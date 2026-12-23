/-
Closed curves in the small cylinder and their edges to the base points.
-/
import Canon.Lemmas.LinkHomotopy.Decide.GridChain
import Canon.Lemmas.LinkHomotopy.Markov.Based

/-!
# Systems of closed curves with edges

Closed curves in the small cylinder of a star together with paths to them from the base points,
forming a based system, give a based system of loops and so a class of configurations.  Nearby
curves have edges giving the same class, polygons have edges that are unions of segments, and the
closure of the class is link-homotopic to the curves.

## Main definitions and results

* `LinkHomotopy.IsSegmental`: finite unions of segments.
* `LinkHomotopy.Star.IsSystem`, `LinkHomotopy.Star.systemClass`.
* `LinkHomotopy.Star.exists_margin`: nearby curves.
* `LinkHomotopy.Star.exists_edges`: edges for polygons.
* `LinkHomotopy.Star.linkHomotopic_closure_system`: the closure of a system.
-/

open Set Function Real Filter
open scoped unitInterval Topology
open DiscStringLink (openDisc centres cylinder toSphere)

noncomputable section

namespace LinkHomotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite union of segments. -/
def IsSegmental (A : Set E) : Prop :=
  ∃ S : List (E × E), A = segmentUnion S

/-- A segment is segmental. -/
theorem isSegmental_segment (a b : E) : IsSegmental (segment ℝ a b) :=
  ⟨[(a, b)], by ext z; simp [mem_segmentUnion]⟩

/-- A union of two segmental sets is segmental. -/
theorem IsSegmental.union {A B : Set E} (hA : IsSegmental A) (hB : IsSegmental B) :
    IsSegmental (A ∪ B) := by
  obtain ⟨S, rfl⟩ := hA
  obtain ⟨T, rfl⟩ := hB
  exact ⟨S ++ T, by ext z; simp only [mem_union, mem_segmentUnion, List.mem_append, or_and_right,
    exists_or]⟩

/-- A union of finitely many segmental sets is segmental. -/
theorem IsSegmental.biUnion {ι : Type*} (s : Finset ι) {A : ι → Set E}
    (hA : ∀ i ∈ s, IsSegmental (A i)) : IsSegmental (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by ext z; simp [mem_segmentUnion]⟩
  | insert i s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hA i (Finset.mem_insert_self _ _)).union
      (ih fun j hj => hA j (Finset.mem_insert_of_mem hj))

/-- A polygon is segmental. -/
theorem isSegmental_poly : ∀ (a : E) (l : List E) (b : E), IsSegmental (range (poly a l b))
  | a, [], b => by
    rw [show poly a [] b = Path.segment a b from rfl, Path.range_segment]
    exact isSegmental_segment a b
  | a, v :: l, b => by
    rw [show poly a (v :: l) b = (Path.segment a v).trans (poly v l b) from rfl, Path.trans_range,
      Path.range_segment]
    exact (isSegmental_segment a v).union (isSegmental_poly v l b)

/-- A closed polygon is segmental. -/
theorem isSegmental_closedPoly {m : ℕ} (hm : m ≠ 0) (v : ℕ → E) :
    IsSegmental (range (closedPoly m v)) := by
  have e : range (closedPoly m v) =
      ⋃ k ∈ Finset.range m, segment ℝ (v k) (v ((k + 1) % m)) := by
    refine Subset.antisymm (range_subset_iff.2 fun θ => ?_) (iUnion₂_subset fun k hk => ?_)
    · obtain ⟨k, hk, t, ht, e⟩ := exists_closedPoly_eq v hm θ
      rw [e]
      refine mem_iUnion₂.2 ⟨k, Finset.mem_range.2 hk, ?_⟩
      rw [segment_eq_image_lineMap]
      exact ⟨t, ht, rfl⟩
    · rw [Finset.mem_range] at hk
      rintro _ hz
      rw [segment_eq_image_lineMap] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
      have hk' : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
      refine ⟨((k : ℝ) + t) / m * (2 * π), ?_⟩
      rw [closedPoly_mul_two_pi v hm (div_nonneg
          (by linarith [ht.1, k.cast_nonneg (α := ℝ)]) hm'.le)
          ((div_le_one hm').2 (by linarith [ht.2])), div_mul_cancel₀ _ hm'.ne',
        polyLine_eq _ hk (by linarith [ht.1]) (by linarith [ht.2]), add_sub_cancel_left,
        Nat.mod_eq_of_lt hk]
  rw [e]
  exact IsSegmental.biUnion _ fun k _ => isSegmental_segment _ _

/-- Continuous closed curves are near polygons through their own samples, uniformly in a
parameter. -/
theorem exists_closedPoly_near {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {ι : Type*}
    [Finite ι] {F : ι → ℝ × ℝ → X} (hF : ∀ i, Continuous (F i))
    (hp : ∀ i u, Periodic (fun t => F i (u, t)) (2 * π)) {η : ℝ} (hη : 0 < η) :
    ∃ M ≠ 0, ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ,
      dist (closedPoly M (fun k => F i (u, k / M * (2 * π))) θ) (F i (u, θ)) ≤ η := by
  obtain ⟨M, hM, hM1⟩ := ((eventually_all.2 fun i => eventually_dist_le (hF i) (hp i) hη).and
    (eventually_ge_atTop 1)).exists
  refine ⟨M, by omega, fun i u hu θ => ?_⟩
  simpa using dist_closedPoly_le_of_near (fun k => F i (u, k / M * (2 * π))) (by omega)
    (g := fun t => F i (u, t)) (hp i u) (ε := η) (ε' := 0)
    (fun s t hst => hM i u hu u hu s t (by rw [sub_self, abs_zero]; positivity) hst)
    (fun k _ => by simp) θ

namespace Star

variable {n : ℕ} {p : Fin n ↪ openDisc} {S : Star p} {L L' : Fin n → ℝ → ℂ × ℝ}

variable (S) in
/-- Closed curves in the small cylinder with edges from the base points, based together. -/
structure IsSystem (L : Fin n → ℝ → ℂ × ℝ) (e : ∀ j, Path (base p j) (L j 0)) : Prop where
  continuous : ∀ j, Continuous (L j)
  periodic : ∀ j, Periodic (L j) (2 * π)
  mem_small : ∀ j θ, L j θ ∈ S.small
  isBased : S.IsBased fun j => range (e j) ∪ range (L j)

/-- The based loop of an edge and a curve. -/
def systemLoop {j : Fin n} {f : ℝ → ℂ × ℝ} (e : Path (base p j) (f 0)) (hc : Continuous f)
    (hp : Periodic f (2 * π)) : Path (base p j) (base p j) :=
  (e.trans (curveLoop f hc hp)).trans e.symm

/-- The loop of an edge and a curve runs on both. -/
theorem systemLoop_mem {j : Fin n} {f : ℝ → ℂ × ℝ} (e : Path (base p j) (f 0)) (hc : Continuous f)
    (hp : Periodic f (2 * π)) (t : I) : systemLoop e hc hp t ∈ range e ∪ range f := by
  have he : ∀ s, e s ∈ range e ∪ range f := fun s => Or.inl (mem_range_self s)
  exact Path.trans_mem (Path.trans_mem he fun s => Or.inr (mem_range_self _)) (Path.symm_mem he) t

variable {e : ∀ j, Path (base p j) (L j 0)}

/-- The loops of a system are based. -/
theorem IsSystem.isBased_loops (h : S.IsSystem L e) :
    S.IsBased fun j => range (systemLoop (e j) (h.continuous j) (h.periodic j)) :=
  h.isBased.mono fun _ => range_subset_iff.2 (systemLoop_mem _ _ _)

/-- The class of a system. -/
def systemClass (h : S.IsSystem L e) : ConfigClass p :=
  ConfigClass.mk (baseConfig _ h.isBased_loops)

/-- Sets in the open cylinder that are disjoint stay disjoint in the 3-sphere. -/
theorem disjoint_image_toSphere {A B : Set (ℂ × ℝ)} (hA : A ⊆ innerCylinder)
    (hB : B ⊆ innerCylinder) (h : Disjoint A B) :
    Disjoint ((fun x => toSphere x.1 x.2) '' A) ((fun x => toSphere x.1 x.2) '' B) := by
  rw [disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
  obtain ⟨hz, m, hm⟩ := toSphere_eq_iff.1 e
  obtain ⟨-, a0, a1⟩ := hA hx
  obtain ⟨-, b0, b1⟩ := hB hy
  have h3 : (m : ℝ) < 1 := by linarith
  have h4 : (-1 : ℝ) < m := by linarith
  have hm0 : m = 0 := by
    have h5 : m < 1 := by exact_mod_cast h3
    have h6 : -1 < m := by exact_mod_cast h4
    omega
  exact h.ne_of_mem hx hy (Prod.ext hz.symm (by simp [hm, hm0]))

/-- **The closure of a system is link-homotopic to its curves.** -/
theorem linkHomotopic_closure_system (h : S.IsSystem L e) :
    Knot.LinkHomotopic (baseConfig _ h.isBased_loops).closure
      fun j θ => toSphere (L j θ).1 (L j θ).2 := by
  refine (linkHomotopic_closure_baseConfig h.isBased_loops).trans ?_
  let T : Fin n → Set ThreeSphere := fun j =>
    (fun x => toSphere x.1 x.2) '' (range (e j) ∪ range (L j))
  refine LoopHomotopic.linkHomotopic T (fun j k hjk => disjoint_image_toSphere
    (h.isBased.subset j) (h.isBased.subset k) (h.isBased.disjoint j k hjk)) fun j => ?_
  let f : ℝ → ThreeSphere := fun θ => toSphere (L j θ).1 (L j θ).2
  have hf : Continuous f := continuous_toSphere.comp (h.continuous j)
  have hfp : Periodic f (2 * π) := fun θ => by simp only [f, h.periodic j θ]
  have he : ∀ t, (e j).map continuous_toSphere t ∈ T j := fun t =>
    ⟨e j t, Or.inl (mem_range_self t), rfl⟩
  have hl : ∀ t, curveLoop f hf hfp t ∈ T j := fun t => ⟨_, Or.inr (mem_range_self _), rfl⟩
  have := LoopHomotopic.conj (S := T j) he hl
  rw [loopCurve_curveLoop] at this
  convert this using 2
  ext1; funext t
  simp only [systemLoop, Path.map_coe, Function.comp_apply, Path.trans_apply, Path.symm_apply]
  split_ifs <;> rfl

/-- **Nearby curves.**  Curves in the small cylinder near those of a system have edges that give
the same class, made of the old ones and segments. -/
theorem exists_margin (h : S.IsSystem L e) : ∃ η > 0, ∀ L' : Fin n → ℝ → ℂ × ℝ,
    (∀ j, Continuous (L' j)) → (∀ j, Periodic (L' j) (2 * π)) → (∀ j θ, L' j θ ∈ S.small) →
    (∀ j θ, dist (L' j θ) (L j θ) < η) →
      ∃ e' : ∀ j, Path (base p j) (L' j 0), ∃ h' : S.IsSystem L' e',
        (∀ j, range (e' j) = range (e j) ∪ segment ℝ (L j 0) (L' j 0)) ∧
          systemClass h' = systemClass h := by
  have hK : ∀ j, IsCompact (range (e j) ∪ range (L j)) := fun j =>
    (isCompact_range (e j).continuous).union
      ((h.periodic j).compact_of_continuous (by positivity) (h.continuous j))
  have hev : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ j k, j ≠ k →
      Disjoint (Metric.thickening η (range (e j) ∪ range (L j)))
        (Metric.thickening η (range (e k) ∪ range (L k))) := by
    simp only [eventually_all]
    intro j k hjk
    obtain ⟨δ, hδ, hd⟩ :=
      (h.isBased.disjoint j k hjk).exists_thickenings (hK j) (hK k).isClosed
    filter_upwards [nhdsWithin_le_nhds (eventually_le_nhds hδ)] with η hη
    exact hd.mono (Metric.thickening_mono hη _) (Metric.thickening_mono hη _)
  obtain ⟨η, hd, hη : 0 < η⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨η, hη, fun L' hc hp hm hnear => ?_⟩
  let A : Fin n → Set (ℂ × ℝ) := fun j =>
    range (e j) ∪ Metric.thickening η (range (e j) ∪ range (L j)) ∩ S.small
  have hsub : ∀ j, A j ⊆ Metric.thickening η (range (e j) ∪ range (L j)) := fun j =>
    union_subset (subset_union_left.trans (Metric.self_subset_thickening hη _)) inter_subset_left
  have hA : S.IsBased A := by
    refine ⟨fun j => union_subset (fun x hx => h.isBased.subset j (Or.inl hx))
      (inter_subset_right.trans S.small_subset), fun j k hjk x hx => ?_,
      fun j k hjk => (hd j k hjk).mono (hsub j) (hsub k)⟩
    rcases hx with hx | hx
    · exact h.isBased.notMem_ray j k hjk x (Or.inl hx)
    · exact S.small_notMem_ray hx.2 k
  -- the straight family of systems
  let F : I → Fin n → ℝ → ℂ × ℝ := fun u j θ => (1 - (u : ℝ)) • L j θ + (u : ℝ) • L' j θ
  have hFm : ∀ u j θ, F u j θ ∈ S.small ∧ dist (F u j θ) (L j θ) < η := fun u j θ =>
    ⟨S.convex_small (h.mem_small j θ) (hm j θ) (sub_nonneg.2 u.2.2) u.2.1 (sub_add_cancel 1 _),
      Metric.mem_ball.1 (convex_ball (L j θ) η (Metric.mem_ball_self hη)
        (Metric.mem_ball.2 (hnear j θ)) (sub_nonneg.2 u.2.2) u.2.1 (sub_add_cancel 1 _))⟩
  let G : ∀ u j, Path (base p j) (F u j 0) := fun u j =>
    (e j).trans (Path.segment (L j 0) (F u j 0))
  have hFA : ∀ u j θ, F u j θ ∈ A j := fun u j θ => Or.inr
    ⟨Metric.mem_thickening_iff.2 ⟨L j θ, Or.inr (mem_range_self θ), (hFm u j θ).2⟩, (hFm u j θ).1⟩
  have hseg : ∀ u j, segment ℝ (L j 0) (F u j 0) ⊆ A j := fun u j z hz => Or.inr
    ⟨Metric.mem_thickening_iff.2 ⟨L j 0, Or.inr (mem_range_self 0), Metric.mem_ball.1
        ((convex_ball (L j 0) η).segment_subset (Metric.mem_ball_self hη)
          (Metric.mem_ball.2 (hFm u j 0).2) hz)⟩,
      S.convex_small.segment_subset (h.mem_small j 0) (hFm u j 0).1 hz⟩
  have hG : ∀ u j, range (G u j) ⊆ A j := fun u j => by
    rw [Path.trans_range, Path.range_segment]
    exact union_subset subset_union_left (hseg u j)
  have hFc : ∀ j, Continuous fun w : I × ℝ => F w.1 j w.2 := fun j => by
    have := h.continuous j; have := hc j
    fun_prop
  have hFp : ∀ u j, Periodic (F u j) (2 * π) := fun u j θ => by
    simp only [F, h.periodic j θ, hp j θ]
  have hsys : ∀ u, S.IsSystem (F u) (G u) := fun u =>
    ⟨fun j => (hFc j).comp (Continuous.prodMk_right u), hFp u, fun j θ => (hFm u j θ).1,
      hA.mono fun j => union_subset (hG u j) (range_subset_iff.2 (hFA u j))⟩
  have hfam : systemClass (hsys 0) = systemClass (hsys 1) := by
    refine ConfigClass.mk_eq_mk_iff.2 (homotopic_baseConfig_family
      (fun u j => systemLoop (G u j) ((hsys u).continuous j) ((hsys u).periodic j))
      (fun j => ?_) fun u => (hsys u).isBased_loops)
    have hseg' : Continuous fun w : I × I => Path.segment (L j 0) (F w.1 j 0) w.2 := by
      simp only [Path.segment_apply, AffineMap.lineMap_apply_module]
      have := h.continuous j; have := hc j
      fun_prop
    have hGc := Path.trans_continuous_family (a := fun _ : I => base p j) (b := fun _ => L j 0)
      (c := fun u => F u j 0) (fun _ => e j) ((e j).continuous.comp continuous_snd)
      (fun u => Path.segment (L j 0) (F u j 0)) hseg'
    refine Path.trans_continuous_family (a := fun _ : I => base p j) (b := fun u => F u j 0)
      (c := fun _ => base p j)
      (fun u => (G u j).trans (curveLoop (F u j) ((hsys u).continuous j) ((hsys u).periodic j)))
      (Path.trans_continuous_family (a := fun _ : I => base p j) (b := fun u => F u j 0)
        (c := fun u => F u j 0) (fun u => G u j) hGc
        (fun u => curveLoop (F u j) ((hsys u).continuous j) ((hsys u).periodic j)) ?_)
      (fun u => (G u j).symm) (Path.symm_continuous_family _ hGc)
    show Continuous fun w : I × I => F w.1 j (w.2 * (2 * π))
    exact (hFc j).comp (f := fun w : I × I => (w.1, (w.2 : ℝ) * (2 * π))) (by fun_prop)
  -- both ends of the family
  have key : ∀ (f : Fin n → ℝ → ℂ × ℝ) (g : ∀ j, Path (base p j) (f j 0)) (hfg : S.IsSystem f g)
      (f' : Fin n → ℝ → ℂ × ℝ) (g' : ∀ j, Path (base p j) (f' j 0)) (hfg' : S.IsSystem f' g'),
      f' = f → (∀ j t, g' j t = (g j).trans (Path.refl (f j 0)) t) →
      systemClass hfg' = systemClass hfg := by
    rintro f g hfg _ g' hfg' rfl hg
    rename_i f'
    refine ConfigClass.mk_eq_mk_iff.2 (baseConfig_congr hfg.isBased (fun j => ?_) _ _)
    have m1 : ∀ t, g j t ∈ range (g j) ∪ range (f' j) := fun t => Or.inl (mem_range_self t)
    have e1 : g' j = (g j).trans (Path.refl (f' j 0)) := Path.ext (funext (hg j))
    rw [systemLoop, systemLoop, e1]
    have h1 := Path.HomotopicIn.trans_refl m1
    exact (h1.hcomp (.refl fun t => Or.inr (mem_range_self _))).hcomp h1.symm₂
  let e' : ∀ j, Path (base p j) (L' j 0) := fun j => (G 1 j).cast rfl (by simp [F])
  have hF1 : F 1 = L' := funext fun j => funext fun θ => by simp [F]
  have he' : ∀ j, range (e' j) = range (e j) ∪ segment ℝ (L j 0) (L' j 0) := fun j => by
    rw [show range (e' j) = range (G 1 j) from rfl, Path.trans_range, Path.range_segment, hF1]
  have h' : S.IsSystem L' e' := by
    refine ⟨hc, hp, hm, hA.mono fun j => ?_⟩
    rw [show range (L' j) = range (F 1 j) by rw [hF1]]
    exact union_subset (hG 1 j) (range_subset_iff.2 (hFA 1 j))
  refine ⟨e', h', he', ?_⟩
  rw [← key L e h (F 0) (G 0) (hsys 0) (funext fun j => funext fun θ => by simp [F]) fun j t => by
    simp only [G, Path.trans_apply]
    split_ifs
    · rfl
    · simp [F, Path.segment_apply], hfam]
  refine ConfigClass.mk_eq_mk_iff.2 (baseConfig_congr (A := A) hA (fun j => ?_) _ _)
  have e1 : systemLoop (e' j) (h'.continuous j) (h'.periodic j) =
      systemLoop (G 1 j) ((hsys 1).continuous j) ((hsys 1).periodic j) := by
    ext1; funext t
    simp only [systemLoop, Path.trans_apply, Path.symm_apply]
    split_ifs
    · rfl
    · exact (congrFun (congrFun hF1 j) _).symm
    · rfl
  rw [e1]
  exact .refl fun t => union_subset (hG 1 j) (range_subset_iff.2 (hFA 1 j)) (systemLoop_mem _ _ _ t)

/-- **Edges.**  Disjoint closed curves in the small cylinder have segmental edges that avoid
given segmental sets round the curves of the other indices. -/
theorem exists_edges_avoid (hc : ∀ j, Continuous (L j)) (hp : ∀ j, Periodic (L j) (2 * π))
    (hm : ∀ j θ, L j θ ∈ S.small) {Z : Fin n → Set (ℂ × ℝ)} (hs : ∀ j, IsSegmental (Z j))
    (hLZ : ∀ j, range (L j) ⊆ Z j)
    (hbase : ∀ j k, j ≠ k → base p j ∉ Z k) (hend : ∀ j k, j ≠ k → L j 0 ∉ Z k)
    (hd : ∀ j k, j ≠ k → Disjoint (range (L j)) (range (L k))) :
    ∃ e : ∀ j, Path (base p j) (L j 0), S.IsSystem L e ∧ (∀ j, IsSegmental (range (e j))) ∧
      ∀ j k, j ≠ k → Disjoint (range (e j)) (Z k) := by
  classical
  let U : Fin n → Set (ℂ × ℝ) := fun j =>
    innerCylinder ∩ ⋂ k ∈ {k | j ≠ k}, Prod.fst ⁻¹' (S.ray k)ᶜ
  have hU : ∀ j, IsOpen (U j) := fun j => isOpen_innerCylinder.inter
    ((Set.toFinite _).isOpen_biInter fun k _ =>
      (S.isClosed_ray k).isOpen_compl.preimage continuous_fst)
  let good : ∀ j, Path (base p j) (L j 0) → Prop := fun j γ =>
    IsSegmental (range γ) ∧ range γ ⊆ U j ∧ ∀ k, j ≠ k → Disjoint (range γ) (Z k)
  suffices key : ∀ s : Finset (Fin n), ∃ e : ∀ j, Path (base p j) (L j 0), (∀ j ∈ s, good j (e j)) ∧
      ∀ j ∈ s, ∀ k ∈ s, j ≠ k → Disjoint (range (e j)) (range (e k)) by
    obtain ⟨e, he, hee⟩ := key Finset.univ
    refine ⟨e, ⟨hc, hp, hm, fun j => ?_, fun j k hjk x hx => ?_, fun j k hjk => ?_⟩,
      fun j => (he j (Finset.mem_univ _)).1, fun j => (he j (Finset.mem_univ _)).2.2⟩
    · exact union_subset (fun x hx => ((he j (Finset.mem_univ _)).2.1 hx).1)
        (range_subset_iff.2 fun θ => S.small_subset (hm j θ))
    · rcases hx with hx | ⟨θ, rfl⟩
      · exact mem_iInter₂.1 ((he j (Finset.mem_univ _)).2.1 hx).2 k hjk
      · exact S.small_notMem_ray (hm j θ) k
    · exact disjoint_union_left.2 ⟨disjoint_union_right.2
        ⟨hee j (Finset.mem_univ _) k (Finset.mem_univ _) hjk,
          ((he j (Finset.mem_univ _)).2.2 k hjk).mono_right (hLZ k)⟩,
        disjoint_union_right.2 ⟨(((he k (Finset.mem_univ _)).2.2 j hjk.symm).mono_right
          (hLZ j)).symm, hd j k hjk⟩⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun j => Path.segment _ _, by simp, by simp⟩
  | insert i s his ih =>
    obtain ⟨e, he, hee⟩ := ih
    obtain ⟨T, hT⟩ := (IsSegmental.biUnion (Finset.univ.erase i) fun k _ => hs k).union
      (IsSegmental.biUnion s fun k hk => (he k hk).1)
    have hbase : base p i ∉ segmentUnion T := by
      rw [← hT]
      rintro (h | h)
      · obtain ⟨k, hk, hx⟩ := mem_iUnion₂.1 h
        exact hbase i k (Finset.ne_of_mem_erase hk).symm hx
      · obtain ⟨k, hk, hx⟩ := mem_iUnion₂.1 h
        have hki : k ≠ i := fun e' => his (e' ▸ hk)
        exact mem_iInter₂.1 ((he k hk).2.1 hx).2 i hki (S.centre_mem_ray i)
    have hend : L i 0 ∉ segmentUnion T := by
      rw [← hT]
      rintro (h | h)
      · obtain ⟨k, hk, hx⟩ := mem_iUnion₂.1 h
        exact hend i k (Finset.ne_of_mem_erase hk).symm hx
      · obtain ⟨k, hk, hx⟩ := mem_iUnion₂.1 h
        exact disjoint_left.1 ((he k hk).2.2 i fun e' => his (e' ▸ hk)) hx
          (hLZ i (mem_range_self 0))
    -- a path off the other walls
    let c : ℂ × ℝ := (S.center, 1 / 2)
    have hc' : c ∈ S.small := ⟨Metric.mem_ball_self S.radius_pos, by norm_num [c], by norm_num [c]⟩
    let γ : Path (base p i) (L i 0) := (Path.segment (base p i) c).trans (Path.segment c (L i 0))
    have hsmallU : S.small ⊆ U i := fun x hx =>
      ⟨S.small_subset hx, mem_iInter₂.2 fun k _ => S.small_notMem_ray hx k⟩
    have hfirst : segment ℝ (base p i) c ⊆ U i := by
      rintro _ ⟨u, v, hu, hv, huv, rfl⟩
      refine ⟨convex_innerCylinder ⟨centres_mem_ball p i, by norm_num [base], by norm_num [base]⟩
        (S.small_subset hc') hu hv huv, mem_iInter₂.2 fun k hk ⟨t, ht, e'⟩ => ?_⟩
      have ht0 : t ≠ 0 := by linarith [mem_Ici.1 ht]
      refine S.notMem_line i k hk (t⁻¹ * u) ?_
      have e2 : t • (centres p k - S.center) = u • (centres p i - S.center) := by
        have e'' : S.center + t • (centres p k - S.center) = u • centres p i + v • S.center := e'
        rw [eq_sub_of_add_eq' huv] at e''
        linear_combination (norm := module) e''
      rw [mul_smul, ← e2, inv_smul_smul₀ ht0, add_sub_cancel]
    have hγ : ∀ t, γ t ∈ cylinder ∩ U i := Path.trans_mem
      (fun t => ⟨innerCylinder_subset (hfirst (segment_path_mem subset_rfl t)).1,
        hfirst (segment_path_mem subset_rfl t)⟩)
      fun t => by
        have := Path.segment_mem_of_convex S.convex_small hc' (hm i 0) t
        exact ⟨innerCylinder_subset (S.small_subset this), hsmallU this⟩
    obtain ⟨l, -, -, hhom, hav⟩ := exists_poly_disjoint (hU i) γ hγ T hbase hend
    set P := poly (base p i) l (L i 0)
    have hP : range P ⊆ U i := range_subset_iff.2 fun t => (hhom.mem_right t).2
    have hPT : ∀ k, (k ∈ Finset.univ.erase i → Disjoint (range P) (Z k)) ∧
        (k ∈ s → Disjoint (range P) (range (e k))) := fun k => by
      refine ⟨fun hk => disjoint_left.2 ?_, fun hk => disjoint_left.2 ?_⟩ <;>
        rintro _ ⟨t, rfl⟩ hx <;> refine hav t (hT ▸ ?_)
      · exact Or.inl (mem_iUnion₂.2 ⟨k, hk, hx⟩)
      · exact Or.inr (mem_iUnion₂.2 ⟨k, hk, hx⟩)
    refine ⟨Function.update e i P, fun j hj => ?_, fun j hj k hk hjk => ?_⟩
    · rcases Finset.mem_insert.1 hj with rfl | hj'
      · rw [update_self]
        exact ⟨isSegmental_poly _ _ _, hP, fun k hk => (hPT k).1
          (Finset.mem_erase.2 ⟨hk.symm, Finset.mem_univ _⟩)⟩
      · rw [update_of_ne fun e' => his (by rw [← e']; exact hj')]
        exact he j hj'
    · rcases Finset.mem_insert.1 hj with rfl | hj'
      · have hks : k ∈ s := (Finset.mem_insert.1 hk).resolve_left hjk.symm
        rw [update_self, update_of_ne hjk.symm]
        exact (hPT k).2 hks
      · rw [update_of_ne fun e' => his (by rw [← e']; exact hj')]
        rcases Finset.mem_insert.1 hk with rfl | hk'
        · rw [update_self]
          exact ((hPT j).2 hj').symm
        · rw [update_of_ne fun e' => his (by rw [← e']; exact hk')]
          exact hee j hj' k hk' hjk

/-- Disjoint segmental closed curves in the small cylinder have segmental edges. -/
theorem exists_edges (hc : ∀ j, Continuous (L j)) (hp : ∀ j, Periodic (L j) (2 * π))
    (hm : ∀ j θ, L j θ ∈ S.small) (hd : ∀ j k, j ≠ k → Disjoint (range (L j)) (range (L k)))
    (hs : ∀ j, IsSegmental (range (L j))) :
    ∃ e : ∀ j, Path (base p j) (L j 0), S.IsSystem L e ∧ ∀ j, IsSegmental (range (e j)) := by
  obtain ⟨e, he, hes, -⟩ := exists_edges_avoid hc hp hm hs (fun _ => subset_rfl)
    (fun j k _ ⟨θ, hθ⟩ => S.small_notMem_ray (hm k θ) j (hθ.symm ▸ S.centre_mem_ray j))
    (fun j k hjk => disjoint_left.1 (hd j k hjk) (mem_range_self 0)) hd
  exact ⟨e, he, hes⟩

end Star

end LinkHomotopy

end
