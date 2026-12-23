import Canon.Bridge.Proofs.Kuperberg.MiddleSurfaceCode
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.CurveIsotopy.Proofs.Disjoint
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.CurveIsotopy.Proofs.Returns

/-!
# Homotopic curves are isotopic

Two simple closed curves of a surface without boundary, compact or not, that are homotopic and
not null-homotopic are isotopic (Baer, Epstein).  While the curves cross, one of them returns on
the other, and surgery along the return gives a homotopic curve that is disjoint from a parallel of
the first curve and crosses a parallel of the second one less often.

## Main results

* `FurtherProofs.DInvariant.CurveIsotopy.exists_isotopy_of_isHomotopicTo`
-/

noncomputable section

open Set Function Filter Metric Topology Surface Canon

open scoped Manifold ContDiff Real

namespace FurtherProofs.DInvariant.CurveIsotopy

open FurtherProofs.DInvariant

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- A curve in minimal position with another one is disjoint from it if it is so from a homotopic
one. -/
theorem ncard_eq_zero_of_disjoint {a b c : SimpleClosedCurve (𝓡 2) F} (h : IsMinimalWith a b)
    (hbc : IsHomotopicTo b c) (hac : Disjoint a.range c.range) :
    (a.range ∩ b.range).ncard = 0 := by
  obtain ⟨ε, -, hε⟩ := hbc
  have := h _ hε
  rw [show Ico (0 : ℝ) 1 ∩ (fun t => c (ε * t)) ⁻¹' a.range = ∅ from
    eq_empty_of_forall_notMem fun t ht => disjoint_left.1 hac ht.2 ⟨_, rfl⟩] at this
  simpa using this

/-- A point of a surface has a neighbourhood whose loops are null-homotopic. -/
theorem exists_nhds_loops (x : F) :
    ∃ N ∈ 𝓝 x, ∀ (a : F) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a) := by
  obtain ⟨V, hV, h⟩ := exists_nhds_loops_nullhomotopic (EuclideanSpace ℝ (Fin 2)) isOpen_univ
    (⟨x, trivial⟩ : (univ : Set F))
  let ι : C(F, (univ : Set F)) := ⟨fun z => ⟨z, trivial⟩, by fun_prop⟩
  exact ⟨ι ⁻¹' V, ι.continuous.continuousAt.preimage_mem_nhds hV, fun a l hl =>
    (h _ (l.map ι.continuous) fun t => hl (mem_range_self t)).map
      ⟨Subtype.val, continuous_subtype_val⟩⟩

/-- Parallels are homotopic. -/
theorem isHomotopicTo_parallel {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e) (r s : ℝ) :
    IsHomotopicTo (he.parallel r) (he.parallel s) :=
  ⟨1, .inl rfl, fun q => e (q.2, r + q.1 * (s - r)),
    he.contMDiff.continuous.comp (by fun_prop), fun t => by simp [IsAnnularBand.parallel],
    fun t => by simp [IsAnnularBand.parallel], fun u t => he.periodic t _⟩

variable [T2Space F] [SecondCountableTopology F] [ConnectedSpace F] [IsManifold (𝓡 2) ∞ F]

omit [SecondCountableTopology F] in
/-- Two crossing homotopic curves that are not null-homotopic: a homotopic curve is disjoint from a
parallel of the first and crosses a parallel of the second less often. -/
theorem exists_fewer_crossings (o : ManifoldOrientation (𝓡 2) F) {U : Set F} (hU : IsOpen U)
    {a b : SimpleClosedCurve (𝓡 2) F} (haU : a.range ⊆ U) (hbU : b.range ⊆ U)
    (hab : a.IsTransverse b) (hh : IsHomotopicTo a b)
    (hn : ∀ z, ¬ LoopHomotopic a.toFun fun _ => z) (hne : (a.range ∩ b.range).ncard ≠ 0) :
    ∃ a' b' c : SimpleClosedCurve (𝓡 2) F, a'.range ⊆ U ∧ b'.range ⊆ U ∧ c.range ⊆ U ∧
      (∃ h, IsIsotopicToIdIn (𝓡 2) U h ∧ h '' a.range = a'.range) ∧
      (∃ h, IsIsotopicToIdIn (𝓡 2) U h ∧ h '' b'.range = b.range) ∧
      Disjoint a'.range c.range ∧ IsHomotopicTo c a ∧ c.IsTransverse b' ∧
      (c.range ∩ b'.range).ncard < (a.range ∩ b.range).ncard := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  have : PathConnectedSpace F := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  by_contra hG
  obtain ⟨E, _, p, hp, hps, _, _⟩ := exists_simplyConnected_covering (X := F) exists_nhds_loops
  obtain ⟨e, he, hea, heU⟩ := exists_annularBand_subset o hU haU
  obtain ⟨f, hf, hfb, hfU⟩ := exists_annularBand_subset o hU hbU
  -- the return
  have hmin : ¬ (IsMinimalWith a b ∧ IsMinimalWith b a) := fun h => hne
    (ncard_eq_zero_of_disjoint h.1 (hh.symm.trans (hea ▸ isHomotopicTo_parallel he 0 1))
      (hea ▸ he.disjoint_parallel zero_ne_one))
  obtain ⟨β, A₀, φ₀, φ₁, u, v, hβ, hA₀, hφ, hφ', hfree₀, hu, hv⟩ :=
    (isMinimalWith_or_exists_return o hab hp hps).resolve_left hmin
  obtain ⟨A, Â, x₀, x₁, ε, hε, hAr, hAfun, hÂ, hx, hx', he₀, he₁⟩ :=
    exists_segment_of_return o hab hp hps hn hβ hA₀ hφ hφ' hfree₀ hu hv
  have hfree : ∀ t ∈ Ioo φ₀ φ₁, b t ∉ A.range := hAr ▸ hfree₀
  have hAb : A.IsTransverse b := hab.of_range_eq hAr rfl
  have hA₀b : A x₀ = b φ₀ := by rw [← hÂ, ← he₀, hβ]
  have hA₁b : A x₁ = b φ₁ := by
    rw [← hβ, he₁, hÂ, show A.toFun (x₁ - 1) = A x₁ from A.periodic.sub_eq x₁]
  -- the two parallels
  obtain ⟨r, hr, -, hrA, hrcard⟩ := hf.exists_parallel_arc o (g := A) (hfb.symm ▸ hAb.symm) hx hx'
    (hfb.symm ▸ ⟨φ₀, hA₀b.symm⟩) one_pos
  obtain ⟨s, hs, -, hsb, hscard⟩ := he.exists_parallel_arc o (g := b) (hea.symm ▸ hab) hφ hφ'
    (hea.symm ▸ hAr ▸ ⟨x₀, hA₀b⟩) one_pos
  set b' := hf.parallel r
  set a' := he.parallel s
  have hbb' : Disjoint b.range b'.range := hfb ▸ hf.disjoint_parallel (Ne.symm hr)
  have haa' : Disjoint A.range a'.range := hAr ▸ hea ▸ he.disjoint_parallel (Ne.symm hs)
  have hoff : ∀ {x φ}, A x = b φ → A x ∉ b'.range ∪ a'.range := fun {x φ} h => by
    rintro (h' | h')
    exacts [disjoint_left.1 hbb' ⟨φ, rfl⟩ (h ▸ h'), disjoint_left.1 haa' ⟨x, rfl⟩ h']
  obtain ⟨c, hcU, hcK, hct, j, hj, hcA, -⟩ := exists_surgery_loopHomotopic_pow o hU (hAr ▸ haU) hbU
    hAb hp hps hβ hÂ (m := 1) hx hx' hφ hφ' he₀ (by simpa using he₁) hfree
    (b'.isCompact_range.isClosed.union a'.isCompact_range.isClosed) (hoff hA₀b) (hoff hA₁b)
  have hcA' : IsHomotopicTo c A := ⟨j, by
    rcases Int.natAbs_eq_iff.1 hj with rfl | rfl <;> simp, hcA⟩
  have hctb : c.IsTransverse b' :=
    hct b' subset_union_left hrA.symm (SimpleClosedCurve.isTransverse_of_disjoint hbb')
  have hcta : a'.IsTransverse c :=
    (hct a' subset_union_right (SimpleClosedCurve.isTransverse_of_disjoint haa') hsb.symm).symm
  have hres : ∀ S ⊆ b'.range ∪ a'.range,
      c.range ∩ S = (A.toFun '' Ioo x₀ x₁ ∪ b.toFun '' Ioo φ₀ φ₁) ∩ S := fun S hS => by
    simpa only [inter_assoc, inter_eq_right.2 hS] using congrArg (· ∩ S) hcK
  -- the new curve is disjoint from the parallel of the first one
  have hone : (a'.range ∩ c.range).ncard ≤ 1 := by
    rw [inter_comm, hres _ subset_union_right, union_inter_distrib_right,
      (haa'.mono_left (image_subset_range A.toFun _)).inter_eq, empty_union, inter_comm]
    refine hscard.trans ((ncard_le_ncard (t := {b φ₁}) ?_ (finite_singleton _)).trans
      (ncard_singleton _).le)
    rintro _ ⟨hz, t, ht, rfl⟩
    rcases ht.2.eq_or_lt with rfl | h
    · rfl
    · exact absurd (hAr ▸ hea ▸ hz) (hfree t ⟨ht.1, h⟩)
  have hdis : Disjoint a'.range c.range := by
    rw [disjoint_iff_inter_eq_empty, ← ncard_eq_zero (finite_inter_range o hcta)]
    rcases isMinimalWith_or_exists_return o hcta hp hps with h | h
    · exact ncard_eq_zero_of_disjoint h.1 hcA' haa'.symm
    · obtain ⟨γ, α, t₀, t₁, y, z, hγ, hα, ht, ht', -, hy, hz⟩ := h
      refine absurd hone (not_le.2 ((one_lt_ncard (finite_inter_range o hcta)).2
        ⟨c t₀, ⟨⟨y, ?_⟩, t₀, rfl⟩, c t₁, ⟨⟨z, ?_⟩, t₁, rfl⟩, fun h => ?_⟩))
      · rw [← hα, hy, hγ]
      · rw [← hα, hz, hγ]
      · linarith [c.injOn_Ico t₀ ⟨le_rfl, lt_add_of_pos_right _ zero_lt_one⟩ ⟨ht.le, ht'⟩ h]
  have himg : ∀ {g : ℝ × ℝ → F} (hg : IsAnnularBand (𝓡 2) g) (t u : ℝ) {h : F → F},
      (∀ x, h (hg.parallel t x) = hg.parallel u x) →
      h '' (hg.parallel t).range = (hg.parallel u).range := fun hg t u h hh => by
    rw [SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
    exact congrArg range (funext hh)
  obtain ⟨h₁, hh₁, hm₁⟩ := exists_isIsotopicToIdIn_parallel o hU he heU 0 s
  obtain ⟨h₂, hh₂, hm₂⟩ := exists_isIsotopicToIdIn_parallel o hU hf hfU r 0
  refine hG ⟨a', b', c, range_subset_iff.2 fun t => heU ⟨_, rfl⟩,
    range_subset_iff.2 fun t => hfU ⟨_, rfl⟩, hcU, ⟨h₁, hh₁, hea ▸ himg he 0 s hm₁⟩,
    ⟨h₂, hh₂, hfb ▸ himg hf r 0 hm₂⟩, hdis, hcA'.trans (isHomotopicTo_of_range_eq hAr), hctb, ?_⟩
  rw [hres _ subset_union_left, union_inter_distrib_right,
    (hbb'.mono_left (image_subset_range b.toFun _)).inter_eq, union_empty, inter_comm]
  refine hrcard.trans_lt ?_
  rw [hfb, ← hAr]
  refine ncard_lt_ncard ⟨fun z hz => ⟨image_subset_range _ _ hz.2, hz.1⟩, fun h => ?_⟩
    (finite_inter_range o hAb)
  obtain ⟨t, ht, hta⟩ := (h ⟨⟨x₀, rfl⟩, φ₀, hA₀b.symm⟩).2
  linarith [A.injOn_Ico x₀ ⟨le_rfl, lt_add_of_pos_right _ zero_lt_one⟩ ⟨ht.1.le, ht.2.trans_lt hx'⟩
      hta.symm, ht.1]

/-- **Homotopic curves are isotopic** if they are not null-homotopic, inside any open set about
them outside which there are only essential curves of other classes. -/
theorem exists_isotopy_of_isHomotopicTo (o : ManifoldOrientation (𝓡 2) F) {U : Set F}
    (hU : IsOpen U) {a b : SimpleClosedCurve (𝓡 2) F} (haU : a.range ⊆ U) (hbU : b.range ⊆ U)
    (hh : IsHomotopicTo a b) (hn : ∀ z, ¬ LoopHomotopic a.toFun fun _ => z)
    (hO : HasOtherCurves U a) : ∃ h, IsIsotopicToIdIn (𝓡 2) U h ∧ h '' a.range = b.range := by
  suffices key : ∀ n, ∀ a b : SimpleClosedCurve (𝓡 2) F, a.range ⊆ U → b.range ⊆ U →
      IsHomotopicTo a b → (∀ z, ¬ LoopHomotopic a.toFun fun _ => z) → HasOtherCurves U a →
      a.IsTransverse b → (a.range ∩ b.range).ncard = n →
      ∃ h, IsIsotopicToIdIn (𝓡 2) U h ∧ h '' a.range = b.range by
    obtain ⟨φ, hφ, ht⟩ := exists_isIsotopicToIdIn_isTransverse o (fun _ : Unit => a)
      (fun _ : Fin 1 => b) (fun i j h => absurd (Subsingleton.elim i j) h) hU fun _ => hbU
    have hφb : φ '' b.range = (b.mapDiffeomorph φ).range :=
      (b.range_mapDiffeomorph φ).symm
    obtain ⟨h, hh', hm⟩ := key _ a (b.mapDiffeomorph φ) haU
      (hφb ▸ image_subset_iff.2 fun x hx => hφ.mapsTo (hbU hx))
      (hh.trans (isHomotopicTo_of_isotopy hφ hφb)) hn hO (ht () 0) rfl
    obtain ⟨g, hg, hgl, -⟩ := hφ.exists_inverse
    exact ⟨g ∘ h, hg.comp hh', by rw [image_comp, hm, ← hφb, hgl.image_image]⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b haU hbU hh hn hO hab hcard
    rcases eq_or_ne n 0 with rfl | hn0
    · exact exists_isotopy_of_disjoint o hU haU hbU (disjoint_iff_inter_eq_empty.2
        ((ncard_eq_zero (finite_inter_range o hab)).1 hcard)) hh hn hO
    obtain ⟨a', b', c, ha'U, hb'U, hcU, ⟨h₁, hh₁, hm₁⟩, ⟨h₂, hh₂, hm₂⟩, hac, hca, hcb, hlt⟩ :=
      exists_fewer_crossings o hU haU hbU hab hh hn (hcard ▸ hn0)
    have haa' := isHomotopicTo_of_isotopy hh₁ hm₁
    obtain ⟨h₃, hh₃, hm₃⟩ := exists_isotopy_of_disjoint o hU ha'U hcU hac
      (haa'.symm.trans hca.symm) (haa'.symm.not_null hn) (hO.congr haa')
    obtain ⟨h₄, hh₄, hm₄⟩ := ih _ (hcard ▸ hlt) c b' hcU hb'U
      (hca.trans (hh.trans (isHomotopicTo_of_isotopy hh₂ hm₂).symm)) (hca.not_null hn)
      (hO.congr hca.symm) hcb rfl
    exact ⟨h₂ ∘ h₄ ∘ h₃ ∘ h₁, hh₂.comp (hh₄.comp (hh₃.comp hh₁)), by
      rw [image_comp, image_comp, image_comp, hm₁, hm₃, hm₄, hm₂]⟩

end FurtherProofs.DInvariant.CurveIsotopy
