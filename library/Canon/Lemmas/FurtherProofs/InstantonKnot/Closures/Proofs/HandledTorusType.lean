/-
Tori with handles without an annulus.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.HandledTorusMaps
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.SurfaceDomain

/-!
# Tori with handles without an annulus

An annulus of a torus with handles that stays away from the handles is taken out.  What is left is
a surface with two boundary circles, whose genus is the number of the handles.

## Main results

* `InstantonKnot.isConnected_of_frontier_subset`: a closed set is connected if its frontier lies in
  a connected part of it.
* `InstantonKnot.IsHandledTorus.isOfType_compl`.
-/

open scoped Manifold ContDiff
open Set Topology Function Real AlgebraicTopology

namespace FurtherProofs.InstantonKnot

/-- A closed set of a connected space is connected if its frontier lies in a connected part. -/
theorem isConnected_of_frontier_subset {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {E P : Set X} (hE : IsClosed E) (hP : IsConnected P) (hPE : P ⊆ E) (hf : frontier E ⊆ P) :
    IsConnected E := by
  have key : ∀ u v : Set X, IsClosed u → IsClosed v → E ⊆ u ∪ v → Disjoint u v → P ⊆ v →
      E ⊆ v := fun u v hu hv huv hd hPv => by
    have h1 : E ∩ u = interior E ∩ vᶜ := by
      ext x
      constructor
      · rintro ⟨hx, hxu⟩
        exact ⟨by_contra fun h => disjoint_left.1 hd hxu (hPv (hf ⟨subset_closure hx, h⟩)),
          disjoint_left.1 hd hxu⟩
      · rintro ⟨hx, hxv⟩
        exact ⟨interior_subset hx, (huv (interior_subset hx)).resolve_right hxv⟩
    have h2 : IsClopen (E ∩ u) := ⟨hE.inter hu, h1 ▸ isOpen_interior.inter hv.isOpen_compl⟩
    rcases isClopen_iff.1 h2 with h | h
    · exact fun x hx => (huv hx).resolve_left fun hxu => h.subset ⟨hx, hxu⟩
    · obtain ⟨p, hp⟩ := hP.nonempty
      exact absurd (hPv hp) (disjoint_left.1 hd (h.symm.subset (mem_univ p)).2)
  refine ⟨hP.nonempty.mono hPE, (isPreconnected_iff_subset_of_fully_disjoint_closed hE).2
    fun u v hu hv huv hd => ?_⟩
  rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hP.isPreconnected) u v hu hv
    (hPE.trans huv) (by rw [hd.inter_eq, inter_empty]) with h | h
  · exact .inl (key v u hv hu (by rwa [union_comm]) hd.symm h)
  · exact .inr (key u v hu hv huv hd h)

attribute [local instance] finrank_real_complex_fact'

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {h : ℕ} {N : Set (Circle × Circle)} {J : Circle × Circle → F}

/-- The surface without an annulus. -/
theorem IsHandledTorus.isOfType_compl (hJ : IsHandledTorus h N J) {r : ℝ} (h0 : 0 < r)
    (h1 : r < 1) :
    Surface.IsOfType ↥(J '' {x | r < (x.2 : ℂ).re})ᶜ h 2 0 ∧
      Subtype.val '' TopManifold.boundary 2 ↥(J '' {x | r < (x.2 : ℂ).re})ᶜ =
        J '' {x | (x.2 : ℂ).re = r} := by
  have := hJ.isOfType.t2Space
  have := hJ.isOfType.connectedSpace
  -- the angle of the annulus
  obtain ⟨θ, hθ0, hθ1, hcos⟩ : ∃ θ, 0 < θ ∧ θ < π / 2 ∧ cos θ = r :=
    ⟨arccos r, arccos_pos.2 h1, arccos_lt_pi_div_two.2 h0, cos_arccos (by linarith) h1.le⟩
  have hre : ∀ t : ℝ, (Circle.exp t : ℂ).re = cos t := fun t => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have hlt : ∀ t : ℝ, |t| < θ → r < cos t := fun t ht => by
    rw [← hcos, ← cos_abs t]
    exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg t) (by linarith) ht
  have hgt : ∀ t : ℝ, θ < |t| → |t| ≤ π → cos t < r := fun t ht ht' => by
    rw [← hcos, ← cos_abs t]
    exact cos_lt_cos_of_nonneg_of_le_pi hθ0.le ht' ht
  have harc : ∀ a : Circle, r ≤ (a : ℂ).re → ∃ t : ℝ, |t| ≤ θ ∧ Circle.exp t = a := fun a ha =>
    ⟨Complex.arg a, not_lt.1 fun ht => ha.not_gt <| by
      have := hgt _ ht (Complex.abs_arg_le_pi a)
      rwa [← hre, Circle.exp_arg] at this, Circle.exp_arg a⟩
  have hN : ∀ x : Circle × Circle, 0 ≤ (x.2 : ℂ).re → x ∉ N := fun x hx hxN =>
    (hJ.neg x hxN).2.1.not_ge hx
  have hN1 : ∀ a : Circle, ((1 : Circle), a) ∉ N := fun a ha => by
    have := (hJ.neg _ ha).1.1
    simp at this
    linarith
  have hc : ∀ x ∉ N, ContinuousAt J x := fun x hx =>
    (hJ.isLocalDiffeomorphAt x hx).contMDiffAt.continuousAt
  have hJc : ∀ {X : Type} [TopologicalSpace X] (g : X → Circle × Circle) (t : X), Continuous g →
      g t ∉ N → ContinuousAt (fun t => J (g t)) t := fun g t hg ht => (hc _ ht).comp hg.continuousAt
  have hrc : Continuous fun x : Circle × Circle => (x.2 : ℂ).re := by fun_prop
  -- the annulus and its closure
  set A := J '' {x | r < (x.2 : ℂ).re} with hA
  have hAo : IsOpen A := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    have hloc : IsLocalHomeomorphOn J Nᶜ :=
      IsLocalDiffeomorphOn.isLocalHomeomorphOn fun x => hJ.isLocalDiffeomorphAt x x.2
    rw [← hloc.map_nhds_eq (hN x (h0.trans hx).le)]
    exact Filter.image_mem_map ((isOpen_lt continuous_const hrc).mem_nhds hx)
  have hcl : closure A = J '' {x | r ≤ (x.2 : ℂ).re} := by
    refine (closure_minimal (image_mono fun x (hx : r < _) => hx.le) (hJ.isClosed_image
      (isClosed_le continuous_const hrc)
      (disjoint_left.2 fun x hx => hN x (h0.le.trans hx)))).antisymm ?_
    rintro _ ⟨⟨p, a⟩, ha, rfl⟩
    obtain ⟨t, ht, rfl⟩ := harc a ha
    refine closure_mono ?_ (mem_closure_image (s := Ioo (-θ) θ)
      (hJc (fun t : ℝ => (p, Circle.exp t)) t (by fun_prop) (hN _ (h0.le.trans ha)))
      (by rw [closure_Ioo (by linarith)]; exact abs_le.1 ht))
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨_, (hlt s (abs_lt.2 hs)).trans_eq (hre s).symm, rfl⟩
  have hB : ∀ x ∉ N, J x ∈ closure A ↔ r ≤ (x.2 : ℂ).re := fun x hx => by
    rw [hcl]
    refine ⟨?_, fun h => ⟨x, h, rfl⟩⟩
    rintro ⟨y, hy, hxy⟩
    rwa [← hJ.injOn (hN y (h0.le.trans hy)) hx hxy]
  have hA' : ∀ x ∉ N, J x ∈ A ↔ r < (x.2 : ℂ).re := fun x hx => by
    refine ⟨?_, fun h => ⟨x, h, rfl⟩⟩
    rintro ⟨y, hy, hxy⟩
    rwa [← hJ.injOn (hN y (h0.trans hy).le) hx hxy]
  have hfr : frontier Aᶜ = J '' {x | (x.2 : ℂ).re = r} := by
    rw [frontier_compl, hAo.frontier_eq, hcl]
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact ⟨x, ((hA' x (hN x (h0.le.trans hx))).not.1 hy |> not_lt.1).antisymm hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx.ge, rfl⟩, (hA' x (hN x (h0.le.trans hx.ge))).not.2 hx.not_gt⟩
  -- the two circles
  have hε : ∀ (i : Fin 2) (t : ℝ), cos ((![1, -1] i : ℝ) * t) = cos t := fun i t => by
    fin_cases i <;> simp
  have hγr : ∀ a : Circle, (a : ℂ).re = r → ∃ i : Fin 2, Circle.exp (![1, -1] i * θ) = a :=
      fun a ha => by
    obtain ⟨t, ht, rfl⟩ := harc a ha.ge
    have ht' : |t| = θ := ht.antisymm (not_lt.1 fun h => (hlt t h).ne' ((hre t).symm.trans ha))
    rcases abs_choice t with h | h
    · exact ⟨0, by simp [← ht', h]⟩
    · exact ⟨1, by simp [← ht', h]⟩
  have hreg : closure (interior Aᶜ) = Aᶜ := by
    rw [interior_compl]
    refine (closure_minimal (compl_subset_compl.2 subset_closure) hAo.isClosed_compl).antisymm
      fun y hy => ?_
    by_cases hy' : y ∈ closure A
    · obtain ⟨⟨p, a⟩, ha, rfl⟩ := hfr.subset (by
        rw [frontier_compl, hAo.frontier_eq]
        exact ⟨hy', hy⟩ : y ∈ frontier Aᶜ)
      obtain ⟨i, rfl⟩ := hγr a ha
      refine closure_mono ?_ (mem_closure_image (s := Ioo θ (π / 2))
        (hJc (fun t : ℝ => (p, Circle.exp (![1, -1] i * t))) θ (by fun_prop)
          (hN _ (h0.le.trans_eq ha.symm)))
        (by rw [closure_Ioo hθ1.ne]; exact ⟨le_rfl, hθ1.le⟩))
      rintro _ ⟨s, hs, rfl⟩
      have hs' : (Circle.exp (![1, -1] i * s) : ℂ).re = cos s := by rw [hre, hε]
      refine (hB _ (hN _ ?_)).not.2 ?_
      · exact (cos_pos_of_mem_Ioo ⟨by linarith [hs.1], hs.2⟩).le.trans_eq hs'.symm
      · refine not_le.2 (hs'.trans_lt (hgt s ?_ ?_)) <;> rw [abs_of_pos (hθ0.trans hs.1)]
        · exact hs.1
        · linarith [hs.2]
    · exact subset_closure hy'
  let γ : Fin 2 → Circle → F := fun i p => J (p, Circle.exp (![1, -1] i * θ))
  have hγN : ∀ (i : Fin 2) (p : Circle), (p, Circle.exp (![1, -1] i * θ)) ∉ N := fun i p =>
    hN _ (by rw [hre, hε, hcos]; exact h0.le)
  have hγ : ∀ i, IsEmbedding (γ i) := fun i =>
    (continuous_iff_continuousAt.2 fun p =>
      hJc (fun p : Circle => (p, Circle.exp (![1, -1] i * θ))) p (by fun_prop) (hγN i p)
      ).isClosedEmbedding (fun p q h => congrArg Prod.fst (hJ.injOn (hγN i p) (hγN i q) h))
      |>.isEmbedding
  have hd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)) := fun i j hij => by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    have h2 := congrArg (fun x : Circle × Circle => (x.2 : ℂ).im)
      (hJ.injOn (hγN j q) (hγN i p) hq)
    have h3 := sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at h2
    fin_cases i <;> fin_cases j <;> simp at h2 hij <;> linarith
  have hfr' : frontier Aᶜ = ⋃ i, range (γ i) := by
    rw [hfr]
    refine Subset.antisymm ?_ (iUnion_subset fun i => ?_)
    · rintro _ ⟨⟨p, a⟩, ha, rfl⟩
      obtain ⟨i, rfl⟩ := hγr a ha
      exact mem_iUnion.2 ⟨i, p, rfl⟩
    · rintro _ ⟨p, rfl⟩
      exact ⟨_, by rw [mem_ofPred, hre, hε, hcos], rfl⟩
  -- an arc from one to the other
  have hcon : IsConnected Aᶜ := by
    let c : ℝ → F := fun t => J (1, Circle.exp t)
    have hcc : Continuous c := continuous_iff_continuousAt.2 fun t =>
      hJc (fun t : ℝ => (1, Circle.exp t)) t (by fun_prop) (hN1 _)
    have hle : θ ≤ 2 * π - θ := by linarith
    have hP : IsConnected (c '' Icc θ (2 * π - θ) ∪ range (γ 0) ∪ range (γ 1)) := by
      have h2 := (isConnected_Icc hle).image c hcc.continuousOn
      have h3 := fun i => isConnected_range (hγ i).continuous
      refine .union ⟨c (2 * π - θ), .inl ⟨_, right_mem_Icc.2 hle, rfl⟩, 1, ?_⟩
        (.union ⟨c θ, ⟨_, left_mem_Icc.2 hle, rfl⟩, 1, ?_⟩ h2 (h3 0)) (h3 1)
      · simp [γ, c, sub_eq_add_neg, Circle.exp_add]
      · simp [γ, c]
    have hγA : ∀ i, range (γ i) ⊆ Aᶜ := fun i => (subset_iUnion (fun i => range (γ i)) i).trans
      (hfr'.symm.subset.trans hAo.isClosed_compl.frontier_subset)
    refine isConnected_of_frontier_subset hAo.isClosed_compl hP
      (union_subset (union_subset ?_ (hγA 0)) (hγA 1))
      (hfr'.subset.trans (iUnion_subset fun i => ?_))
    · rintro _ ⟨t, ht, rfl⟩
      refine (hA' _ (hN1 _)).not.2 (not_lt.2 ((hre t).trans_le ?_))
      rw [← hcos]
      rcases le_total t π with h | h
      · exact cos_le_cos_of_nonneg_of_le_pi hθ0.le h ht.1
      · rw [← cos_two_pi_sub]
        exact cos_le_cos_of_nonneg_of_le_pi hθ0.le (by linarith) (by linarith [ht.2])
    · fin_cases i
      · exact subset_union_right.trans subset_union_left
      · exact subset_union_right
  obtain ⟨h', ht, hb, hχ⟩ := exists_isOfType_of_frontier hJ.isOfType hAo.isClosed_compl hcon hreg
    hγ hd hfr'
  -- the closed annulus has Euler characteristic zero
  have hh : h' = h := by
    let ψ : Circle × Icc (-θ) θ → F := fun q => J (q.1, Circle.exp q.2)
    have hψr : ∀ q : Circle × Icc (-θ) θ, r ≤ (Circle.exp q.2 : ℂ).re := fun q => by
      rw [hre, ← hcos, ← cos_abs q.2]
      exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) (abs_le.2 q.2.2)
    have hψN := fun q => hN (q.1, Circle.exp q.2) (h0.le.trans (hψr q))
    have hψ : IsEmbedding ψ := (continuous_iff_continuousAt.2 fun q =>
      hJc (fun q : Circle × Icc (-θ) θ => (q.1, Circle.exp q.2)) q (by fun_prop) (hψN q)
      ).isClosedEmbedding (fun p q h => by
        have h2 := hJ.injOn (hψN p) (hψN q) h
        refine Prod.ext (Prod.ext_iff.1 h2).1 (Subtype.ext ?_)
        rw [← Circle.arg_exp (x := p.2) (by linarith [p.2.2.1]) (by linarith [p.2.2.2]),
          ← Circle.arg_exp (x := q.2) (by linarith [q.2.2.1]) (by linarith [q.2.2.2])]
        exact congrArg (fun x : Circle × Circle => Complex.arg x.2) h2) |>.isEmbedding
    have hψ' : range ψ = closure Aᶜᶜ := by
      rw [compl_compl, hcl]
      refine Subset.antisymm (range_subset_iff.2 fun q => ⟨_, hψr q, rfl⟩) ?_
      rintro _ ⟨⟨p, a⟩, ha, rfl⟩
      obtain ⟨t, ht, rfl⟩ := harc a ha
      exact ⟨(p, ⟨t, abs_le.1 ht⟩), rfl⟩
    have : ContractibleSpace (Icc (-θ) θ) :=
      (convex_Icc _ _).contractibleSpace (nonempty_Icc.2 (by linarith))
    have h2 := (Manifold.eulerCharacteristic_circle_prod_eq_zero
      (isHomologyFinite_of_contractibleSpace (X := Icc (-θ) θ))).2
    rw [eulerCharacteristic_eq_of_homeomorph (hψ.toHomeomorph.trans (.setCongr hψ')), hχ] at h2
    push_cast at h2
    omega
  exact ⟨hh ▸ ht, hb.trans hfr⟩

end FurtherProofs.InstantonKnot
