import Canon.Lemmas.FurtherTheory.FloerNaturality.Evolution
import Mathlib.Geometry.Manifold.PartitionOfUnity

open Function Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [CompactSpace M]

/-- The family `Φ` is a smooth isotopy from the identity that moves only points of `K` and no
point of `P`. -/
structure IsIsotopyOn (K P : Set M) (Φ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) : Prop where
  /-- It is smooth in time and point. -/
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : ℝ × M => Φ p.1 p.2
  /-- It starts at the identity. -/
  apply_zero : ∀ x, Φ 0 x = x
  /-- It moves only points of `K`. -/
  eq_of_notMem : ∀ t, ∀ x ∉ K, Φ t x = x
  /-- It moves no point of `P`. -/
  eq_of_mem : ∀ t, ∀ x ∈ P, Φ t x = x

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] in
/-- The velocity of an isotopy vanishes at the points that do not move. -/
theorem IsIsotopyOn.velocity_eq_zero {K P : Set M} {Ψ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}
    (hΨ : IsIsotopyOn K P Ψ) {V : ℝ × M → E} (hΨV : ∀ x, IsTrajectory V (fun t => Ψ t x) univ)
    (t : ℝ) {x : M} (hx : x ∈ P) : V (t, x) = 0 := by
  have h1 := hΨV x t (mem_univ t)
  have h2 : (fun t => Ψ t x) = fun _ => x := funext fun t => hΨ.eq_of_mem t x hx
  rw [h2] at h1
  have h3 := DFunLike.congr_fun (hasMFDerivAt_unique h1 (hasMFDerivAt_const x t)) (1 : ℝ)
  have h4 : (1 : ℝ) • V (t, x) = 0 := h3
  rwa [one_smul] at h4

/-- **Localisation of isotopies.**  An isotopy that keeps a compact set in an open set agrees near
the compact set, up to a change of the time, with one supported in the open set. -/
theorem IsIsotopyOn.exists_localised {P K O : Set M} {Ψ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}
    (hΨ : IsIsotopyOn univ P Ψ) (hK : IsCompact K) (hO : IsOpen O)
    (hKO : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, Ψ t x ∈ O) :
    ∃ L ⊆ O, IsCompact L ∧ ∃ N, IsOpen N ∧ K ⊆ N ∧ ∃ Φ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M,
      IsIsotopyOn L P Φ ∧ ∀ t, ∀ x ∈ N, Φ t x = Ψ (Real.smoothTransition t) x := by
  obtain ⟨V, hV, hΨV⟩ := exists_velocity hΨ.contMDiff
  have hΨc : Continuous fun p : ℝ × M => Ψ p.1 p.2 := hΨ.contMDiff.continuous
  let C : Set M := (fun p : ℝ × M => Ψ p.1 p.2) '' (Icc (0 : ℝ) 1 ×ˢ K)
  have hC : IsCompact C := (isCompact_Icc.prod hK).image hΨc
  have hCO : C ⊆ O := by
    rintro _ ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
    exact hKO t ht x hx
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, E) (n := ⊤)
    hO.isClosed_compl hC.isClosed (disjoint_left.2 fun x hx hxC => hx (hCO hxC))
  obtain ⟨A, hA, hAO, hA0⟩ := eventually_nhdsSet_iff_exists.1 hf0
  obtain ⟨W, hW, hWC, hW1⟩ := eventually_nhdsSet_iff_exists.1 hf1
  obtain ⟨φ, hφs, hφ0, hφt, hφu⟩ := exists_evolution (hV.smul f.contMDiff)
  have hI : Icc (0 : ℝ) 1 ⊆ Ioo (-1) 2 := fun t ht =>
      ⟨lt_of_lt_of_le (by norm_num) ht.1, ht.2.trans_lt one_lt_two⟩
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hσ : ∀ t, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hcomp : ∀ a ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, φ u a (φ a u x) = x :=
    fun a ha u hu x => ((hφu _ (-1) 2 subset_rfl (hφt a ha x) u (hI hu) a (hI ha)).symm).trans
      (hφ0 a x)
  -- where the velocity vanishes the points rest
  have hrest : ∀ x, (∀ t, f x • V (t, x) = 0) → ∀ u ∈ Icc (0 : ℝ) 1, φ 0 u x = x := by
    intro x hx u hu
    refine (hφu (fun _ => x) (-1) 2 subset_rfl (fun t _ => ?_) 0 (hI h0I) u (hI hu)).symm
    refine (hasMFDerivAt_const x t).congr_mfderiv (ContinuousLinearMap.ext fun (e : ℝ) => ?_)
    show (0 : E) = e • (f x • V (t, x))
    rw [hx t, smul_zero]
  refine ⟨tsupport f, ?_, (isClosed_tsupport f).isCompact,
    {x | ∀ t ∈ Icc (0 : ℝ) 1, Ψ t x ∈ W}, ?_, fun x hx t ht => hWC ⟨(t, x), ⟨ht, hx⟩, rfl⟩,
    fun t =>
      { toFun := φ 0 (Real.smoothTransition t)
        invFun := φ (Real.smoothTransition t) 0
        left_inv := fun x => hcomp 0 h0I _ (hσ t) x
        right_inv := fun x => hcomp _ (hσ t) 0 h0I x
        contMDiff_toFun := hφs.comp (contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id))
        contMDiff_invFun := hφs.comp
          (contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id)) },
    ⟨?_, fun x => ?_, fun t x hx => ?_, fun t x hx => ?_⟩, fun t x hx => ?_⟩
  · have h1 : tsupport f ⊆ Aᶜ := closure_minimal (fun x hx hxA => hx (hA0 x hxA)) hA.isClosed_compl
    exact fun x hx => by_contra fun hxO => h1 hx (hAO hxO)
  · refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    exact isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
      (hΨc.comp continuous_swap).continuousAt.eventually (hW.mem_nhds (hx t ht))
  · exact hφs.comp (contMDiff_const.prodMk
      (((Real.smoothTransition.contDiff (n := ⊤)).contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd))
  · show φ 0 (Real.smoothTransition 0) x = x
    rw [Real.smoothTransition.zero, hφ0]
  · refine hrest x (fun t => ?_) _ (hσ t)
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  · exact hrest x (fun t => by rw [hΨ.velocity_eq_zero hΨV t hx, smul_zero]) _ (hσ t)
  · show φ 0 (Real.smoothTransition t) x = Ψ (Real.smoothTransition t) x
    let B : Set ℝ := Ioo (-1) 2 ∩ (fun v => Ψ v x) ⁻¹' W
    have hB : IsOpen B := isOpen_Ioo.inter
      (hW.preimage (hΨc.comp (by fun_prop : Continuous fun v : ℝ => (v, x))))
    have hBI : Icc (0 : ℝ) 1 ⊆ B := fun v hv => ⟨hI hv, hx v hv⟩
    obtain ⟨l, hl, hlB⟩ := exists_Ioc_subset_of_mem_nhds (hB.mem_nhds (hBI h0I)) ⟨-1, by norm_num⟩
    obtain ⟨r, hr, hrB⟩ := exists_Ico_subset_of_mem_nhds
      (hB.mem_nhds (hBI (right_mem_Icc.2 zero_le_one))) ⟨2, one_lt_two⟩
    have hlr : Ioo l r ⊆ B := by
      intro v hv
      rcases le_total v 0 with hv0 | hv0
      · exact hlB ⟨hv.1, hv0⟩
      rcases le_total 1 v with hv1 | hv1
      · exact hrB ⟨hv1, hv.2⟩
      exact hBI ⟨hv0, hv1⟩
    have htr : IsTrajectory (fun p => f p.2 • V p) (fun t => Ψ t x) (Ioo l r) := by
      intro v hv
      have h1 := hΨV x v (mem_univ v)
      show HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t => Ψ t x) v ((1 : ℝ →L[ℝ] ℝ).smulRight
        (f (Ψ v x) • V (v, Ψ v x)))
      rwa [hW1 _ (hlr hv).2, one_smul]
    have h := hφu _ l r (hlr.trans inter_subset_left) htr 0 ⟨hl, zero_lt_one.trans hr⟩ _
      ⟨lt_of_lt_of_le hl (hσ t).1, lt_of_le_of_lt (hσ t).2 hr⟩
    rw [h, hΨ.apply_zero]

end FurtherTheory.FloerNaturality
