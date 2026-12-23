import Canon.Lemmas.FareySet.SymmetryIsotopy
import Canon.Lemmas.FurtherTheory.QuantumTeichmuller.FlipRelations

/-!
# Products of the operators of mapping classes

A symmetry of the Farey set that keeps the central character carries the operators of a cluster
transformation to those of the transformation with the same letters between the images.  So the
composite of an operator of `φ` and an operator of `ψ` is an operator of `φ ∘ ψ`.

## Main results

* `FareySet.IdealTriangulation.exists_smul_of_isSymmetryOver`: the symmetries over one
  homeomorphism.
* `FareySet.IdealTriangulation.IsFlipChainOperator.conj`,
  `FareySet.IdealTriangulation.IsFlipChainOperator.exists_comp_eq`,
  `FareySet.IdealTriangulation.IsMappingClassIntertwiner.exists_comp_eq`: transformations and
  symmetries.
* `FareySet.IdealTriangulation.IsMappingClassIntertwiner.mul`: products.
* `FareySet.IdealTriangulation.exists_isMappingClassIntertwiner`,
  `FareySet.IdealTriangulation.IsMappingClassIntertwiner.exists_eq_smul`: existence and uniqueness.
* `FareySet.IdealTriangulation.IsMappingClassIntertwiner.apply_of_eq_reindex`: symmetries of the
  triangulation.
-/

open QuantumTeichmuller
open Complex (fockGoncharovPhiLine)

noncomputable section

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- The symmetries induced by two lifts of one homeomorphism differ by a deck transformation. -/
theorem exists_smul_of_isSymmetryOver (T : IdealTriangulation G p cusp ι) {φ : S ≃ₜ S}
    {Φ Φ' : Equiv.Perm C} (h : IsSymmetryOver p cusp φ Φ) (h' : IsSymmetryOver p cusp φ Φ') :
    ∃ g : G, ∀ c, Φ' c = g • Φ c := by
  obtain ⟨ψ, hψ, hc⟩ := h
  obtain ⟨ψ', hψ', hc'⟩ := h'
  have hq := T.isQuotientCoveringMap
  have := hq.toContinuousConstSMul
  obtain ⟨e₀⟩ : Nonempty E := PathConnectedSpace.nonempty
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1
    (hq.apply_eq_iff_mem_orbit.1 ((hψ' e₀).trans (hψ e₀).symm))
  have hlift : (fun e => g • ψ e) = ψ' :=
    hq.isCoveringMap.eq_of_comp_eq ((continuous_const_smul g).comp ψ.continuous) ψ'.continuous
      (funext fun e => by
        simp only [Function.comp_apply, hψ', ← hψ]
        exact hq.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩) e₀ hg
  refine ⟨g, fun c => ?_⟩
  by_contra hne
  have hd := T.disjoint_cusp _ _ hne
  rw [← hc', ← T.map_smul_cusp, ← hc, Filter.map_map, ← hlift] at hd
  have := T.cusp_neBot c
  exact Filter.map_neBot.ne (disjoint_self.1 hd)

/-- The symmetries induced by two lifts of one homeomorphism move triangulations in the same way. -/
theorem smul_eq_smul_of_isSymmetryOver (T : IdealTriangulation G p cusp ι) {φ : S ≃ₜ S}
    {Φ Φ' : orderNormalizer G C} (h : IsSymmetryOver p cusp φ Φ) (h' : IsSymmetryOver p cusp φ Φ') :
    Φ' • T = Φ • T := by
  obtain ⟨g, hg⟩ := T.exists_smul_of_isSymmetryOver h h'
  have := T.isFareyAction
  have e : Φ' = smulPerm g * Φ := Subtype.ext (Equiv.ext hg)
  rw [e, mul_smul, smulPerm_smul]

variable [Fintype ι] [DecidableEq ι] {ħ : ℝ} {lam : C → ℝ}
  {V : NondegenerateTriangulation G p cusp ι → Type*}
  [∀ T, NormedAddCommGroup (V T)] [∀ T, InnerProductSpace ℂ (V T)]
  {W : ∀ T, (ι → ℝ) → V T →L[ℂ] V T}
  {hW : ∀ T : NondegenerateTriangulation G p cusp ι, T.1.IsHeisenbergRepresentation ħ lam (W T)}

/-- A transport of the generators by a symmetry transports all the operators. -/
theorem IsHeisenbergRepresentation.transport_apply
    (hW : ∀ T : NondegenerateTriangulation G p cusp ι, T.1.IsHeisenbergRepresentation ħ lam (W T))
    {T T' : NondegenerateTriangulation G p cusp ι} {σ : Equiv.Perm ι} {Φ : orderNormalizer G C}
    (hT' : T'.1 = (Φ • T.1).reindex σ) {J : V T ≃ₗᵢ[ℂ] V T'}
    (hJ : ∀ i (t : ℝ) x, J (W T (t • Pi.single (σ i) 1) x) = W T' (t • Pi.single i 1) (J x))
    (v : ι → ℝ) (x : V T) : J (W T v x) = W T' (v ∘ σ) (J x) := by
  refine WeylSystem.intertwines_of_generators ((hW T').weylSystem T'.2) ((hW T).weylSystem T.2)
    (L := LinearMap.funLeft ℝ ℝ σ) (K := (J.toContinuousLinearEquiv : V T →L[ℂ] V T'))
    (fun u w => ?_) (fun l t y => ?_) v x
  · rw [hT']
    exact xForm_funLeft_smul T.1 Φ σ u w
  · obtain ⟨i, rfl⟩ := σ.surjective l
    rw [show LinearMap.funLeft ℝ ℝ σ (Pi.single (σ i) (1 : ℝ)) = Pi.single i 1 by
      ext r; simp [Pi.single_apply]]
    exact hJ i t y

omit [Fintype ι] [DecidableEq ι] in
/-- The value of a functional at a combination of vectors of numbers of ends of a triangulation,
carried to its image by a symmetry. -/
theorem map_sum_cuspEndCount_comp {T T' : IdealTriangulation G p cusp ι} {σ : Equiv.Perm ι}
    {Φ : orderNormalizer G C} (hT' : T' = (Φ • T).reindex σ) {θ : (ι → ℝ) →ₗ[ℝ] ℝ}
    (hθ : ∀ d, θ (fun e => (T'.cuspEndCount d e : ℝ)) = lam d) (s : Finset C) (r : C → ℝ) :
    θ ((fun e => ∑ c ∈ s, r c * (T.cuspEndCount c e : ℝ)) ∘ σ) =
      ∑ c ∈ s, r c * lam ((Φ : Equiv.Perm C) c) := by
  rw [show (fun e => ∑ c ∈ s, r c * (T.cuspEndCount c e : ℝ)) ∘ σ =
      ∑ c ∈ s, r c • fun e => (T'.cuspEndCount ((Φ : Equiv.Perm C) c) e : ℝ) from
    funext fun e => by simp [hT', Finset.sum_apply, cuspEndCount_reindex, cuspEndCount_map],
    map_sum]
  simp only [_root_.map_smul, hθ, smul_eq_mul]

/-- A symmetry by which the generators can be transported keeps the central character, that is, the
sums of its values whose coefficients give a central element. -/
theorem IsHeisenbergRepresentation.sum_apply_eq_of_transport
    (hW : ∀ T : NondegenerateTriangulation G p cusp ι, T.1.IsHeisenbergRepresentation ħ lam (W T))
    {T T' : NondegenerateTriangulation G p cusp ι} {σ : Equiv.Perm ι} {Φ : orderNormalizer G C}
    (hT' : T'.1 = (Φ • T.1).reindex σ) {J : V T ≃ₗᵢ[ℂ] V T'}
    (hJ : ∀ i (t : ℝ) x, J (W T (t • Pi.single (σ i) 1) x) = W T' (t • Pi.single i 1) (J x))
    (s : Finset C) (r : C → ℝ)
    (hr : ∀ f, ∑ e, (∑ c ∈ s, r c * (T.1.cuspEndCount c e : ℝ)) * (T.1.adjacency e f : ℝ) = 0) :
    ∑ c ∈ s, r c * lam ((Φ : Equiv.Perm C) c) = ∑ c ∈ s, r c * lam c := by
  have := (hW T).nontrivial
  obtain ⟨x, hx⟩ := exists_ne (0 : V T)
  obtain ⟨θ, hθ⟩ := (hW T).exists_character
  obtain ⟨θ', hθ'⟩ := (hW T').exists_character
  rw [← map_sum_cuspEndCount hθ, ← map_sum_cuspEndCount_comp hT' hθ']
  set v : ι → ℝ := fun e => ∑ c ∈ s, r c * (T.1.cuspEndCount c e : ℝ)
  have hv : v ∈ formRadical T.1.signedAdjacency := by
    simpa only [mem_formRadical, T.2.signedAdjacency_apply] using hr
  have hv' : v ∘ σ ∈ formRadical T'.1.signedAdjacency :=
    (radicalReindexEquiv hT' ⟨v, by rwa [signedAdjacency_smul]⟩).2
  refine sub_eq_zero.1 (Complex.eq_zero_of_forall_exp fun t => ?_)
  have h := transport_apply hW hT' hJ (t • v) x
  rw [((hW T).isCharacterSystem T.2 hθ).character _ (Submodule.smul_mem _ t hv),
    show (t • v) ∘ σ = t • v ∘ σ from rfl,
    ((hW T').isCharacterSystem T'.2 hθ').character _ (Submodule.smul_mem _ t hv')] at h
  simp only [smul_apply, one_apply_eq_self, _root_.map_smul, smul_eq_mul] at h
  have h1 := smul_left_injective ℂ (J.map_ne_zero_iff.2 hx) h
  rw [mul_sub, Complex.ofReal_sub, sub_mul, Complex.exp_sub, ← h1, div_self (Complex.exp_ne_zero _)]

variable [∀ T, CompleteSpace (V T)]

/-- The generators can be transported by every symmetry that keeps the central character. -/
theorem IsHeisenbergRepresentation.exists_transport (hħ : ħ ≠ 0)
    (hW : ∀ T : NondegenerateTriangulation G p cusp ι, T.1.IsHeisenbergRepresentation ħ lam (W T))
    {T T' : NondegenerateTriangulation G p cusp ι} {σ : Equiv.Perm ι} {Φ : orderNormalizer G C}
    (hΦ : ∀ (s : Finset C) (r : C → ℝ),
      (∀ f, ∑ e, (∑ c ∈ s, r c * (T.1.cuspEndCount c e : ℝ)) * (T.1.adjacency e f : ℝ) = 0) →
        ∑ c ∈ s, r c * lam ((Φ : Equiv.Perm C) c) = ∑ c ∈ s, r c * lam c)
    (hT' : T'.1 = (Φ • T.1).reindex σ) :
    ∃ J : V T ≃ₗᵢ[ℂ] V T', ∀ v x, J (W T v x) = W T' (v ∘ σ) (J x) := by
  obtain ⟨θ, hθ⟩ := (hW T).exists_character
  obtain ⟨θ', hθ'⟩ := (hW T').exists_character
  refine ((hW T').isCharacterSystem T'.2 hθ').exists_intertwines hħ
    ((hW T).isCharacterSystem T.2 hθ) (L := LinearMap.funLeft ℝ ℝ σ)
    (fun v => ⟨v ∘ σ.symm, funext fun i => by simp⟩)
    (fun u v => by rw [hT']; exact xForm_funLeft_smul T.1 Φ σ u v) fun v hv => ?_
  obtain ⟨s, r, rfl, hr⟩ := exists_eq_sum_cuspEndCount T.2 hv
  rw [map_sum_cuspEndCount hθ, ← hΦ s r hr]
  exact map_sum_cuspEndCount_comp hT' hθ' s r

/-- **Transformations and symmetries.**  Transports of the generators by a symmetry carry the
operators of a transformation to those of the transformation with the same letters between the
images. -/
theorem IsFlipChainOperator.conj {w : List (ι ⊕ Equiv.Perm ι)}
    {T T' : NondegenerateTriangulation G p cusp ι} {R : V T' →L[ℂ] V T}
    (h : IsFlipChainOperator hW w T T' R) {Φ : orderNormalizer G C}
    {J : ∀ A : NondegenerateTriangulation G p cusp ι, V A ≃ₗᵢ[ℂ] V ⟨Φ • A.1, A.2.smul Φ⟩}
    (hJ : ∀ A v x, J A (W A v x) = W _ v (J A x)) :
    IsFlipChainOperator hW w ⟨Φ • T.1, T.2.smul Φ⟩ ⟨Φ • T'.1, T'.2.smul Φ⟩
      ((J T).toLinearIsometry.toContinuousLinearMap ∘L R ∘L
        (J T').symm.toLinearIsometry.toContinuousLinearMap) := by
  have hJ' : ∀ A v x, (J A).symm (W _ v x) = W A v ((J A).symm x) := fun A v x => by
    rw [LinearIsometryEquiv.symm_apply_eq, hJ, LinearIsometryEquiv.apply_symm_apply]
  induction h with
  | refl T =>
    refine cast (congrArg _ ?_) (IsFlipChainOperator.refl (hW := hW) ⟨Φ • T.1, T.2.smul Φ⟩)
    exact ContinuousLinearMap.ext fun x => ((J T).apply_symm_apply x).symm
  | @flip w A A' A'' k hk K hK R _ ih =>
    have hK' : (Φ • A.1).IsMonomialIntertwiner k (W ⟨Φ • A.1, A.2.smul Φ⟩)
        (W ⟨Φ • A'.1, A'.2.smul Φ⟩) ((J A').symm.trans (K.trans (J A))) := fun i t x => by
      simp only [LinearIsometryEquiv.trans_apply]
      rw [hJ', hK, hJ]
      simp only [monomialImage, adjacency_smul]
    refine cast (congrArg _ (ContinuousLinearMap.ext fun x => ?_))
      (IsFlipChainOperator.flip (hW := hW) (T := ⟨Φ • A.1, A.2.smul Φ⟩)
        (T' := ⟨Φ • A'.1, A'.2.smul Φ⟩) k (hk.smul Φ) _ hK' ih)
    simp only [flipIntertwiner, UnitaryGroup.functionalCalculus_eq_calculus]
    have e := ((hW A).unitaryGroup k).intertwine_calculus
      ((hW ⟨Φ • A.1, A.2.smul Φ⟩).unitaryGroup k) ((J A).toContinuousLinearEquiv : V A →L[ℂ] _)
      (fun t v => hJ A _ v) (fockGoncharovPhiLine ħ) (K (R ((J A'').symm x)))
    refine Eq.trans ?_ e.symm
    simp
  | @relabel w A A' A'' σ hσ L hL R _ ih =>
    have hσ' : Φ • A'.1 = (Φ • A.1).reindex σ := (congrArg _ hσ).trans (smul_reindex Φ A.1 σ)
    refine cast (congrArg _ (ContinuousLinearMap.ext fun x => ?_))
      (IsFlipChainOperator.relabel (hW := hW) (T := ⟨Φ • A.1, A.2.smul Φ⟩)
        (T' := ⟨Φ • A'.1, A'.2.smul Φ⟩) σ hσ' ((J A).symm.trans (L.trans (J A')))
        (fun i t x => ?_) ih)
    · simp
    · simp only [LinearIsometryEquiv.trans_apply]
      rw [hJ', hL, hJ]

/-- The operators of a homeomorphism are unitary. -/
theorem IsMappingClassIntertwiner.exists_linearIsometryEquiv (hħ : 0 < ħ)
    {T : NondegenerateTriangulation G p cusp ι} {φ : S ≃ₜ S} {u : V T →L[ℂ] V T}
    (hu : IsMappingClassIntertwiner hW T φ u) : ∃ U : V T ≃ₗᵢ[ℂ] V T, ∀ x, u x = U x := by
  obtain ⟨T', σ, Φ, J, R, w, -, -, hR, -, rfl⟩ := hu
  obtain ⟨U, hU⟩ := hR.exists_linearIsometryEquiv hħ
  exact ⟨J.trans U, fun x => hU (J x)⟩

/-- If the generators of one triangulation can be transported by a symmetry, so can those of all. -/
theorem IsHeisenbergRepresentation.exists_transports (hħ : ħ ≠ 0)
    (hW : ∀ T : NondegenerateTriangulation G p cusp ι, T.1.IsHeisenbergRepresentation ħ lam (W T))
    {T T' : NondegenerateTriangulation G p cusp ι} {σ : Equiv.Perm ι} {Φ : orderNormalizer G C}
    (hT' : T'.1 = (Φ • T.1).reindex σ) {J : V T ≃ₗᵢ[ℂ] V T'}
    (hJ : ∀ i (t : ℝ) x, J (W T (t • Pi.single (σ i) 1) x) = W T' (t • Pi.single i 1) (J x)) :
    ∃ K : ∀ A : NondegenerateTriangulation G p cusp ι, V A ≃ₗᵢ[ℂ] V ⟨Φ • A.1, A.2.smul Φ⟩,
      ∀ A v x, K A (W A v x) = W _ v (K A x) := by
  choose K hK using fun A : NondegenerateTriangulation G p cusp ι =>
    IsHeisenbergRepresentation.exists_transport hħ hW (fun s r h =>
      IsHeisenbergRepresentation.sum_apply_eq_of_transport hW hT' hJ s r
        ((sum_cuspEndCount_mul_adjacency_eq_zero_iff s r).2
          ((sum_cuspEndCount_mul_adjacency_eq_zero_iff s r).1 h))) (T := A)
      (T' := ⟨Φ • A.1, A.2.smul Φ⟩) (reindex_one _).symm
  exact ⟨K, hK⟩

/-- The composite of an operator of a transformation that starts at `T` and a transport of the
generators of `T` is the composite of a transport and an operator of a transformation that starts at
the image of `T`. -/
theorem IsFlipChainOperator.exists_comp_eq {w : List (ι ⊕ Equiv.Perm ι)}
    {T T' T₁ : NondegenerateTriangulation G p cusp ι} {R : V T₁ →L[ℂ] V T}
    (h : IsFlipChainOperator hW w T T₁ R) {σ : Equiv.Perm ι} {Φ : orderNormalizer G C}
    (hT' : T'.1 = (Φ • T.1).reindex σ) {J : V T ≃ₗᵢ[ℂ] V T'}
    (hJ : ∀ i (t : ℝ) x, J (W T (t • Pi.single (σ i) 1) x) = W T' (t • Pi.single i 1) (J x))
    {K : ∀ A : NondegenerateTriangulation G p cusp ι, V A ≃ₗᵢ[ℂ] V ⟨Φ • A.1, A.2.smul Φ⟩}
    (hK : ∀ A v x, K A (W A v x) = W _ v (K A x)) :
    ∃ (w' : _) (Q : V ⟨Φ • T₁.1, T₁.2.smul Φ⟩ →L[ℂ] V T'),
      IsFlipChainOperator hW w' T' ⟨Φ • T₁.1, T₁.2.smul Φ⟩ Q ∧ ∀ x, Q (K T₁ x) = J (R x) := by
  have hre : Φ • T.1 = T'.1.reindex σ⁻¹ := by
    rw [hT', reindex_reindex, mul_inv_cancel, reindex_one]
  have hM : ∀ i (t : ℝ) x, (J.symm.trans (K T)) (W T' (t • Pi.single (σ⁻¹ i) 1) x) =
      W _ (t • Pi.single i 1) ((J.symm.trans (K T)) x) := fun i t x => by
    obtain ⟨y, rfl⟩ := J.surjective x
    have e := hJ (σ⁻¹ i) t y
    rw [show σ (σ⁻¹ i) = i from σ.apply_symm_apply i] at e
    simp only [LinearIsometryEquiv.trans_apply]
    rw [← e, J.symm_apply_apply, J.symm_apply_apply, hK]
  exact ⟨_, _, (IsFlipChainOperator.relabel (T' := ⟨Φ • T.1, T.2.smul Φ⟩) σ⁻¹ hre _ hM
    (.refl _)).comp (h.conj hK), fun x => by simp⟩

/-- The composite of an operator of a homeomorphism and an operator of a transformation is the
composite of an operator of a transformation and a transport of the generators. -/
theorem IsMappingClassIntertwiner.exists_comp_eq (hħ : ħ ≠ 0)
    {T : NondegenerateTriangulation G p cusp ι} {φ : S ≃ₜ S} {u : V T →L[ℂ] V T}
    (hu : IsMappingClassIntertwiner hW T φ u) : ∃ (Φ : orderNormalizer G C)
      (K : ∀ A : NondegenerateTriangulation G p cusp ι, V A ≃ₗᵢ[ℂ] V ⟨Φ • A.1, A.2.smul Φ⟩),
      IsSymmetryOver p cusp φ Φ ∧ (∀ A v x, K A (W A v x) = W _ v (K A x)) ∧
        ∀ {w T₁ R}, IsFlipChainOperator hW w T T₁ R → ∃ w' Q,
          IsFlipChainOperator hW w' T ⟨Φ • T₁.1, T₁.2.smul Φ⟩ Q ∧ ∀ x, Q (K T₁ x) = u (R x) := by
  obtain ⟨T', σ, Φ, J, R, w, hΦ, hT', hR, hJ, rfl⟩ := hu
  obtain ⟨K, hK⟩ := IsHeisenbergRepresentation.exists_transports hħ hW hT' hJ
  refine ⟨Φ, K, hΦ, hK, fun h => ?_⟩
  obtain ⟨l, P, hP, hPJ⟩ := h.exists_comp_eq hT' hJ hK
  exact ⟨_, _, hR.comp hP, fun x => congrArg R (hPJ x)⟩

/-- **Products.**  The composite of an operator of `φ` and an operator of `ψ` is an operator of
`φ ∘ ψ`. -/
theorem IsMappingClassIntertwiner.mul (hħ : ħ ≠ 0) {T : NondegenerateTriangulation G p cusp ι}
    {φ ψ : S ≃ₜ S} {u v : V T →L[ℂ] V T} (hu : IsMappingClassIntertwiner hW T φ u)
    (hv : IsMappingClassIntertwiner hW T ψ v) :
    IsMappingClassIntertwiner hW T (φ * ψ) (u ∘L v) := by
  obtain ⟨Φ, K, hΦ, hK, h⟩ := hu.exists_comp_eq hħ
  obtain ⟨T', τ, Ψ, L, Q, w, hΨ, hT', hQ, hL, rfl⟩ := hv
  obtain ⟨l, P, hP, hPQ⟩ := h hQ
  refine ⟨⟨Φ • T'.1, T'.2.smul Φ⟩, τ, Φ * Ψ, L.trans (K T'), P, l, hΦ.mul hΨ, ?_, hP,
    fun i t x => ?_, ContinuousLinearMap.ext fun x => (hPQ (L x)).symm⟩
  · exact (congrArg _ hT').trans ((smul_reindex Φ _ τ).trans
      (congrArg (reindex · τ) (mul_smul Φ Ψ T.1).symm))
  · simp only [LinearIsometryEquiv.trans_apply]
    rw [hL, hK]

/-- **Existence.**  Where all edges are inner, a homeomorphism with a symmetry that keeps the
central character has an operator. -/
theorem exists_isMappingClassIntertwiner (hħ : 0 < ħ)
    (hW : ∀ T : NondegenerateTriangulation G p cusp ι, T.1.IsHeisenbergRepresentation ħ lam (W T))
    (hin : ∀ (A : IdealTriangulation G p cusp ι) i, A.IsInnerEdge i)
    (T : NondegenerateTriangulation G p cusp ι) {φ : S ≃ₜ S} {Φ : orderNormalizer G C}
    (hΦ : IsSymmetryOver p cusp φ Φ) (hlam : ∀ c, lam ((Φ : Equiv.Perm C) c) = lam c) :
    ∃ u, IsMappingClassIntertwiner hW T φ u := by
  obtain ⟨K, hK⟩ := IsHeisenbergRepresentation.exists_transport hħ.ne' hW
    (fun s r _ => by simp only [hlam]) (T := T) (T' := ⟨Φ • T.1, T.2.smul Φ⟩) (reindex_one _).symm
  obtain ⟨w, R, hR⟩ := exists_isFlipChainOperator hħ hW hin T ⟨Φ • T.1, T.2.smul Φ⟩
  exact ⟨_, _, 1, Φ, K, R, w, hΦ, (reindex_one _).symm, hR, fun i t x => hK _ x, rfl⟩

/-- **Uniqueness.**  Where all edges are inner, two operators of one homeomorphism differ by a
phase. -/
theorem IsMappingClassIntertwiner.exists_eq_smul (hħ : 0 < ħ)
    (hin : ∀ (A : IdealTriangulation G p cusp ι) i, A.IsInnerEdge i)
    {T : NondegenerateTriangulation G p cusp ι} {φ : S ≃ₜ S} {u v : V T →L[ℂ] V T}
    (hu : IsMappingClassIntertwiner hW T φ u) (hv : IsMappingClassIntertwiner hW T φ v) :
    ∃ z : Circle, v = (z : ℂ) • u := by
  obtain ⟨T₁, σ, Φ, J, R, w, hΦ, hT₁, hR, hJ, rfl⟩ := hu
  obtain ⟨T₂, τ, Ψ, L, Q, w', hΨ, hT₂, hQ, hL, rfl⟩ := hv
  have hre : T₁.1 = T₂.1.reindex (τ⁻¹ * σ) := by
    rw [hT₁, hT₂, reindex_reindex, mul_inv_cancel_left]
    exact congrArg (reindex · σ) (T.1.smul_eq_smul_of_isSymmetryOver hΨ hΦ)
  obtain ⟨z, hz⟩ := hR.exists_eq_smul hħ hin (hQ.comp (.relabel (τ⁻¹ * σ) hre
    (L.symm.trans J) (fun i t x => by
      obtain ⟨y, rfl⟩ := L.surjective x
      have e := hL ((τ⁻¹ * σ) i) t y
      rw [show τ ((τ⁻¹ * σ) i) = σ i from τ.apply_symm_apply (σ i)] at e
      simp only [LinearIsometryEquiv.trans_apply]
      rw [← e, L.symm_apply_apply, L.symm_apply_apply, hJ]) (.refl T₁)))
  refine ⟨z, ContinuousLinearMap.ext fun x => ?_⟩
  have := DFunLike.congr_fun hz (J x)
  simpa using this

/-- The operators of a homeomorphism that carries the triangulation to itself permute the
generators as it permutes the edges. -/
theorem IsMappingClassIntertwiner.apply_of_eq_reindex (hħ : 0 < ħ)
    (hin : ∀ (A : IdealTriangulation G p cusp ι) i, A.IsInnerEdge i)
    {T : NondegenerateTriangulation G p cusp ι} {φ : S ≃ₜ S} {u : V T →L[ℂ] V T}
    (hu : IsMappingClassIntertwiner hW T φ u) {Φ : orderNormalizer G C}
    (hΦ : IsSymmetryOver p cusp φ Φ) {σ : Equiv.Perm ι} (hσ : T.1 = (Φ • T.1).reindex σ)
    (i : ι) (t : ℝ) (x : V T) :
    u (W T (t • Pi.single (σ i) 1) x) = W T (t • Pi.single i 1) (u x) := by
  obtain ⟨K, hK⟩ := IsHeisenbergRepresentation.exists_transport hħ.ne' hW (fun s r h => by
    obtain ⟨T₁, τ, Ψ, J, R, w, hΨ, hT₁, hR, hJ, rfl⟩ := hu
    obtain ⟨g, hg⟩ := T.1.exists_smul_of_isSymmetryOver hΨ hΦ
    simp only [hg, (hW T).map_smul]
    exact IsHeisenbergRepresentation.sum_apply_eq_of_transport hW hT₁ hJ s r h) hσ
  have hK' : ∀ i (t : ℝ) x, K (W T (t • Pi.single (σ i) 1) x) = W T (t • Pi.single i 1) (K x) :=
    fun i t x => by
      rw [hK]
      congr 2
      ext j
      simp [Pi.single_apply]
  obtain ⟨z, rfl⟩ := IsMappingClassIntertwiner.exists_eq_smul hħ hin
    ⟨T, σ, Φ, K, _, _, hΦ, hσ, .refl T, hK', rfl⟩ hu
  simp [hK']

end IdealTriangulation

end FareySet
