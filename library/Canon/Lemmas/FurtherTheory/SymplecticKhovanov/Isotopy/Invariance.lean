/-
Invariance of Floer cohomology over a path in the base of a tame family.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.Comparison
import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.FloerShift
import Canon.Lemmas.FurtherNotions.KahlerFloer.Degrees
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.AmbientMaps
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.CarriedComplex
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.ExactPullback
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Invariance
import Canon.Lemmas.TopManifold.SubmanifoldBasic

/-!
# Invariance of Floer cohomology over a path in the base

Two pairs of graded Lagrangian submanifolds of members of a tame family, joined over one path in
the base, have the same Floer cohomology.

## Main definitions and results

* `FurtherTheory.SymplecticKhovanov.IsRegularPair`: transverse graded Lagrangian submanifolds with
  a path of almost complex structures that computes their Floer cohomology.
* `FurtherTheory.SymplecticKhovanov.IsRegularPair.exists_pullback`: they come from one member.
* `FurtherTheory.SymplecticKhovanov.IsRegularPair.nonempty_discCohomology_equiv`: invariance.
* `FurtherTheory.SymplecticKhovanov.nonempty_cohomology_equiv_of_areJoined`: the same for Floer
  data.
-/

open Set Function Module EmbeddedKahler SeidelSmith SeidelSmith.Transport HeegaardFloer
open scoped ContDiff InnerProductSpace Manifold

namespace FurtherTheory.SymplecticKhovanov

section Pair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]

/-- The submanifolds `L₀` and `L₁` of `Y`, with the gradings `a₀` and `a₁`, are transverse, all
holomorphic discs between them are cut out for the path `J` of tamed structures on the manifold `M`,
which `ι` embeds onto `Y`, and `deg` gives the degrees of their common points. -/
structure IsRegularPair (Y L₀ : Set E) (a₀ : E → ℝ) (L₁ : Set E) (a₁ : E → ℝ) (ι : M → E)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) (deg : M → ℤ) : Prop where
  isKahlerEmbedding : IsKahlerEmbedding (d := d) ι
  range_eq : range ι = Y
  isTamedStructure : ∃ K, IsCompact K ∧ IsTamedStructure ι K J
  inf_eq_bot : ∀ y ∈ L₀ ∩ L₁, tangent L₀ y ⊓ tangent L₁ y = ⊥
  isRegularFor : IsRegularFor J (ι ⁻¹' L₀) (ι ⁻¹' L₁)
  hasMaslovDegree : ∀ x, ι x ∈ L₀ → ι x ∈ L₁ → HasMaslovDegree Y (ι x) (tangent L₀ (ι x))
    (a₀ (ι x)) (tangent L₁ (ι x)) (a₁ (ι x)) (deg x)

end Pair

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {d : ℕ}
  {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {L₀ L₁ : Set E} {a₀ a₁ : E → ℝ}

/-- The forms of a volume family are volume forms on the members. -/
theorem IsVolumeFamily.isVolumeFormOn {B W : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {G : B × E → W} {O : Set B}
    (hη : IsVolumeFamily G O η) (hG : IsTameFamily G O) (hd : finrank ℂ E = d + finrank ℂ W) {β : B}
    (hβ : β ∈ O) : IsVolumeFormOn (level G β) η := by
  refine ⟨hη.continuousOn.mono fun p hp => ⟨β, hβ, hp.1, fun i =>
    (hG.mem_tangent_iff hβ hp.1 _).1 (hp.2 i)⟩, fun y hy => ?_⟩
  have hY := hG.isRegularFibre hβ
  let e := (stdOrthonormalBasis ℂ (fderiv ℂ (fun y => G (β, y)) y).ker).reindex
    (finCongr (hY.finrank_ker hd hy))
  have he : Orthonormal ℂ fun i => (e i : E) :=
    e.orthonormal.comp_linearIsometry (Submodule.subtypeₗᵢ _)
  have ht : ∀ i, (e i : E) ∈ tangent (level G β) y := fun i => (hY.mem_tangent_iff hy).2 (e i).2
  refine ⟨fun i => e i, ht, hη.ne_zero β hβ y hy _ (he.linearIndependent.restrict_scalars' ℝ)
    (fun i => (hG.mem_tangent_iff hβ hy _).1 (ht i)) fun i j => ?_⟩
  rw [symplecticForm, orthonormal_iff_ite.1 he i j]
  split_ifs <;> simp

/-- A path of graded Lagrangian submanifolds starts with one. -/
theorem IsGradedPath.isGradedLagrangian {F : ℝ → Set E} {L : Set E} {f : ℝ → E → E}
    {θ : E → ℝ → ℝ} {a : E → ℝ} (h : IsGradedPath η F L f θ) (ha : ∀ y ∈ L, θ y 0 = a y) :
    IsGradedLagrangian (F 0) η L a := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hL := h.toIsExactPath.start
  obtain ⟨k, hk, hkL⟩ := hL.exists_primitive
  have h0 : EqOn (f 0) id L := h.zero
  refine ⟨hL.mapsTo 0 h01, hL.isSubmanifold,
    fun y hy v hv w hw => hL.symplecticForm_eq_zero hy hv hw,
    ⟨univ, k, isOpen_univ, subset_univ _, hk.contDiffOn, hkL⟩, ?_, fun y hy => ?_⟩
  · exact (h.continuousOn.comp (f := fun y => (y, (0 : ℝ))) (by fun_prop)
      fun y hy => ⟨hy, h01⟩).congr fun y hy => (ha y hy).symm
  · have h1 := h.hasSquaredPhase y hy 0 h01
    rwa [h0.image_eq, image_id, h0 hy, ha y hy] at h1

/-- **Change of the member.**  An exact diffeomorphism of the ambient space that carries one Kähler
submanifold onto another carries regular paths of structures back to tamed ones. -/
theorem exists_isTamedStructure_of_exact {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [TopologicalSpace M']
    [ChartedSpace (Fin d → ℂ) M'] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M'] {ι : M → E} {ι' : M' → E}
    (hι : IsKahlerEmbedding (d := d) ι) (hι' : IsKahlerEmbedding (d := d) ι') {g g' : E → E}
    (h : IsExactFamily univ (fun _ : ℝ => range ι) (fun _ => range ι') (fun _ => g) fun _ => g')
    {K' : Set M'} (hK' : IsCompact K') {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M'}
    (hJ' : IsTamedStructure ι' K' J') {L₀ L₁ : Set E} (hL₀ : IsCompact L₀) (hL₁ : IsCompact L₁) :
    ∃ (e : M ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ M') (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M)
      (K O : Set M), (∀ p, ι' (e p) = g (ι p)) ∧ IsCompact K ∧ IsTamedStructure ι K J ∧ IsOpen O ∧
        IntertwinesOn e O J J' ∧ ContainsDiscs J' (ι' ⁻¹' L₀) (ι' ⁻¹' L₁) (e '' O) ∧
          ContainsDiscs J (e ⁻¹' (ι' ⁻¹' L₀)) (e ⁻¹' (ι' ⁻¹' L₁)) O ∧
            e ⁻¹' (ι' ⁻¹' L₀ ∪ ι' ⁻¹' L₁) ⊆ O := by
  obtain ⟨e, he⟩ := exists_diffeomorph_restriction hι hι' (h.contDiff_map 0) (h.contDiff_map_inv 0)
    (h.mapsTo 0 trivial) (h.mapsTo_inv 0 trivial) (h.leftInverse 0) (h.rightInverse 0)
  obtain ⟨κ, hκ, hκe⟩ := h.exact
  have hκ0 : ContDiff ℝ ∞ (κ 0) := hκ.comp (contDiff_prodMk_right 0)
  have hcl : ∀ {L : Set E}, IsCompact L → IsCompact (ι' ⁻¹' L) := fun hL =>
    (⟨hι'.1.isEmbedding, hι'.2.1⟩ : Topology.IsClosedEmbedding ι').isCompact_preimage hL
  have hex : ∀ (p : M) (v : Fin d → ℂ), liouvilleForm (ι' (e p))
      (differentialAt (d := d) (fun p => ι' (e p)) p v) - liouvilleForm (ι p)
        (differentialAt (d := d) ι p v) = derivAt (fun p => κ 0 (ι p)) p v := fun p v => by
    have h1 : (fun p => ι' (e p)) = fun p => g (ι p) := funext he
    have h2 := mfderiv_comp p (hκ0.differentiable (by simp) (ι p)).mdifferentiableAt
      ((hι.1.contMDiff p).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h2
    rw [h1, he, differentialAt_comp hι (h.contDiff_map 0), sub_eq_iff_eq_add']
    exact (hκe 0 trivial _ (mem_range_self p) _ (differentialAt_mem_tangent_range hι p v)).trans
      (congrArg _ (DFunLike.congr_fun h2 v).symm)
  obtain ⟨J, K, O, hK, hJ, hO, hJJ', hd', hd⟩ := exists_isTamedStructure_pullback hι hι' e
    (k := fun p => κ 0 (ι p)) (hκ0.contMDiff.comp hι.1.contMDiff) hex hK' hJ'
    ((hcl hL₀).union (hcl hL₁))
  exact ⟨e, J, K, O, he, hK, hJ, hO, hJJ',
    fun x _ y _ u hu hh => hd' u hh fun z hz =>
      (le_total 0 (z : ℂ).re).imp (hu.2.2.1 z hz) (hu.2.2.2 z hz),
    fun x _ y _ u hu hh => hd u hh fun z hz =>
      (le_total 0 (z : ℂ).re).imp (hu.2.2.1 z hz) (hu.2.2.2 z hz),
    fun p hp => hd (.const _ p) (PlaneModel.isHolomorphicDisk_constDisk J p) (fun _ _ => hp)
      ⟨0, by simp⟩⟩

/-- **Regular pairs over a path in the base.**  A regular pair in the last member comes from one in
the first member, whose second submanifold is joined there to the given one.  The diffeomorphism of
the manifolds is the last one of a family `γ` of maps of the first member to the others. -/
theorem IsRegularPair.exists_pullback {B W : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [FiniteDimensional ℝ B] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] {G : B × E → W} {O : Set B} (hG : IsTameFamily G O)
    (hη : IsVolumeFamily G O η) (hd : finrank ℂ E = d + finrank ℂ W) {b : ℝ → B}
    (hb : ContDiff ℝ ∞ b) (hO : ∀ r ∈ Icc (0 : ℝ) 1, b r ∈ O) {L₀' L₁' : Set E} {a₀' a₁' : E → ℝ}
    (h₀ : AreJoined η (fun r => level G (b r)) L₀ a₀ L₀' a₀')
    (h₁ : AreJoined η (fun r => level G (b r)) L₁ a₁ L₁' a₁') {M M' : Type} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [TopologicalSpace M']
    [ChartedSpace (Fin d → ℂ) M'] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M'] {ι : M → E} {ι' : M' → E}
    (hι : IsKahlerEmbedding (d := d) ι) (hr : range ι = level G (b 0))
    {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M'} {deg' : M' → ℤ}
    (h' : IsRegularPair (level G (b 1)) L₀' a₀' L₁' a₁' ι' J' deg') :
    ∃ (γ : ℝ → E → E) (e : M ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ M') (L : Set E) (a : E → ℝ)
      (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) (O' : Set M), ContDiff ℝ ∞ (uncurry γ) ∧
      (∀ y, γ 0 y = y) ∧ (∀ r ∈ Icc (0 : ℝ) 1, MapsTo (γ r) (level G (b 0)) (level G (b r))) ∧
      (∀ p, ι' (e p) = γ 1 (ι p)) ∧ AreJoined η (fun _ => level G (b 0)) L₁ a₁ L a ∧
      IsRegularPair (level G (b 0)) L₀ a₀ L a ι J (deg' ∘ e) ∧ IsOpen O' ∧ IntertwinesOn e O' J J' ∧
      e '' (ι ⁻¹' L₀) = ι' ⁻¹' L₀' ∧ e '' (ι ⁻¹' L) = ι' ⁻¹' L₁' ∧ ι ⁻¹' L₀ ∪ ι ⁻¹' L ⊆ O' ∧
      ContainsDiscs J (ι ⁻¹' L₀) (ι ⁻¹' L) O' ∧
      ContainsDiscs J' (ι' ⁻¹' L₀') (ι' ⁻¹' L₁') (e '' O') := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨f₀, θ₀, hf₀, hθ₀, rfl, hθ₀'⟩ := h₀
  obtain ⟨f₁, θ₁, hf₁, hθ₁, rfl, hθ₁'⟩ := h₁
  obtain ⟨γ, γ', hγ, hγ0, hγf⟩ := hf₀.toIsExactPath.exists_isExactFamily hG hb hO
  obtain ⟨F, Θ, A, hF, hΘ, hγF, hA, hAΘ⟩ := hγ.exists_isGradedPath hγ0 hG hη hO hf₁
  have hγL : γ 1 '' L₀ = f₀ 1 '' L₀ := image_congr (hγf 1 h11)
  have hγN : γ 1 '' (F 1 '' L₁) = f₁ 1 '' L₁ := by
    rw [image_image]
    exact image_congr hγF
  have hL₀ := hf₀.toIsExactPath.start
  have hN := hF.toIsExactPath.member h11
  obtain ⟨K', hK', hJ'⟩ := h'.isTamedStructure
  have hγ1 : IsExactFamily univ (fun _ : ℝ => range ι) (fun _ => range ι') (fun _ => γ 1)
      fun _ => γ' 1 := by
    rw [hr, h'.range_eq]
    exact hγ.reparametrise (u := fun _ : ℝ => 1) contDiff_const fun _ _ => h11
  obtain ⟨e, J₁, K₁, O', he, hK₁, hJ₁, hO', hJJ', hc', hc, hLO⟩ := exists_isTamedStructure_of_exact
    hι h'.isKahlerEmbedding hγ1 hK' hJ'
    (hL₀.isCompact.image (hγ.contDiff_map 1).continuous)
    (hN.isCompact.image (hγ.contDiff_map 1).continuous)
  have hpre : ∀ X : Set E, e ⁻¹' (ι' ⁻¹' (γ 1 '' X)) = ι ⁻¹' X := fun X => Set.ext fun p => by
    rw [mem_preimage, mem_preimage, he, (hγ.leftInverse 1).injective.mem_set_image, mem_preimage]
  have him : ∀ X : Set E, ι' ⁻¹' (γ 1 '' X) = e '' (ι ⁻¹' X) := fun X => by
    rw [← hpre]
    exact (image_preimage_eq _ e.surjective).symm
  rw [preimage_union, hpre, hpre] at hLO
  rw [hpre, hpre] at hc
  have ht : ∀ y ∈ L₀ ∩ F 1 '' L₁, tangent L₀ y ⊓ tangent (F 1 '' L₁) y = ⊥ := fun y hy => by
    refine (hγ.tangent_inf_image hL₀.isCompact hL₀.isSubmanifold hN.isCompact hN.isSubmanifold 1
      hy.1 hy.2).1 ?_
    rw [hγN, hγL]
    exact h'.inf_eq_bot _ ⟨hγL ▸ mem_image_of_mem _ hy.1, hγN ▸ mem_image_of_mem _ hy.2⟩
  obtain ⟨Q, Q', hQ, hQ0, hQf⟩ := hF.toIsExactPath.exists_isExactFamily hG (b := fun _ => b 0)
    contDiff_const fun _ _ => hO 0 h01
  have hQ1 : ∀ y ∈ L₁, Q' 1 (F 1 y) = y := fun y hy => by
    rw [← hQf 1 h11 y hy, hQ.leftInverse]
  have hΘ1 : ∀ y ∈ L₁, Θ (Q' 1 (F 1 y)) 1 = Θ y 1 := fun y hy => by rw [hQ1 y hy]
  refine ⟨γ, e, F 1 '' L₁, fun y => Θ (Q' 1 y) 1, J₁, O', hγ.contDiff, hγ0, hγ.mapsTo, he,
    ⟨F, Θ, hF, fun y hy => (hΘ y hy).trans (hθ₁ y hy), rfl, hΘ1⟩,
    ⟨hι, hr, ⟨K₁, hK₁, hJ₁⟩, ht, ?_, ?_⟩, hO', hJJ', by rw [← him, hγL],
    by rw [← him, hγN], hLO, hc, by rwa [hγL, hγN] at hc'⟩
  · refine isRegularFor_of_image e hO' hJJ' hJ₁.isAlmostComplexPath hJ'.isAlmostComplexPath hc ?_
    rw [← him, ← him, hγL, hγN]
    exact h'.isRegularFor
  · rintro x hx₀ ⟨y, hy, hyx⟩
    have hx₁ : ι x ∈ F 1 '' L₁ := ⟨y, hy, hyx⟩
    have h2 := h'.hasMaslovDegree (e x) (he x ▸ hγL ▸ mem_image_of_mem _ hx₀)
      (he x ▸ hγN ▸ mem_image_of_mem _ hx₁)
    rw [← hyx, hΘ1 y hy, ← (hAΘ y hy).1, hyx, ← hθ₀ _ hx₀]
    refine (hγ.hasMaslovDegree_iff hγ0 hG hd hO hL₀ hN
      (IsGradingAlong.congr ⟨hf₀.continuousOn, hf₀.hasSquaredPhase⟩ hγf) hA hx₀ hx₁
      (ht _ ⟨hx₀, hx₁⟩) (deg' (e x))).2 ?_
    rwa [he, ← hγL, ← hγN, hγf 1 h11 _ hx₀, hθ₀' _ hx₀, ← hγf 1 h11 _ hx₀, ← hyx, hγF y hy,
      hθ₁' y hy, ← (hAΘ y hy).2, ← hγF y hy, hyx] at h2

/-- **Invariance over a path in the base.**  Floer cohomology is the same for two pairs of graded
Lagrangian submanifolds that are joined over one path of members of a tame family. -/
theorem IsRegularPair.nonempty_discCohomology_equiv {B W : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [FiniteDimensional ℝ B] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] {G : B × E → W} {O : Set B} (hG : IsTameFamily G O)
    (hη : IsVolumeFamily G O η) (hd : finrank ℂ E = d + finrank ℂ W) {b : ℝ → B}
    (hb : ContDiff ℝ ∞ b) (hO : ∀ r ∈ Icc (0 : ℝ) 1, b r ∈ O) {L₀' L₁' : Set E} {a₀' a₁' : E → ℝ}
    (h₀ : AreJoined η (fun r => level G (b r)) L₀ a₀ L₀' a₀')
    (h₁ : AreJoined η (fun r => level G (b r)) L₁ a₁ L₁' a₁') {M M' : Type} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [TopologicalSpace M']
    [ChartedSpace (Fin d → ℂ) M'] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M'] {ι : M → E} {ι' : M' → E}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M'}
    {deg : M → ℤ} {deg' : M' → ℤ} (h : IsRegularPair (level G (b 0)) L₀ a₀ L₁ a₁ ι J deg)
    (h' : IsRegularPair (level G (b 1)) L₀' a₀' L₁' a₁' ι' J' deg') (k : ℤ) :
    Nonempty (DiscCohomology J (ι ⁻¹' L₀) (ι ⁻¹' L₁) deg k ≃ₗ[ZMod 2]
      DiscCohomology J' (ι' ⁻¹' L₀') (ι' ⁻¹' L₁') deg' k) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨-, e, L, a, J₁, O', -, -, -, -, ⟨f, θ, hf, hθ, rfl, hθ'⟩, hp, hO', hJJ', him₀, him₁, -,
    hc, hc'⟩ := h'.exists_pullback hG hη hd hb hO h₀ h₁ h.isKahlerEmbedding h.range_eq
  obtain ⟨K, hK, hJ⟩ := h.isTamedStructure
  obtain ⟨K₁, hK₁, hJ₁⟩ := hp.isTamedStructure
  obtain ⟨K', hK', hJ'⟩ := h'.isTamedStructure
  obtain ⟨f₀, θ₀, hf₀, hθ₀, -⟩ := h₀
  have hY := h.range_eq
  obtain ⟨e₁⟩ := SeidelSmith.nonempty_discCohomology_equiv (J₀ := J) (J₁ := J₁) (K := K ∪ K₁)
    h.isKahlerEmbedding (hY.symm ▸ hG.isRegularFibre (hO 0 h01))
    (hY.symm ▸ hη.isVolumeFormOn hG hd (hO 0 h01)) (hY.symm ▸ hf₀.isGradedLagrangian hθ₀)
    hf₀.toIsExactPath.isCompact (hY.symm ▸ hf) (hK.union hK₁)
    ⟨hJ.1, hJ.2, fun s hs p hp => hJ.3 s hs p fun h => hp (.inl h)⟩
    ⟨hJ₁.1, hJ₁.2, fun s hs p hp => hJ₁.3 s hs p fun h => hp (.inr h)⟩ h.inf_eq_bot hp.inf_eq_bot
    h.isRegularFor hp.isRegularFor (deg₀ := deg) (deg₁ := deg' ∘ e)
    (fun x hx₀ hx₁ => by
      rw [hY, hθ _ hx₁]
      exact h.hasMaslovDegree x hx₀ hx₁)
    (fun x hx₀ y hy hyx => by
      rw [hY, ← hθ' y hy, hyx]
      exact hp.hasMaslovDegree x hx₀ ⟨y, hy, hyx⟩) k
  rw [← him₀, ← him₁] at hc' ⊢
  exact (nonempty_discCohomology_equiv_image e hO' hJJ' hJ₁.isAlmostComplexPath
    hJ'.isAlmostComplexPath hc hc' (deg' := deg') (fun _ _ => rfl) k).map e₁.trans

variable {Y : Set E}

/-- **Floer data give a regular pair**, whose second submanifold is joined to the given one. -/
theorem exists_isRegularPair {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] {G : E → W} (hY : IsRegularFibre G Y) (D : FloerData Y η L₀ a₀ L₁ a₁)
    (hL : IsExactPath d (fun _ => Y) L₁ fun _ => id) :
    ∃ (a : E → ℝ) (deg : D.M → ℤ), AreJoined η (fun _ => Y) L₁ a₁ (D.flow 1 '' L₁) a ∧
      IsRegularPair Y L₀ a₀ (D.flow 1 '' L₁) a D.ι D.J deg ∧
        ∀ (x : D.Generator) (i : ℤ), D.HasDegree x i ↔ deg x.1 = i := by
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨H, χ, Θ, hH, hΘ, hΘH, hΘΦ⟩ := hY.exists_isCutoffFlow D.isHamiltonianFlow
  have hΦ := isExactFamily_flow hY hH hΘ hΘH
  have h1 : ∀ s ∈ Icc (0 : ℝ) 1, EqOn (Θ 0 s) (D.flow s) L₁ := fun s hs y hy =>
    (hΘΦ y (D.isGradedLagrangian_snd.1 hy) s hs).symm
  have hA : IsGradingAlong η L₁ (Θ 0) D.grading :=
    IsGradingAlong.congr ⟨D.continuousOn_grading, D.hasSquaredPhase⟩ h1
  choose κ hκ hκu using FurtherNotions.KahlerFloer.existsUnique_hasDegree D
  have hκ' : ∀ x : D.Generator, extend Subtype.val κ 0 x.1 = κ x := fun x =>
    Subtype.val_injective.extend_apply κ 0 x
  obtain ⟨K, hK, hJ⟩ := exists_eq_complexStructure D.isRegularPath.1
  refine ⟨fun z => D.grading (Θ 1 0 z) 1, extend Subtype.val κ 0, ⟨Θ 0, D.grading,
    ⟨hΦ.isExactPath (hΘ.self 0) hL, hA.continuousOn, hA.hasSquaredPhase⟩, D.grading_zero,
    (h1 1 h11).image_eq, fun y _ => congrArg (D.grading · 1) (hΦ.leftInverse 1 y)⟩,
    ⟨D.isKahlerEmbedding, D.range_eq, ⟨K, hK, D.isRegularPath.1.1,
      fun s hs p v => (D.isRegularPath.1.2.1 s hs p v v).2, hJ⟩, D.isRegularPath.2.1,
      D.isRegularPath.2.2, fun x hx₀ hx₁ => ?_⟩, fun x i => ?_⟩
  · obtain ⟨y, hy, hyx, h⟩ := hκ ⟨x, hx₀, hx₁⟩
    have h2 : Θ 1 0 (D.ι x) = y := by rw [← hyx, ← h1 1 h11 hy, hΘ.trans, hΘ.self]
    rw [h2, hκ' ⟨x, hx₀, hx₁⟩]
    exact h
  · rw [hκ' x]
    exact ⟨fun h => (hκu x i h).symm, fun h => h ▸ hκ x⟩

omit [FiniteDimensional ℂ E] in
/-- The Floer cohomology of data is that of the pair, for the degrees of the generators. -/
theorem nonempty_cohomology_equiv_of_hasDegree (D : FloerData Y η L₀ a₀ L₁ a₁) {deg : D.M → ℤ}
    (h : ∀ (x : D.Generator) (i : ℤ), D.HasDegree x i ↔ deg x.1 = i) (k : ℤ) :
    Nonempty (D.cohomology k ≃ₗ[ZMod 2]
      DiscCohomology D.J (D.ι ⁻¹' L₀) (D.ι ⁻¹' (D.flow 1 '' L₁)) deg k) :=
  KhovanovStudies.SymplecticKhovanov.gradedCohomology_congr D.differential
    (C := fun i => Finsupp.supported _ _ {x | D.HasDegree x i})
    (C' := fun i => Finsupp.supported _ _ {x : D.Generator | deg x.1 = i})
    (fun i => congrArg _ (Set.ext fun x => h x i)) k

variable {B W : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {G : B × E → W} {O : Set B}
  {b : ℝ → B} {L₀' L₁' : Set E} {a₀' a₁' : E → ℝ}

/-- Floer cohomology is computed by every regular pair to which the submanifolds are joined. -/
theorem IsRegularPair.nonempty_cohomology_equiv (hG : IsTameFamily G O) (hη : IsVolumeFamily G O η)
    (hd : finrank ℂ E = d + finrank ℂ W) (hb : ContDiff ℝ ∞ b) (hO : ∀ r ∈ Icc (0 : ℝ) 1, b r ∈ O)
    (h₀ : AreJoined η (fun r => level G (b r)) L₀ a₀ L₀' a₀')
    (h₁ : AreJoined η (fun r => level G (b r)) L₁ a₁ L₁' a₁')
    (hY : level G (b 0) = Y) (D : FloerData Y η L₀ a₀ L₁ a₁) {M : Type} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {deg : M → ℤ}
    (h : IsRegularPair (level G (b 1)) L₀' a₀' L₁' a₁' ι J deg) (k : ℤ) :
    Nonempty (D.cohomology k ≃ₗ[ZMod 2] DiscCohomology J (ι ⁻¹' L₀') (ι ⁻¹' L₁') deg k) := by
  subst hY
  obtain ⟨f, θ, hf, -⟩ := id h₁
  obtain ⟨a, deg₀, hj, hp, he⟩ := exists_isRegularPair
    (hG.isRegularFibre (hO 0 (left_mem_Icc.2 zero_le_one))) D hf.start
  exact (nonempty_cohomology_equiv_of_hasDegree D he k).map2 LinearEquiv.trans
    (hp.nonempty_discCohomology_equiv hG hη hd hb hO h₀ (h₁.change hG hη hb hO hj h₁.right) h k)

/-- **Invariance of Floer cohomology over a path in the base**: it is the same for all data of pairs
of graded Lagrangian submanifolds that are joined over one path of members of a tame family. -/
theorem nonempty_cohomology_equiv_of_areJoined (hG : IsTameFamily G O) (hη : IsVolumeFamily G O η)
    (hd : finrank ℂ E = d + finrank ℂ W) (hb : ContDiff ℝ ∞ b) (hO : ∀ r ∈ Icc (0 : ℝ) 1, b r ∈ O)
    (h₀ : AreJoined η (fun r => level G (b r)) L₀ a₀ L₀' a₀')
    (h₁ : AreJoined η (fun r => level G (b r)) L₁ a₁ L₁' a₁')
    {Y' : Set E} (hY : level G (b 0) = Y) (hY' : level G (b 1) = Y')
    (D : FloerData Y η L₀ a₀ L₁ a₁) (D' : FloerData Y' η L₀' a₀' L₁' a₁') (k : ℤ) :
    Nonempty (D.cohomology k ≃ₗ[ZMod 2] D'.cohomology k) := by
  subst hY hY'
  obtain ⟨f, θ, hf, -⟩ := id h₁
  obtain ⟨f', θ', hf', -⟩ := h₁.right
  obtain ⟨a, deg, hj, hp, he⟩ := exists_isRegularPair
    (hG.isRegularFibre (hO 0 (left_mem_Icc.2 zero_le_one))) D hf.start
  obtain ⟨a', deg', hj', hp', he'⟩ := exists_isRegularPair
    (hG.isRegularFibre (hO 1 (right_mem_Icc.2 zero_le_one))) D' hf'.start
  obtain ⟨e₁⟩ := hp.nonempty_discCohomology_equiv hG hη hd hb hO h₀
    (h₁.change hG hη hb hO hj hj') hp' k
  exact (nonempty_cohomology_equiv_of_hasDegree D he k).map2
    (fun e₀ e₂ => e₀.trans (e₁.trans e₂.symm)) (nonempty_cohomology_equiv_of_hasDegree D' he' k)

end FurtherTheory.SymplecticKhovanov
