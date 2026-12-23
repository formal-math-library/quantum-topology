import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.Invariance
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.CommonPart
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.Invariance
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.OpenParts
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.SameImage
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.TamedPairs
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.Braids

/-!
# Invariance of cohomology with signs over a path in the base

Two pairs of graded Lagrangian products of spheres in members of a tame family, joined over one path
in the base, have the same Floer cohomology with signs, for all systems of orientations.

## Main results

* `FurtherTheory.SymplecticKhovanov.IsRegularPair.sameSignedCohomology_of_areJoined`: isotopies in
  one complex manifold.
* `FurtherTheory.SymplecticKhovanov.IsRegularPair.sameSignedCohomology_of_intertwinesOn`:
  diffeomorphisms that carry the discs.
* `FurtherTheory.SymplecticKhovanov.IsRegularPair.sameSignedCohomology`: invariance.
-/

open Set Function Module TopologicalSpace EmbeddedKahler SeidelSmith SeidelSmith.Transport
open HeegaardFloer FloerAnalysis.Orientation
open FarFloer.Sutured (restrictPath)
open SymplecticKhovanov (IsSpherePower)
open scoped ContDiff InnerProductSpace Manifold

namespace FurtherTheory.SymplecticKhovanov

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {n : ℕ}
  {η : E → E [⋀^Fin (2 * n)]→ₗ[ℂ] ℂ} {L₀ L₁ L Y : Set E} {a₀ a₁ a : E → ℝ} {W : Type*}
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {G : E → W} {M : Type}
  [TopologicalSpace M] [ChartedSpace (Fin (2 * n) → ℂ) M] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M]
  {ι : M → E} {J J' : EndomorphismPath 𝓘(ℝ, Fin (2 * n) → ℂ) M} {deg deg' : M → ℤ}

/-- **Isotopies** of the second submanifold and changes of the almost complex structures keep the
cohomology with signs. -/
theorem IsRegularPair.sameSignedCohomology_of_areJoined [IsManifold 𝓘(ℂ, Fin (2 * n) → ℂ) ω M]
    (hY : IsRegularFibre G Y) (hη : IsVolumeFormOn Y η) (h₀ : IsGradedLagrangian Y η L₀ a₀)
    (hc₀ : IsCompact L₀) (hj : AreJoined η (fun _ => Y) L₁ a₁ L a)
    (h : IsRegularPair Y L₀ a₀ L₁ a₁ ι J deg) (h' : IsRegularPair Y L₀ a₀ L a ι J' deg')
    (hs₀ : IsSpherePower n L₀) (hs₁ : IsSpherePower n L₁) (R : Type*) [CommRing R] :
    SameSignedCohomology R J (ι ⁻¹' L₀) (ι ⁻¹' L₁) deg J' (ι ⁻¹' L₀) (ι ⁻¹' L) deg' 0 := by
  obtain ⟨f, θ, hf, hθ, rfl, hθ'⟩ := hj
  obtain ⟨K, hK, hJ⟩ := h.isTamedStructure
  obtain ⟨K', hK', hJ'⟩ := h'.isTamedStructure
  obtain rfl := h.range_eq
  exact sameSignedCohomology_of_isGradedPath (K := K ∪ K')
    h.isKahlerEmbedding hY hη h₀ hc₀ hf (hK.union hK')
    ⟨hJ.1, hJ.2, fun s hs p hp => hJ.3 s hs p fun h => hp (.inl h)⟩
    ⟨hJ'.1, hJ'.2, fun s hs p hp => hJ'.3 s hs p fun h => hp (.inr h)⟩ h.inf_eq_bot h'.inf_eq_bot
    h.isRegularFor h'.isRegularFor
    (fun x hx₀ hx₁ => hθ _ hx₁ ▸ h.hasMaslovDegree x hx₀ hx₁)
    (fun x hx₀ y hy hyx => by
      rw [← hθ' y hy, hyx]
      exact h'.hasMaslovDegree x hx₀ ⟨y, hy, hyx⟩) rfl hs₀ hs₁ R

variable {M' : Type} [TopologicalSpace M'] [ChartedSpace (Fin (2 * n) → ℂ) M']
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M'] {ι' : M' → E}
  {K : EndomorphismPath 𝓘(ℝ, Fin (2 * n) → ℂ) M'} {deg₁ : M' → ℤ}

omit [FiniteDimensional ℂ E] in
/-- **Change of the manifold.**  A regular pair gives one on every manifold with the same image. -/
theorem IsRegularPair.exists_model (h : IsRegularPair Y L₀ a₀ L₁ a₁ ι' K deg₁)
    (hι : IsKahlerEmbedding (d := 2 * n) ι) (hr : range ι = Y) :
    ∃ (e : M ≃ₘ^∞⟮𝓘(ℝ, Fin (2 * n) → ℂ), 𝓘(ℝ, Fin (2 * n) → ℂ)⟯ M')
      (J : EndomorphismPath 𝓘(ℝ, Fin (2 * n) → ℂ) M), (∀ p, ι' (e p) = ι p) ∧
        IsRegularPair Y L₀ a₀ L₁ a₁ ι J (deg₁ ∘ e) ∧ IntertwinesOn e univ J K := by
  obtain ⟨C, hC, hK⟩ := h.isTamedStructure
  obtain ⟨e, J, C', he, hC', hJ, hJK⟩ := hK.exists_model hι h.isKahlerEmbedding
    (hr.trans h.range_eq.symm) hC
  have him : ∀ L : Set E, e '' (ι ⁻¹' L) = ι' ⁻¹' L := fun L => by
    rw [show ι = ι' ∘ e from funext fun p => (he p).symm, preimage_comp]
    exact image_preimage_eq _ e.surjective
  refine ⟨e, J, he, ⟨hι, hr, ⟨C', hC', hJ⟩, h.inf_eq_bot, ?_, fun x h₀ h₁ => ?_⟩, hJK⟩
  · refine isRegularFor_of_image e isOpen_univ hJK hJ.isAlmostComplexPath hK.isAlmostComplexPath
      (fun _ _ _ _ _ _ _ _ => trivial) ?_
    rw [him, him]
    exact h.isRegularFor
  · rw [← he] at h₀ h₁ ⊢
    exact h.hasMaslovDegree _ h₀ h₁

omit [FiniteDimensional ℂ E] in
/-- The structures of a regular pair are almost complex. -/
theorem IsRegularPair.isAlmostComplexPath (h : IsRegularPair Y L₀ a₀ L₁ a₁ ι J deg) :
    IsAlmostComplexPath 𝓘(ℝ, Fin (2 * n) → ℂ) J :=
  let ⟨_, _, h⟩ := h.isTamedStructure
  h.isAlmostComplexPath

/-- The rigid strips of a regular pair are finite in number. -/
theorem IsRegularPair.finite_rigidStrips (h : IsRegularPair Y L₀ a₀ L₁ a₁ ι J deg)
    (hη : IsVolumeFormOn Y η) (h₀ : IsGradedLagrangian Y η L₀ a₀)
    (h₁ : IsGradedLagrangian Y η L₁ a₁) (hc₀ : IsCompact L₀) (hc₁ : IsCompact L₁) :
    ∀ x ∈ ι ⁻¹' L₀ ∩ ι ⁻¹' L₁, ∀ y ∈ ι ⁻¹' L₀ ∩ ι ⁻¹' L₁,
      (rigidStrips J (ι ⁻¹' L₀) (ι ⁻¹' L₁) x y).Finite := by
  obtain ⟨K, hK, hJ⟩ := h.isTamedStructure
  obtain rfl := h.range_eq
  exact fun x hx y hy => hJ.finite_rigidStrips hK h.isKahlerEmbedding hη h₀ h₁ hc₀ hc₁ h.inf_eq_bot
    h.isRegularFor hx hy

/-- In an open part that contains the submanifolds, two systems of orientations differ by signs of
the common points. -/
theorem IsRegularPair.exists_differsAtGenerators_opens [IsManifold 𝓘(ℂ, Fin (2 * n) → ℂ) ω M]
    (h : IsRegularPair Y L₀ a₀ L₁ a₁ ι J deg) (hη : IsVolumeFormOn Y η)
    (h₀ : IsGradedLagrangian Y η L₀ a₀) (h₁ : IsGradedLagrangian Y η L₁ a₁) (hc₀ : IsCompact L₀)
    (hc₁ : IsCompact L₁) (hs₀ : IsSpherePower n L₀) (hs₁ : IsSpherePower n L₁) (O : Opens M)
    (hO : ι ⁻¹' L₀ ∪ ι ⁻¹' L₁ ⊆ O) (o o' : CoherentOrientation {restrictPath O J}
      (((↑) : O → M) ⁻¹' (ι ⁻¹' L₀)) (((↑) : O → M) ⁻¹' (ι ⁻¹' L₁))) :
    ∃ f, DiffersAtGenerators o o' f := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨C, hC, hJ⟩ := h.isTamedStructure
  obtain rfl := h.range_eq
  have hι := h.isKahlerEmbedding
  have : T2Space M := hι.1.isEmbedding.t2Space
  have hj := hι.1.isEmbedding.comp (Topology.IsEmbedding.subtypeVal (p := (· ∈ O)))
  have hsc : ∀ {L : Set E}, L ⊆ range ι → ι ⁻¹' L ⊆ O → IsSpherePower n L →
      SimplyConnectedSpace (((↑) : O → M) ⁻¹' (ι ⁻¹' L)) := fun {L} hL hLO h => by
    have := (simplyConnected_of_isSpherePower h).1
    have hi : (ι ∘ ((↑) : O → M)) '' (((↑) : O → M) ⁻¹' (ι ⁻¹' L)) = L :=
      Subset.antisymm (image_subset_iff.2 fun _ h => h) fun y hy => by
        obtain ⟨x, rfl⟩ := hL hy
        exact ⟨⟨x, hLO hy⟩, hy, rfl⟩
    have e := hj.homeomorphImage (((↑) : O → M) ⁻¹' (ι ⁻¹' L))
    rw [hi] at e
    exact e.toHomotopyEquiv.simplyConnectedSpace
  have := hsc h₀.1 (subset_union_left.trans hO) hs₀
  have := hsc h₁.1 (subset_union_right.trans hO) hs₁
  exact ((isStraightPair_preimage hι h₀.2.1 h₁.2.1 h₀.1 h₁.1
    h.inf_eq_bot).opens O).exists_differsAtGenerators (hc₀.isClosed.preimage hj.continuous)
      (hc₁.isClosed.preimage hj.continuous)
      (isTamedPath_restrictPath O (hJ.isTamedPath_preimage hι h₀ h₁))
      (isPhasedPair_opens O (isPhasedPair_pullbackVolume hι hη h₀.2.2.2.2 h₁.2.2.2.2)) o o'

/-- **Diffeomorphisms that carry the discs** of a regular pair, on an open part that contains them,
to those of two subsets keep the cohomology with signs. -/
theorem IsRegularPair.sameSignedCohomology_of_intertwinesOn [IsManifold 𝓘(ℂ, Fin (2 * n) → ℂ) ω M]
    (h : IsRegularPair Y L₀ a₀ L₁ a₁ ι J deg) (hη : IsVolumeFormOn Y η)
    (h₀ : IsGradedLagrangian Y η L₀ a₀) (h₁ : IsGradedLagrangian Y η L₁ a₁) (hc₀ : IsCompact L₀)
    (hc₁ : IsCompact L₁) (hs₀ : IsSpherePower n L₀) (hs₁ : IsSpherePower n L₁)
    (e : M ≃ₘ^∞⟮𝓘(ℝ, Fin (2 * n) → ℂ), 𝓘(ℝ, Fin (2 * n) → ℂ)⟯ M') {O : Set M} (hO : IsOpen O)
    (he : IntertwinesOn e O J K) (hLO : ι ⁻¹' L₀ ∪ ι ⁻¹' L₁ ⊆ O)
    (hc : ContainsDiscs J (ι ⁻¹' L₀) (ι ⁻¹' L₁) O)
    (hK : IsAlmostComplexPath 𝓘(ℝ, Fin (2 * n) → ℂ) K) {Tα Tβ : Set M'}
    (hα : e '' (ι ⁻¹' L₀) = Tα) (hβ : e '' (ι ⁻¹' L₁) = Tβ) (hc' : ContainsDiscs K Tα Tβ (e '' O))
    (hdeg : deg₁ ∘ e = deg)
    (hfin' : ∀ x ∈ Tα ∩ Tβ, ∀ y ∈ Tα ∩ Tβ, (rigidStrips K Tα Tβ x y).Finite)
    {R : Type*} [CommRing R] (hS : SameSignedCohomology R J (ι ⁻¹' L₀) (ι ⁻¹' L₁) deg J (ι ⁻¹' L₀)
      (ι ⁻¹' L₁) deg 0) (hS' : Nonempty (CoherentOrientation {K} Tα Tβ)) :
    SameSignedCohomology R J (ι ⁻¹' L₀) (ι ⁻¹' L₁) deg K Tα Tβ deg₁ 0 := by
  obtain ⟨C, hC, hJ⟩ := h.isTamedStructure
  let U : Opens M := ⟨O, hO⟩
  subst hα hβ hdeg
  refine .of_containsStrips (K := restrictPath U J) (containsStrips_inclMap U hJ.isAlmostComplexPath
      (inter_subset_left.trans (subset_union_left.trans hLO)) hc
      (h.finite_rigidStrips hη h₀ h₁ hc₀ hc₁))
    (containsStrips_opens e U he hK (fun x hx => image_mono (subset_union_left.trans hLO) hx.1) hc'
      hfin') (isAlmostComplexPath_restrictPath U hJ.isAlmostComplexPath) ?_ ?_ rfl (fun o o' => ?_)
    hS.nonempty_fst hS' hS.comp_self_fst
  · exact congrArg (((↑) : U → M) ⁻¹' ·) (e.injective.preimage_image _).symm
  · exact congrArg (((↑) : U → M) ⁻¹' ·) (e.injective.preimage_image _).symm
  · exact h.exists_differsAtGenerators_opens hη h₀ h₁ hc₀ hc₁ hs₀ hs₁ U hLO o o'

section Path

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {G : B × E → W} {O : Set B} (hG : IsTameFamily G O) (hω : ∀ b, ContDiff ℂ ω fun y => G (b, y))
  (hη : IsVolumeFamily G O η) (hd : finrank ℂ E = 2 * n + finrank ℂ W) {b : ℝ → B}
  (hb : ContDiff ℝ ∞ b) (hO : ∀ r ∈ Icc (0 : ℝ) 1, b r ∈ O) {L₀' L₁' : Set E} {a₀' a₁' : E → ℝ}

include hG hω hd in
omit [FiniteDimensional ℝ B] in
/-- The members of a tame family of analytic maps are complex manifolds. -/
theorem exists_isKahlerEmbedding_level {β : B} (hβ : β ∈ O) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (Fin (2 * n) → ℂ) M)
      (_ : IsManifold 𝓘(ℂ, Fin (2 * n) → ℂ) ω M) (_ : IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M)
      (ι : M → E), IsKahlerEmbedding (d := 2 * n) ι ∧ range ι = level G β := by
  have h : RegularZeros (level G β) fun y => G (β, y) := ⟨fun _ => .rfl, hω β, hG.surjective β hβ⟩
  exact ⟨level G β, inferInstance, h.chartedSpace hd, h.isManifold_complex hd, h.isManifold hd,
    Subtype.val, h.isKahlerEmbedding hd, Subtype.range_val⟩

include hG hω hη hd hb hO in
/-- **Invariance with signs over a path in the base.**  Floer cohomology with signs is the same for
two pairs of products of spheres that are joined over one path of members of a tame family. -/
theorem IsRegularPair.sameSignedCohomology
    (h₀ : AreJoined η (fun r => level G (b r)) L₀ a₀ L₀' a₀')
    (h₁ : AreJoined η (fun r => level G (b r)) L₁ a₁ L₁' a₁')
    (h : IsRegularPair (level G (b 0)) L₀ a₀ L₁ a₁ ι J deg)
    (h' : IsRegularPair (level G (b 1)) L₀' a₀' L₁' a₁' ι' K deg₁) (hs₀ : IsSpherePower n L₀)
    (hs₁ : IsSpherePower n L₁) (R : Type*) [CommRing R] :
    SameSignedCohomology R J (ι ⁻¹' L₀) (ι ⁻¹' L₁) deg K (ι' ⁻¹' L₀') (ι' ⁻¹' L₁') deg₁ 0 := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨M₀, _, _, _, _, ι₀, hι₀, hr₀⟩ := exists_isKahlerEmbedding_level hG hω hd (hO 0 h01)
  obtain ⟨M₁, _, _, _, _, ι₁, hι₁, hr₁⟩ := exists_isKahlerEmbedding_level hG hω hd (hO 1 h11)
  obtain ⟨e₀, J₀, he₀, hp₀, hJ₀⟩ := h.exists_model hι₀ hr₀
  obtain ⟨e₁, J₁, he₁, hp₁, hJ₁⟩ := h'.exists_model hι₁ hr₁
  obtain ⟨-, e, L, a, J₂, O', -, -, -, -, hj, hp₂, hO', he, him₀, him₁, hLO, hc, hc'⟩ :=
    hp₁.exists_pullback hG hη hd hb hO h₀ h₁ hι₀ hr₀
  have hgr : ∀ {F : ℝ → Set E} {L L' : Set E} {a a' : E → ℝ}, AreJoined η F L a L' a' →
      IsGradedLagrangian (F 0) η L a ∧ IsCompact L := fun ⟨f, θ, hf, hθ, _⟩ =>
    ⟨hf.isGradedLagrangian hθ, hf.toIsExactPath.isCompact⟩
  obtain ⟨g₀, c₀⟩ := hgr h₀
  obtain ⟨g₁, c₁⟩ := hgr h₁
  obtain ⟨g₀', c₀'⟩ := hgr h₀.right
  obtain ⟨g₁', c₁'⟩ := hgr h₁.right
  have hη₀ := hη.isVolumeFormOn hG hd (hO 0 h01)
  have hη₁ := hη.isVolumeFormOn hG hd (hO 1 h11)
  -- the two fibres, and the pair that is carried from one to the other
  have s₁ := hp₀.sameSignedCohomology_of_areJoined (hG.isRegularFibre (hO 0 h01)) hη₀ g₀ c₀ hj hp₂
    hs₀ hs₁ R
  have s₂ := hp₁.sameSignedCohomology_of_areJoined (hG.isRegularFibre (hO 1 h11)) hη₁ g₀' c₀'
    h₁.right hp₁ (isSpherePower_of_areJoined h₀ hs₀) (isSpherePower_of_areJoined h₁ hs₁) R
  have s₃ := hp₂.sameSignedCohomology_of_intertwinesOn hη₀ g₀ (hgr hj.right).1 c₀ (hgr hj.right).2
    hs₀ (isSpherePower_of_areJoined hj hs₁) e hO' he hLO hc hp₁.isAlmostComplexPath him₀ him₁ hc'
    rfl (hp₁.finite_rigidStrips hη₁ g₀' g₁' c₀' c₁') (R := R) (by simpa using s₁.symm.trans s₁)
    s₂.nonempty_fst
  -- back to the given manifolds
  have hpre : ∀ {N N' : Type} {κ : N → E} {κ' : N' → E} {f : N → N'}, (∀ p, κ' (f p) = κ p) →
      ∀ L : Set E, f ⁻¹' (κ' ⁻¹' L) = κ ⁻¹' L := fun h L => by
    rw [← preimage_comp, show _ ∘ _ = _ from funext h]
  have s₄ := (s₁.trans s₃).image e₁ hJ₁ hp₁.isAlmostComplexPath h'.isAlmostComplexPath
    (hpre he₁ L₀') (hpre he₁ L₁') rfl (hp₁.finite_rigidStrips hη₁ g₀' g₁' c₀' c₁')
    (h'.finite_rigidStrips hη₁ g₀' g₁' c₀' c₁')
  simpa using (s₄.symm.image e₀ hJ₀ hp₀.isAlmostComplexPath h.isAlmostComplexPath (hpre he₀ L₀)
    (hpre he₀ L₁) rfl (hp₀.finite_rigidStrips hη₀ g₀ g₁ c₀ c₁)
    (h.finite_rigidStrips hη₀ g₀ g₁ c₀ c₁)).symm

end Path

end FurtherTheory.SymplecticKhovanov
