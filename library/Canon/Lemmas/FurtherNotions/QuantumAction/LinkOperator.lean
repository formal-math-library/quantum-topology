/-
The map of a bordism with a framed link on the vector spaces of surfaces.
-/
import Canon.Lemmas.Bordism.GluingRegroup
import Canon.Lemmas.FurtherNotions.PointAction.GluingSets
import Canon.Lemmas.FurtherNotions.QuantumAction.InvariantVectors
import Canon.Lemmas.WRT.PointStateSpace.Empty
import Canon.Lemmas.WRT.PointStateSpace.TangleGluing

/-!
# The map of a bordism with a framed link

Where diffeomorphic 3-manifolds with boundary `S'` have one vector, an extended bordism from `S` to
`S'` with a framed link acts on the vector spaces `V_p`: the vector of a 3-manifold with boundary
`S` goes to the vector of its gluing with the bordism.

## Main definitions

* `FurtherNotions.QuantumAction.IsLinkOperator W K T`: the linear map `T` is that of the extended
  bordism `W` with the framed link `K`.

## Main results

* `FurtherNotions.QuantumAction.exists_isLinkOperator`: existence.
-/

open scoped Manifold ContDiff
open BordismB Function Set Skein WRT

noncomputable section

namespace FurtherNotions.QuantumAction

variable {p : ℕ} {A : ℂˣ}

/-- Two gluings of the same bordisms with framed links which are the unions of the images of the
same sets have the same values. -/
theorem isExtendedValue_of_isGluing {R S T : ExtendedSurface} {W₁ : ExtendedBordismB R S}
    {W₂ : ExtendedBordismB S T} {X X' : ExtendedBordismB R T}
    {j₁ : W₁.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : W₂.toBordismB.carrier → X.toBordismB.carrier}
    {i₁ : W₁.toBordismB.carrier → X'.toBordismB.carrier}
    {i₂ : W₂.toBordismB.carrier → X'.toBordismB.carrier} (h : W₁.IsGluing W₂ X j₁ j₂)
    (h' : W₁.IsGluing W₂ X' i₁ i₂) {C₁ : Set W₁.toBordismB.carrier} {C₂ : Set W₂.toBordismB.carrier}
    {L : FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier}
    {L' : FramedLink (𝓡∂ (2 + 1)) X'.toBordismB.carrier}
    (hL : (L : Set X.toBordismB.carrier) = j₁ '' C₁ ∪ j₂ '' C₂)
    (hL' : (L' : Set X'.toBordismB.carrier) = i₁ '' C₁ ∪ i₂ '' C₂) {z : ℂ}
    (hz : IsExtendedValue p A X L z) : IsExtendedValue p A X' L' z := by
  obtain ⟨hg, β, hβ, hw⟩ := h
  obtain ⟨hg', β', hβ', hw'⟩ := h'
  obtain ⟨ψ, hψ₁, hψ₂⟩ := hg.exists_comparison hg'
  refine hz.of_diffeomorph ((hg.isLocalDiffeomorph_comparison hg' hψ₁ hψ₂).diffeomorphOfBijective
      (hg.bijective_comparison hg' hψ₁ hψ₂)) (hg.preserves_comparison hg' hψ₁ hψ₂)
    (by rw [hw, hw', hβ.eq (k := 1) hβ']) ?_
  show (L' : Set X'.toBordismB.carrier) = ψ '' (L : Set X.toBordismB.carrier)
  rw [hL, hL', image_union, image_image, image_image]
  simp only [hψ₁, hψ₂]

variable {S S' : ExtendedSurface}

/-- **Glued values of a glued 3-manifold.**  Let a 3-manifold `F` with a tangle and a bordism `W`
with a set `K` be glued, and `W` and a test manifold `N`.  The values of the first gluing with `N`
are those of `F` with the second gluing. -/
theorem isGluedValue_iff_of_isGluing {Q : BandedPoints S} {P : BandedPoints S'} {F : PointFilling Q}
    {W : ExtendedBordismB S S'} {K : Set W.toBordismB.carrier} {X : ExtendedBordismB F.1.1 S'}
    {LX : Set X.toBordismB.carrier} (hLX : P.IsTangle X.toBordismB.outCollar LX)
    {j₁ : F.2.1.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : W.toBordismB.carrier → X.toBordismB.carrier} (hX : F.2.1.IsGluing W X j₁ j₂)
    (hset : LX = j₁ '' F.2.2.1 ∪ j₂ '' K) {E' : ExtendedSurface} {N : ExtendedBordismB S' E'}
    {KN : Set N.toBordismB.carrier} (hKN : P.IsTangle N.toBordismB.inCollar KN)
    {N' : ExtendedBordismB S E'} {l₁ : W.toBordismB.carrier → N'.toBordismB.carrier}
    {l₂ : N.toBordismB.carrier → N'.toBordismB.carrier} (hN : W.IsGluing N N' l₁ l₂) {z : ℂ} :
    PointFilling.IsGluedValue (⟨F.1, X, LX, hLX⟩ : PointFilling P) p A N KN z ↔
      F.IsGluedValue p A N' (l₂ '' KN ∪ l₁ '' K) z := by
  have key : ∀ {Y : ExtendedBordismB F.1.1 E'} {k₁ : X.toBordismB.carrier → Y.toBordismB.carrier}
      {k₂ : N.toBordismB.carrier → Y.toBordismB.carrier} (hY : X.IsGluing N Y k₁ k₂),
      k₁ '' LX ∪ k₂ '' KN =
        (k₁ ∘ j₁) '' F.2.2.1 ∪ hN.1.desc (k₁ ∘ j₂) k₂ '' (l₂ '' KN ∪ l₁ '' K) := fun hY => by
    rw [hset]
    exact PointAction.image_gluing_assoc hX.1 hN.1 hY.1 _ _ _
  constructor
  · rintro ⟨Y, LY, k₁, k₂, hY, hLY, hz⟩
    exact ⟨Y, LY, _, _, hX.assoc hN hY, hLY.trans (key hY), hz⟩
  · rintro ⟨Y', LY', i₁, i₂, hY', hLY', hz⟩
    obtain ⟨Y, k₁, k₂, hY⟩ := ExtendedBordismB.exists_extendedGluing X N
    obtain ⟨LY, hLY⟩ := hLX.exists_framedLink_union hY.1 hKN
    exact ⟨Y, LY, k₁, k₂, hY, hLY, isExtendedValue_of_isGluing hY' (hX.assoc hN hY) hLY'
      (hLY.trans (key hY)) hz⟩

/-- The linear map `T` is that of the extended bordism `W` with the framed link `K`: it sends the
vector of a 3-manifold with a framed link to the vector of every gluing of the 3-manifold and `W`
with the union of the links. -/
def IsLinkOperator (W : ExtendedBordismB S S') (K : FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier)
    (T : PointStateSpace p A (BandedPoints.empty S) →ₗ[ℂ]
      PointStateSpace p A (BandedPoints.empty S')) : Prop :=
  ∀ (F : PointFilling (BandedPoints.empty S)) (X : ExtendedBordismB F.1.1 S')
    (LX : Set X.toBordismB.carrier)
    (hLX : (BandedPoints.empty S').IsTangle X.toBordismB.outCollar LX)
    (j₁ : F.2.1.toBordismB.carrier → X.toBordismB.carrier)
    (j₂ : W.toBordismB.carrier → X.toBordismB.carrier), F.2.1.IsGluing W X j₁ j₂ →
    LX = j₁ '' F.2.2.1 ∪ j₂ '' (K : Set W.toBordismB.carrier) →
      T (PointStateSpace.mk p A F) = PointStateSpace.mk p A ⟨F.1, X, LX, hLX⟩

/-- Every 3-manifold with a framed link has a gluing with an extended bordism and a framed link. -/
theorem exists_framedLink_isGluing (F : PointFilling (BandedPoints.empty S))
    (W : ExtendedBordismB S S') (K : FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier) :
    ∃ (X : ExtendedBordismB F.1.1 S') (LX : FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier)
      (j₁ : F.2.1.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : W.toBordismB.carrier → X.toBordismB.carrier), F.2.1.IsGluing W X j₁ j₂ ∧
        (LX : Set X.toBordismB.carrier) = j₁ '' F.2.2.1 ∪ j₂ '' (K : Set W.toBordismB.carrier) := by
  obtain ⟨X, j₁, j₂, hX⟩ := ExtendedBordismB.exists_extendedGluing F.2.1 W
  obtain ⟨LX, hLX⟩ := F.2.2.2.exists_framedLink_union hX.1
    ((PointStateSpace.isTangle_empty_inCollar_iff W _).2 ⟨K, rfl⟩)
  exact ⟨X, LX, j₁, j₂, hX, hLX⟩

/-- **The map of a bordism with a framed link** exists where diffeomorphic 3-manifolds have one
vector. -/
theorem exists_isLinkOperator (hS' : HasInvariantVectors p A S') (W : ExtendedBordismB S S')
    (K : FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier) :
    ∃ T : PointStateSpace p A (BandedPoints.empty S) →ₗ[ℂ]
      PointStateSpace p A (BandedPoints.empty S'), IsLinkOperator W K T := by
  have hK := (PointStateSpace.isTangle_empty_outCollar_iff W _).2 ⟨K, rfl⟩
  choose X LX j₁ j₂ hX hLX using fun F => exists_framedLink_isGluing F W K
  have hT := fun F => (PointStateSpace.isTangle_empty_outCollar_iff (X F) _).2 ⟨LX F, rfl⟩
  obtain ⟨T, hT'⟩ := PointStateSpace.exists_map_mk (p := p) (A := A)
    (fun F => (⟨F.1, X F, LX F, hT F⟩ : PointFilling (BandedPoints.empty S')))
    (fun E' N KN hKN => by
      obtain ⟨N', l₁, l₂, hN⟩ := ExtendedBordismB.exists_extendedGluing W N
      obtain ⟨K', hK'⟩ := hK.exists_framedLink_union hN.1 hKN
      rw [union_comm] at hK'
      exact ⟨E', N', _, (PointStateSpace.isTangle_empty_inCollar_iff N' _).2 ⟨K', hK'⟩,
        fun F z => isGluedValue_iff_of_isGluing (hT F) (hX F) (hLX F) hKN hN⟩)
    (fun F ⟨i, _⟩ => i.elim0)
  exact ⟨T, fun F Y LY hLY i₁ i₂ hY hset => (hT' F).trans
    (hS'.mk_eq_mk_of_isGluing (hX F) hY (hLX F) hset)⟩

end FurtherNotions.QuantumAction
