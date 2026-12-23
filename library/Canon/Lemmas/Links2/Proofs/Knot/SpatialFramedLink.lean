import Canon.Bridge.Proofs.Kirby.Assembly
import Canon.Lemmas.Knot.FramedComponent
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.SelectComponents

/-!
# Framed links of space

The framed links of `ℝ³` in the proofs on surgery have curves and framing fields of period one and
carry their number of components with them.  After the change of parameter `t ↦ t / 2π` they are
the official framed links `Knot.FramedLink` with any number of components; with their framing
numbers they give official framed links of the 3-sphere, whose framings are integers.  Under this
correspondence sublinks, linking matrices and their numbers of positive and of negative eigenvalues
agree.

## Main results

* `Published2.Links.SpatialFramedLink.framedLinkEquiv`: the framed links of the two kinds
  correspond.
* `Published2.Links.SpatialFramedLink.framedLinkEquiv_selectComponents`: chosen components are the
  official sublink, with its fields.
* `Published2.Links.SpatialFramedLink.isIsotopicUnoriented_iff`: isotopy of framed links without
  numbering and orientation is the official one in the 3-sphere.
* `Published2.Links.SpatialFramedLink.linkingMatrix_eq`: the linking matrix is the official one.
* `Published2.Links.SpatialFramedLink.sigmaPos_eq`,
  `Published2.Links.SpatialFramedLink.sigmaNeg_eq`: the numbers of positive and of negative
  eigenvalues are the official ones.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Canon Metric

namespace Published2.Links.SpatialFramedLink

/-- Framed links of period one with the same curves and fields are equal. -/
private theorem mk_congr {n : ℕ} {γ γ' v v' : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : γ = γ')
    (hv : v = v') (h₁ h₂ h₃ h₄ h₅ h₁' h₂' h₃' h₄' h₅') :
    (⟨⟨n, γ, h₁, h₂, h₃, h₄⟩, v, h₅⟩ : SpatialFramedLink) =
      ⟨⟨n, γ', h₁', h₂', h₃', h₄'⟩, v', h₅'⟩ := by
  subst hγ hv
  rfl

/-- A framed link of period one, with its number of components, is the same as an official framed
link of `ℝ³`: the component `i` of the official link is `t ↦ F.curve i (t / 2π)`, with the field
`t ↦ F.framing i (t / 2π)`. -/
def framedLinkEquiv :
    SpatialFramedLink ≃ Σ n, Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n where
  toFun F := ⟨F.numComponents, Knot.FramedLink.ofPeriodOneFramed F (Equiv.refl _)⟩
  invFun K := K.2.toPeriodOneFramed
  left_inv F :=
    have h (t : ℝ) : (2 * π)⁻¹ * (2 * π * t) = t := inv_mul_cancel_left₀ (by positivity) t
    mk_congr (funext₂ fun i t => congrArg (F.curve i) (h t))
      (funext₂ fun i t => congrArg (F.framing i) (h t)) ..
  right_inv K := Sigma.ext rfl (heq_of_eq (Knot.FramedLink.ofPeriodOneFramed_toPeriodOneFramed K.2))

variable (F : SpatialFramedLink)

/-- The components of the official framed link. -/
theorem framedLinkEquiv_apply (i : Fin F.numComponents) (t : ℝ) :
    (framedLinkEquiv F).2.toLink i t = F.curve i ((2 * π)⁻¹ * t) := rfl

/-- The fields of the official framed link. -/
theorem framedLinkEquiv_framing (i : Fin F.numComponents) (t : ℝ) :
    (framedLinkEquiv F).2.framing i t = F.framing i ((2 * π)⁻¹ * t) := rfl

/-- The framing number of the `i`-th component is the official self-linking number of this
component, for every framed link. -/
theorem framingNumber_eq_iff (i : Fin F.numComponents) {z : ℤ} :
    F.framingNumber i = z ↔ ((framedLinkEquiv F).2.component i).IsSelfLinkingNumber z := by
  have h (t : ℝ) : (2 * π)⁻¹ * (2 * π * t) = t := inv_mul_cancel_left₀ (by positivity) t
  rw [Knot.FramedLink.isSelfLinkingNumber_iff_framingNumber]
  refine Eq.congr_left (congrArg round (congrArg _ (funext fun ε => ?_)))
  exact congrArg₂ gaussLinkingIntegral (funext fun t => congrArg (F.curve i) (h t).symm)
    (funext fun t => congrArg (fun t => F.curve i t + ε • F.framing i t) (h t).symm)

/-! ### Chosen components -/

/-- The operation `selectComponents` of the proofs, which keeps the components chosen by an
injective numbering, agrees with the official `Knot.Link.sublink`, for every framed link: the
official link of the chosen components is the official sublink, and each component keeps its
field. -/
theorem framedLinkEquiv_selectComponents {m : ℕ} (f : Fin m ↪ Fin F.numComponents) :
    (framedLinkEquiv (F.selectComponents f)).2.toLink = (framedLinkEquiv F).2.toLink.sublink f ∧
      ∀ i, (framedLinkEquiv (F.selectComponents f)).2.framing i =
        (framedLinkEquiv F).2.framing (f i) :=
  ⟨rfl, fun _ => rfl⟩

/-! ### Framed links of the 3-sphere -/

/-- The official framed link of the 3-sphere that a framed link of the proofs gives: its curves are
carried to the sphere by the inverse stereographic projection, and its framing numbers are the
framings. -/
def sphereLink :
    Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) F.numComponents :=
  (⟨(framedLinkEquiv F).2.toLink, F.framingNumber⟩ : Knot.IntFramedLink _ _ _).toSphere

variable {F} in
/-- The isotopy of framed links without numbering and orientation in the proofs agrees with the
official `Knot.IntFramedLink.IsotopicB`, for all framed links `F` and `G`. -/
theorem isIsotopicUnoriented_iff {G : SpatialFramedLink} :
    F.IsIsotopicUnoriented G ↔ (sphereLink F).IsotopicB (sphereLink G) :=
  Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB_toSphere (Equiv.refl _) (Equiv.refl _)

/-- Every official framed link of the 3-sphere is isotopic to one that a framed link of the proofs
gives. -/
theorem exists_isotopicB_sphereLink {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ F : SpatialFramedLink, L.IsotopicB (sphereLink F) := by
  obtain ⟨F, e, h⟩ := L.exists_isotopicB_ofPeriodOne
  exact ⟨F, Kirby.isotopicB_numbering h (Equiv.refl _)⟩

/-! ### The linking matrix -/

/-- The linking matrix of the proofs agrees with the official `Knot.Link.linkingMatrix`, for every
framed link: it is the official linking matrix of the framed link of the 3-sphere. -/
theorem linkingMatrix_eq :
    F.linkingMatrix = (sphereLink F).toLink.linkingMatrix (sphereLink F).framing :=
  (Knot.Link.linkingMatrix_toSphere_ofPeriodOne F (Equiv.refl _)).symm

/-- The number `σ₊` of the proofs is the official `Matrix.posInertia` of the linking matrix, for
every framed link. -/
theorem sigmaPos_eq : F.sigmaPos = (F.linkingMatrix.map (Int.cast : ℤ → ℝ)).posInertia := by
  rw [linkingMatrix_eq]
  exact (Knot.IntFramedLink.posInertia_linkingMatrix_ofPeriodOne F (Equiv.refl _)).symm

/-- The number `σ₋` of the proofs is the official `Matrix.negInertia` of the linking matrix, for
every framed link. -/
theorem sigmaNeg_eq : F.sigmaNeg = (F.linkingMatrix.map (Int.cast : ℤ → ℝ)).negInertia := by
  rw [linkingMatrix_eq]
  exact (Knot.IntFramedLink.negInertia_linkingMatrix_ofPeriodOne F (Equiv.refl _)).symm

end Published2.Links.SpatialFramedLink
