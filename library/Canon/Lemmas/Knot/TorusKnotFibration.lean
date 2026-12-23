/-
The Milnor fibration of the complement of a torus knot.
-/
import Canon.Knot.Fibred
import Canon.Lemmas.Knot.MilnorFibreCharts
import Canon.Lemmas.Knot.OpenBookSeifert
import Canon.Lemmas.Knot.Seifert
import Canon.Lemmas.Surface.DiscType

/-!
# The Milnor fibration of the complement of a torus knot

For coprime positive integers `p`, `q` the torus knot `T(p, q)` of the three-sphere is the zero
set of `f = Z₁ ^ p - Z₂ ^ q` (`Knot.Milnor.carrier_torusKnot`), and the Milnor map `f / |f|` is a
locally trivial fibre bundle from its complement onto the circle.  The closure of the fibre over
`θ` is the closed Milnor fibre `Knot.Milnor.closedFibre p q θ`, a smooth surface with edge the
knot (`Knot.Milnor.isSurfaceAt_closedFibre`, `Knot.Milnor.isSurfaceWithEdgeAt_closedFibre`), and
all the closed fibres are homeomorphic.  So, as soon as one closed fibre is known to be a
connected orientable surface of some genus `g` with one boundary circle, every closed fibre is a
Seifert surface of genus `g` of the knot and a fibre surface, and the knot is fibred.

* `Knot.Milnor.torusKnotProj`: the Milnor map on the complement of `Knot.torusKnot p q`, with its
  local triviality (`Knot.Milnor.exists_trivialization_torusKnotProj`) and its fibres
  (`Knot.Milnor.image_torusKnotProj_fibre`, `Knot.Milnor.closure_image_torusKnotProj_fibre`);
* `Knot.Milnor.isOfType_closedFibre_of_isOfType`: the closed fibres have the same topological type;
* `Knot.Milnor.isSeifertSurface_closedFibre`, `Knot.Milnor.genus_torusKnot_le`: a closed fibre of
  type `(g, 1, 0)` is a Seifert surface of the torus knot, whose genus is therefore at most `g`;
* `Knot.Milnor.isFibration_torusKnotProj`, `Knot.Milnor.isFibred_torusKnot`,
  `Knot.Milnor.isFibreSurface_closedFibre`: the torus knot is then fibred, with fibre surfaces
  the closed Milnor fibres.
-/

open scoped Manifold
open Knot.OpenBook

noncomputable section

namespace Knot.Milnor

variable {p q : ℕ}

/-- The complement of the torus knot `T(p, q)` is the complement of the zero set of
`Z₁ ^ p - Z₂ ^ q`. -/
theorem compl_carrier_torusKnot (hp : 0 < p) (h : Int.gcd p q = 1) :
    (Knot.torusKnot p q h).carrierᶜ = (zeroSet p q)ᶜ := by
  rw [carrier_torusKnot hp h]

/-- The Milnor map `(Z₁ ^ p - Z₂ ^ q) / |Z₁ ^ p - Z₂ ^ q|` on the complement of the torus knot
`T(p, q)`. -/
def torusKnotProj (hp : 0 < p) (h : Int.gcd p q = 1)
    (x : ↥((Knot.torusKnot p q h).carrierᶜ)) : Circle :=
  milnorMap p q (Homeomorph.setCongr (compl_carrier_torusKnot hp h) x)

/-- The Milnor map on the complement of a torus knot is locally trivial, with fibre its own
fibre. -/
theorem exists_trivialization_torusKnotProj (hp : 0 < p) (hq : 0 < q) (h : Int.gcd p q = 1)
    (z : Circle) :
    ∃ e : Bundle.Trivialization (torusKnotProj hp h ⁻¹' {z}) (torusKnotProj hp h),
      z ∈ e.baseSet := by
  obtain ⟨e, he⟩ := exists_trivialization_milnorMap hp hq z
  exact exists_trivialization_preimage
    (e.compHomeomorph (Homeomorph.setCongr (compl_carrier_torusKnot hp h))) he

/-- The fibre over `θ` of the Milnor map on the complement of a torus knot is the closed Milnor
fibre over `θ` with the knot removed. -/
theorem image_torusKnotProj_fibre (hp : 0 < p) (h : Int.gcd p q = 1) (θ : Circle) :
    (Subtype.val : ↥((Knot.torusKnot p q h).carrierᶜ) → _) '' (torusKnotProj hp h ⁻¹' {θ}) =
      closedFibre p q θ \ (Knot.torusKnot p q h).carrier := by
  have hK : closedFibre p q θ \ (Knot.torusKnot p q h).carrier =
      (Subtype.val : ↥((zeroSet p q)ᶜ) → _) '' (milnorMap p q ⁻¹' {θ}) := by
    rw [carrier_torusKnot hp h, closedFibre_diff_zeroSet]
  rw [hK]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨Homeomorph.setCongr (compl_carrier_torusKnot hp h) y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(Homeomorph.setCongr (compl_carrier_torusKnot hp h)).symm y, ?_, rfl⟩
    change milnorMap p q (Homeomorph.setCongr (compl_carrier_torusKnot hp h)
      ((Homeomorph.setCongr (compl_carrier_torusKnot hp h)).symm y)) ∈ ({θ} : Set Circle)
    rw [Homeomorph.apply_symm_apply]
    exact hy

/-- The closure of the fibre over `θ` of the Milnor map on the complement of a torus knot is the
closed Milnor fibre over `θ`. -/
theorem closure_image_torusKnotProj_fibre (hp : 0 < p) (h : Int.gcd p q = 1) (θ : Circle) :
    closure ((Subtype.val : ↥((Knot.torusKnot p q h).carrierᶜ) → _) ''
      (torusKnotProj hp h ⁻¹' {θ})) = closedFibre p q θ := by
  rw [image_torusKnotProj_fibre, carrier_torusKnot hp h, closure_closedFibre_diff_zeroSet hp]

/-- For positive exponents all the closed Milnor fibres of `Z₁ ^ p - Z₂ ^ q` have the topological
type of one of them. -/
theorem isOfType_closedFibre_of_isOfType (hp : 0 < p) (hq : 0 < q) {θ₀ : Circle} {g n k : ℕ}
    (hT : Surface.IsOfType ↥(closedFibre p q θ₀) g n k) (θ : Circle) :
    Surface.IsOfType ↥(closedFibre p q θ) g n k := by
  obtain ⟨e⟩ := nonempty_closedFibre_homeomorph hp hq θ₀ θ
  exact hT.of_homeomorph e

/-- **A closed Milnor fibre is a Seifert surface of the torus knot.**  For coprime positive
integers `p`, `q`, a closed Milnor fibre of `Z₁ ^ p - Z₂ ^ q` that is a connected orientable
surface of genus `g` with one boundary circle is a Seifert surface of the torus knot `T(p, q)`:
it is smoothly embedded in the three-sphere and its boundary is the knot. -/
theorem isSeifertSurface_closedFibre (hp : 0 < p) (hq : 0 < q) (h : Int.gcd p q = 1)
    {θ : Circle} {g : ℕ} (hT : Surface.IsOfType ↥(closedFibre p q θ) g 1 0) :
    IsSeifertSurface (Knot.torusKnot p q h) (closedFibre p q θ) := by
  refine IsSeifertSurface.of_isOfType hT ?_ ?_
  · rw [carrier_torusKnot hp h]
    exact fun x hx => isSurfaceAt_closedFibre hp hq θ hx
  · rw [carrier_torusKnot hp h]
    exact fun x hx => isSurfaceWithEdgeAt_closedFibre hp θ hx

/-- The genus of the torus knot `T(p, q)`, for coprime positive integers `p`, `q`, is at most the
genus of a closed Milnor fibre of `Z₁ ^ p - Z₂ ^ q`. -/
theorem genus_torusKnot_le (hp : 0 < p) (hq : 0 < q) (h : Int.gcd p q = 1) {θ : Circle} {g : ℕ}
    (hT : Surface.IsOfType ↥(closedFibre p q θ) g 1 0) :
    Knot.genus (Knot.torusKnot p q h) ≤ g :=
  genus_le (isSeifertSurface_closedFibre hp hq h hT) hT

/-- **The Milnor map is a fibration of the complement of a torus knot** by Seifert surfaces, as
soon as one closed Milnor fibre is a connected orientable surface with one boundary circle: it is
locally trivial, and the closure of its fibre over `θ` is the closed Milnor fibre over `θ`. -/
theorem isFibration_torusKnotProj (hp : 0 < p) (hq : 0 < q) (h : Int.gcd p q = 1) {θ₀ : Circle}
    {g : ℕ} (hT : Surface.IsOfType ↥(closedFibre p q θ₀) g 1 0) :
    IsFibration (Knot.torusKnot p q h) (torusKnotProj hp h) :=
  ⟨exists_trivialization_torusKnotProj hp hq h, fun z => by
    rw [closure_image_torusKnotProj_fibre]
    exact isSeifertSurface_closedFibre hp hq h (isOfType_closedFibre_of_isOfType hp hq hT z)⟩

/-- **Torus knots are fibred**, as soon as one closed Milnor fibre of `Z₁ ^ p - Z₂ ^ q` is a
connected orientable surface with one boundary circle. -/
theorem isFibred_torusKnot (hp : 0 < p) (hq : 0 < q) (h : Int.gcd p q = 1) {θ₀ : Circle} {g : ℕ}
    (hT : Surface.IsOfType ↥(closedFibre p q θ₀) g 1 0) : IsFibred (Knot.torusKnot p q h) :=
  ⟨torusKnotProj hp h, isFibration_torusKnotProj hp hq h hT⟩

/-- **The closed Milnor fibres are fibre surfaces of the torus knot**, as soon as one of them is a
connected orientable surface with one boundary circle. -/
theorem isFibreSurface_closedFibre (hp : 0 < p) (hq : 0 < q) (h : Int.gcd p q = 1) {θ₀ : Circle}
    {g : ℕ} (hT : Surface.IsOfType ↥(closedFibre p q θ₀) g 1 0) (θ : Circle) :
    IsFibreSurface (Knot.torusKnot p q h) (closedFibre p q θ) :=
  ⟨by rw [carrier_torusKnot hp h]; exact zeroSet_subset_closedFibre p q θ, torusKnotProj hp h,
    isFibration_torusKnotProj hp hq h hT, θ, image_torusKnotProj_fibre hp h θ⟩

end Knot.Milnor
