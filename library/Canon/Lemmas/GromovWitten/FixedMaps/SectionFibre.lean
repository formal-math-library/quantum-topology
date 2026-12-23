/-
The fibres of the bundle of the sections of a pulled back line bundle.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.AssemblySections
import Canon.Lemmas.GromovWitten.FixedMaps.SectionBundle

/-!
# The sections of a pulled back line bundle on an assembled map

Let `f` be a stable map from a curve `C` to the sphere that is put together along a numbered graph.
The sections of the pull back of the line bundle `O(l)` form the fibre of `sectionBundle`, if `l` is
positive or `f` is constant.

## Main definition

* `GromovWitten.FixedMaps.IsAssembly.sectionEquiv`: the space `H⁰(C, f^*O(l))` as a fibre.

## Main results

* `GromovWitten.FixedMaps.IsAssembly.sectionEquiv_sectionAction`: the action of the torus.
* `GromovWitten.FixedMaps.IsAssembly.map_sectionEquiv`: isomorphisms of maps.
-/

open Function Set RiemannSurface GromovWitten.TorusKnotBrane
open StableMappingClass.Moduli (IsNodalIso)
open scoped Manifold OnePoint

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
  {C C' : ∀ v, StableNodalCurve (Γ.genus v) (numPoints Γ m v)} {f f' : StableMap g (h + n) d}
  {i : ∀ v, (C v).carrier → f.curve.carrier} {j : Fin e → OnePoint ℂ → f.curve.carrier}
  {i' : ∀ v, (C' v).carrier → f'.curve.carrier} {j' : Fin e → OnePoint ℂ → f'.curve.carrier}
  {l : ℤ} {ξ : atlas ℂ f.curve.carrier → ℂ → ℂ}

variable (Γ m C) in
/-- The vectors of a fibre of `sectionBundle` are families of numbers. -/
def sectionFibreEquiv (t w : ℂ) (l : ℤ) :
    ((Fin a ⊕ Fin b → ℂ) × ∀ k, Finset.Ioo (0 : ℤ) (l * (Γ.degree k : ℕ)) → ℂ) ≃ₗ[ℂ]
      (sectionBundle Γ m t w l).fibre C where
  toFun p
    | ⟨false, v, _⟩ => fun _ => p.1 v
    | ⟨true, k, r, _⟩ => fun _ => p.2 k r
  map_add' p q := by
    funext ⟨s, x⟩
    cases s <;> rfl
  map_smul' c p := by
    funext ⟨s, x⟩
    cases s <;> rfl
  invFun q := (fun v => q ⟨false, v, ()⟩ (), fun k r => q ⟨true, k, r, ()⟩ ())
  left_inv p := rfl
  right_inv q := by
    funext ⟨s, x⟩
    cases s <;> rfl

namespace IsAssembly

/-- **The sections of the pull back of `O(l)`**, as the fibre of `sectionBundle`: a section is given
by its values at the vertices and its inner coefficients on the covers. -/
def sectionEquiv (hA : IsAssembly Γ m C f i j) (hl : e = 0 ∨ 0 < l) (t w : ℂ) :
    lineSections f.curve.node f.toFun l ≃ₗ[ℂ] (sectionBundle Γ m t w l).fibre C :=
  .ofBijective _ (hA.bijective_sectionCoordinates hl) ≪≫ₗ sectionFibreEquiv Γ m C t w l

/-- The torus acts on the sections as on the fibre. -/
theorem sectionEquiv_sectionAction (hA : IsAssembly Γ m C f i j) (hl : e = 0 ∨ 0 < l) {t : ℂ}
    (hξ : IsTorusField f.curve.node f.toFun t ξ) (w : ℂ) (σ : lineSections f.curve.node f.toFun l) :
    hA.sectionEquiv hl t w (sectionAction f.mdifferentiable hξ w l σ) =
      (sectionBundle Γ m t w l).torusAction C (hA.sectionEquiv hl t w σ) := by
  obtain ⟨h1, h2⟩ := hA.sectionCoordinates_sectionAction hξ w σ
  funext ⟨s, x⟩
  cases s
  · exact funext fun _ => h1 x.1
  · exact funext fun _ => h2 x.1 x.2.1

/-- **Isomorphisms of assembled maps** act on the sections as on the fibres. -/
theorem map_sectionEquiv (hA : IsAssembly Γ m C f i j) (hA' : IsAssembly Γ m C' f' i' j')
    (hl : e = 0 ∨ 0 < l) (t w : ℂ) {H : RiemannSurface.Biholomorph f.curve.carrier f'.curve.carrier}
    (hH : f.IsIso f' H) (hi : ∀ v, ¬ IsPoint Γ m v → ∀ x, H.toEquiv (i v x) ∈ range (i' v))
    (hj : ∀ k z, H.toEquiv (j k z) = j' k z)
    {φ : ∀ v, RiemannSurface.Biholomorph (C v).carrier (C' v).carrier}
    (hφ : ∀ v, IsNodalIso (C v) (C' v) (φ v)) (σ : lineSections f'.curve.node f'.toFun l) :
    (sectionBundle Γ m t w l).map φ hφ (hA.sectionEquiv hl t w (hH.pullSections l σ)) =
      hA'.sectionEquiv hl t w σ := by
  obtain ⟨h1, h2⟩ := hA.sectionCoordinates_pullSections hA' hH hi (ζ := fun _ => 1)
    (fun k z => (hj k z).trans (by induction z using OnePoint.rec <;> simp)) σ
  funext ⟨s, x⟩
  cases s
  · exact funext fun _ => h1 x.1
  · exact funext fun _ => (h2 x.1 x.2.1).trans (by rw [one_zpow, one_mul]; rfl)

end IsAssembly

end GromovWitten.FixedMaps
