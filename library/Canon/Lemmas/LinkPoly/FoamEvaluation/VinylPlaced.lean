/-
Local coefficients and degrees of elementary maps below letters.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylFunctorPieces

/-!
# Elementary maps below letters

A map placed below some letters acts on the values by the local coefficients of the map at the
level below those letters, between choices that agree at them, and shifts the degree as the map
does.  A thick edge that appears or disappears shifts it by one.

* `GlFoam.Vinyl.prefixMatrix`, `GlFoam.Vinyl.prefixMatrix_append`: coefficients below letters.
* `GlFoam.Vinyl.Placed.exists_prefix`: those of a placed map.
* `GlFoam.Vinyl.unit_mem_homogeneousPart`, `GlFoam.Vinyl.counit_mem_homogeneousPart`: the degrees.
-/

open MvPolynomial

namespace GlFoam

set_option maxSynthPendingDepth 3

namespace Vinyl

variable {N k : ℕ} {v v' : List ℕ}

/-- The coefficients below the letters of a word. -/
noncomputable def prefixMatrix : List ℕ →
    ((Fin k → Fin N) → List Bool → List Bool → FractionRing (MvPolynomial (Fin N) ℚ)) →
    (Fin k → Fin N) → List Bool → List Bool → FractionRing (MvPolynomial (Fin N) ℚ)
  | [], L => L
  | a :: u, L => consMatrix a (prefixMatrix u L)

/-- Below letters the choices at them are kept and the level below them is seen. -/
theorem prefixMatrix_append
    (L : (Fin k → Fin N) → List Bool → List Bool →
      FractionRing (MvPolynomial (Fin N) ℚ)) :
    ∀ (u : List ℕ) (y : Fin k → Fin N) (e' e t' t : List Bool), e'.length = u.length →
      e.length = u.length → prefixMatrix u L y (e' ++ t') (e ++ t) =
        if e = e' then L (bottomLevel u y e') t' t else 0
  | [], y, e', e, t', t, h', h => by
    obtain rfl := List.length_eq_zero_iff.1 h'
    obtain rfl := List.length_eq_zero_iff.1 h
    simp [prefixMatrix, bottomLevel]
  | a :: u, y, e', e, t', t, h', h => by
    obtain ⟨x', e', rfl⟩ := List.exists_cons_of_length_eq_add_one h'
    obtain ⟨x, e, rfl⟩ := List.exists_cons_of_length_eq_add_one h
    simp only [prefixMatrix, consMatrix, List.cons_append, List.headD_cons, List.tail_cons,
      prefixMatrix_append L u _ e' e t' t (Nat.succ.inj h') (Nat.succ.inj h), bottomLevel,
      List.cons.injEq, ite_and]

/-- **A placed map**: the letters above it, its coefficients and its degree. -/
theorem Placed.exists_prefix {f : bottSamelson k v →ₗ[Sides k] bottSamelson k v'}
    {w w' : List ℕ}
    {g : bottSamelson k w →ₗ[Sides k] bottSamelson k w'} (hg : Placed f g) :
    ∃ u, w = u ++ v ∧ w' = u ++ v' ∧
      (∀ L, HasLocalMatrix (N := N) f L → HasLocalMatrix g (prefixMatrix u L)) ∧
      ∀ c : ℤ,
        (∀ {d : ℤ} {x}, x ∈ homogeneousPart v d → f x ∈ homogeneousPart v' (d + c)) →
        ∀ {d : ℤ} {x}, x ∈ homogeneousPart w d → g x ∈ homogeneousPart w' (d + c) := by
  induction hg with
  | here => exact ⟨[], rfl, rfl, fun L h => h, fun c h => h⟩
  | @cons a h w w' g _ ih =>
    obtain ⟨u, rfl, rfl, hL, hd⟩ := ih
    exact ⟨a :: u, rfl, rfl, fun L hf => (hL L hf).cons h,
      fun c hf _ _ hx => consMap_mem_homogeneousPart h (hd c hf) hx⟩

/-- A thick edge that appears raises the degree by one. -/
theorem unit_mem_homogeneousPart {a : ℕ} (h : a + 1 < k) (v : List ℕ) {d : ℤ}
    {x : bottSamelson k v} (hx : x ∈ homogeneousPart v d) :
    (consEquiv v h).symm.toLinearMap.comp (unitMap _ _ _ (letter_ne h)) x ∈
      homogeneousPart (a :: v) (d + 1) := by
  refine (mem_homogeneousPart_cons h).2 ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  exact mem_thickPart.1 (unitMap_mem_thickPart (variable_smul_mem_homogeneousPart v) _ hx)

/-- A thick edge that disappears raises the degree by one. -/
theorem counit_mem_homogeneousPart {a : ℕ} (h : a + 1 < k) (v : List ℕ) {d : ℤ}
    {x : bottSamelson k (a :: v)} (hx : x ∈ homogeneousPart (a :: v) d) :
    (counitMap _ _ _ (letter_ne h)).comp (consEquiv v h).toLinearMap x ∈
      homogeneousPart v (d + 1) :=
  counitMap_mem_of_mem_thickPart (variable_smul_mem_homogeneousPart v) (letter_ne h)
    (mem_thickPart.2 ((mem_homogeneousPart_cons h).1 hx))

end Vinyl

end GlFoam
