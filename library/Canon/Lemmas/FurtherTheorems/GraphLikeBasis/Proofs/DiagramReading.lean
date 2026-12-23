/-
The category of diagrams and the category of planar matchings: juxtaposition, negligible morphisms
and Jones–Wenzl idempotents.
-/
import Canon.Lemmas.SharedLemmasB.Proofs.TemperleyLiebCategory
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.PlanarDiagrams
import Canon.Lemmas.TemperleyLieb.NegligibleGenerated

/-!
# Diagrams read as planar matchings

The isomorphism from the Temperley–Lieb category of diagrams to that of planar matchings respects
juxtaposition, negligible endomorphisms and the Jones–Wenzl idempotents.  So the laws of the one
category hold in the other.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.reading`: a morphism of diagrams as one of planar matchings.

## Main results

* `FurtherTheorems.GraphLikeBasis.reading_tensorHom`, `FurtherTheorems.GraphLikeBasis.reading_jonesWenzl`
* `FurtherTheorems.GraphLikeBasis.isNegligible_reading`
* `FurtherTheorems.GraphLikeBasis.tensorHom_comp_tensorHom`: the interchange law of planar matchings.
* `FurtherTheorems.GraphLikeBasis.jonesWenzl_comp_comp_eq_zero`: no morphism passes between colours.
-/

universe u

open CategoryTheory TemperleyLiebB

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {k : Type u} [CommRing k] {δ : k} {l m n l' m' n' : ℕ}

variable (δ) in
/-- Morphisms of the category of diagrams, read as combinations of planar matchings. -/
def reading (m n : ℕ) : (TLCat.obj k δ m ⟶ TLCat.obj k δ n) ≃ₗ[k]
    (Canon.TLCat.of δ m ⟶ Canon.TLCat.of δ n) :=
  SharedLemmasB.toMatchings k δ m n

/-- A diagram is read as a planar matching. -/
theorem reading_single (D : Diagram m n) (r : k) {x : TLCat.obj k δ m ⟶ TLCat.obj k δ n}
    (hx : x = Finsupp.single D r) :
    reading δ m n x = r • Canon.TL.diagram δ (Diagram.toMatching D) := by
  subst hx
  exact (SharedLemmasB.toMatchings_single D r).trans (Finsupp.smul_single_one _ _).symm

/-- Composition is respected. -/
theorem reading_comp (x : TLCat.obj k δ l ⟶ TLCat.obj k δ m)
    (y : TLCat.obj k δ m ⟶ TLCat.obj k δ n) :
    reading δ l n (x ≫ y) = reading δ l m x ≫ reading δ m n y :=
  SharedLemmasB.toMatchings_compose x y

/-- Identities are respected. -/
theorem reading_id (n : ℕ) : reading δ n n (𝟙 (TLCat.obj k δ n)) = 𝟙 (Canon.TLCat.of δ n) := by
  refine (reading_single (Diagram.id n) 1 rfl).trans ?_
  rw [one_smul, Diagram.toMatching_id]
  rfl

/-- Diagrams side by side are matchings side by side. -/
theorem toMatching_tensor (D : Diagram m n) (E : Diagram m' n') :
    Diagram.toMatching (D.tensor E) = (Diagram.toMatching D).tensor (Diagram.toMatching E) :=
  rfl

/-- Juxtaposition is respected. -/
theorem reading_tensorHom (x : TLCat.obj k δ m ⟶ TLCat.obj k δ n)
    (y : TLCat.obj k δ m' ⟶ TLCat.obj k δ n') :
    reading δ (m + m') (n + n') (tensorHom x y) =
      Canon.TL.tensorHom δ (reading δ m n x) (reading δ m' n' y) := by
  have h (x : Diagram m n →₀ k) (y : Diagram m' n' →₀ k) :
      SharedLemmasB.toMatchings k δ _ _ (tensorLin x y) = x.sum fun D r => y.sum fun E s =>
        Finsupp.single ((Diagram.toMatching D).tensor (Diagram.toMatching E)) (r * s) := by
    simp [tensorLin, Finsupp.lift_apply, Finsupp.smul_sum, map_finsuppSum,
      SharedLemmasB.toMatchings_single, toMatching_tensor]
  exact (h x y).trans ((Finsupp.sum_equivMapDomain _ _ _).trans
    (Finsupp.sum_congr fun D _ => Finsupp.sum_equivMapDomain _ _ _)).symm

/-- Matchings side by side, as morphisms. -/
theorem tensorHom_diagram (D : Canon.PlanarMatching m n) (E : Canon.PlanarMatching m' n') :
    Canon.TL.tensorHom δ (Canon.TL.diagram δ D) (Canon.TL.diagram δ E) =
      Canon.TL.diagram δ (D.tensor E) := by
  refine (Finsupp.sum_single_index (by simp)).trans ((Finsupp.sum_single_index (by simp)).trans ?_)
  rw [one_mul]
  rfl

/-- The interchange law of planar matchings. -/
theorem tensorHom_comp_tensorHom (f : Canon.TLCat.of δ l ⟶ Canon.TLCat.of δ m)
    (g : Canon.TLCat.of δ m ⟶ Canon.TLCat.of δ n) (f' : Canon.TLCat.of δ l' ⟶ Canon.TLCat.of δ m')
    (g' : Canon.TLCat.of δ m' ⟶ Canon.TLCat.of δ n') :
    Canon.TL.tensorHom δ f f' ≫ Canon.TL.tensorHom δ g g' =
      Canon.TL.tensorHom δ (f ≫ g) (f' ≫ g') := by
  obtain ⟨x, rfl⟩ := (reading δ l m).surjective f
  obtain ⟨y, rfl⟩ := (reading δ m n).surjective g
  obtain ⟨x', rfl⟩ := (reading δ l' m').surjective f'
  obtain ⟨y', rfl⟩ := (reading δ m' n').surjective g'
  rw [← reading_comp, ← reading_comp, ← reading_tensorHom, ← reading_tensorHom,
    ← reading_tensorHom, ← reading_comp, TemperleyLiebB.tensorHom_comp_tensorHom]

/-- A morphism is the sum of its planar matchings with the coefficients of its diagrams. -/
theorem reading_eq_sum {x : TLCat.obj k δ n ⟶ TLCat.obj k δ n} {y : TL k δ n} (hx : x = y) :
    reading δ n n x =
      ∑ D, (TL.basis k δ n).repr y D • Canon.TL.diagram δ (Diagram.toMatching D) := by
  subst hx
  have h (x : Diagram n n →₀ k) : SharedLemmasB.toMatchings k δ n n x =
      ∑ D, x D • Canon.TL.diagram δ (Diagram.toMatching D) := by
    conv_lhs => rw [← Finsupp.univ_sum_single x, map_sum]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [SharedLemmasB.toMatchings_single]
    exact (Finsupp.smul_single_one _ _).symm
  exact h x

/-- Negligible endomorphisms are read as negligible ones. -/
theorem isNegligible_reading {x : TLCat.obj k δ n ⟶ TLCat.obj k δ n} (hx : IsNegligible k δ x) :
    Canon.TL.IsNegligible (reading δ n n x) := by
  rw [reading_eq_sum rfl]
  exact Export.isNegligible_toMatching x hx

/-- The Jones–Wenzl idempotents agree. -/
theorem reading_jonesWenzl {k : Type} [CommRing k] {δ : k}
    (hu : ∀ j, j < n → IsUnit ((Polynomial.Chebyshev.S k j).eval δ))
    {J : TLCat.obj k δ n ⟶ TLCat.obj k δ n} (hJ : J = jonesWenzl k δ n) :
    reading δ n n J = (Canon.TL.jonesWenzl δ n).asHom :=
  (reading_eq_sum hJ).trans (sum_repr_jonesWenzl hu)

section Field

variable {K : Type} [Field K] {δ : K}

/-- The Jones–Wenzl idempotent is idempotent. -/
theorem jonesWenzl_comp_self (hu : ∀ j, j < n → (Polynomial.Chebyshev.S K j).eval δ ≠ 0) :
    (Canon.TL.jonesWenzl δ n).asHom ≫ (Canon.TL.jonesWenzl δ n).asHom =
      (Canon.TL.jonesWenzl δ n).asHom := by
  obtain ⟨J, hJ⟩ : ∃ J : TLCat.obj K δ n ⟶ TLCat.obj K δ n, J = jonesWenzl K δ n := ⟨_, rfl⟩
  have hu' := fun j hj => (hu j hj).isUnit
  rw [← reading_jonesWenzl hu' hJ, ← reading_comp, hJ]
  exact congrArg _ (jonesWenzl_mul_self hu')

/-- No morphism passes between two colours. -/
theorem jonesWenzl_comp_comp_eq_zero {s i j : ℕ}
    (hu : ∀ l, l < s → (Polynomial.Chebyshev.S K l).eval δ ≠ 0) (hi : i < s) (hj : j < s)
    (hij : i ≠ j) (f : Canon.TLCat.of δ i ⟶ Canon.TLCat.of δ j) :
    (Canon.TL.jonesWenzl δ i).asHom ≫ f ≫ (Canon.TL.jonesWenzl δ j).asHom = 0 := by
  obtain ⟨x, rfl⟩ := (reading δ i j).surjective f
  obtain ⟨J, hJ⟩ : ∃ J : TLCat.obj K δ i ⟶ TLCat.obj K δ i, J = jonesWenzl K δ i := ⟨_, rfl⟩
  obtain ⟨J', hJ'⟩ : ∃ J : TLCat.obj K δ j ⟶ TLCat.obj K δ j, J = jonesWenzl K δ j := ⟨_, rfl⟩
  rw [← reading_jonesWenzl (fun l hl => (hu l (hl.trans hi)).isUnit) hJ,
    ← reading_jonesWenzl (fun l hl => (hu l (hl.trans hj)).isUnit) hJ', ← reading_comp,
    ← reading_comp, TemperleyLiebB.jonesWenzl_comp_comp_eq_zero s hu hi hj hij _ hJ _ hJ' x,
    map_zero]

end Field

end FurtherTheorems.GraphLikeBasis
