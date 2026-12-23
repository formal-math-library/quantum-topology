/-
Laws of the comparisons of an induced symmetric monoidal structure along maps of labels.
-/
import Canon.Lemmas.HigherCat.HoMonoidalBraided

/-!
# The laws of the comparisons along maps of labels

For a symmetric monoidal structure induced by a symmetric monoidal Segal space, the comparisons of
the tensor product at an object over labels are compatible with the braiding and with the units,
along every map of labels.

## Main definitions and results

* `Published2.Links.SerreTwist.unitIsoAt`: the unit at an object over labels.
* `Published2.Links.SerreTwist.braiding_tensorIsoAt`
* `Published2.Links.SerreTwist.leftUnitor_tensorIsoAt`, `rightUnitor_tensorIsoAt`
-/

universe u

open CategoryTheory MonoidalCategory HigherCat HigherCat.Bridge

noncomputable section

namespace Published2.Links.SerreTwist

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)}
  [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
  (h : InducedComparisons A) {m : SegalGamma} (T : hoCat (A.obj m))

omit [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))] in
/-- The images along a composite of maps of labels. -/
theorem hoCat_map_obj_comp {m₁ m₂ : SegalGamma} {f : m ⟶ m₁} {g : m₁ ⟶ m₂} {c : m ⟶ m₂}
    (e : f ≫ g = c) :
    (hoCat.map (A.map c)).obj T = (hoCat.map (A.map g)).obj ((hoCat.map (A.map f)).obj T) := by
  subst e
  rw [A.map_comp, hoCat.map_comp]
  rfl

/-- The comparison of the exchanged factors is the comparison after the braiding. -/
theorem braiding_tensorIsoAt {φ φ' : m ⟶ (2 : ℕ)} {a b c : m ⟶ (1 : ℕ)}
    (ha : φ ≫ SegalGamma.segalMorphism 2 0 = a) (hb : φ ≫ SegalGamma.segalMorphism 2 1 = b)
    (hc : φ ≫ SegalGamma.ofFun ![1, 1] = c) (hφ : φ ≫ SegalGamma.ofFun ![2, 1] = φ')
    (ha' : φ' ≫ SegalGamma.segalMorphism 2 0 = b) (hb' : φ' ≫ SegalGamma.segalMorphism 2 1 = a)
    (hc' : φ' ≫ SegalGamma.ofFun ![1, 1] = c) :
    (β_ ((hoCat.map (A.map a)).obj T) ((hoCat.map (A.map b)).obj T)).hom ≫
        (tensorIsoAt A h.tensorIso φ' ha' hb' hc' T).hom =
      (tensorIsoAt A h.tensorIso φ ha hb hc T).hom := by
  have e := braiding_of_eq (hoCat_map_obj_comp T ha) (hoCat_map_obj_comp T hb)
    (hoCat_map_obj_comp T hc) _ _ (h.braiding_eq ((hoCat.map (A.map φ)).obj T))
  simp only [tensorIsoAt, hoGammaCompIso, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, eqToIso.hom,
    eqToIso.inv, Iso.app_hom, Category.assoc, eqToHom_trans, tensorHom_comp_tensorHom_assoc] at e ⊢
  rw [← e]
  exact congrArg ((β_ _ _).hom ≫ ·)
    (tensor_app_of_eq h.tensorIso (hoCat_map_obj_comp T hφ) _ _ _ _ _ _)

/-- The unit of the tensor product is the image of an object over labels along a map through no
labels. -/
def unitIsoAt {z₀ : m ⟶ (0 : ℕ)} {z : m ⟶ (1 : ℕ)} (hz : z₀ ≫ SegalGamma.unitHom (1 : ℕ) = z) :
    𝟙_ (hoCat (A.obj (1 : ℕ))) ≅ (hoCat.map (A.map z)).obj T :=
  h.unitIso.app ((hoCat.map (A.map z₀)).obj T) ≪≫ eqToIso (hoCat_map_obj_comp T hz).symm

/-- The unit beside an object, at equal objects over no labels and over two labels. -/
private theorem unit_tensor_app_of_eq {Z Z' : hoCat (A.obj (0 : ℕ))} (hZ : Z = Z')
    {S S' : hoCat (A.obj (2 : ℕ))} (hS : S = S') {b c : hoCat (A.obj (1 : ℕ))}
    (p : (hoCat.map (A.map (SegalGamma.unitHom (1 : ℕ)))).obj Z =
      (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).obj S)
    (p' : (hoCat.map (A.map (SegalGamma.unitHom (1 : ℕ)))).obj Z' =
      (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).obj S')
    (q : b = (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).obj S)
    (q' : b = (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).obj S')
    (r : (hoCat.map (A.map (SegalGamma.ofFun ![1, 1]))).obj S = c)
    (r' : (hoCat.map (A.map (SegalGamma.ofFun ![1, 1]))).obj S' = c) :
    ((h.unitIso.hom.app Z ≫ eqToHom p) ⊗ₘ eqToHom q) ≫ h.tensorIso.hom.app S ≫ eqToHom r =
      ((h.unitIso.hom.app Z' ≫ eqToHom p') ⊗ₘ eqToHom q') ≫ h.tensorIso.hom.app S' ≫
        eqToHom r' := by
  subst hZ hS
  rfl

/-- The comparison with an empty first factor is the left unitor. -/
theorem leftUnitor_tensorIsoAt {z₀ : m ⟶ (0 : ℕ)} {φ : m ⟶ (2 : ℕ)} {z c : m ⟶ (1 : ℕ)}
    (hz : z₀ ≫ SegalGamma.unitHom (1 : ℕ) = z) (hφ : c ≫ SegalGamma.ofFun ![2] = φ)
    (h₀ : c ≫ SegalGamma.ofFun (m' := 0) ![0] = z₀) (ha : φ ≫ SegalGamma.segalMorphism 2 0 = z)
    (hb : φ ≫ SegalGamma.segalMorphism 2 1 = c) (hc : φ ≫ SegalGamma.ofFun ![1, 1] = c) :
    (unitIsoAt h T hz).hom ▷ (hoCat.map (A.map c)).obj T ≫
        (tensorIsoAt A h.tensorIso φ ha hb hc T).hom =
      (λ_ ((hoCat.map (A.map c)).obj T)).hom := by
  rw [h.leftUnitor_eq]
  simp only [tensorIsoAt, hoGammaCompIso, hoGammaIdIso, unitIsoAt, Iso.trans_hom, Iso.symm_hom,
    tensorIso_hom, eqToIso.hom, eqToIso.inv, Iso.app_hom, Category.assoc, eqToHom_trans,
    ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]
  exact unit_tensor_app_of_eq h (hoCat_map_obj_comp T h₀) (hoCat_map_obj_comp T hφ) _ _ _ _ _ _

/-- The comparison with an empty second factor is the right unitor. -/
theorem rightUnitor_tensorIsoAt {z₀ : m ⟶ (0 : ℕ)} {φ φ' : m ⟶ (2 : ℕ)} {z c : m ⟶ (1 : ℕ)}
    (hz : z₀ ≫ SegalGamma.unitHom (1 : ℕ) = z) (hφ : c ≫ SegalGamma.ofFun ![2] = φ)
    (hφ' : φ' ≫ SegalGamma.ofFun ![2, 1] = φ) (h₀ : c ≫ SegalGamma.ofFun (m' := 0) ![0] = z₀)
    (ha : φ ≫ SegalGamma.segalMorphism 2 0 = z) (hb : φ ≫ SegalGamma.segalMorphism 2 1 = c)
    (hc : φ ≫ SegalGamma.ofFun ![1, 1] = c) (ha' : φ' ≫ SegalGamma.segalMorphism 2 0 = c)
    (hb' : φ' ≫ SegalGamma.segalMorphism 2 1 = z) (hc' : φ' ≫ SegalGamma.ofFun ![1, 1] = c) :
    (hoCat.map (A.map c)).obj T ◁ (unitIsoAt h T hz).hom ≫
        (tensorIsoAt A h.tensorIso φ' ha' hb' hc' T).hom =
      (ρ_ ((hoCat.map (A.map c)).obj T)).hom := by
  rw [← braiding_tensorIsoAt h T ha' hb' hc' hφ' ha hb hc,
    BraidedCategory.braiding_naturality_right_assoc, leftUnitor_tensorIsoAt h T hz hφ h₀,
    braiding_leftUnitor]

end Published2.Links.SerreTwist
