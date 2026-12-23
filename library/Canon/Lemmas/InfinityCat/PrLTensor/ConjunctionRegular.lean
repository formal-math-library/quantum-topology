import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.InfinityCat.Equivalence
import Canon.InfinityCat.PrLAlgebra
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.PrLTensor.ConjunctionAlgebra
import Canon.Lemmas.InfinityTwo.HoVertex

/-!
# The category of the algebra of truth values

The category of the algebra of truth values is the nerve of the two values, so its two objects
are not isomorphic, and an equivalence out of it keeps them apart.

## Main definitions and results

* `InfinityCat.Conjunction.categoryIso`, `InfinityCat.Conjunction.object`.
* `InfinityCat.Conjunction.not_vertexIso_map_object`,
  `InfinityCat.Conjunction.not_vertexIso_false_map_true`.
-/

universe w u

open CategoryTheory SSet Simplicial Opposite

noncomputable section

namespace InfinityCat.Conjunction

/-- The category of the algebra of truth values. -/
abbrev category : SSet.{u} :=
  (CatInfty.obj ((PrLTensor.algebraDiagram algebra.{w, u}).app (op ⦋0⦌) ⟨NFin.pt 1⟩)).obj

/-- It is the first power of the nerve of the truth values. -/
theorem category_eq : category.{w, u} = piSSet fun _ : Fin 1 => nerve Truth.{u} := by
  unfold category PrLTensor.algebraDiagram algebraSection
  rw [section_algebra]
  rfl

/-- It is the nerve of the truth values. -/
def categoryIso : category.{w, u} ≅ nerve Truth.{u} :=
  eqToIso category_eq ≪≫
    { hom := piSSetProj (0 : Fin 1)
      inv := piSSetLift fun _ => 𝟙 _
      hom_inv_id := piSSet_hom_ext fun i => by
        obtain rfl : i = 0 := Subsingleton.elim _ _
        rw [Category.assoc, piSSetLift_proj, Category.comp_id, Category.id_comp]
      inv_hom_id := by rw [piSSetLift_proj] }

/-- The object of a truth value. -/
def object (b : Bool) : category.{w, u} _⦋0⦌ :=
  categoryIso.inv.app _ (nerveEquiv.symm (ULift.up b))

/-- An invertible edge in the nerve of the truth values has equal ends. -/
theorem eq_of_isInvertibleEdge {x y : (nerve Truth.{u}) _⦋0⦌} {e : Edge x y}
    (h : IsInvertibleEdge e) : x = y := by
  obtain ⟨g, -, -, -⟩ := h
  exact nerveEquiv.injective
    (le_antisymm (leOfHom (nerve.homEquiv e)) (leOfHom (nerve.homEquiv g)))

/-- Naturally equivalent maps agree after projection to the truth values. -/
theorem app_eq_of_areNaturallyEquivalent {X : SSet.{u}} {f g : X ⟶ category.{w, u}}
    (h : AreNaturallyEquivalent f g) (x : X _⦋0⦌) :
    categoryIso.hom.app _ (f.app _ x) = categoryIso.hom.app _ (g.app _ x) := by
  obtain ⟨H, rfl, rfl, hH⟩ := h
  have := eq_of_isInvertibleEdge ((hH x).map categoryIso.hom)
  exact (congrArg (fun v => categoryIso.hom.app (op ⦋0⦌) v) (δ_one_component H x)).symm.trans
    (this.trans (congrArg (fun v => categoryIso.hom.app (op ⦋0⦌) v) (δ_zero_component H x)))

/-- An equivalence out of the category of the truth values keeps true and false apart. -/
theorem not_vertexIso_map_object {Y : SSet.{u}} {F : category.{w, u} ⟶ Y} (hF : IsEquivalence F) :
    ¬ SSet.VertexIso Y (F.app _ (object true)) (F.app _ (object false)) := by
  obtain ⟨-, -, G, hG, -⟩ := hF
  intro h
  obtain ⟨e⟩ := (SSet.nonempty_hoIso_map (G ≫ categoryIso.hom) h)
  have key : ∀ b, (G ≫ categoryIso.{w, u}.hom).app _ (F.app _ (object b)) =
      nerveEquiv.symm (ULift.up b) := fun b =>
    (app_eq_of_areNaturallyEquivalent hG (object b)).symm.trans
      (Iso.inv_hom_id_app_apply categoryIso.{w, u} (op ⦋0⦌) _)
  rw [key, key] at e
  obtain ⟨i⟩ := (SSet.nonempty_hoIso_nerve_iff _ _).1 ⟨e⟩
  exact absurd (leOfHom i.hom) (show ¬ (ULift.up true : Truth.{u}) ≤ ULift.up false by decide)

/-- An equivalence of the category of the truth values with itself takes true to no copy of
false, as it preserves the order. -/
theorem not_vertexIso_false_map_true {F : category.{w, u} ⟶ category.{w, u}} (hF : IsEquivalence F) :
    ¬ SSet.VertexIso category.{w, u} (object false) (F.app _ (object true)) := by
  intro h
  let vt (b : Bool) : (nerve Truth.{u}) _⦋0⦌ := nerveEquiv.symm (ULift.up b)
  let G : nerve Truth.{u} ⟶ nerve Truth.{u} := categoryIso.inv ≫ F ≫ categoryIso.hom
  have hb : ∀ b, categoryIso.{w, u}.hom.app (op ⦋0⦌) (object b) = nerveEquiv.symm (ULift.up b) :=
    fun b => Iso.inv_hom_id_app_apply categoryIso.{w, u} (op ⦋0⦌) _
  obtain ⟨e⟩ := SSet.nonempty_hoIso_map categoryIso.{w, u}.hom h
  have hv : categoryIso.{w, u}.hom.app (op ⦋0⦌) (F.app _ (object true)) =
      nerveEquiv.symm (nerveEquiv (G.app (op ⦋0⦌) (vt true))) :=
    (Equiv.symm_apply_apply nerveEquiv _).symm
  rw [hb, hv] at e
  obtain ⟨i⟩ := (SSet.nonempty_hoIso_nerve_iff _ _).1 ⟨e⟩
  let E := (nerve.edgeMk (homOfLE (show (ULift.up false : Truth.{u}) ≤ ULift.up true from
    Bool.false_le _))).map G
  have hle : nerveEquiv (G.app (op ⦋0⦌) (vt false)) ≤
      nerveEquiv (G.app (op ⦋0⦌) (vt true)) :=
    leOfHom (nerve.homEquiv E)
  have ht : (ULift.up false : Truth.{u}) =
      nerveEquiv (G.app (op ⦋0⦌) (vt true)) :=
    le_antisymm (leOfHom i.hom) (leOfHom i.inv)
  have hf := le_antisymm (hle.trans ht.ge) (false_le _)
  have heq : F.app (op ⦋0⦌) (object true) = F.app (op ⦋0⦌) (object false) :=
    (ConcreteCategory.bijective_of_isIso (categoryIso.{w, u}.hom.app (op ⦋0⦌))).injective
      (nerveEquiv.injective (ht.symm.trans hf.symm))
  refine not_vertexIso_map_object hF ?_
  rw [heq]
  exact ⟨Iso.refl _⟩

end InfinityCat.Conjunction
