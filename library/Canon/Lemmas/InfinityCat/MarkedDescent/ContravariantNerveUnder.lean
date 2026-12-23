import Canon.Lemmas.InfinityCat.MarkedDescent.ContravariantNerve
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Contravariant relative nerves over the categories under the objects

For a diagram `P` on `I` and an object `a`, the contravariant relative nerve of `P` over the
category under `a` retracts to the value `P a` by restricting along the structure maps, and the
value is a deformation retract, since the identity of `a` is initial under `a`.

## Main definitions and results

* `InfinityCat.relativeContravariantNerve.underDiagram P a`, with its cone `underCone P a` to
  `P a`, its forgetful map `underForget P a` and its functoriality `underRestrict`.
* `InfinityCat.relativeContravariantNerve.exists_homotopy_underCone`: the deformation.
* `InfinityCat.relativeContravariantNerve.underForget_injective`, `exists_underSimplex`: a simplex
  under `a` is a simplex and a map from `a` to its first object.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.relativeContravariantNerve

variable {I : Type u} [SmallCategory I] (P : Iᵒᵖ ⥤ SSet.{u})

/-- The diagram on the category under an object. -/
abbrev underDiagram (a : I) : (Under a)ᵒᵖ ⥤ SSet.{u} :=
  (Under.forget a).op ⋙ P

/-- The restrictions along the structure maps, as a cone to the value at the object. -/
def underCone (a : I) : underDiagram P a ⟶ (Functor.const (Under a)ᵒᵖ).obj (P.obj (op a)) where
  app s := P.map s.unop.hom.op
  naturality s t f := by
    change P.map f.unop.right.op ≫ P.map t.unop.hom.op = P.map s.unop.hom.op ≫ 𝟙 _
    rw [Category.comp_id, ← P.map_comp, ← op_comp, Under.w]

/-- The forgetful map to the relative nerve over the index category. -/
noncomputable abbrev underForget (a : I) :
    relativeContravariantNerve (underDiagram P a) ⟶ relativeContravariantNerve P :=
  map (Under.forget a) (𝟙 _)

variable {P} in
/-- A map of objects restricts the relative nerves under them. -/
noncomputable abbrev underRestrict {a c : I} (f : a ⟶ c) :
    relativeContravariantNerve (underDiagram P c) ⟶
      relativeContravariantNerve (underDiagram P a) :=
  map (Under.map f) { app := fun _ => 𝟙 _ }

theorem underRestrict_forget {a c : I} (f : a ⟶ c) :
    underRestrict (P := P) f ≫ underForget P a = underForget P c :=
  rfl

/-- Restricting a relative nerve restricts its retraction to the value. -/
theorem underRestrict_desc {a c : I} (f : a ⟶ c) :
    underRestrict (P := P) f ≫ desc (underCone P a) = desc (underCone P c) ≫ P.map f.op := by
  rw [map_desc _ _ (underCone P a)
    (underCone P c ≫ (Functor.const _).map (P.map f.op)) fun s => ?_]
  · rfl
  · change 𝟙 _ ≫ P.map (f ≫ s.unop.hom).op = P.map s.unop.hom.op ≫ P.map f.op
    rw [Category.id_comp, op_comp, P.map_comp]

/-- The value is a section of the retraction. -/
theorem inclusion_desc_underCone (a : I) :
    inclusion (underDiagram P a) (Under.mk (𝟙 a)) ≫ desc (underCone P a) = 𝟙 _ :=
  (inclusion_desc (underCone P a) _).trans (P.map_id (op a))

/-- **The value is a deformation retract of the relative nerve under the object.** -/
theorem exists_homotopy_underCone (a : I) :
    ∃ H : relativeContravariantNerve (underDiagram P a) ⊗ Δ[1] ⟶
        relativeContravariantNerve (underDiagram P a),
      ι₀ ≫ H = desc (underCone P a) ≫ inclusion (underDiagram P a) (Under.mk (𝟙 a)) ∧
        ι₁ ≫ H = 𝟙 _ := by
  let η : (Functor.const (Under a)).obj (Under.mk (𝟙 a)) ⟶ 𝟭 (Under a) :=
    { app := fun s => Under.homMk s.hom (Category.id_comp _)
      naturality := fun s t f => Under.UnderMorphism.ext (by
        change 𝟙 a ≫ t.hom = s.hom ≫ f.right
        rw [Category.id_comp, Under.w]) }
  let α : underDiagram P a ⟶
      ((Functor.const (Under a)).obj (Under.mk (𝟙 a))).op ⋙ underDiagram P a :=
    { app := fun s => P.map s.unop.hom.op
      naturality := fun s t f => by
        change P.map f.unop.right.op ≫ P.map t.unop.hom.op = P.map s.unop.hom.op ≫ P.map (𝟙 _)
        rw [P.map_id, Category.comp_id, ← P.map_comp, ← op_comp, Under.w] }
  obtain ⟨H, h₀, h₁, -⟩ := exists_homotopy η α (𝟙 (underDiagram P a))
    (fun s => Category.id_comp _) (underCone P a) (underCone P a) (fun s => Category.id_comp _)
  refine ⟨H, h₀.trans ?_, h₁.trans (map_id _)⟩
  exact (map_const (underCone P a) (Under.mk (𝟙 a)) (𝟙 (P.obj (op a))) α
    fun s => (Category.comp_id _).symm).trans rfl

/-- A simplex under `a` is determined by its image and its first structure map. -/
theorem underForget_injective {a : I} {n : SimplexCategoryᵒᵖ}
    {s t : ContravariantNerveSimplex (underDiagram P a) n.unop}
    (h : (underForget P a).app n s = (underForget P a).app n t)
    (h₀ : (s.chain.obj 0).hom ≍ (t.chain.obj 0).hom) : s = t := by
  obtain ⟨c, f, hf⟩ := s
  obtain ⟨c', f', hf'⟩ := t
  have hc : c ⋙ Under.forget a = c' ⋙ Under.forget a :=
    congrArg (fun z : ContravariantNerveSimplex P n.unop => z.chain) h
  have key : ∀ {p q : I} (e : p = q) (g : a ⟶ p) (g' : a ⟶ q), g ≍ g' → g ≫ eqToHom e = g' := by
    rintro p _ rfl g g' hg
    rw [eqToHom_refl, Category.comp_id]
    exact eq_of_heq hg
  have ho : ∀ i, c.obj i = c'.obj i := fun i => by
    refine StructuredArrow.obj_ext _ _ (Functor.congr_obj hc i) ?_
    have hm := Functor.congr_hom hc (homOfLE (Fin.zero_le i))
    change (c.obj i).hom ≫ eqToHom (Functor.congr_obj hc i) = (c'.obj i).hom
    rw [← Under.w (c.map (homOfLE (Fin.zero_le i))),
      ← Under.w (c'.map (homOfLE (Fin.zero_le i))),
      ← key (Functor.congr_obj hc 0) (c.obj 0).hom (c'.obj 0).hom h₀]
    have key' : ∀ {p q p' q' : I} (v : a ⟶ p) (g : p ⟶ q) (g' : p' ⟶ q') (ep : p = p')
        (eq' : q = q'), g = eqToHom ep ≫ g' ≫ eqToHom eq'.symm →
        (v ≫ g) ≫ eqToHom eq' = (v ≫ eqToHom ep) ≫ g' := by
      rintro p q _ _ v g g' rfl rfl hg
      simp [hg]
    exact key' _ _ _ _ _ hm
  obtain rfl : c = c' := by
    refine CategoryTheory.Functor.ext ho fun i j g => ?_
    ext
    have := Functor.congr_hom hc g
    simpa using this
  exact ContravariantNerveSimplex.ext rfl (ContravariantNerveSimplex.ext_iff.1 h).2

/-- A simplex and a map to its first object give a simplex under the source of the map. -/
theorem exists_underSimplex {a : I} {n : SimplexCategoryᵒᵖ}
    (σ : ContravariantNerveSimplex P n.unop) (v : a ⟶ σ.chain.obj 0) :
    ∃ s : ContravariantNerveSimplex (underDiagram P a) n.unop,
      (underForget P a).app n s = σ ∧ (s.chain.obj 0).hom ≍ v := by
  obtain ⟨c, f, hf⟩ := σ
  refine ⟨
    { chain :=
        { obj := fun i => Under.mk (v ≫ c.map (homOfLE (Fin.zero_le i)))
          map := fun {i j} g => Under.homMk (c.map g) ((Category.assoc _ _ _).trans
            (congrArg (v ≫ ·) ((c.map_comp (homOfLE (Fin.zero_le i)) g).symm.trans
              (congrArg c.map (Subsingleton.elim _ _)))))
          map_id := fun i => Under.UnderMorphism.ext (c.map_id i)
          map_comp := fun g g' => Under.UnderMorphism.ext (c.map_comp g g') },
      family := f, compat := hf }, rfl, heq_of_eq ?_⟩
  exact (congrArg (v ≫ ·) (c.map_id 0)).trans (Category.comp_id v)

end InfinityCat.relativeContravariantNerve
