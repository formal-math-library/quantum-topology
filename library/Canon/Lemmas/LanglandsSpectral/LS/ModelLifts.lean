import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdges
import Canon.Lemmas.DerivedGeometry.EtaleLift.PathClasses
import Canon.Lemmas.DerivedGeometry.MappingPrestack.TranslationModels
import Canon.Lemmas.InfinityCat.LeftFibrationComposite
import Canon.Lemmas.InfinityCat.LeftFibrationWeakPushout

/-!
# Edges over given edges and lifts to resolutions

In a left fibration a class with the image of the class of an edge is that of an edge over it,
and two edges over edges of one class differ by an edge over an identity. Lifts to a resolution
of the ends of a path of maps have one class.

## Main results

* `LanglandsSpectral.exists_edge_of_imageClass`, `LanglandsSpectral.exists_edge_over_identity`;
* `LanglandsSpectral.classOfHom_eq_of_path_over`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry CommDGAlgCat
open SSet (hoObj edgeClass)
open SSet.Truncated.HomotopyCategory (homMk_id)

noncomputable section

namespace LanglandsSpectral

section Fibrations

variable {X B : SSet.{u}} {p : X ⟶ B}

/-- Equality of classes depends only on the simplices of the edges. -/
theorem edgeClass_eq_of_edge_eq {x y x' y' : B _⦋0⦌} (hx : x = x') (hy : y = y')
    (a b : Edge x y) (a' b' : Edge x' y') (ha : a.edge = a'.edge) (hb : b.edge = b'.edge)
    (h : edgeClass a = edgeClass b) : edgeClass a' = edgeClass b' := by
  subst hx hy
  obtain rfl := Edge.ext ha
  obtain rfl := Edge.ext hb
  exact h

variable [Quasicategory X] [Quasicategory B]

/-- A class with the image of the class of an edge is that of an edge over it. -/
theorem exists_edge_of_imageClass (hp : leftFibrations p) {x y : X _⦋0⦌}
    (a : hoObj x ⟶ hoObj y) (b : Edge (p.app _ x) (p.app _ y))
    (h : imageClass p a = edgeClass b) :
    ∃ g : Edge x y, p.app _ g.edge = b.edge ∧ edgeClass g = a := by
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq a
  have hid : edgeClass ((Edge.id y).map p) = 𝟙 _ := by
    rw [Edge.map_id]
    exact homMk_id _
  obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff (e.map p) ((Edge.id y).map p) b).2
    (((congrArg (_ ≫ ·) hid).trans (Category.comp_id _)).trans h)
  obtain ⟨g, hg, ⟨s⟩⟩ := hp.exists_composite e (Edge.id y) c
  exact ⟨g, hg, (((congrArg (_ ≫ ·) (homMk_id _)).trans (Category.comp_id _)).symm.trans
    ((TwoCells.nonempty_compStruct_iff e (Edge.id y) g).1 ⟨s⟩)).symm⟩

/-- Edges out of a vertex over edges of one class differ by an edge over an identity. -/
theorem exists_edge_over_identity (hp : leftFibrations p) {x y y' : X _⦋0⦌} {u v : B _⦋0⦌}
    (g : Edge x y) (g' : Edge x y') (b b' : Edge u v) (hg : p.app _ g.edge = b.edge)
    (hg' : p.app _ g'.edge = b'.edge) (h : edgeClass b = edgeClass b') :
    ∃ ε : Edge y y', p.app _ ε.edge = B.σ 0 v ∧ edgeClass g ≫ edgeClass ε = edgeClass g' := by
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff b (Edge.id v) b').2
    (((congrArg (_ ≫ ·) (homMk_id _)).trans (Category.comp_id _)).trans h)
  obtain ⟨τ, h₂, h₁, hτ⟩ := hp.exists_triangle g.edge g'.edge t.simplex
    (g.src_eq.trans g'.src_eq.symm) (t.d₂.trans hg.symm) (t.d₁.trans hg'.symm)
  exact ⟨Edge.mk (X.δ 0 τ)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
      ((congrArg (X.δ 0) h₂).trans g.tgt_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
      ((congrArg (X.δ 0) h₁).trans g'.tgt_eq)),
    (δ_naturality_apply p 0 τ).trans ((congrArg (B.δ 0) hτ).trans t.d₀),
    (TwoCells.nonempty_compStruct_iff g _ g').1 ⟨Edge.CompStruct.mk τ h₂ rfl h₁⟩⟩

/-- Edges that differ by an edge over an identity lie over edges of one class. -/
theorem edgeClass_eq_of_comp_over_identity {x y y' : X _⦋0⦌} {u v : B _⦋0⦌}
    (g : Edge x y) (g' : Edge x y') (ε : Edge y y') (b b' : Edge u v)
    (hg : p.app _ g.edge = b.edge) (hg' : p.app _ g'.edge = b'.edge)
    (hε : p.app _ ε.edge = B.σ 0 v) (h : edgeClass g ≫ edgeClass ε = edgeClass g') :
    edgeClass b = edgeClass b' := by
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff g ε g').2 h
  have hs := (TwoCells.nonempty_compStruct_iff b (Edge.id v) b').1 ⟨Edge.CompStruct.mk
    (p.app _ s.simplex) ((δ_naturality_apply p 2 s.simplex).symm.trans
      ((congrArg (p.app _) s.d₂).trans hg))
    ((δ_naturality_apply p 0 s.simplex).symm.trans ((congrArg (p.app _) s.d₀).trans hε))
    ((δ_naturality_apply p 1 s.simplex).symm.trans ((congrArg (p.app _) s.d₁).trans hg'))⟩
  exact ((congrArg (_ ≫ ·) (homMk_id _)).trans (Category.comp_id _)).symm.trans hs

end Fibrations

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X Z : (semifreeAlgebras k).Obj}

/-- Lifts to a resolution of the ends of a path have one class. -/
theorem classOfHom_eq_of_path_over {A : CommDGAlgCat.{u} k} {q : Z.1 ⟶ A}
    (hsurj : Function.Surjective q.hom.toAlgHom)
    (hker : ∀ a, q.hom.toAlgHom a = 0 → Z.1.obj.d a = 0 →
      ∃ c, q.hom.toAlgHom c = 0 ∧ Z.1.obj.d c = a)
    {F₀ F₁ : X.1 ⟶ Z.1} (H : X.1 ⟶ PathForms.obj A)
    (h₀ : H ≫ PathForms.eval A 0 = F₀ ≫ q) (h₁ : H ≫ PathForms.eval A 1 = F₁ ≫ q) :
    classOfHom (homOfMap (X := X) (Y := Z) F₀) = classOfHom (homOfMap (X := X) (Y := Z) F₁) := by
  let ends : Fin 2 → (X.1 ⟶ (tensorForms Z.1).obj (op ⦋0⦌)) :=
    ![F₁ ≫ constants Z.1 (op ⦋0⦌), F₀ ≫ constants Z.1 (op ⦋0⦌)]
  have hq : ∀ F : X.1 ⟶ Z.1, (F ≫ constants Z.1 (op ⦋0⦌)) ≫ (tensorFormsHom q).app _ =
      (F ≫ q) ≫ constants A (op ⦋0⦌) := fun F =>
    (Category.assoc _ _ _).trans ((congrArg (F ≫ ·) (constants_tensorFormsHom q _)).trans
      (Category.assoc _ _ _).symm)
  obtain ⟨l, -, hl⟩ := exists_sphere_lift q hsurj hker X.2 (n := 0) H ends
    (fun _ _ _ => trivial) (fun j => by
      match j with
      | 0 => exact (hq F₁).trans ((comp_map_δ_eq_iff 0 H (F₁ ≫ q)).2 h₁).symm
      | 1 => exact (hq F₀).trans ((comp_map_δ_eq_iff 1 H (F₀ ≫ q)).2 h₀).symm)
  exact classOfHom_eq_of_path l ((comp_map_δ_eq_iff 1 l F₀).1 (hl 1))
    ((comp_map_δ_eq_iff 0 l F₁).1 (hl 0))

/-- Maps of one class go to edges of animated algebras of one class. -/
theorem edgeClass_algebraEdge_eq {f g : X.1 ⟶ Z.1}
    (h : classOfHom (homOfMap (X := X) (Y := Z) f) = classOfHom (homOfMap (X := X) (Y := Z) g)) :
    edgeClass ((algebraEdge (R := X) (S := Z) f).map (toAnimated k)) =
      edgeClass ((algebraEdge (R := X) (S := Z) g).map (toAnimated k)) :=
  congrArg (hoToAnimated k).map h

/-- Edges of animated algebras of one class come from maps joined by a path. -/
theorem exists_path_of_edgeClass_eq (hT : IsEquivalence (toAnimated k)) {f g : X.1 ⟶ Z.1}
    (h : edgeClass ((algebraEdge (R := X) (S := Z) f).map (toAnimated k)) =
      edgeClass ((algebraEdge (R := X) (S := Z) g).map (toAnimated k))) :
    ∃ H : X.1 ⟶ PathForms.obj Z.1,
      H ≫ PathForms.eval Z.1 0 = f ∧ H ≫ PathForms.eval Z.1 1 = g := by
  have : (hoToAnimated k).IsEquivalence := isEquivalence_hoFunctor_map hT
  exact exists_path_of_classOfHom_eq ((hoToAnimated k).map_injective h)

/-- An edge between animated algebras of semifree algebras has the class of the edge of a map. -/
theorem exists_map_of_edge (hT : IsEquivalence (toAnimated k))
    (b : Edge ((toAnimated k).app _ (algebraVertex X)) ((toAnimated k).app _ (algebraVertex Z))) :
    ∃ f : X.1 ⟶ Z.1,
      edgeClass ((algebraEdge (R := X) (S := Z) f).map (toAnimated k)) = edgeClass b := by
  have : (hoToAnimated k).IsEquivalence := isEquivalence_hoFunctor_map hT
  have := quasicategory_dgAlgebra k
  obtain ⟨a, ha⟩ := (hoToAnimated k).map_surjective
    (X := Truncated.HomotopyCategory.mk (V := (truncation 2).obj (DGAlgebra k)) (algebraVertex X))
    (Y := Truncated.HomotopyCategory.mk (V := (truncation 2).obj (DGAlgebra k)) (algebraVertex Z))
    (Truncated.HomotopyCategory.homMk
      (V := (truncation 2).obj (animatedAlgebras k : SSet.{u + 1})) b.toTruncated)
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq a
  obtain ⟨f, hf⟩ := exists_algebraEdge_eq e
  have hfe : algebraEdge (R := X) (S := Z) f = e := Edge.ext hf
  exact ⟨f, ((congrArg (hoToAnimated k).map
    ((congrArg (fun e' : Edge _ _ => edgeClass e') hfe).trans he))).trans ha⟩

end LanglandsSpectral

end
