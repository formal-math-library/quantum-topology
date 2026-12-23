import Canon.Lemmas.CategoryTheory.Monoidal.EvaluationComparison
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.Operators.DualisableCompact
import Canon.Lemmas.InfinityCat.Operators.EvaluationIdentifications
import Canon.Lemmas.InfinityCat.Rigid.ExtendedEvaluation

/-!
# The evaluation of an internal Hom

When tensoring with an object `x` has a right adjoint `G`, its counit is a morphism of diagrams
`x ⊗ G ⟶ 𝟙`, and the adjunct of `x ⊗ 1 ≅ x` is an element `1 ⟶ G x` that this morphism carries,
tensored with `x`, to an invertible morphism.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry*, Chapter 1, Lemma 9.1.5.

## Main results

* `InfinityCat.Operators.exists_evaluation_of_adjunction`: the evaluation and the element.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

namespace Operators

open SymmetricMonoidalInfinityCategory CategoryTheory.Functor.LaxMonoidal

section

variable {W D : Type*} [Category W] [Category D]

/-- Two images between identifications compose to an isomorphism when their sources do. -/
theorem isIso_comp_of_sandwich (F : W ⥤ D) {p q r : W} {f : p ⟶ q} {g : q ⟶ r}
    (hfg : IsIso (f ≫ g)) {x y z w v : D} {a : x ⟶ y} {b : y ⟶ z} {c : z ⟶ w} {d : w ⟶ v}
    (ha : ∃ h h', a = eqToHom h ≫ F.map f ≫ eqToHom h') (hb : ∃ h, b = eqToHom h)
    (hc : ∃ h, c = eqToHom h) (hd : ∃ h h', d = eqToHom h ≫ F.map g ≫ eqToHom h') :
    IsIso (a ≫ b ≫ c ≫ d) := by
  obtain ⟨ha₀, ha₁, rfl⟩ := ha
  obtain ⟨hb₀, rfl⟩ := hb
  obtain ⟨hc₀, rfl⟩ := hc
  obtain ⟨hd₀, hd₁, rfl⟩ := hd
  subst ha₀ ha₁ hb₀ hc₀ hd₁
  have : IsIso (F.map f ≫ F.map g) := by
    rw [← F.map_comp]
    infer_instance
  simpa using this

variable [MonoidalCategory W] [MonoidalCategory D] (Q : W ⥤ W) [Q.Monoidal]
  (Ex Eg Eu : W ⥤ D) [Ex.Monoidal] [Eg.Monoidal] [Eu.Monoidal]

/-- A morphism `Q (X ⊗ O) ⟶ O` gives a morphism `X ⊗ Q O ⟶ O`, and transporting the unit to the
value of `Q O` gives an element that it carries to an isomorphism, if it does so after the
transport. -/
theorem exists_evaluation_of_transport (η : Q ⋙ Ex ≅ Eg) [NatTrans.IsMonoidal η.hom]
    (θ : Eu ⟶ Eg) [NatTrans.IsMonoidal θ] {X O Y L : W} (qx : X ≅ Q.obj X) (qy : Y ≅ Q.obj O)
    (i : X ⊗ O ≅ L) (w : Q.obj L ⟶ O) (j : 𝟙_ D ≅ Eu.obj O) [IsIso (θ.app X)]
    (h : IsIso (θ.app L ≫ η.inv.app L ≫ Ex.map w)) :
    ∃ (v : X ⊗ Y ⟶ O) (e : 𝟙_ D ⟶ Ex.obj Y), IsIso (Ex.obj X ◁ e ≫ μ Ex X Y ≫ Ex.map v) := by
  refine ⟨(qx.hom ⊗ₘ qy.hom) ≫ μ Q X O ≫ Q.map i.hom ≫ w,
    j.hom ≫ θ.app O ≫ η.inv.app O ≫ Ex.map qy.inv, ?_⟩
  have hη : μ (Q ⋙ Ex) X O ≫ η.hom.app (X ⊗ O) = (η.hom.app X ⊗ₘ η.hom.app O) ≫ μ Eg X O :=
    NatTrans.IsMonoidal.tensor X O
  let κ : Eg.obj X ≅ Ex.obj X := (Ex.mapIso qx ≪≫ η.app X).symm
  have hQ : Ex.map (Q.map i.hom) = η.hom.app (X ⊗ O) ≫ Eg.map i.hom ≫ η.inv.app L := by
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv (η.app L)).2 (η.hom.naturality i.hom)
  have hμ : μ Ex (Q.obj X) (Q.obj O) ≫ Ex.map (μ Q X O) = μ (Q ⋙ Ex) X O := rfl
  have key : Ex.obj X ◁ (j.hom ≫ θ.app O ≫ η.inv.app O ≫ Ex.map qy.inv) ≫ μ Ex X Y ≫
      Ex.map ((qx.hom ⊗ₘ qy.hom) ≫ μ Q X O ≫ Q.map i.hom ≫ w) =
      Ex.obj X ◁ (j.hom ≫ θ.app O) ≫ κ.inv ▷ Eg.obj O ≫ μ Eg X O ≫ Eg.map i.hom ≫
        η.inv.app L ≫ Ex.map w := by
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, ← μ_natural_assoc,
      whiskerLeft_comp_tensorHom_assoc, reassoc_of% hμ, hQ]
    simp only [Category.assoc, reassoc_of% hη, tensorHom_comp_tensorHom_assoc]
    simp [κ, tensorHom_def'_assoc]
  rw [key]
  exact isIso_whiskerLeft_of_transport Eu Eg θ i _ h (asIso (θ.app X) ≪≫ κ) κ rfl j

end

variable {A : SymmetricMonoidalInfinityCategory.{u}}

/-- The adjunct of a morphism, followed by the component of the counit, is the morphism. -/
theorem exists_edge_comp_counit {L G : underlyingQCat A ⟶ underlyingQCat A} (adj : Adjunction L G)
    {x y : (underlyingQCat A).obj _⦋0⦌}
    (k : Truncated.HomotopyCategory.mk (V := (truncation 2).obj (underlyingQCat A).obj)
        (L.hom.app _ y) ⟶ Truncated.HomotopyCategory.mk x) :
    ∃ f : Edge y (G.hom.app _ x),
      Truncated.HomotopyCategory.homMk (f.map L.hom).toTruncated ≫
        Truncated.HomotopyCategory.homMk
          (MapEdge.component adj.counit adj.ι₀_counit adj.ι₁_counit x).toTruncated = k := by
  have : Quasicategory (underlyingQCat A).obj := (underlyingQCat A).property
  let h := Adjunction.homotopyCategoryAdjunction adj
  obtain ⟨f, hf⟩ := TwoCells.exists_homMk_eq (E := (underlyingQCat A).obj)
    (h.homEquiv (Truncated.HomotopyCategory.mk y) (Truncated.HomotopyCategory.mk x) k)
  refine ⟨f, Eq.trans ?_ ((CategoryTheory.Adjunction.homEquiv_counit h
    (Truncated.HomotopyCategory.mk y) (Truncated.HomotopyCategory.mk x) _).symm.trans
    ((h.homEquiv (Truncated.HomotopyCategory.mk y)
      (Truncated.HomotopyCategory.mk x)).symm_apply_apply k))⟩
  refine congrArg₂ (· ≫ ·) ?_ rfl
  rw [← hf]
  exact (Truncated.mapHomotopyCategory_homMk _ _).symm

/-- **The evaluation and the element of an internal Hom.** -/
theorem exists_evaluation_of_adjunction
    {T : underlyingSSet A ⊗ underlyingSSet A ⟶ underlyingSSet A} (hT : A.IsTensorProduct T)
    (x : (underlying A.proj : SSet.{u}) _⦋0⦌) {G : underlyingQCat A ⟶ underlyingQCat A}
    (adj : Adjunction (ObjectProperty.homMk (lift (SSet.const x) (𝟙 _) ≫ T) :
      underlyingQCat A ⟶ underlyingQCat A) G) :
    ∃ (v : diagramColour (SSet.const x) ⊗ diagramColour G.hom ⟶
        diagramColour (𝟙 (underlyingSSet A)))
      (e : 𝟙_ (Colours (isOperatorCategory_homotopyIndex A)) ⟶
        (evalFunctor A x).obj (diagramColour G.hom)),
      IsIso ((evalFunctor A x).obj (diagramColour (SSet.const x)) ◁ e ≫
        μ (evalFunctor A x) _ _ ≫ (evalFunctor A x).map v) := by
  let U := underlyingSSet A
  let L : U ⟶ U := lift (SSet.const x) (𝟙 _) ≫ T
  obtain ⟨u, hu⟩ := exists_unitObject A
  obtain ⟨k⟩ := nonempty_iso_tensor_unit hT x hu
  obtain ⟨f, hf⟩ := exists_edge_comp_counit adj k.hom
  obtain ⟨i⟩ := nonempty_const_tensor_iso hT x (𝟙 U) rfl rfl
  obtain ⟨ju⟩ := nonempty_objColour_iso_unit hu
  have h₀ : ι₀ ≫ adj.counit = G.hom ≫ L := adj.ι₀_counit
  have h₁ : ι₁ ≫ adj.counit = 𝟙 U := adj.ι₁_counit
  let w : (preFunctor (C := A) (K := U) (L := U) G.hom).obj (diagramColour L) ⟶
      diagramColour (𝟙 U) :=
    eqToHom (preFunctor_obj_of_eq G.hom rfl) ≫ diagramHom adj.counit h₀ h₁
  obtain ⟨hX, hθX⟩ := evalTransport_app_const f x (X := diagramColour (SSet.const x)) rfl
  have : IsIso ((evalTransport A f).app (diagramColour (SSet.const x))) := by
    rw [hθX]
    infer_instance
  have hiso : IsIso (Truncated.HomotopyCategory.homMk (f.map L).toTruncated ≫
      Truncated.HomotopyCategory.homMk (MapEdge.component adj.counit h₀ h₁ x).toTruncated) :=
    hf ▸ k.isIso_hom
  refine exists_evaluation_of_transport (preFunctor (C := A) (K := U) (L := U) G.hom)
    (evalFunctor A (K := U) x) (evalFunctor A (K := U) (G.hom.app _ x))
    (evalFunctor A (K := U) u) (preEvalIso (C := A) (K := U) (L := U) G.hom x)
    (evalTransport A f) (eqToIso (preFunctor_obj_of_eq G.hom (SSet.comp_const _ _)).symm)
    (eqToIso (preFunctor_obj_of_eq G.hom (Category.comp_id _)).symm)
    (i ≪≫ eqToIso (congrArg diagramColour (Category.id_comp L))) w
    (ju.symm ≪≫ eqToIso (evalFunctor_obj_of_eq u (p := 𝟙 U) rfl).symm) ?_
  rw [Functor.map_comp]
  exact isIso_comp_of_sandwich (underlyingToColours A) hiso
    (evalTransport_app_of_eq f L rfl)
    (exists_eqToHom_inv (i := (preEvalIso (C := A) (K := U) (L := U) G.hom x).app _)
      (triangleIso_app _ _))
    (exists_eqToHom_map (evalFunctor A (K := U) x) ⟨preFunctor_obj_of_eq G.hom rfl, rfl⟩)
    ⟨_, _, map_eval_diagramHom adj.counit h₀ h₁ x⟩

end Operators

end InfinityCat
