import Canon.Lemmas.FusionFieldTheory.Boundary.EvaluationEndo
import Canon.Lemmas.FusionFieldTheory.Converse.Regular
import Canon.Lemmas.FusionFieldTheory.Dualizable.PureTensors
import Canon.Lemmas.FusionFieldTheory.Labels.VectObjects
import Canon.Lemmas.Ostrik.Separable
import Canon.Lemmas.TensorCat.Dual.InternalHomExact
import Canon.Lemmas.TensorCat.Dual.ProductRigid

/-!
# Separability from the Drinfeld centre

A finite tensor category over a perfect field is separable as soon as every morphism `φ` of its
Drinfeld centre is von Neumann regular, that is, `φ ≫ ψ ≫ φ = φ` for some `ψ`. The category is not
assumed to be semisimple: some object of the centre with a projective underlying object maps onto
an object over the unit, and when this map is regular the unit object is projective.

## Main results

* `Published.Links.IsFullyDualizable.isSeparable_of_regular_center`
-/

namespace Published.Links.IsFullyDualizable

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.FinBimodCat

open TensorCat.FinTensorCat (vect)

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w

variable {k : Type w} [Field k]

/-- A right exact linear functor that commutes with the left actions, as a bimodule functor when
vector spaces act from the right. -/
noncomputable def homOfLeftLinear {A : FinTensorCat.{w, w, w + 1} k}
    {M N : FinBimodCat k A (vect k)} (F : M.carrier ⥤ N.carrier) [F.LeftLinear A.carrier]
    (hF : IsRightExactLinear k F) : M ⟶ N :=
  have h : Nonempty (F.RightLinear (vect k).carrier) := by
    obtain ⟨g, rfl⟩ := FusionFieldTheory.Dualizable.exists_hom_vect_right F hF
    exact ⟨g.rightLinear⟩
  letI := h.some
  { toFunctor := F
    isRightExactLinear := hF
    middle := fun c m d => by
      have nat : ∀ (P : FinBimodCat k A (vect k)) (p : P.carrier) {X X' : (vect k).carrier}
          (g : X ⟶ X'), (c ⊙ₗ p) ⊴ᵣ g ≫ (BimoduleCategory.middleAssocIso c p X').hom =
            (BimoduleCategory.middleAssocIso c p X).hom ≫ c ⊴ₗ (p ⊴ᵣ g) := fun P p X X' g =>
        (BimoduleCategory.actionHomRight_middleAssocIso_hom c p g)
      refine FusionFieldTheory.eq_of_naturality_vect
        (G := (MonoidalRightAction.curriedAction (vect k).carrier M.carrier).flip.obj (c ⊙ₗ m) ⋙ F)
        (G' := (MonoidalRightAction.curriedAction (vect k).carrier N.carrier).flip.obj
          (F.obj m) ⋙ (MonoidalLeftAction.curriedAction A.carrier N.carrier).obj c)
        ((M.rightAction_bilinear.2 (c ⊙ₗ m)).comp hF)
        (a := fun X => F.map (BimoduleCategory.middleAssocIso c m X).hom ≫ δₗ F c (m ⊙ᵣ X) ≫
          c ⊴ₗ δᵣ F m X)
        (b := fun X => δᵣ F (c ⊙ₗ m) X ≫ δₗ F c m ⊵ᵣ X ≫
          (BimoduleCategory.middleAssocIso c (F.obj m) X).hom) (fun {X X'} g => ?_)
        (fun {X X'} g => ?_) (FusionFieldTheory.Dualizable.middle_unit F c m) d
      · change F.map ((c ⊙ₗ m) ⊴ᵣ g) ≫ F.map _ ≫ δₗ F c (m ⊙ᵣ X') ≫ c ⊴ₗ δᵣ F m X' =
          (F.map _ ≫ δₗ F c (m ⊙ᵣ X) ≫ c ⊴ₗ δᵣ F m X) ≫ c ⊴ₗ (F.obj m ⊴ᵣ g)
        rw [← F.map_comp_assoc, nat, F.map_comp_assoc, δₗ_naturality_right_assoc,
          ← MonoidalLeftAction.actionHomRight_comp, δᵣ_naturality_right,
          MonoidalLeftAction.actionHomRight_comp]
        simp only [Category.assoc]
      · change F.map ((c ⊙ₗ m) ⊴ᵣ g) ≫ δᵣ F (c ⊙ₗ m) X' ≫ δₗ F c m ⊵ᵣ X' ≫ _ =
          (δᵣ F (c ⊙ₗ m) X ≫ δₗ F c m ⊵ᵣ X ≫ _) ≫ c ⊴ₗ (F.obj m ⊴ᵣ g)
        rw [δᵣ_naturality_right_assoc, MonoidalRightAction.action_exchange_assoc, nat]
        simp only [Category.assoc] }

/-- A morphism conjugate to an epimorphism is an epimorphism. -/
theorem epi_of_conj {V : Type*} [Category V] {a b c d a' b' : V} {f : b ⟶ c} (hf : Epi f)
    (e₁ : a ≅ b) (e₂ : c ≅ d) (e₃ : d ≅ b') (e₄ : a ≅ a') {g : a' ⟶ b'}
    (h : (e₁.hom ≫ f ≫ e₂.hom) ≫ e₃.hom = e₄.hom ≫ g) : Epi g := by
  rw [← Iso.inv_comp_eq] at h
  rw [← h]
  infer_instance

/-- A morphism is an epimorphism if its tensor product with the unit object is. -/
theorem epi_of_whiskerRight_unit {V : Type*} [Category V] [MonoidalCategory V] {x y : V}
    (f : x ⟶ y) (hf : Epi (f ▷ 𝟙_ V)) : Epi f :=
  epi_of_conj hf (ρ_ x).symm (ρ_ y) (Iso.refl _) (Iso.refl _) (by simp)

/-- The functor `n ↦ Hom(q, n) ⊙ₗ q` is right exact for a projective object `q`. -/
theorem isRightExactLinear_homAct {B N : Type (w + 1)} [Category.{w} B] [Preadditive B]
    [Linear k B] [IsFiniteAbelian k B] [MonoidalCategory B] [RigidCategory B] [Category.{w} N]
    [Preadditive N] [Linear k N] [IsFiniteAbelian k N] [MonoidalLeftAction B N]
    (hN : IsRightExactBilinear k (MonoidalLeftAction.curriedAction B N)) {q : N} [Projective q]
    (ih : ∀ n : N, InternalHom B q n) :
    IsRightExactLinear k (Ostrik.ihom ih ⋙ MonoidalLeftAction.actionRight B q) := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := B)
  subst ha
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := N)
  subst ha
  have := actionLinear_of_isRightExactBilinear hN
  have h₁ := Ostrik.ihom_additive (k := k) ih
  exact IsRightExactLinear.comp
    ⟨h₁, Ostrik.ihom_linear (k := k) ih, Ostrik.preservesFiniteColimits_ihom ih⟩ (hN.2 q)

/-- An object of the centre with projective underlying object maps onto an object over the unit. -/
theorem exists_center_epi [PerfectField k] (C : FinTensorCat.{w, w, w + 1} k) :
    ∃ (Z U : DrinfeldCenter C.carrier) (φ : Z ⟶ U),
      Projective ((DrinfeldCenter.forget C.carrier).obj Z) ∧
      Nonempty ((DrinfeldCenter.forget C.carrier).obj U ≅ 𝟙_ C.carrier) ∧
      Epi ((DrinfeldCenter.forget C.carrier).map φ) := by
  obtain ⟨E, ⟨P⟩⟩ := FinTensorCat.exists_product C C.mop
  obtain ⟨rE⟩ := E.rigid
  have := IsFiniteAbelian.enoughProjectives (k := k) (C := P.evaluation.carrier)
  have : HasFiniteColimits P.evaluation.carrier := by
    obtain ⟨a, -⟩ := IsLocallyFinite.abelian (k := k) (C := P.evaluation.carrier)
    infer_instance
  let o : P.evaluation.carrier := 𝟙_ C.carrier
  let q : P.evaluation.carrier := Projective.over o
  have hN := P.evaluation.leftAction_bilinear
  have ih : ∀ n : P.evaluation.carrier, InternalHom E.carrier q n := fun n =>
    (nonempty_internalHom_of_isFiniteAbelian (k := k) IsLocallyFinite.finite_hom hN q n).some
  have hiso : ∀ (X : E.carrier) (n : P.evaluation.carrier), IsIso (Ostrik.tau ih X n) :=
    fun X n => Ostrik.isIso_tau ih X Xᘁ n
  let _ := Ostrik.homActLeftLinear ih hiso
  let T : P.evaluation ⟶ P.evaluation := homOfLeftLinear
    (Ostrik.ihom ih ⋙ MonoidalLeftAction.actionRight E.carrier q) (isRightExactLinear_homAct hN ih)
  let ε₀ : T.toFunctor ⟶ (𝟙 P.evaluation : P.evaluation ⟶ P.evaluation).toFunctor :=
    { app := fun n => (ih n).ev
      naturality := fun _ _ f => Ostrik.ihomMap_ev ih f }
  let ε : T ⟶ 𝟙 P.evaluation := ⟨ε₀, fun X n => by
    change (Ostrik.homActIso ih hiso X n).inv ≫ X ⊴ₗ (ih n).ev = (ih (X ⊙ₗ n)).ev ≫ 𝟙 _
    rw [Category.comp_id, Iso.inv_comp_eq, Ostrik.homActIso_hom, Category.assoc, Ostrik.tau_ev,
      Iso.inv_hom_id_assoc],
    fun m v => FusionFieldTheory.Boundary.δᵣ_natTrans_vect ε₀ m v⟩
  obtain ⟨Z, ⟨eZ⟩, ⟨iZ⟩⟩ := FusionFieldTheory.Boundary.exists_iso_actCenter_centerLift P T
  obtain ⟨U, ⟨eU⟩, ⟨iU⟩⟩ :=
    FusionFieldTheory.Boundary.exists_iso_actCenter_centerLift P (𝟙 P.evaluation)
  obtain ⟨φ, hφ⟩ := FusionFieldTheory.exists_center_hom_of_evaluation P (iZ.inv ≫ ε ≫ iU.hom)
  refine ⟨Z, U, φ, ?_, ⟨eU⟩, ?_⟩
  · have h : Projective ((ih o).obj ⊙ₗ q) := Ostrik.projective_actionObj (q := q) (ih o).obj
    have h' : Projective ((FusionFieldTheory.Boundary.evalEndoFunctor P T).obj (𝟙_ C.carrier)) := h
    exact Projective.of_iso eZ.symm h'
  · have h₀ : Epi ((ih o).ev) := by
      have h₁ : (ih o).homEquiv (𝟙_ E.carrier) ((λₗ q).hom ≫ Projective.π o) ⊵ₗ q ≫ (ih o).ev =
          (λₗ q).hom ≫ Projective.π o := InternalHom.homEquiv_actionHomLeft_comp_ev _ _
      have : Epi ((ih o).homEquiv (𝟙_ E.carrier) ((λₗ q).hom ≫ Projective.π o) ⊵ₗ q ≫
        (ih o).ev) := by
        rw [h₁]
        infer_instance
      exact epi_of_epi ((ih o).homEquiv (𝟙_ E.carrier) ((λₗ q).hom ≫ Projective.π o) ⊵ₗ q) _
    let ζ : ∀ {F G : P.evaluation ⟶ P.evaluation} (i : F ≅ G) (n : P.evaluation.carrier),
        F.toFunctor.obj n ≅ G.toFunctor.obj n := fun i n =>
      ⟨i.hom.1.app n, i.inv.1.app n, congrArg (fun t => t.1.app n) i.hom_inv_id,
        congrArg (fun t => t.1.app n) i.inv_hom_id⟩
    have h₂ := hφ o
    have h₃ := epi_of_conj (V := C.carrier) (f := (ih o).ev) h₀ (ζ iZ o).symm (ζ iU o)
      (P.evaluationIso ((DrinfeldCenter.forget C.carrier).obj U, 𝟙_ C.mop.carrier) o)
      (P.evaluationIso ((DrinfeldCenter.forget C.carrier).obj Z, 𝟙_ C.mop.carrier) o) h₂
    exact epi_of_whiskerRight_unit _ (epi_of_whiskerRight_unit _ h₃)

/-- **Separability from the centre.** A finite tensor category over a perfect field is separable
if every morphism of its Drinfeld centre is von Neumann regular. -/
theorem isSeparable_of_regular_center [PerfectField k] (C : FinTensorCat.{w, w, w + 1} k)
    (h : ∀ {x y : DrinfeldCenter C.carrier} (φ : x ⟶ y), ∃ ψ : y ⟶ x, φ ≫ ψ ≫ φ = φ) :
    IsSeparable k C.carrier := by
  obtain ⟨rC⟩ := C.rigid
  obtain ⟨Z, U, φ, hZ, ⟨e⟩, hφ⟩ := exists_center_epi C
  obtain ⟨ψ, hψ⟩ := h φ
  let F := DrinfeldCenter.forget C.carrier
  have hs : F.map ψ ≫ F.map φ = 𝟙 _ := by
    rw [← cancel_epi (F.map φ), ← Functor.map_comp, ← Functor.map_comp, hψ, Category.comp_id]
  have : Projective (F.obj U) := Retract.projective
    { i := F.map ψ
      r := F.map φ
      retract := hs }
  have : Projective (𝟙_ C.carrier) := Projective.of_iso e this
  have hC : IsSemisimple C.carrier := IsFiniteAbelian.isSemisimple_of_forall_projective k _
    fun X => Projective.of_iso (ρ_ X) (Ostrik.projective_actionObj (q := 𝟙_ C.carrier) X)
  have hm : IsMultifusion k C.carrier :=
    { C.isFiniteAbelian, hC with
      rigid := C.rigid
      monoidalPreadditiveB := inferInstance
      monoidalLinear := inferInstance }
  exact hm.isSeparable_of_regular_center h

end Published.Links.IsFullyDualizable
