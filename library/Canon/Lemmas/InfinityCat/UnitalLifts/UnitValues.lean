import Canon.InfinityCat.AlgebraUnit
import Canon.Lemmas.InfinityCat.SegalConservative
import Canon.Lemmas.InfinityCat.UnitalLifts.Invertible
import Canon.Lemmas.InfinityCat.UnitalLifts.Section

/-!
# Algebras whose unit is coCartesian relative to a set with unital lifts

An algebra whose unit is equivalent to an operation without inputs between objects of `P` that is
coCartesian relative to `P` takes values in `P`, and its unit is coCartesian relative to `P`.

## Main results

* `InfinityCat.HasUnitalLifts.values_of_unit_equiv`: both facts.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)
open InfinityCat.MapEdge (component)

namespace InfinityCat

namespace HasUnitalLifts

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {P : Set (C _⦋0⦌)}

/-- An algebra with unit equivalent to an operation between objects of `P` that is coCartesian
relative to `P` takes values in `P` and has a unit coCartesian relative to `P`. -/
theorem values_of_unit_equiv [Quasicategory C] (h : HasUnitalLifts q P)
    (η : (fullSubcomplex C P : SSet.{u}) _⦋1⦌) (hη : IsCoCartesianEdge (restrictTo q P) η)
    (F : NFin.{u} ⟶ C) (hF : IsOperadMap (𝟙 NFin.{u}) q F)
    (H : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (h₀ : ι₀ ≫ H = SSet.yonedaEquiv.symm η.1)
    (h₁ : ι₁ ≫ H = unitArrow ≫ F)
    (hinv : ∀ x : (Δ[1] : SSet.{u}) _⦋0⦌,
      C.IsInvertibleEdge (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const x) (𝟙 Δ[1]) ≫ H))) :
    (∀ z, F.app _ z ∈ P) ∧
      ∀ hmem : F.app _ (NFin.fold.{u} 0).edge ∈ (fullSubcomplex C P).obj _,
        IsCoCartesianEdge (restrictTo q P)
          (⟨_, hmem⟩ : (fullSubcomplex C P : SSet.{u}) _⦋1⦌) := by
  let v₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let v₁ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  let a : Edge v₀ v₁ :=
    Edge.mk (SSet.yonedaEquiv (𝟙 _)) (by ext i; fin_cases i; rfl) (by ext i; fin_cases i; rfl)
  have hP₀ : (SSet.yonedaEquiv.symm η.1).app _ v₀ ∈ P :=
    (yonedaEquiv_symm_app_zero η.1).symm ▸
      (vertex_mem_fullSubcomplex_iff _).1 ((fullSubcomplex C P : SSet.{u}).δ 1 η).2
  have hP₁ : (SSet.yonedaEquiv.symm η.1).app _ v₁ ∈ P :=
    (yonedaEquiv_symm_app_one η.1).symm ▸
      (vertex_mem_fullSubcomplex_iff _).1 ((fullSubcomplex C P : SSet.{u}).δ 0 η).2
  have hG : ∀ x, (SSet.yonedaEquiv.symm η.1).app _ x ∈ P → (unitArrow ≫ F).app _ x ∈ P :=
    fun x hx => by
      have c := component H h₀ h₁ x
      have e := h.mem_of_isInvertibleEdge (component H h₀ h₁ x).edge (hinv x)
      rw [(component H h₀ h₁ x).src_eq, (component H h₀ h₁ x).tgt_eq] at e
      exact e hx
  have hone : F.app _ (NFin.pt 1) ∈ P := hG v₁ hP₁
  have hvals : ∀ z, F.app _ z ∈ P := fun z => by
    obtain ⟨⟨n⟩, rfl⟩ := nerveEquiv.symm.surjective z
    refine h.mem_of_projections n _
      (ConcreteCategory.congr_hom (NatTrans.congr_app hF.1 _) _) fun i => ?_
    refine ⟨F.app _ (NFin.rho n i).edge, ?_,
      ConcreteCategory.congr_hom (NatTrans.congr_app hF.1 _) _,
      (hF.2 _ ⟨NFin.isInertEdge_rho n i, isCoCartesianEdge_id _⟩).2, ?_⟩
    · exact ((NFin.rho n i).map F).src_eq
    · exact ((NFin.rho n i).map F).tgt_eq.symm ▸ hone
  refine ⟨hvals, fun hmem => ?_⟩
  -- the square of the equivalence
  have hsq := homMk_component_square H h₀ h₁ a
  let l := component H h₀ h₁ v₀
  let r := component H h₀ h₁ v₁
  obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq (E := C)
    (HomotopyCategory.homMk (a.map (SSet.yonedaEquiv.symm η.1)).toTruncated ≫
      HomotopyCategory.homMk r.toTruncated)
  obtain ⟨s₁⟩ := (TwoCells.nonempty_compStruct_iff _ r d).2 hd.symm
  obtain ⟨s₂⟩ := (TwoCells.nonempty_compStruct_iff l (a.map (unitArrow ≫ F)) d).2
    (hsq.trans hd.symm)
  have hq := innerFibration_of_quasicategory_nerve (D := FinPtd) (restrictTo q P)
  have mem : ∀ {x y : C _⦋0⦌} (e : Edge x y), x ∈ P → y ∈ P →
      e.edge ∈ (fullSubcomplex C P).obj (op ⦋1⦌) := fun e hx hy =>
    mem_fullSubcomplex_of_edge e hx hy
  let A₀ : (fullSubcomplex C P : SSet.{u}) _⦋0⦌ := ⟨_, (vertex_mem_fullSubcomplex_iff _).2 hP₀⟩
  let A₁ : (fullSubcomplex C P : SSet.{u}) _⦋0⦌ := ⟨_, (vertex_mem_fullSubcomplex_iff _).2 hP₁⟩
  let B₀ : (fullSubcomplex C P : SSet.{u}) _⦋0⦌ :=
    ⟨_, (vertex_mem_fullSubcomplex_iff _).2 (hG v₀ hP₀)⟩
  let B₁ : (fullSubcomplex C P : SSet.{u}) _⦋0⦌ :=
    ⟨_, (vertex_mem_fullSubcomplex_iff _).2 (hG v₁ hP₁)⟩
  let η' : Edge A₀ A₁ := Edge.mk ⟨_, mem (a.map (SSet.yonedaEquiv.symm η.1)) hP₀ hP₁⟩
    (Subtype.ext (a.map (SSet.yonedaEquiv.symm η.1)).src_eq)
    (Subtype.ext (a.map (SSet.yonedaEquiv.symm η.1)).tgt_eq)
  let u' : Edge B₀ B₁ := Edge.mk ⟨_, mem (a.map (unitArrow ≫ F)) (hG v₀ hP₀) (hG v₁ hP₁)⟩
    (Subtype.ext (a.map (unitArrow ≫ F)).src_eq) (Subtype.ext (a.map (unitArrow ≫ F)).tgt_eq)
  let l' : Edge A₀ B₀ := Edge.mk ⟨_, mem l hP₀ (hG v₀ hP₀)⟩
    (Subtype.ext l.src_eq) (Subtype.ext l.tgt_eq)
  let r' : Edge A₁ B₁ := Edge.mk ⟨_, mem r hP₁ (hG v₁ hP₁)⟩
    (Subtype.ext r.src_eq) (Subtype.ext r.tgt_eq)
  let d' : Edge A₀ B₁ := Edge.mk ⟨_, mem d hP₀ (hG v₁ hP₁)⟩
    (Subtype.ext d.src_eq) (Subtype.ext d.tgt_eq)
  obtain ⟨t₁⟩ : Nonempty (Edge.CompStruct η' r' d') := nonempty_compStruct_fullSubcomplex s₁
  obtain ⟨t₂⟩ : Nonempty (Edge.CompStruct l' u' d') := nonempty_compStruct_fullSubcomplex s₂
  have hη' : IsCoCartesianEdge (restrictTo q P) η'.edge :=
    (congrArg (IsCoCartesianEdge _) (Subtype.ext (yonedaEquiv_symm_app_id η.1))).mpr hη
  have hd' : IsCoCartesianEdge (restrictTo q P) d'.edge :=
    (congrArg (IsCoCartesianEdge _) t₁.d₁).mp (IsCoCartesianEdge.long_of_triangle hq t₁.simplex
      ((congrArg (IsCoCartesianEdge _) t₁.d₂).mpr hη')
      ((congrArg (IsCoCartesianEdge _) t₁.d₀).mpr
        (isCoCartesianEdge_restrictTo_of_isInvertibleEdge r' (hinv v₁))))
  have hu := (congrArg (IsCoCartesianEdge _) t₂.d₀).mp (IsCoCartesianEdge.of_triangle hq t₂.simplex
    ((congrArg (IsCoCartesianEdge _) t₂.d₂).mpr
      (isCoCartesianEdge_restrictTo_of_isInvertibleEdge l' (hinv v₀)))
    ((congrArg (IsCoCartesianEdge _) t₂.d₁).mpr hd'))
  refine (congrArg (IsCoCartesianEdge _) (Subtype.ext ?_)).mp hu
  exact congrArg (fun z => F.app _ z) (yonedaEquiv_symm_app_id (NFin.fold.{u} 0).edge)

end HasUnitalLifts

end InfinityCat
