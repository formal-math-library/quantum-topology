import Canon.Lemmas.HigherFusion.Condensation.ShapeNerve
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
# The walking retract classifies 1-condensations in categories

A map of the presentation of the walking 1-condensation into the nerve of a category with
discrete levels is determined by its triangle, and a map between such nerves is the nerve of a
functor. So restriction along `toWalkingRetract` identifies the functors out of the walking
retract with the maps out of the presentation.

## Main results

* `HigherFusion.eq_of_generatorValue_loopTriangle_eq`
* `HigherFusion.exists_eq_map_nerveMap`
* `HigherFusion.bijective_classes_toWalkingRetract`
-/

universe u

open CategoryTheory Limits Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion

variable {C : Type u} [Category.{u} C]

/-- Two maps of the presentation into a nerve with the same value on the triangle are equal. -/
theorem eq_of_generatorValue_loopTriangle_eq
    {φ φ' : condensationPresentation.{u} 1 ⟶ discreteSpace.obj (nerve C)}
    (h : generatorValue (pushout.inl _ _ ≫ pushout.inl _ _ ≫ φ) =
      generatorValue (pushout.inl _ _ ≫ pushout.inl _ _ ≫ φ')) : φ = φ' := by
  have ht : pushout.inl _ _ ≫ φ = pushout.inl _ _ ≫ φ' := by
    refine pushout.hom_ext (representable_hom_ext h) ?_
    have e₀ := (firstVertex_inl_loopTriangle.{u} 0).1
    change loopTriangleY 0 ≫ _ = loopTriangleY 0 ≫ _
    rw [← e₀]
    exact (Category.assoc _ _ _).trans
      ((congrArg (representableMap _ ≫ ·) (representable_hom_ext h)).trans
        (Category.assoc _ _ _).symm)
  refine pushout.hom_ext ht ?_
  let r : suspension.obj (condensationPresentationData.{u} 0).1 ⟶ discreteSpace.obj (nerve C) :=
    pushout.inr _ _ ≫ φ
  let r' : suspension.obj (condensationPresentationData.{u} 0).1 ⟶ discreteSpace.obj (nerve C) :=
    pushout.inr _ _ ≫ φ'
  change r = r'
  let P := (condensationPresentationData.{u} 0).1
  let x := (condensationPresentationData.{u} 0).2.1
  let y := (condensationPresentationData.{u} 0).2.2
  have hc : suspendedPair x y ≫ r = suspendedPair x y ≫ r' := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ) pushout.condition.symm).trans ?_)
    refine Eq.trans ?_ (((congrArg (· ≫ φ') pushout.condition.symm).symm).trans
        (Category.assoc _ _ _))
    exact (Category.assoc _ _ _).trans ((congrArg (loopTrianglePair 0 ≫ ·) ht).trans
      (Category.assoc _ _ _).symm)
  have hp : (r.app (op (firstIndex 0 ⦋1⦌))).app (op ⦋0⦌) (suspendedPoint (generatorValue x)) =
      (r'.app _).app (op ⦋0⦌) (suspendedPoint (generatorValue x)) := by
    have h₁ := congrArg (fun f => generatorValue (pushout.inl _ _ ≫ f)) hc
    simp only [suspendedPair, pushout.inl_desc_assoc] at h₁
    have e : ∀ s : suspension.obj P ⟶ discreteSpace.obj (nerve C),
        generatorValue (suspendedArrow x ≫ s) =
          (s.app _).app (op ⦋0⦌) (suspendedPoint (generatorValue x)) := fun s =>
      congrArg ((s.app _).app (op ⦋0⦌)) (generatorValue_desc _)
    rw [e, e] at h₁
    exact h₁
  have all : ∀ p : P.Obj, (r.app (op (firstIndex 0 ⦋1⦌))).app (op ⦋0⦌) (suspendedPoint p) =
      (r'.app _).app (op ⦋0⦌) (suspendedPoint p) := by
    intro p
    have hπ : SSet.π₀.mk (suspendedPoint p) = SSet.π₀.mk (suspendedPoint (generatorValue x)) := by
      have hx : SSet.π₀.mk p = SSet.π₀.mk (generatorValue x) := by
        have key : ∀ q : (Δ[1] : SSet.{u}) _⦋0⦌, SSet.π₀.mk q =
            SSet.π₀.mk (SSet.stdSimplex.obj₀Equiv.symm 0) := by
          intro q
          obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective q
          fin_cases i
          · rfl
          · exact (SSet.π₀.sound (X := (Δ[1] : SSet.{u}))
              (x₀ := SSet.stdSimplex.obj₀Equiv.symm 0) (x₁ := SSet.stdSimplex.obj₀Equiv.symm 1)
              (SSet.Edge.mk (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
              (SSet.stdSimplex.obj₀Equiv.injective rfl)
              (SSet.stdSimplex.obj₀Equiv.injective rfl))).symm
        exact (key p).trans (key _).symm
      have h' := congrArg (SSet.mapπ₀ ((suspensionEdge P).app (op (zeroIndex 0)))) hx
      erw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h'
      exact h'
    have e := congrArg (discreteHomEquiv (r.app (op (firstIndex 0 ⦋1⦌)))) hπ
    have e' := congrArg (discreteHomEquiv (r'.app (op (firstIndex 0 ⦋1⦌)))) hπ
    erw [discreteHomEquiv_mk, discreteHomEquiv_mk] at e e'
    exact e.trans (hp.trans e'.symm)
  ext1
  funext K
  refine discrete_hom_ext fun s => ?_
  obtain ⟨⟨⟨c⟩, z⟩, hs⟩ := (s : SuspensionSimplex P K.unop (op ⦋0⦌))
  let p₀ : P.Obj := generatorValue x
  let p : P.Obj := z.elim p₀ fun a => (P.map (eqToHom (Subsingleton.elim (α := (Fin 0 →
    SimplexCategory)ᵒᵖ) _ _))).app (op ⦋0⦌) a
  let f : K.unop ⟶ firstIndex 0 ⦋1⦌ := fun i => Fin.cases
    (motive := fun i => K.unop i ⟶ firstIndex 0 ⦋1⦌ i) c (fun j => j.elim0) i
  have hf : ((suspension.obj P).map f.op).app (op ⦋0⦌) (suspendedPoint p) = ⟨⟨⟨c⟩, z⟩, hs⟩ := by
    refine SuspensionSimplex.ext (Category.comp_id c) ?_
    change (if IsConstantMap (c ≫ 𝟙 _) then none else _) = z
    by_cases hc : IsConstantMap (c ≫ 𝟙 _)
    · rw [if_pos hc]
      exact (hs.2 (by rwa [Category.comp_id] at hc)).symm
    · rw [if_neg hc]
      cases z with
      | none => exact absurd (hs.1 rfl) (by rwa [Category.comp_id] at hc)
      | some a =>
        refine congrArg some ?_
        change (P.map _).app (op ⦋0⦌) ((P.map _).app (op ⦋0⦌) a) = a
        rw [← NatTrans.comp_app_apply]
        refine (congrArg (fun m => m.app (op ⦋0⦌) a) (((P.map_comp _ _).symm.trans
          (congrArg P.map ?_)).trans (P.map_id _))).trans rfl
        exact Quiver.Hom.unop_inj (funext fun i => i.elim0)
  rw [← hf]
  refine (congrArg (fun t => t.app (op ⦋0⦌) (suspendedPoint p)) (r.naturality f.op)).trans ?_
  refine Eq.trans ?_ (congrArg (fun t => t.app (op ⦋0⦌) (suspendedPoint p))
      (r'.naturality f.op)).symm
  exact congrArg (((discreteSpace.obj (nerve C)).map f.op).app (op ⦋0⦌)) (all p)

/-- A map between nerves with discrete levels is the nerve of a functor. -/
theorem exists_eq_map_nerveMap {D : Type u} [Category.{u} D]
    (α : discreteSpace.obj (nerve D) ⟶ discreteSpace.obj (nerve C)) :
    ∃ F : D ⥤ C, discreteSpace.map (nerveMap F) = α := by
  let m : nerve D ⟶ nerve C :=
    { app := fun j => ↾fun s => (α.app (op fun _ => j.unop)).app (op ⦋0⦌) s
      naturality := fun j j' θ => by
        ext s
        have h := α.naturality
          (show (fun _ : Fin 1 => j'.unop) ⟶ (fun _ => j.unop) from fun _ => θ.unop).op
        exact congrArg (fun t => t.app (op ⦋0⦌) s) h }
  refine ⟨(nerveFunctor.fullyfaithful.preimage (X := Cat.of D) (Y := Cat.of C) m).toFunctor, ?_⟩
  have hm : nerveMap (nerveFunctor.fullyfaithful.preimage (X := Cat.of D) (Y := Cat.of C)
      m).toFunctor
      = m := nerveFunctor.fullyfaithful.map_preimage (X := Cat.of D) (Y := Cat.of C) m
  refine (congrArg discreteSpace.map hm).trans ?_
  ext1
  funext k
  obtain ⟨k⟩ := k
  obtain ⟨j, rfl⟩ : ∃ j, k = fun _ : Fin 1 => j :=
    ⟨k 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
  exact discrete_hom_ext fun s => rfl

/-- Among nerves of categories the walking retract is freely generated by a 1-condensation:
functors out of it are the maps out of the presentation. -/
theorem bijective_classes_toWalkingRetract (C : Type u) [Category.{u} C] :
    Function.Bijective (SSet.mapπ₀
      (coherentNat.precomp toWalkingRetract.{u} (discreteSpace.obj (nerve C)))) := by
  let V := (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ nerve C
  have value : ∀ F : WalkingRetract.{u} ⥤ C,
      generatorValue (pushout.inl _ _ ≫ pushout.inl _ _ ≫
        (toWalkingRetract ≫ discreteSpace.map (nerveMap F))) =
      (nerveMap F).app (op ⦋2⦌) retractChain := fun F => by
    simp only [toWalkingRetract]
    erw [pushout.inl_desc_assoc, pushout.inl_desc_assoc]
    exact congrArg ((nerveMap F).app (op ⦋2⦌)) (generatorValue_desc _)
  refine ⟨fun q q' h => ?_, fun q => ?_⟩
  · obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective q
    obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective q'
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
    obtain ⟨α, rfl⟩ := exists_natTrans_eq_of_discrete (V := V) a
    obtain ⟨β, rfl⟩ := exists_natTrans_eq_of_discrete (V := V) b
    obtain ⟨F, rfl⟩ := exists_eq_map_nerveMap α
    obtain ⟨G, rfl⟩ := exists_eq_map_nerveMap β
    erw [coherentNat.precomp_ofNatTrans, coherentNat.precomp_ofNatTrans] at h
    have h' := congrArg (fun f => generatorValue (pushout.inl _ _ ≫ pushout.inl _ _ ≫ f))
      (natTrans_eq_of_π₀_mk_eq (V := V) h)
    replace h' := (value F).symm.trans (h'.trans (value G))
    let uF : ComposableArrows C 2 := (nerveMap F).app (op ⦋2⦌) retractChain
    let uG : ComposableArrows C 2 := (nerveMap G).app (op ⦋2⦌) retractChain
    have hu : uF = uG := h'
    have hi : HEq (F.map WalkingRetract.incl) (G.map WalkingRetract.incl) :=
      congr_arg_heq (fun s : ComposableArrows C 2 => s.map' 0 1) hu
    have hp : HEq (F.map WalkingRetract.proj) (G.map WalkingRetract.proj) :=
      congr_arg_heq (fun s : ComposableArrows C 2 => s.map' 1 2) hu
    have hobj : ∀ a, F.obj a = G.obj a := by
      rintro ⟨⟩
      · exact congrArg (fun s : ComposableArrows C 2 => s.obj 1) hu
      · exact congrArg (fun s : ComposableArrows C 2 => s.obj 0) hu
    suffices F = G by rw [this]
    refine CategoryTheory.Functor.hext hobj fun a b k => ?_
    change WalkingRetract.Hom a b at k
    cases k
    · exact (heq_of_eq (F.map_id _)).trans ((congr_arg_heq (fun X => 𝟙 X) (hobj _)).trans
        (heq_of_eq (G.map_id _).symm))
    · exact CategoryTheory.Functor.map_comp_heq (f := WalkingRetract.proj)
        (g := WalkingRetract.incl) (hobj _) (hobj _) (hobj _) hp hi
    · exact hp
    · exact hi
    · exact (heq_of_eq (F.map_id _)).trans ((congr_arg_heq (fun X => 𝟙 X) (hobj _)).trans
        (heq_of_eq (G.map_id _).symm))
  · obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective q
    obtain ⟨φ, rfl⟩ := exists_natTrans_eq_of_discrete (V := V) a
    obtain ⟨F, hF⟩ : ∃ F : WalkingRetract.{u} ⥤ C, (nerveMap F).app (op ⦋2⦌) retractChain =
        generatorValue (pushout.inl _ _ ≫ pushout.inl _ _ ≫ φ) := by
      let u : ComposableArrows C 2 := generatorValue (pushout.inl _ _ ≫ pushout.inl _ _ ≫ φ)
      have hh := hom_loopTriangle_eq φ
      have h₀₂ : u.obj 2 = u.obj 0 := congrArg (fun s : ComposableArrows C 1 => s.obj 1) hh
      have w : u.map' 0 1 ≫ u.map' 1 2 ≫ eqToHom h₀₂ = 𝟙 _ := by
        have h := Functor.congr_hom hh (homOfLE (by decide : (0 : Fin 2) ≤ 1))
        have h' : u.map' 0 2 = eqToHom h₀₂.symm := by
          refine h.trans ?_
          change eqToHom _ ≫ u.map (homOfLE (le_refl (0 : Fin 3))) ≫ eqToHom _ = _
          rw [Subsingleton.elim (homOfLE (le_refl (0 : Fin 3))) (𝟙 _), u.map_id, Category.id_comp]
          exact eqToHom_trans _ _
        rw [← Category.assoc, ← u.map'_comp 0 1 2, h', eqToHom_trans, eqToHom_refl]
      refine ⟨WalkingRetract.desc (u.map' 1 2 ≫ eqToHom h₀₂) (u.map' 0 1) w, ?_⟩
      change (retractChain ⋙ WalkingRetract.desc (u.map' 1 2 ≫ eqToHom h₀₂) (u.map' 0 1) w :
        ComposableArrows C 2) = u
      refine ComposableArrows.ext₂ rfl rfl h₀₂.symm ?_ ?_
      · change u.map' 0 1 = _
        exact ((Category.id_comp _).trans (Category.comp_id _)).symm
      · change u.map' 1 2 ≫ eqToHom h₀₂ = _
        exact (Category.id_comp _).symm
    refine ⟨SSet.π₀.mk (coherentNat.ofNatTrans (discreteSpace.map (nerveMap F))), ?_⟩
    rw [SSet.mapπ₀_mk]
    erw [coherentNat.precomp_ofNatTrans]
    exact congrArg (fun m => SSet.π₀.mk (coherentNat.ofNatTrans m))
      (eq_of_generatorValue_loopTriangle_eq ((value F).trans hF))

end HigherFusion
