import Canon.Lemmas.FurtherTheory.DefectMap.OrbifoldTransport
import Canon.Lemmas.FurtherTheory.PointDefects.Extend
import Canon.Lemmas.FurtherTheory.PointDefects.Extension

/-!
# Orbifold data and the labels of points

Two theories that agree on bordisms without points have the same orbifold data, and these have the
same orbifold theories, when the labels of the points have the same states.

* `FurtherTheory.SameStates e x₁ x₂`: the labels `x₁` and `x₂` have the same states.
* `FurtherTheory.SameLabels.isOrbifoldTheory`: the orbifold data and their orbifold theories.
-/

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.StratifiedComplex
  FurtherTheory.PointDefects
open Functor.LaxMonoidal

noncomputable section

universe u w

namespace FurtherTheory

variable {n : ℕ} {D D₁ D₂ : DefectTQFT.DefectData.{u} (n + 1)} {h₁ : DefectMap D D₁}
  {h₂ : DefectMap D D₂} {k : Type w} [Field k] {Z₁ : DefectObj D₁ ⥤ ModuleCat.{w} k} [Z₁.Braided]
  {Z₂ : DefectObj D₂ ⥤ ModuleCat.{w} k} [Z₂.Braided]

/-- The labels `x₁` and `x₂` of points have the same spheres and the same states. -/
structure SameStates (e : h₁.functor ⋙ Z₁ ≅ h₂.functor ⋙ Z₂) (x₁ : D₁.Label 0) (x₂ : D₂.Label 0) :
    Prop where
  exists_sphere : ∃ (S : PointSphere D) (s : ℤˣ),
    Class.mk (h₁.obj S.1).complex = D₁.adjacency 0 x₁ s ∧
      Class.mk (h₂.obj S.1).complex = D₂.adjacency 0 x₂ s
  state_eq : ∀ (s : ℤˣ) (S : DefectObj D) (B₁ : DefectBordism (DefectObj.empty D₁) (h₁.obj S))
    (B₂ : DefectBordism (DefectObj.empty D₂) (h₂.obj S)), IsPointBall B₁ x₁ s →
      IsPointBall B₂ x₂ s → (e.hom.app S).hom (stateOf Z₁ B₁) = stateOf Z₂ B₂

theorem SameStates.symm {e : h₁.functor ⋙ Z₁ ≅ h₂.functor ⋙ Z₂} {x₁ : D₁.Label 0} {x₂ : D₂.Label 0}
    (h : SameStates e x₁ x₂) : SameStates e.symm x₂ x₁ := by
  obtain ⟨S, s, hS₁, hS₂⟩ := h.exists_sphere
  refine ⟨⟨S, s, hS₂, hS₁⟩, fun s S B₂ B₁ hB₂ hB₁ => ?_⟩
  exact (congrArg (e.inv.app S).hom (h.state_eq s S B₁ B₂ hB₁ hB₂)).symm.trans
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (e.hom_inv_id_app S)) _)

/-- Labels with the same spheres have them around positive points. -/
theorem SameStates.exists_positive_sphere {e : h₁.functor ⋙ Z₁ ≅ h₂.functor ⋙ Z₂}
    {x₁ : D₁.Label 0} {x₂ : D₂.Label 0} (h : SameStates e x₁ x₂) :
    ∃ S : PointSphere D, Class.mk (S.1.complex.mapLabel h₁.label) = D₁.adjacency 0 x₁ 1 ∧
      Class.mk (S.1.complex.mapLabel h₂.label) = D₂.adjacency 0 x₂ 1 := by
  obtain ⟨S, s, hS₁, hS₂⟩ := h.exists_sphere
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact ⟨S, hS₁, hS₂⟩
  · have key {D' : DefectTQFT.DefectData.{u} (n + 1)} {h : DefectMap D D'} {x : D'.Label 0}
        (hS : Class.mk (h.obj S.1).complex = D'.adjacency 0 x (-1)) :
        Class.mk (S.1.complex.reverse.mapLabel h.label) = D'.adjacency 0 x 1 := by
      obtain ⟨R, hR⟩ := (D'.adjacency 0 x 1).exists_rep
      exact (congrArg Class.mk (mapLabel_reverse h.label _)).trans ((congrArg Class.reverse
        (hS.trans ((D'.adjacency_neg 0 x).trans (congrArg Class.reverse hR.symm)))).trans
          ((congrArg Class.mk (reverse_reverse_eq R)).trans hR))
    exact ⟨⟨⟨S.1.complex.reverse, fun v hv => (S.1.isModelled v hv).reverse Nat.one_pos⟩,
      S.2.reverse⟩, key hS₁, key hS₂⟩

/-- A ball around a point with its boundary written differently. -/
theorem exists_isPointBall_objIso {D : DefectTQFT.DefectData.{u} (n + 1)} {A A' : DefectObj D}
    (hA : A'.complex = A.complex) {B : DefectBordism (DefectObj.empty D) A} {x : D.Label 0} {s : ℤˣ}
    (hB : IsPointBall B x s) : ∃ B' : DefectBordism (DefectObj.empty D) A', IsPointBall B' x s ∧
      B.toHom ≫ (DefectMap.objIso hA).hom = B'.toHom := by
  obtain ⟨K, hK⟩ := A
  obtain ⟨K', hK'⟩ := A'
  obtain rfl : K' = K := hA
  exact ⟨B, hB, (congrArg (B.toHom ≫ ·) (DefectMap.objIso_self_hom _)).trans (Category.comp_id _)⟩

/-- A map of defect data takes balls around points to balls around points. -/
theorem isPointBall_bordism {D D' : DefectTQFT.DefectData.{u} (n + 1)} (h : DefectMap D D')
    {A : DefectObj D} {B : DefectBordism (DefectObj.empty D) A} {x : D.Label 0} {s : ℤˣ}
    (hB : IsPointBall B x s) : IsPointBall (S := h.obj A) (h.bordism B) (h.label 0 x) s := by
  obtain ⟨a, hc, hx, hs, hS⟩ := hB
  refine ⟨a, ⟨?_, fun t ht => ?_, fun t ht hta => ?_⟩, ?_, hs, fun t ht hat => ?_⟩
  · exact (faces_mapLabel h.label _).superset hc.apex
  · exact (faces_mapLabel h.label _).superset
      (hc.insert_mem t ((faces_mapLabel h.label _).subset ht))
  · exact congrArg (Option.map _) (hc.label_insert t ((faces_mapLabel h.label _).subset ht) hta)
  · exact Option.map_eq_some_iff.2 ⟨_, hx, rfl⟩
  · obtain ⟨r, hr, hrt⟩ := hS t ((faces_mapLabel h.label _).subset ht) hat
    exact ⟨r, (faces_mapLabel h.label _).superset hr, hrt⟩

/-- The state of a bordism after a map of defect data. -/
theorem ε_comp_map {D D' : DefectTQFT.DefectData.{u} (n + 1)} (h : DefectMap D D')
    (Z : DefectObj D' ⥤ ModuleCat.{w} k) [Z.LaxMonoidal] {A : DefectObj D}
    (B : DefectBordism (DefectObj.empty D) A) :
    ε (h.functor ⋙ Z) ≫ (h.functor ⋙ Z).map B.toHom = ε Z ≫ Z.map (h.bordism B).toHom := by
  have hid : ε h.functor = 𝟙 (𝟙_ (DefectObj D')) := DefectMap.objIso_self_hom rfl
  refine (congrArg (· ≫ _) ((Functor.LaxMonoidal.comp_ε _ _).trans
    ((congrArg (ε Z ≫ ·) ((congrArg Z.map hid).trans (Z.map_id _))).trans (Category.comp_id _))))

/-- The states of the balls around added points, after the extension of a map of defect data. -/
theorem exists_state_extendPoints [IsEmpty (D.Label 0)] {P : Type u} {σ : P → PointSphere D}
    {q : P → D₁.Label 0} (hq : ∀ x, Class.mk ((σ x).1.complex.mapLabel h₁.label) =
      D₁.adjacency 0 (q x) 1) (j : PointBall (addPoints σ)) :
    ∃ B : DefectBordism (DefectObj.empty D₁) (h₁.obj j.sphere), IsPointBall B (q j.label) j.sign ∧
      (ε ((extendPoints h₁ q hq).functor ⋙ Z₁) ≫
          ((extendPoints h₁ q hq).functor ⋙ Z₁).map j.state) ≫
        Z₁.map ((extendPointsIso h₁ q hq).hom.app j.sphere) = ε Z₁ ≫ Z₁.map B.toHom := by
  obtain ⟨B, hB, hBj⟩ := exists_isPointBall_objIso (A := (extendPoints h₁ q hq).obj
      ((addPoints σ).obj j.sphere)) (A' := h₁.obj j.sphere)
    (DefectMap.mapLabel_comp (addPoints σ) (extendPoints h₁ q hq) h₁
      (extendLabel_toPointedLabel h₁ q) j.sphere.complex)
    (isPointBall_bordism (extendPoints h₁ q hq) j.isPointBall)
  refine ⟨B, hB, (congrArg (· ≫ _) (ε_comp_map (extendPoints h₁ q hq) Z₁ j.ball)).trans
    ((Category.assoc _ _ _).trans (congrArg (ε Z₁ ≫ ·) ?_))⟩
  exact (Z₁.map_comp _ _).symm.trans (congrArg Z₁.map hBj)

section Iso

variable [IsEmpty (D.Label 0)] {P : Type u} {σ : P → PointSphere D} {q₁ : P → D₁.Label 0}
  {q₂ : P → D₂.Label 0} (e : h₁.functor ⋙ Z₁ ≅ h₂.functor ⋙ Z₂) [NatTrans.IsMonoidal e.hom]
  (hq₁ : ∀ x, Class.mk ((σ x).1.complex.mapLabel h₁.label) = D₁.adjacency 0 (q₁ x) 1)
  (hq₂ : ∀ x, Class.mk ((σ x).1.complex.mapLabel h₂.label) = D₂.adjacency 0 (q₂ x) 1)

/-- Theories that agree on bordisms without points are isomorphic on the bordisms with points of
labels with the same states. -/
theorem exists_iso_extendPoints (he : ∀ x, SameStates e (q₁ x) (q₂ x)) :
    ∃ i : (extendPoints h₁ q₁ hq₁).functor ⋙ Z₁ ≅ (extendPoints h₂ q₂ hq₂).functor ⋙ Z₂,
      NatTrans.IsMonoidal i.hom := by
  let i₁ := extendPointsIso h₁ q₁ hq₁
  let i₂ := extendPointsIso h₂ q₂ hq₂
  let e' : (addPoints σ).functor ⋙ (extendPoints h₁ q₁ hq₁).functor ⋙ Z₁ ≅
      (addPoints σ).functor ⋙ (extendPoints h₂ q₂ hq₂).functor ⋙ Z₂ :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i₁ Z₁ ≪≫ e ≪≫
      (Functor.isoWhiskerRight i₂ Z₂).symm ≪≫ Functor.associator _ _ _
  have : NatTrans.IsMonoidal e'.hom := by
    dsimp [e']
    infer_instance
  have hst (j : PointBall (addPoints σ)) :
      (ε ((extendPoints h₁ q₁ hq₁).functor ⋙ Z₁) ≫
        ((extendPoints h₁ q₁ hq₁).functor ⋙ Z₁).map j.state) ≫ e'.hom.app j.sphere =
      ε ((extendPoints h₂ q₂ hq₂).functor ⋙ Z₂) ≫
        ((extendPoints h₂ q₂ hq₂).functor ⋙ Z₂).map j.state := by
    obtain ⟨B₁, hB₁, h₁'⟩ := exists_state_extendPoints (Z₁ := Z₁) hq₁ j
    obtain ⟨B₂, hB₂, h₂'⟩ := exists_state_extendPoints (Z₁ := Z₂) hq₂ j
    have h : (ε Z₁ ≫ Z₁.map B₁.toHom) ≫ e.hom.app j.sphere = ε Z₂ ≫ Z₂.map B₂.toHom :=
      ModuleCat.hom_ext (LinearMap.ext_ring ((he j.label).state_eq _ _ B₁ B₂ hB₁ hB₂))
    rw [← h₁', ← h₂', Category.assoc] at h
    refine (cancel_mono (Z₂.map (i₂.hom.app j.sphere))).1 (.trans ?_ h)
    have hi : Z₂.map (i₂.inv.app j.sphere) ≫ Z₂.map (i₂.hom.app j.sphere) = 𝟙 _ := by
      rw [← Z₂.map_comp, Iso.inv_hom_id_app, Z₂.map_id]
    simp only [e', Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.associator_inv_app,
      Functor.associator_hom_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
      Functor.isoWhiskerRight_inv, Category.assoc, Category.id_comp, hi, Category.comp_id]
    rfl
  obtain ⟨i, hi, -⟩ := exists_iso_of_addsPoints (h := addPoints σ) e' hst
  exact ⟨i, hi⟩

end Iso

/-- The labels `L₁` and `L₂` of orbifold data agree: those of strata of positive dimension come from
the data without points, and those of points have the same states. -/
structure SameLabels (e : h₁.functor ⋙ Z₁ ≅ h₂.functor ⋙ Z₂) (L₁ : OrbifoldLabels D₁)
    (L₂ : OrbifoldLabels D₂) : Prop where
  exists_label : ∀ j, ∃ x : D.Label j.succ, h₁.label _ x = L₁.label j ∧ h₂.label _ x = L₂.label j
  pos : SameStates e L₁.pos L₂.pos
  neg : SameStates e L₁.neg L₂.neg

theorem SameLabels.symm {e : h₁.functor ⋙ Z₁ ≅ h₂.functor ⋙ Z₂} {L₁ : OrbifoldLabels D₁}
    {L₂ : OrbifoldLabels D₂} (H : SameLabels e L₁ L₂) : SameLabels e.symm L₂ L₁ :=
  ⟨fun j => (H.exists_label j).imp fun _ => And.symm, H.pos.symm, H.neg.symm⟩

section Orbifold

variable [IsEmpty (D.Label 0)] {e : h₁.functor ⋙ Z₁ ≅ h₂.functor ⋙ Z₂} [NatTrans.IsMonoidal e.hom]
  {L₁ : OrbifoldLabels D₁} {L₂ : OrbifoldLabels D₂}

/-- Labels that agree come from common data, on which the theories are isomorphic. -/
theorem SameLabels.exists_common (H : SameLabels e L₁ L₂)
    (hinj : ∀ i, Function.Injective (h₁.label i)) (hne : L₁.pos ≠ L₁.neg) :
    ∃ (D' : DefectTQFT.DefectData.{u} (n + 1)) (g₁ : DefectMap D' D₁) (g₂ : DefectMap D' D₂)
      (L : OrbifoldLabels D') (i : g₁.functor ⋙ Z₁ ≅ g₂.functor ⋙ Z₂), NatTrans.IsMonoidal i.hom ∧
        (∀ i, Function.Injective (g₁.label i)) ∧ g₁.labels L = L₁ ∧ g₂.labels L = L₂ := by
  choose x hx₁ hx₂ using H.exists_label
  obtain ⟨S, hS₁, hS₂⟩ := H.pos.exists_positive_sphere
  obtain ⟨S', hS₁', hS₂'⟩ := H.neg.exists_positive_sphere
  let σ : ULift.{u} Bool → PointSphere D := fun b => if b.down then S else S'
  let q₁ : ULift.{u} Bool → D₁.Label 0 := fun b => if b.down then L₁.pos else L₁.neg
  let q₂ : ULift.{u} Bool → D₂.Label 0 := fun b => if b.down then L₂.pos else L₂.neg
  have hq₁ : ∀ b, Class.mk ((σ b).1.complex.mapLabel h₁.label) = D₁.adjacency 0 (q₁ b) 1 := by
    rintro ⟨_ | _⟩ <;> assumption
  have hq₂ : ∀ b, Class.mk ((σ b).1.complex.mapLabel h₂.label) = D₂.adjacency 0 (q₂ b) 1 := by
    rintro ⟨_ | _⟩ <;> assumption
  obtain ⟨i, hi⟩ := exists_iso_extendPoints e hq₁ hq₂ (by
    rintro ⟨_ | _⟩
    exacts [H.neg, H.pos])
  refine ⟨withPoints σ, extendPoints h₁ q₁ hq₁, extendPoints h₂ q₂ hq₂,
    .mk x ⟨true⟩ ⟨false⟩, i, hi, fun j => ?_, ?_, ?_⟩
  · induction j using Fin.cases with
    | zero =>
      rintro ⟨_ | _⟩ ⟨_ | _⟩ h
      exacts [rfl, absurd h hne.symm, absurd h hne, rfl]
    | succ j => exact hinj j.succ
  · exact Prod.ext (funext hx₁) rfl
  · exact Prod.ext (funext hx₂) rfl

/-- Orbifold data of theories that agree on bordisms without points, with labels that agree, have
the same orbifold theories. -/
theorem SameLabels.isOrbifoldTheory (H : SameLabels e L₁ L₂)
    (hinj : ∀ i, Function.Injective (h₁.label i)) (hne : L₁.pos ≠ L₁.neg) {A₁ : OrbifoldDatum Z₁}
    (hA₁ : A₁.toOrbifoldLabels = L₁) :
    ∃ A₂ : OrbifoldDatum Z₂, A₂.toOrbifoldLabels = L₂ ∧ ∀ T : BordismB.TQFT n (ModuleCat.{w} k),
      IsOrbifoldTheory A₁ T → IsOrbifoldTheory A₂ T := by
  obtain ⟨D', g₁, g₂, L, i, _, hg₁, hL₁, rfl⟩ := H.exists_common hinj hne
  obtain ⟨B₁, rfl⟩ := DefectMap.Comparison.exists_datum_of_labels hg₁ (.refl g₁ L Z₁)
    (hA₁.trans hL₁.symm)
  obtain ⟨B₂, hB⟩ := DefectMap.exists_datum_of_iso i B₁
  obtain ⟨A₂, hA₂⟩ := DefectMap.Comparison.exists_datum B₂ (.refl g₂ _ Z₂)
  exact ⟨A₂, hA₂.trans (congrArg _ hB), fun T hT => DefectMap.Comparison.isOrbifoldTheory B₂
    (.refl g₂ _ Z₂) hA₂ ((DefectMap.isOrbifoldTheory_iff_of_iso i hB).2
      (DefectMap.Comparison.isOrbifoldTheory_of_labels hg₁ B₁ (.refl g₁ _ Z₁)
        (hA₁.trans hL₁.symm) hT))⟩

end Orbifold

end FurtherTheory
