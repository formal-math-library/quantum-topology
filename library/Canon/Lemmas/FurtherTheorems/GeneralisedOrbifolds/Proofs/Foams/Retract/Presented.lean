/-
Closed diagrams coloured by pairs have one value.
-/
import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Retract.Words
import Canon.TensorCat.Modular

/-!
# Closed diagrams coloured by pairs have one value

A closed diagram coloured by pairs of an object and a retract of it has one value with the objects
and with the retracts, when its small coupons are the big ones between the retracts and every ribbon
with two different colours ends at a coupon whose big colour is the extended small one.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.RetractPair.exists_isPresentedBy`.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open Canon Canon.SlicedTangle DefectTQFT.RT

noncomputable section

universe v u w

namespace FurtherTheorems.GeneralisedOrbifolds.RetractPair

variable {C : Type u} [Category.{v} C]

section Sums

variable [Preadditive C] [IsIdempotentComplete C]

/-- The object of a pair is the sum of the retract and a complement. -/
theorem exists_complement (X : RetractPair C) : ∃ (Y : C) (i : Y ⟶ X.snd) (r : X.snd ⟶ Y),
    i ≫ r = 𝟙 Y ∧ X.retract.i ≫ r = 0 ∧ i ≫ X.retract.r = 0 ∧
      X.retract.r ≫ X.retract.i + r ≫ i = 𝟙 X.snd := by
  obtain ⟨Y, i, r, h, h'⟩ := IsIdempotentComplete.idempotents_split X.snd
    (𝟙 X.snd - X.retract.r ≫ X.retract.i)
    (by simp [Preadditive.sub_comp, Preadditive.comp_sub])
  refine ⟨Y, i, r, h, ?_, ?_, by rw [h']; abel⟩
  · rw [← Category.comp_id r, ← h, ← Category.assoc r, h']
    simp [Preadditive.sub_comp, Preadditive.comp_sub]
  · rw [← Category.id_comp i, ← h, Category.assoc, Category.assoc, ← Category.assoc r, h']
    simp [Preadditive.sub_comp]

/-- The colours of the ribbons as sums of the retracts and their complements. -/
def sumColours {κ : Type w} (X : κ → RetractPair C) : SumColours κ C where
  whole c := (X c).snd
  part b c := match b with
    | true => (X c).fst
    | false => (X c).exists_complement.choose
  incl b c := match b with
    | true => (X c).retract.i
    | false => (X c).exists_complement.choose_spec.choose
  proj b c := match b with
    | true => (X c).retract.r
    | false => (X c).exists_complement.choose_spec.choose_spec.choose
  incl_proj b c := match b with
    | true => (X c).retract.retract
    | false => (X c).exists_complement.choose_spec.choose_spec.choose_spec.1
  incl_proj_not b c := match b with
    | true => (X c).exists_complement.choose_spec.choose_spec.choose_spec.2.1
    | false => (X c).exists_complement.choose_spec.choose_spec.choose_spec.2.2.1
  total c := (X c).exists_complement.choose_spec.choose_spec.choose_spec.2.2.2

end Sums

section Monoidal

variable [MonoidalCategory C] [RigidCategory C] {κ : Type w} (X : κ → RetractPair C)

theorem endsIso_small (L : List (TangleEnd κ)) :
    endsIso (isStrictOnObjects_small C) X L = fstIso X L :=
  Iso.ext (fstIso_hom X L).symm

theorem endsIso_big (L : List (TangleEnd κ)) :
    endsIso (isStrictOnObjects_big C) X L = sndIso X L :=
  Iso.ext (sndIso_hom X L).symm

variable [Preadditive C] [IsIdempotentComplete C]

/-- The line of the inclusions. -/
theorem incl_sndIso_line (L : List (TangleEnd κ)) :
    (RibbonGraphB.tensorList (L.map (endObject X))).retract.i ≫ (sndIso X L).hom =
      (fstIso X L).hom ≫ (sumColours X).line (fun _ => some true) (fun _ => none) L := by
  rw [incl_sndIso]
  congr 3
  · exact funext fun c => (Category.comp_id _).symm
  · exact funext fun c => (Category.id_comp _).symm

/-- The line of the projections. -/
theorem proj_fstIso_line (L : List (TangleEnd κ)) :
    (RibbonGraphB.tensorList (L.map (endObject X))).retract.r ≫ (fstIso X L).hom =
      (sndIso X L).hom ≫ (sumColours X).line (fun _ => none) (fun _ => some true) L := by
  rw [proj_fstIso]
  congr 3
  · exact funext fun c => (Category.id_comp _).symm
  · exact funext fun c => (Category.comp_id _).symm

variable {s t : List (TangleEnd κ)} {f : RibbonGraphB.tensorList (s.map (endObject X)) ⟶
  RibbonGraphB.tensorList (t.map (endObject X))}

omit [MonoidalCategory C] [RigidCategory C] [Preadditive C] [IsIdempotentComplete C] in
private theorem comp_conj {A₁ A₂ B₁ B₂ A₁' A₂' B₁' B₂' : C} (a₁ : A₁ ≅ A₁') (a₂ : A₂ ≅ A₂')
    (b₁ : B₁ ≅ B₁') (b₂ : B₂ ≅ B₂') {i : A₁ ⟶ A₂} {i' : A₁' ⟶ A₂'}
    (hi : i ≫ a₂.hom = a₁.hom ≫ i') {r : B₂ ⟶ B₁} {r' : B₂' ⟶ B₁'}
    (hr : r ≫ b₁.hom = b₂.hom ≫ r') {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂} (h : f₁ = i ≫ f₂ ≫ r) :
    i' ≫ (a₂.inv ≫ f₂ ≫ b₂.hom) ≫ r' = a₁.inv ≫ f₁ ≫ b₁.hom := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← hi, h]
  simp [hr]

/-- The small colour of a coupon is the big one between the retracts. -/
theorem line_comp_line (hf : IsCut f) :
    (sumColours X).line (fun _ => some true) (fun _ => none) s ≫
        ((sndIso X s).inv ≫ f.2 ≫ (sndIso X t).hom) ≫
          (sumColours X).line (fun _ => none) (fun _ => some true) t =
      (fstIso X s).inv ≫ f.1 ≫ (fstIso X t).hom :=
  comp_conj _ _ _ _ (incl_sndIso_line X s) (proj_fstIso_line X t) hf

/-- The big colour of a coupon is the extended small one. -/
theorem line_comp_line' (hf : IsExtended f) :
    (sumColours X).line (fun _ => none) (fun _ => some true) s ≫
        ((fstIso X s).inv ≫ f.1 ≫ (fstIso X t).hom) ≫
          (sumColours X).line (fun _ => some true) (fun _ => none) t =
      (sndIso X s).inv ≫ f.2 ≫ (sndIso X t).hom :=
  comp_conj _ _ _ _ (proj_fstIso_line X s) (incl_sndIso_line X t) hf

end Monoidal

variable {k : Type v} [Field k] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RigidCategory C]

/-- **A closed diagram coloured by pairs has one value** with the retracts and with the objects. -/
theorem exists_isPresentedBy {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsModular k θ)
    (Λ : Diagram (Boundary.empty : Boundary (RetractPair C)) Boundary.empty)
    (hcut : ∀ c, IsCut (Λ.colouring.coupon c))
    (hext : ∀ r, ¬ IsIso (Λ.colouring.ribbon r).retract.i →
      ∃ c top, ∃ b ∈ Λ.graph.legs c top, b.1 = r ∧ IsExtended (Λ.colouring.coupon c)) :
    ∃ E E' : RibbonDiagramB C .unit .unit,
      (Recolour.closed (isStrictOnObjects_small C) Λ).IsPresentedBy E ∧
      (Recolour.closed (isStrictOnObjects_big C) Λ).IsPresentedBy E' ∧
      RibbonDiagramB.eval θ E = RibbonDiagramB.eval θ E' := by
  let _ := TensorCat.toOtherRibbonCategory θ hθ.1.2
  have : MonoidalPreadditive C := hθ.1.1.monoidalPreadditiveB
  have : IsIdempotentComplete C := by
    obtain ⟨_, -⟩ := hθ.1.1.abelian
    infer_instance
  obtain ⟨d, hd₁, hd₂, hd₃⟩ := exists_ownWord Λ
  obtain ⟨E, hE, e⟩ := hd₃ (isStrictOnObjects_small C) θ fun _ => rfl
  obtain ⟨E', hE', e'⟩ := hd₃ (isStrictOnObjects_big C) θ fun _ => rfl
  refine ⟨E, E', hE, hE', e.trans (Eq.trans ?_ e'.symm)⟩
  let P := sumColours Λ.colouring.ribbon
  let G : ∀ ⦃s t : List (TangleEnd (Fin Λ.graph.ribbons))⦄, OwnBox Λ.graph s t →
      (endsObject (fun c => P.obj c none) s ⟶ endsObject (fun c => P.obj c none) t) :=
    fun s t b => (sndIso Λ.colouring.ribbon s).inv ≫ (ownColour Λ.colouring b).2 ≫
      (sndIso Λ.colouring.ribbon t).hom
  have hG {p : ∀ {X Y : RetractPair C}, (X ⟶ Y) → Prop}
      {s t : List (TangleEnd (Fin Λ.graph.ribbons))} (b : OwnBox Λ.graph s t)
      (hb : p (Λ.colouring.coupon b.1)) : p (ownColour Λ.colouring b) :=
    (congrArg (fun a : Arrow (RetractPair C) => p a.hom) (mk_ownColour Λ.colouring b)).mpr hb
  have key := P.value_none_eq G d.isPath fun r => ?_
  · refine Eq.trans ?_ (key.symm.trans ?_)
    · refine congrArg (fun G : ∀ ⦃s t : List (TangleEnd (Fin Λ.graph.ribbons))⦄,
        OwnBox Λ.graph s t → (endsObject (fun c => P.obj c (some true)) s ⟶
          endsObject (fun c => P.obj c (some true)) t) => evalPath _ G d.slices d.isPath)
        (funext fun s => funext fun t => funext fun b => ?_)
      refine Eq.trans ?_ (line_comp_line _ (hG (p := IsCut) b (hcut b.1))).symm
      rw [endsIso_small, endsIso_small]
      rfl
    · refine congrArg (fun G : ∀ ⦃s t : List (TangleEnd (Fin Λ.graph.ribbons))⦄,
        OwnBox Λ.graph s t → (endsObject (fun c => P.obj c none) s ⟶
          endsObject (fun c => P.obj c none) t) => evalPath _ G d.slices d.isPath)
        (funext fun s => funext fun t => funext fun b => ?_)
      rw [SumColours.coupon, SumColours.line_self, SumColours.line_self, endsIso_big, endsIso_big]
      exact (Category.id_comp _).trans (Category.comp_id _)
  · by_cases hr : IsIso (Λ.colouring.ribbon r).retract.i
    · right
      refine (cancel_epi (Λ.colouring.ribbon r).retract.i).1 ?_
      exact ((Λ.colouring.ribbon r).retract.retract_assoc _).trans (Category.comp_id _).symm
    · left
      obtain ⟨c, top, b, hb, rfl, hc⟩ := hext r hr
      obtain ⟨x, hx, s, t, box, hgen, rfl⟩ := hd₂ c
      refine ⟨hd₁ b.1 ?_, s, t, box, ⟨x, hx, hgen⟩, ?_, _,
        (line_comp_line' _ (hG (p := IsExtended) box hc)).symm⟩
      · exact Bool.eq_false_iff.2 fun h => Λ.graph.annular_not_leg b.1 b.2 box.1 top h hb
      · have h : (b.1, Λ.graph.upward b !top) ∈ Λ.graph.baseEnds _root_.id box.1 top :=
          List.mem_map_of_mem (f := fun b => (b.1, Λ.graph.upward b !top)) hb
        cases top
        · exact ⟨(b.1, Λ.graph.upward b !false), List.mem_append_left _ (box.2.1 ▸ h), rfl⟩
        · exact ⟨(b.1, Λ.graph.upward b !true), List.mem_append_right _ (box.2.2 ▸ h), rfl⟩

end FurtherTheorems.GeneralisedOrbifolds.RetractPair

end
