/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ActionConj
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cone.Sum
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.DualReps
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Seam.Value
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.CouponBehind
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.DressCone
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.FrontSigns
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.GaugeDress
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Move

/-!
# An element of the group at a coupon

An element of the group changes the colours at a coupon.  The state sum of the exterior of the graph
with the new weight is the old one if the path in front of the coupon changes by a loop of the same
degree.

## Main definitions

* `FurtherTheory.GraphHQFT.GDress.crossing`: the way of the coupon behind a face.

## Main results

* `FurtherTheory.GraphHQFT.GDress.coneSum_gauge`: the cone on the triangles in front of the coupon.
* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.sum_gauge_coupon`: the state sum.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT.StateSum Function
open FieldTheoryResults.DeltaSurface (sideMiddlePoint)
open _root_.FurtherTheorems.GraphHQFT (Region SeesOnly coneSum)

universe w w' v' v u

noncomputable section

/-- Acting on a quotient of isomorphisms over the elements of a group. -/
theorem TensorCat.GroupAction.compIso_splitIso_rightDivIso {G : Type w} [Group G] {C : Type u}
    [Category.{v} C] [MonoidalCategory C] (T : TensorCat.GroupAction G C) {a b c d m n : G}
    {X Z : C} (f : X ≅ (T.F c).obj Z) (h : m * d = b * c) (hn : n * d = a * b * c)
    (hl : a * m = n) : T.compIso hl (T.splitIso rfl X)
        (T.rightDivIso h (T.compIso rfl (Iso.refl ((T.F b).obj X)) f) (Iso.refl ((T.F d).obj Z))) =
      T.rightDivIso hn (T.compIso rfl (Iso.refl ((T.F (a * b)).obj X)) f)
        (Iso.refl ((T.F d).obj Z)) := by
  refine T.compIso_left_inj hn (Iso.refl _) ?_
  rw [compIso_rightDivIso, T.compIso_assoc _ _ _ hl hn h (mul_assoc a b c).symm,
    compIso_rightDivIso, ← T.compIso_assoc _ _ _ rfl rfl rfl, compIso_splitIso]

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {γ : Grading G C} [RightRigidCategory γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}

namespace GDress

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} {ι : Type} {tip : ι → Fin Γ.arcs × Bool}
  (D : GDress S Γ tip) (u : Γ.Stratum → G) (c : Fin Γ.coupons) (g : G)

/-- The elements `u` at the arcs, and at every coupon `g` times the element at `c`.  It is only used
for the colours at `c`, where it multiplies the element by `g`; other coupons lose their own
element. -/
def mulAt : Γ.Stratum → G :=
  Sum.elim (fun r => u (.inl r)) fun _ => g * u (.inr c)

variable {u c g}

/-- The morphism of a coupon that an element of the group changes. -/
theorem hom_gauge_comp : (D.gauge (mulAt u c g)).hom c ≫
        (tensorIso (S.action.F g) rfl fun l => signedIso (S.action.F g) (S.action.splitIso rfl
          (D.near (.inl ⟨c, true, l⟩))) (rfl : (((Γ.legs c true).get l).2 != true) = _)).hom =
      (tensorIso (S.action.F g) rfl fun l => signedIso (S.action.F g) (S.action.splitIso rfl
          (D.near (.inl ⟨c, false, l⟩))) (rfl : (((Γ.legs c false).get l).2 != false) = _)).hom ≫
        (S.action.F g).map ((D.gauge u).hom c) := by
  have e (top : Bool) := compIso_splitIso_signed S.action (rfl : g * u (.inr c) = _)
    (s := fun i => ((Γ.legs c top).get i).2 != top) (X := fun i => D.near (.inl ⟨c, top, i⟩))
  have key : ∀ {A B X Y : γ.GCentre} (a : A ⟶ B) (b : B ⟶ X) (i : Y ≅ X),
      (a ≫ b ≫ i.inv) ≫ i.hom = a ≫ b := by
    intros
    simp
  refine S.action.comp_hom_eq (rfl : g * u (.inr c) = _) (g := moveIso _ _ _) (g' := moveIso _ _ _)
    (m := D.hom c) (key _ _ _) ?_
  exact (congrArg (fun i => _ ≫ i.hom) (e true)).trans ((key _ _ _).trans
    (congrArg (fun i => i.hom ≫ _) (e false)).symm)

variable [RightRigidCategory C] [PivotalCategoryB C] (hS : IsGCentreConstruction γ S)
  {u' : Γ.Stratum → G}

/-- The colours at a coupon see the element there and those at the arcs. -/
theorem coupon_gauge_congr (h : ∀ r, u' (.inl r) = u (.inl r)) (hc : u' (.inr c) = u (.inr c)) :
    ((D.gauge u').toDress hS).coupon c = ((D.gauge u).toDress hS).coupon c := by
  have key : ∀ u : Γ.Stratum → G, ((D.gauge u).toDress hS).coupon c =
      ((D.gauge (Sum.elim (fun r => u (.inl r)) fun _ => u (.inr c))).toDress hS).coupon c :=
    fun _ => rfl
  rw [key u', key u, funext h, hc]

theorem agreeOff_gauge (h : ∀ e, e ≠ .inr c → u' e = u e) :
    ((D.gauge u').toDress hS).AgreeOff ((D.gauge u).toDress hS) c where
  mid := funext fun r => congrArg (fun g => (S.action.F g).obj (D.mid r)) (h (.inl r) nofun)
  coupon c' hc := D.coupon_gauge_congr hS (fun r => h _ nofun) (h _ (by simpa using hc))
  strand a := by
    have key : ∀ u : Γ.Stratum → G, ((D.gauge u).toDress hS).strand (.inr a) =
        ((D.gauge (Sum.elim (fun r => u (.inl r)) fun _ => 1)).toDress hS).strand (.inr a) :=
      fun _ => rfl
    rw [key u', key u, funext fun r => h (.inl r) nofun]

/-- **The way of a coupon behind a face** of the degree by which its colours change. -/
def crossing [IsSpherical C] [PivotalCategoryB γ.GCentre] (hγ : γ.IsGFusion k)
    (hF : IsPivotalFunctor (S.action.F g)) {A : C} (hA : γ.component g A) :
    CouponCrossing (Grading.GCentre.forget γ) A
      (e := fun p => (RibbonGraph.Leg.tip (Γ := Γ) ⟨c, p⟩).2)
      (U := fun p => (D.gauge u).near (.inl ⟨c, p⟩))
      (U' := fun p => (D.gauge (mulAt u c g)).near (.inl ⟨c, p⟩))
      ((D.gauge u).hom c) ((D.gauge (mulAt u c g)).hom c) :=
  CouponCrossing.behind hγ hS hA hF (e := fun p => (RibbonGraph.Leg.tip (Γ := Γ) ⟨c, p⟩).2)
    (V := fun p => (S.action.F (u (.inr c))).obj (D.near (.inl ⟨c, p⟩)))
    (fun p => S.action.splitIso rfl (D.near (.inl ⟨c, p⟩))) D.hom_gauge_comp

end GDress

variable [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]

open scoped Classical in
/-- **A strand behind two faces** that meet a third one. -/
theorem behind_comp_B (hS : IsGCentreConstruction γ S) (R : Reps k γ) (hγ : γ.IsGFusion k)
    {U V W : γ.GCentre} {g h l : G} (hl : g * h = l) {s : U ≅ (S.action.F g).obj V}
    {f : V ≅ (S.action.F h).obj W} {f' : U ≅ (S.action.F l).obj W}
    (hf : S.action.compIso hl s f = f') (e : Bool) {j j' x : R.Label} (hj : j.1 = g)
    (hj' : j'.1 = g * x.1) (i : ℕ) {p : R.obj j' ⊗ (signed e W).1 ⟶ (signed e U).1 ⊗ R.obj j'}
    {q : R.obj x ⊗ (signed e W).1 ⟶ (signed e V).1 ⊗ R.obj x}
    (hp : p = if hA : γ.component l (R.obj j') then
      (behind hS hA (signedIso (S.action.F l) f' (rfl : e = e))).hom else 0)
    (hq : q = if hA : γ.component h (R.obj x) then
      (behind hS hA (signedIso (S.action.F h) f (rfl : e = e))).hom else 0) :
    p ≫ (signed e U).1 ◁ R.B j j' x i = R.B j j' x i ▷ (signed e W).1 ≫ (α_ _ _ _).hom ≫
      R.obj j ◁ q ≫ (α_ _ _ _).inv ≫ (behind hS (R.component_obj_iff.2 hj)
        (signedIso (S.action.F g) s (rfl : e = e))).hom ▷ R.obj x ≫ (α_ _ _ _).hom := by
  by_cases hx : x.1 = h
  · have hx' := R.component_obj_iff.2 hx
    have hj'' : γ.component l (R.obj j') := R.component_obj_iff.2 (by rw [hj', hx, hl])
    have hB : γ.component l (R.obj j ⊗ R.obj x) :=
      hl ▸ γ.tensor_mem (R.component_obj_iff.2 hj) hx'
    obtain rfl := hp.trans (dif_pos hj'')
    obtain rfl := hq.trans (dif_pos hx')
    refine (whiskerRight_behind hS hj'' hB _ _).symm.trans (congrArg (R.B j j' x i ▷ _ ≫ ·) ?_)
    subst hf
    exact (congrArg (fun f => (behind hS hB f).hom)
      (signedIso_transIso (S.action.mulIso hl) s f rfl rfl rfl)).trans (behind_compIso hS
        (R.component_obj_iff.2 hj) hx' hγ hl hB (signedIso (S.action.F g) s (rfl : e = e))
          (signedIso (S.action.F h) f (rfl : e = e)))
  · obtain rfl := hq.trans (dif_neg (mt R.component_obj_iff.1 hx))
    obtain rfl := hp.trans (dif_neg fun h' => hx (mul_left_cancel
      ((hj'.symm.trans (R.component_obj_iff.1 h')).trans hl.symm)))
    have key : ∀ {A B X Y Z E : C} (a : A ⟶ B) (b : B ⟶ X ⊗ Y) (c : X ⊗ Z ⟶ E),
        0 = a ≫ b ≫ X ◁ (0 : Y ⟶ Z) ≫ c := by
      intros
      simp
    exact Limits.zero_comp.trans (key _ _ _)

variable {X : Type v'} [TopologicalSpace X] {x : X} [PivotalCategoryB γ.GCentre]
  {hS : IsGCentreConstruction γ S} {R : Reps k γ} (hR : IsStandard hS R)

include hR

open RibbonGraph (PortAt Leg acrossGap) in
/-- **The cone on the triangles in front of a coupon**, when an element of the group changes the
colours at the coupon. -/
theorem GDress.coneSum_gauge {P : Region X x} {Γ : RibbonGraph P.around} {ι : Type} [Finite ι]
    {tip : ι → Fin Γ.arcs × Bool} (ht : Bijective (endOf tip)) (out : ι → Bool) (b : ι → ℕ)
    (hP : P.IsRegular) (A : Γ.StripMap) (ρ : Γ.Flank → Bool) {tri : Γ.Flank × Bool → P.Index}
    (htri : ∀ a, P.face (tri a) = A.face ρ a) (hinj : Injective tri) {c : Fin Γ.coupons}
    {w : P.around.W} (K : P.Star w 2 (PortAt c × Bool) (PortAt c) (PortAt c))
    (hK : ∀ i, K.tri i = tri ((Leg.tip ⟨c, i.1⟩, !i.2), true)) (hfst : ∀ i, K.fst i = i.1)
    (hsnd : ∀ i, K.snd i = bif i.2 then (acrossGap (i.1, false)).1 else i.1)
    (hρ : ∀ p o, ρ (Leg.tip ⟨c, p⟩, o) = true) (hn : Nonempty (PortAt c)) (D : GDress S Γ tip)
    {u u' : Γ.Stratum → G} {g : G} (hu : ∀ e, e ≠ .inr c → u' e = u e)
    (hc : u' (.inr c) = g * u (.inr c)) (Φ : (P.around.W → R.Label) → (P.around.W → ℕ) → k)
    (χ : P.around.W → R.Label) (s : P.around.W → ℕ)
    (hΦ : ∀ μ r, Φ (extend K.mid μ χ) (extend K.centre r s) = Φ χ s) :
    coneSum R 2 true Prod.snd K.fst K.snd g (fun i => χ (P.face (K.tri i) (sideMiddlePoint 2)))
        (fun a => χ (K.mid (.inl a))) (fun b => χ (K.mid (.inr b))) (fun i => s (K.centre i))
        (fun μ ν r => Φ (extend K.mid (Sum.elim μ ν) χ) (extend K.centre r s) *
          ((D.gauge u').toDress hS).weight ρ out b R (A.face ρ) (extend K.mid (Sum.elim μ ν) χ)
            (extend K.centre r s)) =
      Φ χ s * ((D.gauge u).toDress hS).weight ρ out b R (A.face ρ) χ s := by
  refine Dress.coneSum_weight hR.isGFusion R ht out b hP A ρ htri hinj K hK hfst hsnd hρ hn
    hR.categoryDim_ne_zero (fun _ _ _ _ => hR.B_eq _ _ _ _) (fun _ _ _ _ => hR.B'_eq _ _ _ _)
    (D.agreeOff_gauge hS hu)
    (near' := fun p => ((D.gauge (mulAt u c g)).toDress hS).near (.inl ⟨c, p⟩))
    (pass' := fun p => ((D.gauge (mulAt u c g)).toDress hS).pass (.inl ⟨c, p⟩))
    (hom' := ((D.gauge (mulAt u c g)).toDress hS).hom c)
    (D.coupon_gauge_congr hS (u := mulAt u c g) (fun r => hu _ nofun) hc)
    (fun j hj => D.crossing hS hR.isGFusion (hR.isPivotal_action g)
      (R.component_obj_iff.2 (R.mem_labelsOfDegree.1 hj)))
    (fun j hj p x j' hj' i => ?_) Φ χ s hΦ
  have hl : g * (u (.inr c) * D.degree (.inl ⟨c, p⟩) * (u (.inl (Leg.tip (Γ := Γ) ⟨c, p⟩).1))⁻¹) =
      g * u (.inr c) * D.degree (.inl ⟨c, p⟩) * (u (.inl (Leg.tip (Γ := Γ) ⟨c, p⟩).1))⁻¹ := by
    simp only [mul_assoc]
  exact behind_comp_B hS R hR.isGFusion hl (S.action.compIso_splitIso_rightDivIso
    (D.iso (.inl ⟨c, p⟩)) (inv_mul_cancel_right _ _) (inv_mul_cancel_right _ _) hl) _
      (R.mem_labelsOfDegree.1 hj) ((R.mem_labelsOfDegree.1 hj').trans (by
        rw [R.mem_labelsOfDegree.1 hj])) i rfl rfl

namespace ColouredCobordism.Choice

variable {T : PointedEilenbergMacLaneOne G X x} {M N : ColouredSurface S T.fundamentalGroupEquiv}
  {P : ColouredCobordism M N} {a : Frame M} {b : Frame N} [Nonempty R.Label] (hP : P.graph.IsTied)
  (ha : P.source.Fits a) (hb : P.target.Fits b) (d : P.Choice a b) (hd : d.strips = .refl P.graph)

include hP ha hb hd

/-- **The state sum when an element of the group changes the colours at a coupon**, and a loop is
added to the path in front of it. -/
theorem sum_gauge_coupon {c : Fin P.graph.coupons} (hc : d.IsClear (.inr c) true)
    (η : ∀ q, Path (d.map.1.1 q) x) {ℓ : P.space.W → Path x x}
    (hℓ : ∀ q : P.space.W, q ≠ P.graph.copy (.inr c) → ℓ q = .refl x) (D : GDress S P.graph P.tip)
    {u u' : P.graph.Stratum → G} (hu : ∀ e, e ≠ .inr c → u' e = u e)
    (hφ : T.fundamentalGroupEquiv (.mk (ℓ (P.graph.copy (.inr c)))) * u' (.inr c) = u (.inr c))
    (n : M.marks ⊕ N.marks → ℕ) {Φ : (P.space.W → R.Label) → (P.space.W → ℕ) → k}
    (hΦ : SeesOnly (P.frameTri a b) Φ) :
    (d.region.withMap P.graph.support d.map.1.1 fun q => (η q).trans (ℓ q.1)).sum
        T.fundamentalGroupEquiv R (fun χ s => Φ χ s * ((D.gauge u').toDress hS).weight d.rises
          (Sum.elim (fun _ => false) fun _ => true) n R d.sheet χ s) =
      (d.region.withMap P.graph.support d.map.1.1 η).sum T.fundamentalGroupEquiv R fun χ s =>
        Φ χ s * ((D.gauge u).toDress hS).weight d.rises (Sum.elim (fun _ => false) fun _ => true) n
          R d.sheet χ s := by
  have := M.finite_marks.to_subtype
  have := N.finite_marks.to_subtype
  have hreg := d.isRegular_region hP ha hb
  let Q := d.region.withMap P.graph.support d.map.1.1 η
  have hQ : Q.IsRegular := hreg.withMap hreg.graph_inter_subset hreg.vertex_notMem
  let K := (d.couponFront c fun l o hl => hc _ ⟨l, rfl, hl⟩ o).withMap P.graph.support d.map.1.1 η
  have hs : K.HasSigns T.fundamentalGroupEquiv fun i => !i.2 :=
    hasSigns_frontStar hd (RibbonGraph.isAround_coupon c) hc η
  obtain ⟨top, hn⟩ := hP c
  have hn : Nonempty (Port fun top => (P.graph.legs c top).length) :=
    ⟨⟨top, 0, List.length_pos_iff.2 hn⟩⟩
  refine (K.sum_loop hQ hR.isGFusion hR.categoryDim_ne_zero hs true hℓ ?_).trans
    (congrArg (Q.sum T.fundamentalGroupEquiv R) (funext₂ fun χ s => ?_))
  · exact fun χ χ' s s' hχ hs => congrArg₂ (· * ·)
      (hΦ (fun t => hχ (.inr t)) fun t => hs (.inr t))
        (((D.gauge u').toDress hS).weight_congr _ _ _ R (fun c => hχ (.inl c)) fun c => hs (.inl c))
  · have ht : ∀ t, .inr t ∉ range K.tri := by
      rintro t ⟨i, hi⟩
      cases hi
    have hg : u' (.inr c) = (T.fundamentalGroupEquiv (.mk (ℓ (P.graph.copy (.inr c)))))⁻¹ *
        u (.inr c) := by
      rw [← hφ, inv_mul_cancel_left]
    have hΦ' : ∀ μ r, Φ (extend K.mid μ χ) (extend K.centre r s) = Φ χ s := fun μ r =>
      hΦ (fun t => K.extend_mid_of_notMem hQ _ _ (ht t)) fun t =>
        K.extend_centre_of_notMem hQ _ _ (ht t)
    have hsign : (fun i : Port (fun top => (P.graph.legs c top).length) × Bool =>
        (!i.2) == (true == ((2 : Fin 3) == 1))) = Prod.snd := funext fun i => by
      cases i.2 <;> rfl
    have key := GDress.coneSum_gauge hR (P := Q) (Γ := P.graph) P.bijective_endOf
      (Sum.elim (fun _ => false) fun _ => true) n hQ d.strips d.rises (tri := fun c => .inl c)
      (fun _ => rfl) Sum.inl_injective (c := c) K (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun p o => hc _ ⟨_, rfl, rfl⟩ o) hn D hu hg Φ χ s hΦ'
    exact (congrArg (fun f => coneSum R 2 true f K.fst K.snd _ _ _ _ _ _) hsign).trans key

end ColouredCobordism.Choice

end FurtherTheory.GraphHQFT

end
