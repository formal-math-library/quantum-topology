/-
Stages of a walk along a curve that runs through the feet of 1-handles.
-/
import Canon.Lemmas.FurtherNotions.KirbyRoute.Change
import Canon.Lemmas.FurtherNotions.KirbyRoute.Recoloured
import Canon.Lemmas.FurtherNotions.KirbyRoute.Route

/-!
# Stages of a walk along a curve through the feet of 1-handles

A morphism `c : strands p ⟶ strands q` is led along a curve of ribbons that runs through the feet of
1-handles: the ribbons have `p` strands before it has passed, and `q` strands afterwards. At a stage
of this walk, the ribbons of the curve beyond a given one have been changed. At every coupon there
are changes of the number of strands, from the numbers `x` of the ribbons to the numbers `l` at the
legs.

A foot of a 1-handle may have any numbers of strands at its legs, if the other foot has the same
ones, and the value of the diagram does not depend on them (`presentedVal_stage_eq_of_isFramed`). So
they can be chosen to suit the ribbons before and after the change of one of them
(`Route.exists_isFramed_insert`).

## Main definitions

* `FurtherNotions.KirbyRoute.stage`: the colours of a ribbon graph at a stage of the walk.
* `FurtherNotions.KirbyRoute.Route.IsFramed`: the numbers of strands at the legs suit the feet.

## Main results

* `FurtherNotions.KirbyRoute.presentedVal_stage_eq_of_isFramed`: the value does not depend on the
  numbers of strands at the legs of the feet.
-/

open CategoryTheory MonoidalCategory Kirby DefectTQFT.RT FurtherNotions.KirbyPlug
open RibbonGraphB hiding strands
open Enlargement

noncomputable section

namespace FurtherNotions.KirbyRoute

attribute [local instance] KirbyValue.rightRigidCategory arrowMonoid

variable {M : ℕ}

section Bundles

/-- The tensor product of a list of bundles of strands is the bundle with the sum of their numbers
of strands. -/
theorem tensorList_map_strands {ι : Type*} (m : ι → ℕ) : ∀ L : List ι,
    tensorList (L.map fun i => (strands (m i) : KirbyFeet M)) = strands (L.map m).sum
  | [] => rfl
  | [_] => rfl
  | i :: j :: L => congrArg (strands (m i) ⊗ ·) (tensorList_map_strands m (j :: L))

variable {Γ : RibbonGraphB} (x : Fin Γ.ribbons → ℕ)

/-- If the ribbons are coloured by bundles of strands, the colour of a leg of a coupon is the bundle
of its ribbon. -/
theorem legColour_strands (below : Bool) (b : Fin Γ.ribbons × Bool) :
    Γ.legColour (fun r => (strands (x r) : KirbyFeet M)) below b = strands (x b.1) := by
  unfold RibbonGraphB.legColour
  split_ifs <;> rfl

/-- If the ribbons are coloured by bundles of strands, the colour of a base of a coupon is the
bundle of all strands that end there. -/
theorem baseColour_strands (c : Fin Γ.coupons) (top : Bool) :
    Γ.baseColour (fun r => (strands (x r) : KirbyFeet M)) c top =
      strands ((Γ.legs c top).map fun b => x b.1).sum := by
  rw [RibbonGraphB.baseColour, funext (legColour_strands x !top), tensorList_map_strands]

variable (f : ∀ c, (strands ((Γ.legs c false).map fun b => x b.1).sum : KirbyFeet M) ⟶
  strands ((Γ.legs c true).map fun b => x b.1).sum)

/-- The colouring of a ribbon graph by bundles of strands. -/
def bundleColouring : Γ.Colouring (KirbyFeet M) where
  ribbon r := strands (x r)
  coupon c :=
    eqToHom (baseColour_strands x c false) ≫ f c ≫ eqToHom (baseColour_strands x c true).symm

/-- The coupons of a colouring by bundles of strands have the given colours. -/
theorem arrow_mk_coupon_bundleColouring (c) :
    Arrow.mk ((bundleColouring x f).coupon c) = Arrow.mk (f c) :=
  (Arrow.arrow_mk_eqToHom_comp _ _).trans (Arrow.arrow_mk_comp_eqToHom _ _)

end Bundles

section Stage

variable {Γ : RibbonGraphB} {N p q : ℕ}

/-- The morphisms that can colour the coupon `d`, if its legs have the numbers of strands `l`. -/
abbrev CouponHom (M p q : ℕ) (l : Fin Γ.ribbons × Bool → Option Bool) (d : Fin Γ.coupons) :=
  (strands ((Γ.legs d false).map fun b => width p q (l b)).sum : KirbyFeet M) ⟶
    strands ((Γ.legs d true).map fun b => width p q (l b)).sum

variable (c : (strands p : KirbyFeet M) ⟶ strands q) (x : Fin Γ.ribbons → Option Bool)
  (l : Fin Γ.ribbons × Bool → Option Bool)

/-- The colour of a coupon, with a change of the number of strands at each leg. -/
def stageHom {d : Fin Γ.coupons} (w : CouponHom M p q l d) :
    CouponHom M p q (fun b => x b.1) d :=
  rowHom (fun b => change c (x b.1) (l b)) (Γ.legs d false) ≫ w ≫
    rowHom (fun b => turned (change c (x b.1) (l b))) (Γ.legs d true)

/-- The colours of the ribbons and coupons at a stage of the walk. -/
def stage (w : ∀ d, CouponHom M p q l d) : Γ.Colouring (KirbyFeet M) :=
  bundleColouring (fun r => width p q (x r)) fun d => stageHom c x l (w d)

variable {x l} {l' : Fin Γ.ribbons × Bool → Option Bool}

/-- The colour of a coupon with changes at its legs depends only on the numbers of strands at its
own legs and on the arrow of the morphism between the changes. -/
theorem arrow_mk_stageHom_congr {d : Fin Γ.coupons} (e : ∀ top, ∀ b ∈ Γ.legs d top, l b = l' b)
    {v : CouponHom M p q l d} {v' : CouponHom M p q l' d} (hv : Arrow.mk v = Arrow.mk v') :
    Arrow.mk (stageHom c x l v) = Arrow.mk (stageHom c x l' v') := by
  refine arrow_mk_comp_congr ?_ (arrow_mk_comp_congr hv ?_)
  · rw [arrow_mk_rowHom, arrow_mk_rowHom]
    exact congrArg List.prod (List.map_congr_left fun b hb => by rw [e false b hb])
  · rw [arrow_mk_rowHom, arrow_mk_rowHom]
    exact congrArg List.prod (List.map_congr_left fun b hb => by rw [e true b hb])

end Stage

section Labels

variable {Γ : RibbonGraphB} {N : ℕ} (ρ : Route Γ N)

/-- A leg at the first foot of a 1-handle goes through the handle to a leg at the second foot, on
the same base. -/
theorem Route.through_mem {j : Fin N} {top : Bool} {b : Fin Γ.ribbons × Bool}
    (hb : b ∈ Γ.legs (ρ.foot (j, false)) top) : ρ.through b ∈ Γ.legs (ρ.foot (j, true)) top := by
  rw [ρ.legs_foot]
  exact List.mem_reverse.2 (List.mem_map_of_mem hb)

/-- A leg belongs to one coupon and to one base of it. -/
theorem eq_of_mem_legs {b : Fin Γ.ribbons × Bool} {c c' : Fin Γ.coupons} {top top' : Bool}
    (h : b ∈ Γ.legs c top) (h' : b ∈ Γ.legs c' top') : c = c' ∧ top = top' := by
  by_contra hne
  exact Γ.legs_disjoint c top c' top' (fun e => hne (Prod.mk.inj e)) h h'

/-- There are functions on the legs with prescribed values at the first foot of each 1-handle, the
same values at the second foot, and prescribed values at the coupons that are no feet. -/
theorem Route.exists_label {T : Type*} (f g : Fin Γ.ribbons × Bool → T) :
    ∃ l : Fin Γ.ribbons × Bool → T,
      (∀ j top, ∀ b ∈ Γ.legs (ρ.foot (j, false)) top, l b = f b ∧ l (ρ.through b) = f b) ∧
        ∀ d, (∀ i, ρ.foot i ≠ d) → ∀ top, ∀ b ∈ Γ.legs d top, l b = g b := by
  classical
  let F : Set (Fin Γ.ribbons × Bool) := {b | ∃ j top, b ∈ Γ.legs (ρ.foot (j, false)) top}
  have hF : ∀ b ∈ F, ρ.through b ∉ F := by
    rintro b ⟨j, top, hb⟩ ⟨j', top', hb'⟩
    simpa using ρ.foot_injective (eq_of_mem_legs (ρ.through_mem hb) hb').1
  have hinj : Set.InjOn ρ.through F := by
    rintro a ⟨j, top, ha⟩ b ⟨j', top', hb⟩ hab
    obtain ⟨h₁, rfl⟩ := eq_of_mem_legs (ρ.through_mem ha) (hab ▸ ρ.through_mem hb)
    obtain ⟨rfl, -⟩ := Prod.mk.inj (ρ.foot_injective h₁)
    have hn := Γ.legs_nodup (ρ.foot (j, true)) top
    rw [ρ.legs_foot, List.nodup_reverse] at hn
    exact List.inj_on_of_nodup_map hn ha hb hab
  refine ⟨fun b => if b ∈ F then f b else if h : ∃ a ∈ F, ρ.through a = b then f h.choose else g b,
    fun j top b hb => ?_, fun d hd top b hb => ?_⟩
  · have hbF : b ∈ F := ⟨j, top, hb⟩
    have h : ∃ a ∈ F, ρ.through a = ρ.through b := ⟨b, hbF, rfl⟩
    refine ⟨if_pos hbF, (if_neg (hF b hbF)).trans ((dif_pos h).trans (congrArg f ?_))⟩
    exact hinj h.choose_spec.1 hbF h.choose_spec.2
  · have h₁ : b ∉ F := by
      rintro ⟨j, top', hb'⟩
      exact hd _ (eq_of_mem_legs hb' hb).1
    have h₂ : ¬∃ a ∈ F, ρ.through a = b := by
      rintro ⟨a, ⟨j, top', ha⟩, rfl⟩
      exact hd _ (eq_of_mem_legs (ρ.through_mem ha) hb).1
    exact (if_neg h₁).trans (dif_neg h₂)

end Labels

section Framed

variable {Γ : RibbonGraphB} {N p q : ℕ} (ρ : Route Γ N) (k : Fin N → Fin M)
  (c : (strands p : KirbyFeet M) ⟶ strands q) (W : Fin Γ.coupons → Arrow (KirbyFeet M))

open Classical in
/-- The number of strands at a leg of a coupon that is no foot: a ribbon of the curve ends there
with the new number of strands, and it starts there with the old one. -/
def Route.mark (b : Fin Γ.ribbons × Bool) : Option Bool :=
  if b.1 ∈ ρ.arcs then some (b.2 == Γ.dir b.1) else none

/-- The numbers `l` of strands at the legs of the coupons, and the colours `w` of the coupons for
these numbers, suit the numbers `x` of the ribbons: the coupons of the feet are the plugs of their
1-handles, with the same numbers at both feet, and the other coupons have the given colours `W`. -/
structure Route.IsFramed (x : Fin Γ.ribbons → Option Bool) (l : Fin Γ.ribbons × Bool → Option Bool)
    (w : ∀ d, CouponHom M p q l d) : Prop where
  through (j : Fin N) (top : Bool) : ∀ b ∈ Γ.legs (ρ.foot (j, false)) top,
    l (ρ.through b) = l b ∧ (l b = x b.1 ∨ l b = x (ρ.through b).1)
  mark (d : Fin Γ.coupons) (hd : ∀ i, ρ.foot i ≠ d) (top : Bool) :
    ∀ b ∈ Γ.legs d top, l b = ρ.mark b
  plug (i : Fin N × Bool) : w (ρ.foot i) = KirbyPlug.plug (k i.1) i.2 _ _
  other (d : Fin Γ.coupons) (hd : ∀ i, ρ.foot i ≠ d) : Arrow.mk (w d) = W d

variable {ρ k W} {x : Fin Γ.ribbons → Option Bool} {l l' : Fin Γ.ribbons × Bool → Option Bool}
  {w : ∀ d, CouponHom M p q l d} {w' : ∀ d, CouponHom M p q l' d}

/-- The colours of the coupons that are no feet do not depend on the numbers of strands at the legs
of the feet. -/
theorem Route.IsFramed.arrow_mk_stageHom_eq (h : ρ.IsFramed k W x l w)
    (h' : ρ.IsFramed k W x l' w') {d : Fin Γ.coupons} (hd : ∀ i, ρ.foot i ≠ d) :
    Arrow.mk (stageHom c x l (w d)) = Arrow.mk (stageHom c x l' (w' d)) :=
  arrow_mk_stageHom_congr c
    (fun top b hb => (h.mark d hd top b hb).trans (h'.mark d hd top b hb).symm)
    ((h.other d hd).trans (h'.other d hd).symm)

/-- The tensor product of the colours of the two feet of a 1-handle does not depend on the numbers
of strands at their legs. -/
theorem Route.IsFramed.arrow_mk_stageHom_mul (h : ρ.IsFramed k W x l w) (j : Fin N) :
    Arrow.mk (stageHom c x l (w (ρ.foot (j, false)))) *
        Arrow.mk (stageHom c x l (w (ρ.foot (j, true)))) =
      Arrow.mk (KirbyPlug.plug (k j) false
          ((Γ.legs (ρ.foot (j, false)) false).map fun b => width p q (x b.1)).sum
          ((Γ.legs (ρ.foot (j, false)) true).map fun b => width p q (x b.1)).sum) *
        Arrow.mk (footHom (k j) true (fun b => change c (x (ρ.through b).1) (x b.1))
          (Γ.legs (ρ.foot (j, false)) false).reverse
          (Γ.legs (ρ.foot (j, false)) true).reverse) := by
  have e : ∀ i, Arrow.mk (stageHom c x l (w (ρ.foot i))) =
      Arrow.mk (footHom (k i.1) i.2 (fun b : Fin Γ.ribbons × Bool => change c (x b.1) (l b))
        (Γ.legs (ρ.foot i) false) (Γ.legs (ρ.foot i) true)) := fun i => by
    rw [stageHom, h.plug]
    rfl
  have e' : ∀ top, (Γ.legs (ρ.foot (j, true)) top).map
      (fun b : Fin Γ.ribbons × Bool => Arrow.mk (change c (x b.1) (l b))) =
        ((Γ.legs (ρ.foot (j, false)) top).map ρ.through).reverse.map
          fun b : Fin Γ.ribbons × Bool => Arrow.mk (change c (x b.1) (l b)) := fun top => by
    rw [ρ.legs_foot]
  rw [e, e, arrow_mk_footHom_congr (k j) true (e' false) (e' true)]
  refine arrow_mk_footHom_mul c (k j) (x := fun b : Fin Γ.ribbons × Bool => x b.1) fun b hb => ?_
  obtain hb | hb := List.mem_append.1 hb
  exacts [h.through j false b hb, h.through j true b hb]

end Framed

/-- The value of a diagram at a stage of the walk does not depend on the numbers of strands at the
legs of the feet. -/
theorem presentedVal_stage_eq_of_isFramed {A B : Boundary (KirbyFeet M)} (hA : A.IsCentred)
    (hB : B.IsCentred) {D : Diagram A B} {N p q : ℕ} {ρ : Route D.graph N} {k : Fin N → Fin M}
    (c : (strands p : KirbyFeet M) ⟶ strands q) {W : Fin D.graph.coupons → Arrow (KirbyFeet M)}
    {x : Fin D.graph.ribbons → Option Bool} {l l' : Fin D.graph.ribbons × Bool → Option Bool}
    {w : ∀ d, CouponHom M p q l d} {w' : ∀ d, CouponHom M p q l' d}
    (h : ρ.IsFramed k W x l w) (h' : ρ.IsFramed k W x l' w')
    (hf : ∀ b, D.graph.IsFree b → strands (width p q (x b.1)) = D.colouring.ribbon b.1) :
    (recoloured D (stage c x l w) hf).presentedVal
        (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB =
      (recoloured D (stage c x l' w') hf).presentedVal
        (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB := by
  have e : ∀ (l) (w : ∀ d, CouponHom M p q l d) d,
      Arrow.mk ((stage c x l w).coupon d) = Arrow.mk (stageHom c x l (w d)) :=
    fun l w d => arrow_mk_coupon_bundleColouring _ _ d
  refine presentedVal_recoloured_eq_of_tensorHom_eq D _ hA hB ρ.foot_injective hf (fun d hd => ?_)
    fun j => ?_
  · exact (Arrow.mk_inj _ _).1
      ((e l w d).trans ((h.arrow_mk_stageHom_eq c h' hd).trans (e l' w' d).symm))
  · refine (Arrow.mk_inj (T := KirbyFeet M) _ _).1 ?_
    change Arrow.mk ((stage c x l w).coupon _) * Arrow.mk ((stage c x l w).coupon _) =
      Arrow.mk ((stage c x l' w').coupon _) * Arrow.mk ((stage c x l' w').coupon _)
    rw [e, e, e, e, h.arrow_mk_stageHom_mul, h'.arrow_mk_stageHom_mul]

section Steps

variable {Γ : RibbonGraphB} {N p q : ℕ} (ρ : Route Γ N) (k : Fin N → Fin M)

open Classical in
/-- The numbers of strands of the ribbons when the ribbons of the curve in `S` have been changed. -/
def Route.flag (S : Set (Fin Γ.ribbons)) (r : Fin Γ.ribbons) : Option Bool :=
  if r ∈ ρ.arcs then some (decide (r ∈ S)) else none

variable {ρ}

/-- A ribbon of the curve that has been changed has the new number of strands. -/
theorem Route.flag_of_mem {S : Set (Fin Γ.ribbons)} {r : Fin Γ.ribbons} (hr : r ∈ ρ.arcs)
    (h : r ∈ S) : ρ.flag S r = some true := by
  simp [Route.flag, hr, h]

/-- A ribbon of the curve that has not been changed has the old number of strands. -/
theorem Route.flag_of_notMem {S : Set (Fin Γ.ribbons)} {r : Fin Γ.ribbons} (hr : r ∈ ρ.arcs)
    (h : r ∉ S) : ρ.flag S r = some false := by
  simp [Route.flag, hr, h]

/-- The change of one ribbon leaves the numbers of strands of the other ribbons as they are. -/
theorem Route.flag_insert {S : Set (Fin Γ.ribbons)} {r r' : Fin Γ.ribbons} (h : r' ≠ r) :
    ρ.flag (insert r S) r' = ρ.flag S r' := by
  have e : (r' ∈ insert r S) = (r' ∈ S) := propext (Set.mem_insert_iff.trans (or_iff_right h))
  rw [Route.flag, Route.flag, e]

variable (ρ) {W : Fin Γ.coupons → Arrow (KirbyFeet M)}
  (hW : ∀ d, (∀ i, ρ.foot i ≠ d) →
    (W d).left = strands ((Γ.legs d false).map fun b => width p q (ρ.mark b)).sum ∧
      (W d).right = strands ((Γ.legs d true).map fun b => width p q (ρ.mark b)).sum)

include hW

/-- There are numbers of strands at the legs, and colours of the coupons, with given numbers `f` at
the first feet. They suit the ribbons if every `f b` is the number of strands of the ribbon at one
of the two feet. -/
theorem Route.exists_isFramed (f : Fin Γ.ribbons × Bool → Option Bool) :
    ∃ (l : Fin Γ.ribbons × Bool → Option Bool) (w : ∀ d, CouponHom M p q l d),
      (∀ j top, ∀ b ∈ Γ.legs (ρ.foot (j, false)) top, l b = f b ∧ l (ρ.through b) = f b) ∧
        ∀ x : Fin Γ.ribbons → Option Bool, (∀ j top, ∀ b ∈ Γ.legs (ρ.foot (j, false)) top,
          f b = x b.1 ∨ f b = x (ρ.through b).1) → ρ.IsFramed k W x l w := by
  obtain ⟨l, hl, hl'⟩ := ρ.exists_label f ρ.mark
  have hw : ∀ d : Fin Γ.coupons, ∃ w : CouponHom M p q l d,
      (∀ i, ρ.foot i = d → w = plug (k i.1) i.2 _ _) ∧
        ((∀ i, ρ.foot i ≠ d) → Arrow.mk w = W d) := fun d => by
    by_cases h : ∃ i, ρ.foot i = d
    · obtain ⟨i, rfl⟩ := h
      refine ⟨plug (k i.1) i.2 _ _, fun i' hi => ?_, fun h => absurd rfl (h i)⟩
      rw [ρ.foot_injective hi]
    · have hd := not_exists.1 h
      have e : ∀ top, (Γ.legs d top).map (fun b => width p q (l b)) =
          (Γ.legs d top).map fun b => width p q (ρ.mark b) := fun top =>
        List.map_congr_left fun b hb => by rw [hl' d hd top b hb]
      have e₀ := (hW d hd).1
      have e₁ := (hW d hd).2
      rw [← e] at e₀ e₁
      exact ⟨eqToHom e₀.symm ≫ (W d).hom ≫ eqToHom e₁, fun i hi => absurd hi (hd i), fun _ =>
        (Arrow.arrow_mk_eqToHom_comp _ _).trans (Arrow.arrow_mk_comp_eqToHom _ _)⟩
  choose w hw hw' using hw
  exact ⟨l, w, hl, fun x hx => ⟨fun j top b hb => by
    rw [(hl j top b hb).1, (hl j top b hb).2]
    exact ⟨rfl, hx j top b hb⟩, hl', fun i => hw _ i rfl, hw'⟩⟩

/-- If the ribbons of the curve beyond the ribbon `r` have been changed, then there are numbers of
strands at the legs that suit the ribbons before and after the change of `r`. -/
theorem Route.exists_isFramed_insert {S : Set (Fin Γ.ribbons)} {r : Fin Γ.ribbons}
    (hr : r ∈ ρ.arcs) (h₁ : ∀ a ∈ ρ.arcs, ρ.rank r < ρ.rank a → a ∈ S)
    (h₂ : ∀ a ∈ S, ρ.rank r ≤ ρ.rank a) :
    ∃ (l : Fin Γ.ribbons × Bool → Option Bool) (w : ∀ d, CouponHom M p q l d),
      ρ.IsFramed k W (ρ.flag S) l w ∧ ρ.IsFramed k W (ρ.flag (insert r S)) l w ∧
        l (r, Γ.dir r) = some true ∧ l (r, !Γ.dir r) = some false := by
  have hins := ρ.flag_of_mem hr (Set.mem_insert r S)
  have hlow : ∀ a ∈ ρ.arcs, ρ.rank a < ρ.rank r → ρ.flag (insert r S) a = some false :=
    fun a ha h => ρ.flag_of_notMem ha fun h' => by
      obtain rfl | h' := h'
      exacts [lt_irrefl _ h, absurd (h₂ a h') (not_le.2 h)]
  obtain ⟨l, w, hl, hx⟩ := ρ.exists_isFramed k (p := p) (q := q) hW fun b =>
    if b.2 = Γ.dir b.1 then ρ.flag (insert r S) b.1 else ρ.flag (insert r S) (ρ.through b).1
  have hframed := hx (ρ.flag (insert r S)) fun j top b _ => by
    by_cases h : b.2 = Γ.dir b.1
    exacts [Or.inl (if_pos h), Or.inr (if_neg h)]
  have hnot : ∀ e : Bool, ¬(!e) = e := by decide
  refine ⟨l, w, hx _ fun j top b hb => ?_, hframed, ?_, ?_⟩
  · by_cases hb' : b.1 ∈ ρ.arcs
    · have ht := (ρ.mem_arcs_iff j top b hb).2 hb'
      obtain ⟨e, -, hlt⟩ | ⟨e, -, hlt⟩ := ρ.rank_lt_rank j top b hb hb'
      · rw [if_pos e]
        by_cases hbr : b.1 = r
        · rw [hbr] at hlt ⊢
          exact Or.inr (hins.trans (ρ.flag_of_mem ht (h₁ _ ht hlt)).symm)
        · exact Or.inl (Route.flag_insert hbr)
      · rw [if_neg (by rw [e]; exact hnot _)]
        by_cases hbr : (ρ.through b).1 = r
        · rw [hbr] at hlt ⊢
          exact Or.inl (hins.trans (ρ.flag_of_mem hb' (h₁ _ hb' hlt)).symm)
        · exact Or.inr (Route.flag_insert hbr)
    · have ht := fun h => hb' ((ρ.mem_arcs_iff j top b hb).1 h)
      left
      simp only [Route.flag, if_neg hb', if_neg ht, ite_self]
  · obtain ⟨d, top, hd⟩ := ρ.exists_mem_legs r hr (Γ.dir r)
    by_cases hf : ∃ i, ρ.foot i = d
    · obtain ⟨⟨j, e⟩, rfl⟩ := hf
      cases e with
      | false => exact (hl j top _ hd).1.trans ((if_pos rfl).trans hins)
      | true =>
        rw [ρ.legs_foot, List.mem_reverse, List.mem_map] at hd
        obtain ⟨b, hb, e⟩ := hd
        have hb' := (ρ.mem_arcs_iff j top b hb).1 (by rw [e]; exact hr)
        obtain ⟨-, e', -⟩ | ⟨e', -, -⟩ := ρ.rank_lt_rank j top b hb hb'
        · rw [e] at e'
          exact absurd e'.symm (hnot _)
        · rw [← e, (hl j top b hb).2, if_neg (by rw [e']; exact hnot _), e]
          exact hins
    · refine (hframed.mark d (not_exists.1 hf) top _ hd).trans ?_
      simp [Route.mark, hr]
  · obtain ⟨d, top, hd⟩ := ρ.exists_mem_legs r hr (!Γ.dir r)
    by_cases hf : ∃ i, ρ.foot i = d
    · obtain ⟨⟨j, e⟩, rfl⟩ := hf
      cases e with
      | false =>
        obtain ⟨e', -, -⟩ | ⟨-, -, hlt⟩ := ρ.rank_lt_rank j top _ hd hr
        · exact absurd e' (hnot _)
        · exact (hl j top _ hd).1.trans ((if_neg (hnot _)).trans
            (hlow _ ((ρ.mem_arcs_iff j top _ hd).2 hr) hlt))
      | true =>
        rw [ρ.legs_foot, List.mem_reverse, List.mem_map] at hd
        obtain ⟨b, hb, e⟩ := hd
        have hb' := (ρ.mem_arcs_iff j top b hb).1 (by rw [e]; exact hr)
        obtain ⟨e', -, hlt⟩ | ⟨-, e', -⟩ := ρ.rank_lt_rank j top b hb hb'
        · rw [← e, (hl j top b hb).2, if_pos e']
          rw [e] at hlt
          exact hlow _ hb' hlt
        · rw [e] at e'
          exact absurd e' (hnot _)
    · refine (hframed.mark d (not_exists.1 hf) top _ hd).trans ?_
      simp [Route.mark, hr]

end Steps

end FurtherNotions.KirbyRoute
