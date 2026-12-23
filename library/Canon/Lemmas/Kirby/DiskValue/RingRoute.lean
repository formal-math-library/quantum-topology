/-
Curves of ribbons that run through dotted unknots.
-/
import Canon.Lemmas.FurtherNotions.KirbyRoute.Walk

/-!
# A morphism is led along a curve through dotted unknots

A ribbon diagram may have coupons which stand for dotted unknots: the strands below such a coupon go
on above it.  A morphism `c : strands p ⟶ strands q` may be led along a curve of ribbons which runs
through these coupons.  The numbers of strands of its ribbons change from `p` to `q` in doing so,
and the value of the diagram stays the same.

## Main definitions

* `Kirby.RingRoute`: curves of ribbons that run through dotted unknots.

## Main results

* `Kirby.RingRoute.presentedVal_eq`: two diagrams that differ by a morphism led along such a curve
  have the same value.
-/

open CategoryTheory MonoidalCategory DefectTQFT.RT FurtherNotions FurtherNotions.KirbyPlug
open FurtherNotions.KirbyRoute FurtherNotions.KirbyPlug.Enlargement
open RibbonGraphB hiding strands

noncomputable section

namespace Kirby

attribute [local instance] KirbyValue.rightRigidCategory arrowMonoid

/-- Ribbons of a ribbon graph that are run one after the other, through coupons which stand for
dotted unknots.  A ribbon that runs into such a coupon is followed by the ribbon that comes out of
it on the other side.  The curve starts and ends at other coupons, in one or several pieces. -/
structure RingRoute (Γ : RibbonGraphB) where
  /-- The coupons of the dotted unknots. -/
  rings : Set (Fin Γ.coupons)
  /-- The leg above a dotted unknot that goes on a leg below it. -/
  through : Fin Γ.ribbons × Bool → Fin Γ.ribbons × Bool
  legs_ring : ∀ d ∈ rings, Γ.legs d true = (Γ.legs d false).map through
  /-- The ribbons of the curve. -/
  arcs : Set (Fin Γ.ribbons)
  exists_mem_legs (r : Fin Γ.ribbons) (hr : r ∈ arcs) (e : Bool) : ∃ c top, (r, e) ∈ Γ.legs c top
  mem_arcs_iff : ∀ d ∈ rings, ∀ b ∈ Γ.legs d false, (through b).1 ∈ arcs ↔ b.1 ∈ arcs
  /-- The order in which the ribbons are run. -/
  rank : Fin Γ.ribbons → ℝ
  rank_lt_rank : ∀ d ∈ rings, ∀ b ∈ Γ.legs d false, b.1 ∈ arcs →
    b.2 = Γ.dir b.1 ∧ (through b).2 = !Γ.dir (through b).1 ∧ rank b.1 < rank (through b).1 ∨
      b.2 = !Γ.dir b.1 ∧ (through b).2 = Γ.dir (through b).1 ∧ rank (through b).1 < rank b.1

variable {M p q : ℕ}

/-- The dotted unknot round `n` strands. -/
def ringHom (n : ℕ) : (strands n : KirbyFeet M) ⟶ strands n :=
  (rings _).ring (strands n)

/-- A dotted unknot slides along Kirby tangles. -/
theorem comp_ringHom {m n : ℕ} (f : (strands m : KirbyFeet M) ⟶ strands n) :
    f ≫ ringHom n = ringHom m ≫ f :=
  (rings _).naturality f

section Stage

variable {Γ : RibbonGraphB} (c : (strands p : KirbyFeet M) ⟶ strands q)
  {x : Fin Γ.ribbons → Option Bool} {l : Fin Γ.ribbons × Bool → Option Bool} {d : Fin Γ.coupons}

/-- The coupon of a dotted unknot, with changes of the numbers of strands at its legs, depends on
the numbers of strands of the ribbons alone. -/
theorem arrow_mk_stageHom_ring {m : Fin Γ.ribbons × Bool → Fin Γ.ribbons × Bool}
    (hm : Γ.legs d true = (Γ.legs d false).map m) {w : CouponHom M p q l d} {n : ℕ}
    (hw : Arrow.mk w = Arrow.mk (ringHom n : (strands n : KirbyFeet M) ⟶ strands n))
    (h : ∀ b ∈ Γ.legs d false, l (m b) = l b ∧ (l b = x b.1 ∨ l b = x (m b).1)) :
    Arrow.mk (stageHom c x l w) = Arrow.mk (ringHom _ ≫
      rowHom (fun b : Fin Γ.ribbons × Bool => change c (x b.1) (x (m b).1)) (Γ.legs d false)) := by
  let A := rowHom (fun b : Fin Γ.ribbons × Bool => change c (x b.1) (l b)) (Γ.legs d false)
  let B := rowHom (fun b : Fin Γ.ribbons × Bool => change c (l b) (x (m b).1)) (Γ.legs d false)
  have hn : n = ((Γ.legs d false).map fun b => width p q (l b)).sum :=
    (congrArg (fun a : Arrow (KirbyFeet M) => a.left.base.ends) hw).symm
  have hB : Arrow.mk (rowHom (fun b : Fin Γ.ribbons × Bool => turned (change c (x b.1) (l b)))
      (Γ.legs d true)) = Arrow.mk B := by
    rw [arrow_mk_rowHom, arrow_mk_rowHom, hm, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun b hb => ?_)
    change Arrow.mk (turned (change c (x (m b).1) (l (m b)))) = _
    rw [turned_change, (h b hb).1]
  have e : Arrow.mk (A ≫ ringHom _ ≫ B) = Arrow.mk (ringHom _ ≫
      rowHom (fun b : Fin Γ.ribbons × Bool => change c (x b.1) (x (m b).1)) (Γ.legs d false)) := by
    rw [← Category.assoc, comp_ringHom, Category.assoc, rowHom_comp]
    refine arrow_mk_comp_congr rfl ?_
    rw [arrow_mk_rowHom, arrow_mk_rowHom]
    exact congrArg List.prod (List.map_congr_left fun b hb => by rw [change_comp c (h b hb).2])
  rw [← e]
  subst hn
  exact arrow_mk_comp_congr rfl (arrow_mk_comp_congr hw hB)

end Stage

namespace RingRoute

section Labels

variable {Γ : RibbonGraphB} (ρ : RingRoute Γ)

/-- The same curve without its passages through dotted unknots. -/
def toRoute : Route Γ 0 where
  foot i := i.1.elim0
  foot_injective i := i.1.elim0
  through := id
  legs_foot j := j.elim0
  arcs := ρ.arcs
  exists_mem_legs := ρ.exists_mem_legs
  mem_arcs_iff j := j.elim0
  rank := ρ.rank
  rank_lt_rank j := j.elim0

/-- A leg below a dotted unknot goes on in a leg above it. -/
theorem through_mem {d : Fin Γ.coupons} (hd : d ∈ ρ.rings) {b : Fin Γ.ribbons × Bool}
    (hb : b ∈ Γ.legs d false) : ρ.through b ∈ Γ.legs d true := by
  rw [ρ.legs_ring d hd]
  exact List.mem_map_of_mem hb

/-- There are functions on the legs with prescribed values below each dotted unknot, the same values
above it, and prescribed values at the other coupons. -/
theorem exists_label {T : Type*} (f g : Fin Γ.ribbons × Bool → T) :
    ∃ l : Fin Γ.ribbons × Bool → T,
      (∀ d ∈ ρ.rings, ∀ b ∈ Γ.legs d false, l b = f b ∧ l (ρ.through b) = f b) ∧
        ∀ d ∉ ρ.rings, ∀ top, ∀ b ∈ Γ.legs d top, l b = g b := by
  classical
  let F : Set (Fin Γ.ribbons × Bool) := {b | ∃ d ∈ ρ.rings, b ∈ Γ.legs d false}
  have hF : ∀ b ∈ F, ρ.through b ∉ F := by
    rintro b ⟨d, hd, hb⟩ ⟨d', hd', hb'⟩
    simpa using (eq_of_mem_legs (ρ.through_mem hd hb) hb').2
  have hinj : Set.InjOn ρ.through F := by
    rintro a ⟨d, hd, ha⟩ b ⟨d', hd', hb⟩ hab
    obtain ⟨rfl, -⟩ := eq_of_mem_legs (ρ.through_mem hd ha) (hab ▸ ρ.through_mem hd' hb)
    have hn := Γ.legs_nodup d true
    rw [ρ.legs_ring d hd] at hn
    exact List.inj_on_of_nodup_map hn ha hb hab
  refine ⟨fun b => if b ∈ F then f b else if h : ∃ a ∈ F, ρ.through a = b then f h.choose else g b,
    fun d hd b hb => ?_, fun d hd top b hb => ?_⟩
  · have hbF : b ∈ F := ⟨d, hd, hb⟩
    have h : ∃ a ∈ F, ρ.through a = ρ.through b := ⟨b, hbF, rfl⟩
    refine ⟨if_pos hbF, (if_neg (hF b hbF)).trans ((dif_pos h).trans (congrArg f ?_))⟩
    exact hinj h.choose_spec.1 hbF h.choose_spec.2
  · have h₁ : b ∉ F := by
      rintro ⟨d', hd', hb'⟩
      exact hd ((eq_of_mem_legs hb hb').1 ▸ hd')
    have h₂ : ¬∃ a ∈ F, ρ.through a = b := by
      rintro ⟨a, ⟨d', hd', ha⟩, rfl⟩
      exact hd ((eq_of_mem_legs hb (ρ.through_mem hd' ha)).1 ▸ hd')
    exact (if_neg h₁).trans (dif_neg h₂)

end Labels

section Framed

variable {Γ : RibbonGraphB} (ρ : RingRoute Γ) (W : Fin Γ.coupons → Arrow (KirbyFeet M))

/-- The numbers `l` of strands at the legs of the coupons, and the colours `w` of the coupons for
these numbers, suit the numbers `x` of the ribbons: the dotted unknots have the same numbers below
and above, and the other coupons have the given colours `W`. -/
structure IsFramed (x : Fin Γ.ribbons → Option Bool) (l : Fin Γ.ribbons × Bool → Option Bool)
    (w : ∀ d, CouponHom M p q l d) : Prop where
  through : ∀ d ∈ ρ.rings, ∀ b ∈ Γ.legs d false,
    l (ρ.through b) = l b ∧ (l b = x b.1 ∨ l b = x (ρ.through b).1)
  mark : ∀ d ∉ ρ.rings, ∀ top, ∀ b ∈ Γ.legs d top, l b = ρ.toRoute.mark b
  ring : ∀ d ∈ ρ.rings, ∃ n,
    Arrow.mk (w d) = Arrow.mk (ringHom n : (strands n : KirbyFeet M) ⟶ strands n)
  other : ∀ d ∉ ρ.rings, Arrow.mk (w d) = W d

variable {ρ W} (c : (strands p : KirbyFeet M) ⟶ strands q) {x : Fin Γ.ribbons → Option Bool}
  {l l' : Fin Γ.ribbons × Bool → Option Bool} {w : ∀ d, CouponHom M p q l d}
  {w' : ∀ d, CouponHom M p q l' d}

/-- The colouring at a stage of the walk does not depend on the numbers of strands at the legs of
the dotted unknots. -/
theorem IsFramed.stage_eq (h : ρ.IsFramed W x l w) (h' : ρ.IsFramed W x l' w') :
    stage c x l w = stage c x l' w' := by
  refine colouring_ext rfl fun d => ?_
  refine (arrow_mk_coupon_bundleColouring _ _ d).trans
    (Eq.trans ?_ (arrow_mk_coupon_bundleColouring _ _ d).symm)
  by_cases hd : d ∈ ρ.rings
  · obtain ⟨n, hn⟩ := h.ring d hd
    obtain ⟨n', hn'⟩ := h'.ring d hd
    exact (arrow_mk_stageHom_ring c (ρ.legs_ring d hd) hn (h.through d hd)).trans
      (arrow_mk_stageHom_ring c (ρ.legs_ring d hd) hn' (h'.through d hd)).symm
  · exact arrow_mk_stageHom_congr c
      (fun top b hb => (h.mark d hd top b hb).trans (h'.mark d hd top b hb).symm)
      ((h.other d hd).trans (h'.other d hd).symm)

variable (ρ)
  (hW : ∀ d ∉ ρ.rings,
    (W d).left = strands ((Γ.legs d false).map fun b => width p q (ρ.toRoute.mark b)).sum ∧
      (W d).right = strands ((Γ.legs d true).map fun b => width p q (ρ.toRoute.mark b)).sum)

include hW

/-- There are numbers of strands at the legs, and colours of the coupons, with given numbers `f`
below the dotted unknots. They suit the ribbons if every `f b` is the number of strands of the
ribbon on one of the two sides. -/
theorem exists_isFramed (f : Fin Γ.ribbons × Bool → Option Bool) :
    ∃ (l : Fin Γ.ribbons × Bool → Option Bool) (w : ∀ d, CouponHom M p q l d),
      (∀ d ∈ ρ.rings, ∀ b ∈ Γ.legs d false, l b = f b ∧ l (ρ.through b) = f b) ∧
        ∀ x : Fin Γ.ribbons → Option Bool, (∀ d ∈ ρ.rings, ∀ b ∈ Γ.legs d false,
          f b = x b.1 ∨ f b = x (ρ.through b).1) → ρ.IsFramed W x l w := by
  obtain ⟨l, hl, hl'⟩ := ρ.exists_label f ρ.toRoute.mark
  have hw : ∀ d : Fin Γ.coupons, ∃ w : CouponHom M p q l d,
      (d ∈ ρ.rings → ∃ n,
        Arrow.mk w = Arrow.mk (ringHom n : (strands n : KirbyFeet M) ⟶ strands n)) ∧
        (d ∉ ρ.rings → Arrow.mk w = W d) := fun d => by
    by_cases hd : d ∈ ρ.rings
    · have e : ((Γ.legs d true).map fun b => width p q (l b)).sum =
          ((Γ.legs d false).map fun b => width p q (l b)).sum := by
        rw [ρ.legs_ring d hd, List.map_map]
        refine congrArg List.sum (List.map_congr_left fun b hb => congrArg (width p q) ?_)
        exact (hl d hd b hb).2.trans (hl d hd b hb).1.symm
      exact ⟨ringHom _ ≫ eqToHom (congrArg strands e.symm),
        fun _ => ⟨_, Arrow.arrow_mk_comp_eqToHom _ _⟩, fun h => absurd hd h⟩
    · have e : ∀ top, (Γ.legs d top).map (fun b => width p q (l b)) =
          (Γ.legs d top).map fun b => width p q (ρ.toRoute.mark b) := fun top =>
        List.map_congr_left fun b hb => by rw [hl' d hd top b hb]
      have e₀ := (hW d hd).1
      have e₁ := (hW d hd).2
      rw [← e] at e₀ e₁
      exact ⟨eqToHom e₀.symm ≫ (W d).hom ≫ eqToHom e₁, fun h => absurd h hd, fun _ =>
        (Arrow.arrow_mk_eqToHom_comp _ _).trans (Arrow.arrow_mk_comp_eqToHom _ _)⟩
  choose w hw hw' using hw
  exact ⟨l, w, hl, fun x hx => ⟨fun d hd b hb => by
    rw [(hl d hd b hb).1, (hl d hd b hb).2]
    exact ⟨rfl, hx d hd b hb⟩, hl', hw, hw'⟩⟩

/-- If the ribbons of the curve beyond the ribbon `r` have been changed, then there are numbers of
strands at the legs that suit the ribbons before and after the change of `r`. -/
theorem exists_isFramed_insert {S : Set (Fin Γ.ribbons)} {r : Fin Γ.ribbons}
    (hr : r ∈ ρ.arcs) (h₁ : ∀ a ∈ ρ.arcs, ρ.rank r < ρ.rank a → a ∈ S)
    (h₂ : ∀ a ∈ S, ρ.rank r ≤ ρ.rank a) :
    ∃ (l : Fin Γ.ribbons × Bool → Option Bool) (w : ∀ d, CouponHom M p q l d),
      ρ.IsFramed W (ρ.toRoute.flag S) l w ∧ ρ.IsFramed W (ρ.toRoute.flag (insert r S)) l w ∧
        l (r, Γ.dir r) = some true ∧ l (r, !Γ.dir r) = some false := by
  have hr' : r ∈ ρ.toRoute.arcs := hr
  have hins := ρ.toRoute.flag_of_mem hr' (Set.mem_insert r S)
  have hlow : ∀ a ∈ ρ.arcs, ρ.rank a < ρ.rank r → ρ.toRoute.flag (insert r S) a = some false :=
    fun a ha h => ρ.toRoute.flag_of_notMem ha fun h' => by
      obtain rfl | h' := h'
      exacts [lt_irrefl _ h, absurd (h₂ a h') (not_le.2 h)]
  obtain ⟨l, w, hl, hx⟩ := ρ.exists_isFramed (p := p) (q := q) hW fun b =>
    if b.2 = Γ.dir b.1 then ρ.toRoute.flag (insert r S) b.1
      else ρ.toRoute.flag (insert r S) (ρ.through b).1
  have hframed := hx (ρ.toRoute.flag (insert r S)) fun d _ b _ => by
    by_cases h : b.2 = Γ.dir b.1
    exacts [Or.inl (if_pos h), Or.inr (if_neg h)]
  have hnot : ∀ e : Bool, ¬(!e) = e := by decide
  refine ⟨l, w, hx _ fun d hd b hb => ?_, hframed, ?_, ?_⟩
  · by_cases hb' : b.1 ∈ ρ.arcs
    · have ht := (ρ.mem_arcs_iff d hd b hb).2 hb'
      obtain ⟨e, -, hlt⟩ | ⟨e, -, hlt⟩ := ρ.rank_lt_rank d hd b hb hb'
      · rw [if_pos e]
        by_cases hbr : b.1 = r
        · rw [hbr] at hlt ⊢
          exact Or.inr (hins.trans (ρ.toRoute.flag_of_mem ht (h₁ _ ht hlt)).symm)
        · exact Or.inl (Route.flag_insert hbr)
      · rw [if_neg (by rw [e]; exact hnot _)]
        by_cases hbr : (ρ.through b).1 = r
        · rw [hbr] at hlt ⊢
          exact Or.inl (hins.trans (ρ.toRoute.flag_of_mem hb' (h₁ _ hb' hlt)).symm)
        · exact Or.inr (Route.flag_insert hbr)
    · have ht := fun h => hb' ((ρ.mem_arcs_iff d hd b hb).1 h)
      left
      have e₁ : b.1 ∉ ρ.toRoute.arcs := hb'
      have e₂ : (ρ.through b).1 ∉ ρ.toRoute.arcs := ht
      simp only [Route.flag, if_neg e₁, if_neg e₂, ite_self]
  · obtain ⟨d, top, hb⟩ := ρ.exists_mem_legs r hr (Γ.dir r)
    by_cases hd : d ∈ ρ.rings
    · cases top with
      | false => exact (hl d hd _ hb).1.trans ((if_pos rfl).trans hins)
      | true =>
        rw [ρ.legs_ring d hd, List.mem_map] at hb
        obtain ⟨b, hb, e⟩ := hb
        have hb' := (ρ.mem_arcs_iff d hd b hb).1 (by rw [e]; exact hr)
        obtain ⟨-, e', -⟩ | ⟨e', -, -⟩ := ρ.rank_lt_rank d hd b hb hb'
        · rw [e] at e'
          exact absurd e'.symm (hnot _)
        · rw [← e, (hl d hd b hb).2, if_neg (by rw [e']; exact hnot _), e]
          exact hins
    · refine (hframed.mark d hd top _ hb).trans ?_
      simp [Route.mark, hr']
  · obtain ⟨d, top, hb⟩ := ρ.exists_mem_legs r hr (!Γ.dir r)
    by_cases hd : d ∈ ρ.rings
    · cases top with
      | false =>
        obtain ⟨e', -, -⟩ | ⟨-, -, hlt⟩ := ρ.rank_lt_rank d hd _ hb hr
        · exact absurd e' (hnot _)
        · exact (hl d hd _ hb).1.trans ((if_neg (hnot _)).trans
            (hlow _ ((ρ.mem_arcs_iff d hd _ hb).2 hr) hlt))
      | true =>
        rw [ρ.legs_ring d hd, List.mem_map] at hb
        obtain ⟨b, hb, e⟩ := hb
        have hb' := (ρ.mem_arcs_iff d hd b hb).1 (by rw [e]; exact hr)
        obtain ⟨e', -, hlt⟩ | ⟨-, e', -⟩ := ρ.rank_lt_rank d hd b hb hb'
        · rw [← e, (hl d hd b hb).2, if_pos e']
          rw [e] at hlt
          exact hlow _ hb' hlt
        · rw [e] at e'
          exact absurd e' (hnot _)
    · refine (hframed.mark d hd top _ hb).trans ?_
      simp [Route.mark, hr']

end Framed

section Walk

variable {A B : Boundary (KirbyFeet M)} (hA : A.IsCentred) (hB : B.IsCentred) {D : Diagram A B}
  (c : (strands p : KirbyFeet M) ⟶ strands q) {ρ : RingRoute D.graph}
  {W : Fin D.graph.coupons → Arrow (KirbyFeet M)}
  (hW : ∀ d ∉ ρ.rings,
    (W d).left = strands ((D.graph.legs d false).map fun b => width p q (ρ.toRoute.mark b)).sum ∧
      (W d).right = strands ((D.graph.legs d true).map fun b => width p q (ρ.toRoute.mark b)).sum)

/-- Diagrams with equal colourings have the same value. -/
theorem presentedVal_congr {κ₀ κ₁ : D.graph.Colouring (KirbyFeet M)} (h : κ₀ = κ₁) (h₀ h₁) :
    (recoloured D κ₀ h₀).presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB =
      (recoloured D κ₁ h₁).presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB := by
  subst h
  rfl

include hW

/-- The walk along the curve, from the end of the curve up to the ribbons in `S`. -/
theorem presentedVal_stage_flag_eq
    (hD : ∀ b, D.graph.IsFree b → D.colouring.ribbon b.1 = strands 1)
    {l' w'} (h' : ρ.IsFramed W (ρ.toRoute.flag ∅) l' w') (S : Set (Fin D.graph.ribbons))
    (hS : S ⊆ ρ.arcs) (hup : ∀ a ∈ S, ∀ b ∈ ρ.arcs, b ∉ S → ρ.rank b ≤ ρ.rank a) :
    ∀ {l w}, ρ.IsFramed W (ρ.toRoute.flag S) l w →
    (recoloured D (stage c (ρ.toRoute.flag S) l w) (Route.strands_width_flag hD S)).presentedVal
        (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB =
      (recoloured D (stage c (ρ.toRoute.flag ∅) l' w')
        (Route.strands_width_flag hD ∅)).presentedVal
          (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB := by
  induction hn : S.ncard generalizing S with
  | zero =>
    intro l w h
    obtain rfl := (Set.ncard_eq_zero S.toFinite).1 hn
    exact presentedVal_congr hA hB (h.stage_eq c h') _ _
  | succ n ih =>
    intro l w h
    have hne : S.Nonempty := (Set.ncard_pos S.toFinite).1 (by omega)
    obtain ⟨r, hr, hmin⟩ := Set.exists_min_image S ρ.rank S.toFinite hne
    have hSr : insert r (S \ {r}) = S := Set.insert_sdiff_self_of_mem hr
    have h₁ : ∀ a ∈ ρ.arcs, ρ.rank r < ρ.rank a → a ∈ S \ {r} := fun a ha hlt => by
      refine ⟨by_contra fun h => absurd (hup r hr a ha h) (not_le.2 hlt), ?_⟩
      rintro rfl
      exact lt_irrefl _ hlt
    obtain ⟨l₁, w₁, e₁, e₂, hl₁, hl₀⟩ := ρ.exists_isFramed_insert hW (hS hr) h₁
      fun a ha => hmin a ha.1
    have step := ih (S \ {r}) (fun a ha => hS ha.1) (fun a ha b hb hb' => ?_) ?_ e₁
    · rw [hSr] at e₂
      refine (presentedVal_congr hA hB (h.stage_eq c e₂) _ (Route.strands_width_flag hD S)).trans
        (Eq.trans ?_ step)
      refine (presentedVal_stage_eq hA hB c (ρ.exists_mem_legs r (hS hr)) (fun r' hr' => ?_)
        (ρ.toRoute.flag_of_notMem (hS hr) fun h => h.2 rfl) (ρ.toRoute.flag_of_mem (hS hr) hr)
          hl₁ hl₀ _ _).symm
      conv_lhs => rw [← hSr]
      exact Route.flag_insert hr'
    · by_cases hbr : b = r
      · rw [hbr]
        exact hmin a ha.1
      · exact hup a ha.1 b hb fun h => hb' ⟨h, hbr⟩
    · rw [Set.ncard_sdiff_singleton_of_mem hr]
      omega

/-- A colouring with dotted unknots is a stage of the walk, if the colours of the other coupons are
those of this stage. -/
theorem exists_eq_stage {S : Set (Fin D.graph.ribbons)}
    (hS : ∀ d ∈ ρ.rings, ∀ b ∈ D.graph.legs d false,
      ρ.toRoute.flag S (ρ.through b).1 = ρ.toRoute.flag S b.1)
    {κ : D.graph.Colouring (KirbyFeet M)}
    (h₁ : κ.ribbon = fun r => strands (width p q (ρ.toRoute.flag S r)))
    (h₂ : ∀ d ∈ ρ.rings, ∃ n,
      Arrow.mk (κ.coupon d) = Arrow.mk (ringHom n : (strands n : KirbyFeet M) ⟶ strands n))
    (h₃ : ∀ d ∉ ρ.rings, ∃ w, Arrow.mk w = W d ∧
      Arrow.mk (κ.coupon d) = Arrow.mk (stageHom (d := d) c (ρ.toRoute.flag S) ρ.toRoute.mark w)) :
    ∃ l w, ρ.IsFramed W (ρ.toRoute.flag S) l w ∧ κ = stage c (ρ.toRoute.flag S) l w := by
  obtain ⟨l, w, hl, hx⟩ := ρ.exists_isFramed (p := p) (q := q) hW fun b => ρ.toRoute.flag S b.1
  have hframed := hx (ρ.toRoute.flag S) fun _ _ _ _ => Or.inl rfl
  refine ⟨l, w, hframed, colouring_ext h₁ fun d => ?_⟩
  refine Eq.trans ?_ (arrow_mk_coupon_bundleColouring _ _ d).symm
  by_cases hd : d ∈ ρ.rings
  · obtain ⟨n, hn⟩ := hframed.ring d hd
    obtain ⟨n', hn'⟩ := h₂ d hd
    rw [arrow_mk_stageHom_ring c (ρ.legs_ring d hd) hn (hframed.through d hd), hn']
    have e : n' = ((D.graph.legs d false).map fun b =>
        width p q (ρ.toRoute.flag S b.1)).sum := by
      have e₁ := congrArg (fun a : Arrow (KirbyFeet M) => a.left.base.ends) hn'
      have e₂ : D.graph.baseColour κ.ribbon d false = strands ((D.graph.legs d false).map fun b =>
          width p q (ρ.toRoute.flag S b.1)).sum := by
        rw [h₁]
        exact baseColour_strands _ _ false
      exact e₁.symm.trans (congrArg (fun X : KirbyFeet M => X.base.ends) e₂)
    subst e
    have e : Arrow.mk (rowHom (fun b : Fin D.graph.ribbons × Bool => change c
        (ρ.toRoute.flag S b.1) (ρ.toRoute.flag S (ρ.through b).1)) (D.graph.legs d false)) =
          Arrow.mk (𝟙 (strands ((D.graph.legs d false).map fun b =>
            width p q (ρ.toRoute.flag S b.1)).sum : KirbyFeet M)) := by
      rw [← rowHom_id (fun b : Fin D.graph.ribbons × Bool => width p q (ρ.toRoute.flag S b.1)),
        arrow_mk_rowHom, arrow_mk_rowHom]
      exact congrArg List.prod (List.map_congr_left fun b hb => by rw [hS d hd b hb, change_self])
    exact (congrArg Arrow.mk (Category.comp_id _).symm).trans (arrow_mk_comp_congr rfl e).symm
  · obtain ⟨v, hv, e⟩ := h₃ d hd
    exact e.trans (arrow_mk_stageHom_congr c (fun top b hb => (hframed.mark d hd top b hb).symm)
      (hv.trans (hframed.other d hd).symm))

omit hW

/-- **A morphism is led along a curve through dotted unknots**: the value of the diagram stays the
same. The ribbons of the curve have `p` strands before and `q` strands afterwards, the other ribbons
have one strand, and the coupons that stand for no dotted unknot are changed where the curve starts
and ends. -/
theorem presentedVal_eq (ρ : RingRoute D.graph) {κ : D.graph.Colouring (KirbyFeet M)}
    (h : ∀ b, D.graph.IsFree b → κ.ribbon b.1 = D.colouring.ribbon b.1)
    (hp : ∀ r ∈ ρ.arcs, D.colouring.ribbon r = strands p)
    (hq : ∀ r ∈ ρ.arcs, κ.ribbon r = strands q)
    (h₁ : ∀ r ∉ ρ.arcs, D.colouring.ribbon r = strands 1 ∧ κ.ribbon r = strands 1)
    (hf : ∀ d ∈ ρ.rings,
      (∃ n, Arrow.mk (D.colouring.coupon d) =
        Arrow.mk (ringHom n : (strands n : KirbyFeet M) ⟶ strands n)) ∧
        ∃ n, Arrow.mk (κ.coupon d) =
          Arrow.mk (ringHom n : (strands n : KirbyFeet M) ⟶ strands n))
    (ho : ∀ d ∉ ρ.rings,
      ρ.toRoute.IsMoved c d (Arrow.mk (D.colouring.coupon d)) (Arrow.mk (κ.coupon d))) :
    D.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB =
      (recoloured D κ h).presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB := by
  classical
  choose w hw hw' using ho
  let W : Fin D.graph.coupons → Arrow (KirbyFeet M) := fun d =>
    if hd : d ∉ ρ.rings then Arrow.mk (w d hd) else Arrow.mk (𝟙 (𝟙_ _))
  have hWd : ∀ d hd, W d = Arrow.mk (w d hd) := fun d hd => dif_pos hd
  have hW : ∀ d ∉ ρ.rings,
      (W d).left = strands ((D.graph.legs d false).map fun b => width p q (ρ.toRoute.mark b)).sum ∧
      (W d).right = strands ((D.graph.legs d true).map fun b => width p q (ρ.toRoute.mark b)).sum :=
    fun d hd => by
      rw [hWd d hd]
      exact ⟨rfl, rfl⟩
  have hS : ∀ S, S = ∅ ∨ S = ρ.arcs → ∀ d ∈ ρ.rings, ∀ b ∈ D.graph.legs d false,
      ρ.toRoute.flag S (ρ.through b).1 = ρ.toRoute.flag S b.1 := fun S hS d hd b hb => by
    have h2 := ρ.mem_arcs_iff d hd b hb
    have h3 : ρ.toRoute.arcs = ρ.arcs := rfl
    obtain rfl | rfl := hS <;> simp [Route.flag, h3, h2]
  have hfree : ∀ b, D.graph.IsFree b → D.colouring.ribbon b.1 = strands 1 := fun b hb =>
    (h₁ b.1 fun hr => by
      obtain ⟨c, top, h'⟩ := ρ.exists_mem_legs b.1 hr b.2
      exact hb.2 c top h').1
  obtain ⟨l₀, w₀, hl₀, e₀⟩ := exists_eq_stage c hW (hS ∅ (Or.inl rfl))
    (κ := D.colouring) (funext fun r => by
      by_cases hr : r ∈ ρ.arcs
      · rw [hp r hr, ρ.toRoute.flag_of_notMem hr (Set.notMem_empty r)]
        rfl
      · have hr' : r ∉ ρ.toRoute.arcs := hr
        rw [(h₁ r hr).1, Route.flag, if_neg hr']
        rfl) (fun d hd => (hf d hd).1) fun d hd => ⟨w d hd, (hWd d hd).symm, hw d hd⟩
  obtain ⟨l₁, w₁, hl₁, e₁⟩ := exists_eq_stage c hW (hS _ (Or.inr rfl)) (κ := κ)
    (funext fun r => by
      by_cases hr : r ∈ ρ.arcs
      · rw [hq r hr, ρ.toRoute.flag_of_mem hr hr]
        rfl
      · have hr' : r ∉ ρ.toRoute.arcs := hr
        rw [(h₁ r hr).2, Route.flag, if_neg hr']
        rfl) (fun d hd => (hf d hd).2) fun d hd => ⟨w d hd, (hWd d hd).symm, hw' d hd⟩
  have key := presentedVal_stage_flag_eq hA hB c hW hfree hl₀ ρ.arcs subset_rfl
    (fun a _ b hb hb' => absurd hb hb') hl₁
  exact (presentedVal_congr hA hB e₀ (fun _ _ => rfl) (Route.strands_width_flag hfree ∅)).trans
    (key.symm.trans (presentedVal_congr hA hB e₁ h (Route.strands_width_flag hfree ρ.arcs)).symm)

end Walk

end RingRoute

end Kirby

end
