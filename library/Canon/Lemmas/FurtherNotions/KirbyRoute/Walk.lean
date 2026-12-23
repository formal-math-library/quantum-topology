/-
Morphisms that are led along a curve through the feet of 1-handles.
-/
import Canon.Lemmas.FurtherNotions.KirbyPair.SlidRibbon
import Canon.Lemmas.FurtherNotions.KirbyRoute.Moved

/-!
# A morphism is led along a curve through the feet of 1-handles

A coupon with one strand below and one above it may slide along a ribbon. In the picture of a link
that runs over 1-handles, it may also slide through the feet of the 1-handles: it vanishes at one
foot and comes out of the other one. So a morphism `c : strands p ⟶ strands q` can be led along a
whole curve of ribbons, whose numbers of strands change from `p` to `q` in doing so, and the value
of the diagram stays the same.

## Main results

* `FurtherNotions.KirbyRoute.Route.presentedVal_eq`: two diagrams that differ by a morphism led along a
  curve through the feet of 1-handles have the same value.
-/

open CategoryTheory MonoidalCategory Kirby DefectTQFT.RT FurtherNotions.KirbyPlug
open RibbonGraphB hiding strands
open Enlargement

noncomputable section

namespace FurtherNotions.KirbyRoute

attribute [local instance] KirbyValue.rightRigidCategory arrowMonoid

variable {M : ℕ} {A B : Boundary (KirbyFeet M)} (hA : A.IsCentred) (hB : B.IsCentred)
  {D : Diagram A B} {N p q : ℕ} (c : (strands p : KirbyFeet M) ⟶ strands q)

section Slide

variable {x x' : Fin D.graph.ribbons → Option Bool}
  {l : Fin D.graph.ribbons × Bool → Option Bool} {w : ∀ d, CouponHom M p q l d}

/-- The value stays the same if the number of strands of one ribbon is changed: the morphism slides
along this ribbon. -/
theorem presentedVal_stage_eq {r : Fin D.graph.ribbons}
    (hr : ∀ e, ∃ c top, (r, e) ∈ D.graph.legs c top) (hx : ∀ r', r' ≠ r → x' r' = x r')
    (h₀ : x r = some false) (h₁ : x' r = some true) (hl₁ : l (r, D.graph.dir r) = some true)
    (hl₀ : l (r, !D.graph.dir r) = some false) (h) (h') :
    (recoloured D (stage c x l w) h).presentedVal
        (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB =
      (recoloured D (stage c x' l w) h').presentedVal
        (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB := by
  obtain ⟨hcov, hfree, e⟩ := exists_recolour_eq (recoloured D (stage c x l w) h)
    (stage c x' l w) (fun b hb => (h' b hb).trans (h b hb).symm)
  refine (KirbyPair.presentedVal_eq_of_slid _ hA hB (recoloured D (stage c x l w) h)
    (stage c x' l w) hcov hfree hr
    (fun r' hr' => congrArg (fun s => strands (width p q s)) (hx r' hr'))
    (change c (x r) (x' r)) fun d => ?_).trans
      (congrArg (fun E : Diagram A B => E.presentedVal
        (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB) e)
  -- the numbers of strands between the changes at the ends of `r` and the other ones
  let y : Fin D.graph.ribbons × Bool → Option Bool := fun b => if b.1 = r then l b else x b.1
  have hy : ∀ b, b.1 ≠ r → y b = x b.1 ∧ y b = x' b.1 := fun b hb =>
    ⟨if_neg hb, (if_neg hb).trans (hx b.1 hb).symm⟩
  have hy' : ∀ b, b.1 = r → y b = l b := fun b hb => if_pos hb
  have hch : ∀ (z : Fin D.graph.ribbons → Option Bool), (∀ b, b.1 ≠ r → y b = z b.1) → ∀ b,
      change c (z b.1) (y b) ≫ change c (y b) (l b) = change c (z b.1) (l b) := fun z hz b =>
    change_comp c (if hb : b.1 = r then Or.inr (hy' b hb) else Or.inl (hz b hb))
  let α := fun z : Fin D.graph.ribbons → Option Bool =>
    rowHom (fun b => change c (z b.1) (y b)) (D.graph.legs d false)
  let β := fun z : Fin D.graph.ribbons → Option Bool =>
    rowHom (fun b => turned (change c (z b.1) (y b))) (D.graph.legs d true)
  let μ := rowHom (fun b => change c (y b) (l b)) (D.graph.legs d false) ≫ w d ≫
    rowHom (fun b => turned (change c (y b) (l b))) (D.graph.legs d true)
  have key : ∀ z : Fin D.graph.ribbons → Option Bool, (∀ b, b.1 ≠ r → y b = z b.1) →
      stageHom c z l (w d) = α z ≫ μ ≫ β z := fun z hz => by
    have h₁ := rowHom_comp (fun b : Fin D.graph.ribbons × Bool => change c (z b.1) (y b))
      (fun b => change c (y b) (l b)) (D.graph.legs d false)
    have h₂ := rowHom_comp (fun b : Fin D.graph.ribbons × Bool => turned (change c (y b) (l b)))
      (fun b => turned (change c (z b.1) (y b))) (D.graph.legs d true)
    simp only [← turned_comp, hch z hz] at h₁ h₂
    simp only [α, β, μ, Category.assoc, h₂, reassoc_of% h₁]
    rfl
  have hid : ∀ (z : Fin D.graph.ribbons → Option Bool) (b) (below : Bool), y b = z b.1 →
      Arrow.mk (change c (z b.1) (y b)) = Arrow.mk (𝟙 (D.graph.legColour
        (fun r => (strands (width p q (z r)) : KirbyFeet M)) below b)) := fun z b below hz => by
    rw [hz, change_self, legColour_strands]
  have hid' : ∀ (z : Fin D.graph.ribbons → Option Bool) (b) (below : Bool), y b = z b.1 →
      Arrow.mk (turned (change c (z b.1) (y b))) = Arrow.mk (𝟙 (D.graph.legColour
        (fun r => (strands (width p q (z r)) : KirbyFeet M)) below b)) := fun z b below hz => by
    rw [hz, change_self, turned_id, legColour_strands]
  have hbase : ∀ b : Fin D.graph.ribbons × Bool, b.1 = r → b = (r, D.graph.dir r) ∨
      b = (r, !D.graph.dir r) := by
    rintro ⟨_, e⟩ rfl
    cases e <;> cases D.graph.dir _ <;> simp
  have hy₀ : ∀ b, b ≠ (r, D.graph.dir r) → y b = x b.1 := fun b hb => by
    by_cases hbr : b.1 = r
    · obtain rfl := (hbase b hbr).resolve_left hb
      exact (hy' _ rfl).trans (hl₀.trans h₀.symm)
    · exact (hy b hbr).1
  have hy₁ : ∀ b, b ≠ (r, !D.graph.dir r) → y b = x' b.1 := fun b hb => by
    by_cases hbr : b.1 = r
    · obtain rfl := (hbase b hbr).resolve_right hb
      exact (hy' _ rfl).trans (hl₁.trans h₁.symm)
    · exact (hy b hbr).2
  have hend : y (r, D.graph.dir r) = x' r := (hy' _ rfl).trans (hl₁.trans h₁.symm)
  have hstart : y (r, !D.graph.dir r) = x r := (hy' _ rfl).trans (hl₀.trans h₀.symm)
  refine ⟨_, _, eqToHom (baseColour_strands (fun r => width p q (x r)) d false) ≫ α x, μ,
    β x ≫ eqToHom (baseColour_strands (fun r => width p q (x r)) d true).symm,
    eqToHom (baseColour_strands (fun r => width p q (x' r)) d false) ≫ α x',
    β x' ≫ eqToHom (baseColour_strands (fun r => width p q (x' r)) d true).symm,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change eqToHom _ ≫ stageHom c x l (w d) ≫ eqToHom _ = _
    rw [key x fun b hb => (hy b hb).1]
    simp only [Category.assoc]
    rfl
  · change eqToHom _ ≫ stageHom c x' l (w d) ≫ eqToHom _ = _
    rw [key x' fun b hb => (hy b hb).2]
    simp only [Category.assoc]
    rfl
  · refine (Arrow.arrow_mk_eqToHom_comp _ _).trans ((arrow_mk_rowHom _ _).trans
      (congrArg List.prod (List.map_congr_left fun b _ => ?_)))
    split_ifs with hb
    · subst hb
      exact congrArg (fun t => Arrow.mk (change c (x r) t)) hend
    · exact hid x b _ (hy₀ b hb)
  · refine (Arrow.arrow_mk_comp_eqToHom _ _).trans ((arrow_mk_rowHom _ _).trans
      (congrArg List.prod (List.map_congr_left fun b _ => ?_)))
    split_ifs with hb
    · subst hb
      exact congrArg (fun t => Arrow.mk (turned (change c (x r) t))) hend
    · exact hid' x b _ (hy₀ b hb)
  · refine (Arrow.arrow_mk_eqToHom_comp _ _).trans ((arrow_mk_rowHom _ _).trans
      (congrArg List.prod (List.map_congr_left fun b _ => ?_)))
    split_ifs with hb
    · subst hb
      exact (congrArg (fun t => Arrow.mk (change c (x' r) t)) hstart).trans
        (congrArg Arrow.mk (turned_change c _ _).symm)
    · exact hid x' b _ (hy₁ b hb)
  · refine (Arrow.arrow_mk_comp_eqToHom _ _).trans ((arrow_mk_rowHom _ _).trans
      (congrArg List.prod (List.map_congr_left fun b _ => ?_)))
    split_ifs with hb
    · subst hb
      exact (congrArg (fun t => Arrow.mk (turned (change c (x' r) t))) hstart).trans
        (congrArg Arrow.mk (turned_change c _ _))
    · exact hid' x' b _ (hy₁ b hb)

end Slide

namespace Route

variable {ρ : Route D.graph N} {k : Fin N → Fin M} {W : Fin D.graph.coupons → Arrow (KirbyFeet M)}

/-- At every stage of the walk, the ribbons that end at the boundary keep their colour, one strand.
-/
theorem strands_width_flag (hD : ∀ b, D.graph.IsFree b → D.colouring.ribbon b.1 = strands 1)
    (S : Set (Fin D.graph.ribbons)) (b) (hb : D.graph.IsFree b) :
    strands (width p q (ρ.flag S b.1)) = D.colouring.ribbon b.1 := by
  have h : b.1 ∉ ρ.arcs := fun h => by
    obtain ⟨c, top, h'⟩ := ρ.exists_mem_legs b.1 h b.2
    exact hb.2 c top h'
  rw [hD b hb, flag, if_neg h]
  rfl

variable (hW : ∀ d, (∀ i, ρ.foot i ≠ d) →
  (W d).left = strands ((D.graph.legs d false).map fun b => width p q (ρ.mark b)).sum ∧
    (W d).right = strands ((D.graph.legs d true).map fun b => width p q (ρ.mark b)).sum)

include hW

/-- The walk along the curve, from the end of the curve up to the ribbons in `S`. -/
theorem presentedVal_stage_flag_eq
    (hD : ∀ b, D.graph.IsFree b → D.colouring.ribbon b.1 = strands 1)
    {l' w'} (h' : ρ.IsFramed k W (ρ.flag ∅) l' w') (S : Set (Fin D.graph.ribbons))
    (hS : S ⊆ ρ.arcs) (hup : ∀ a ∈ S, ∀ b ∈ ρ.arcs, b ∉ S → ρ.rank b ≤ ρ.rank a) :
    ∀ {l w}, ρ.IsFramed k W (ρ.flag S) l w →
    (recoloured D (stage c (ρ.flag S) l w) (strands_width_flag hD S)).presentedVal
        (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB =
      (recoloured D (stage c (ρ.flag ∅) l' w') (strands_width_flag hD ∅)).presentedVal
        (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB := by
  induction hn : S.ncard generalizing S with
  | zero =>
    intro l w h
    obtain rfl := (Set.ncard_eq_zero S.toFinite).1 hn
    exact presentedVal_stage_eq_of_isFramed hA hB c h h' (strands_width_flag hD ∅)
  | succ n ih =>
    intro l w h
    have hne : S.Nonempty := (Set.ncard_pos S.toFinite).1 (by omega)
    obtain ⟨r, hr, hmin⟩ := Set.exists_min_image S ρ.rank S.toFinite hne
    have hSr : insert r (S \ {r}) = S := Set.insert_sdiff_self_of_mem hr
    have h₁ : ∀ a ∈ ρ.arcs, ρ.rank r < ρ.rank a → a ∈ S \ {r} := fun a ha hlt => by
      refine ⟨by_contra fun h => absurd (hup r hr a ha h) (not_le.2 hlt), ?_⟩
      rintro rfl
      exact lt_irrefl _ hlt
    obtain ⟨l₁, w₁, e₁, e₂, hl₁, hl₀⟩ := ρ.exists_isFramed_insert k hW (hS hr) h₁
      fun a ha => hmin a ha.1
    have step := ih (S \ {r}) (fun a ha => hS ha.1) (fun a ha b hb hb' => ?_) ?_ e₁
    · rw [hSr] at e₂
      refine (presentedVal_stage_eq_of_isFramed hA hB c h e₂ (strands_width_flag hD S)).trans
        (Eq.trans ?_ step)
      refine (presentedVal_stage_eq hA hB c (ρ.exists_mem_legs r (hS hr)) (fun r' hr' => ?_)
        (ρ.flag_of_notMem (hS hr) fun h => h.2 rfl) (ρ.flag_of_mem (hS hr) hr) hl₁ hl₀ _ _).symm
      conv_lhs => rw [← hSr]
      exact flag_insert hr'
    · by_cases hbr : b = r
      · rw [hbr]
        exact hmin a ha.1
      · exact hup a ha.1 b hb fun h => hb' ⟨h, hbr⟩
    · rw [Set.ncard_sdiff_singleton_of_mem hr]
      omega

/-- A colouring whose feet are those of 1-handles is a stage of the walk, if the colours of the
other coupons are those of this stage. -/
theorem exists_eq_stage {S : Set (Fin D.graph.ribbons)}
    (hS : ∀ j top, ∀ b ∈ D.graph.legs (ρ.foot (j, false)) top,
      ρ.flag S (ρ.through b).1 = ρ.flag S b.1) {κ : D.graph.Colouring (KirbyFeet M)}
    (h₁ : κ.ribbon = fun r => strands (width p q (ρ.flag S r)))
    (h₂ : ∀ i, ∃ m n, Arrow.mk (κ.coupon (ρ.foot i)) = Arrow.mk (plug (k i.1) i.2 m n))
    (h₃ : ∀ d, (∀ i, ρ.foot i ≠ d) → ∃ w, Arrow.mk w = W d ∧
      Arrow.mk (κ.coupon d) = Arrow.mk (stageHom (d := d) c (ρ.flag S) ρ.mark w)) :
    ∃ l w, ρ.IsFramed k W (ρ.flag S) l w ∧ κ = stage c (ρ.flag S) l w := by
  obtain ⟨l, w, hl, hx⟩ := ρ.exists_isFramed k (p := p) (q := q) hW fun b => ρ.flag S b.1
  have hframed := hx (ρ.flag S) fun _ _ _ _ => Or.inl rfl
  refine ⟨l, w, hframed, colouring_ext h₁ fun d => ?_⟩
  refine Eq.trans ?_ (arrow_mk_coupon_bundleColouring _ _ d).symm
  by_cases hd : ∃ i, ρ.foot i = d
  · obtain ⟨i, rfl⟩ := hd
    have hli : ∀ top, ∀ b ∈ D.graph.legs (ρ.foot i) top, l b = ρ.flag S b.1 := by
      obtain ⟨j, _ | _⟩ := i
      · exact fun top b hb => (hl j top b hb).1
      · intro top b hb
        rw [ρ.legs_foot, List.mem_reverse, List.mem_map] at hb
        obtain ⟨b, hb, rfl⟩ := hb
        exact (hl j top b hb).2.trans (hS j top b hb).symm
    have e₁ : Arrow.mk (stageHom c (ρ.flag S) l (w (ρ.foot i))) = Arrow.mk (plug (k i.1) i.2
        ((D.graph.legs (ρ.foot i) false).map fun b => width p q (ρ.flag S b.1)).sum
        ((D.graph.legs (ρ.foot i) true).map fun b => width p q (ρ.flag S b.1)).sum) := by
      rw [← footHom_id, hframed.plug]
      have e : ∀ top, (D.graph.legs (ρ.foot i) top).map (fun b : Fin D.graph.ribbons × Bool =>
          Arrow.mk (change c (ρ.flag S b.1) (l b))) =
          (D.graph.legs (ρ.foot i) top).map fun b =>
            Arrow.mk (𝟙 (strands (width p q (ρ.flag S b.1)))) :=
        fun top => List.map_congr_left fun b hb => by rw [hli top b hb, change_self]
      exact arrow_mk_footHom_congr (k i.1) i.2 (e false) (e true)
    obtain ⟨m, n, e₂⟩ := h₂ i
    have e₃ : ∀ top, D.graph.baseColour κ.ribbon (ρ.foot i) top =
        strands ((D.graph.legs (ρ.foot i) top).map fun b => width p q (ρ.flag S b.1)).sum :=
      fun top => by
        rw [h₁]
        exact baseColour_strands _ _ top
    have hm := congrArg (fun X : KirbyFeet M => X.base.ends)
      ((congrArg (fun a : Arrow (KirbyFeet M) => a.left) e₂).symm.trans (e₃ false))
    have hn := congrArg (fun X : KirbyFeet M => X.base.ends)
      ((congrArg (fun a : Arrow (KirbyFeet M) => a.right) e₂).symm.trans (e₃ true))
    change m = _ at hm
    change n = _ at hn
    rw [e₁, e₂, hm, hn]
    rfl
  · have hd := not_exists.1 hd
    obtain ⟨v, hv, e⟩ := h₃ d hd
    exact e.trans (arrow_mk_stageHom_congr c (fun top b hb => (hframed.mark d hd top b hb).symm)
      (hv.trans (hframed.other d hd).symm))

omit hW

/-- **A morphism is led along a curve through the feet of 1-handles**: the value of the diagram
stays the same. The ribbons of the curve have `p` strands before and `q` strands afterwards, the
other ribbons have one strand, the coupons of the feet are plugs, and the other coupons are changed
where the curve starts and ends. -/
theorem presentedVal_eq (ρ : Route D.graph N) (k : Fin N → Fin M)
    {κ : D.graph.Colouring (KirbyFeet M)}
    (h : ∀ b, D.graph.IsFree b → κ.ribbon b.1 = D.colouring.ribbon b.1)
    (hp : ∀ r ∈ ρ.arcs, D.colouring.ribbon r = strands p)
    (hq : ∀ r ∈ ρ.arcs, κ.ribbon r = strands q)
    (h₁ : ∀ r ∉ ρ.arcs, D.colouring.ribbon r = strands 1 ∧ κ.ribbon r = strands 1)
    (hf : ∀ i,
      (∃ m n, Arrow.mk (D.colouring.coupon (ρ.foot i)) = Arrow.mk (plug (k i.1) i.2 m n)) ∧
        ∃ m n, Arrow.mk (κ.coupon (ρ.foot i)) = Arrow.mk (plug (k i.1) i.2 m n))
    (ho : ∀ d, (∀ i, ρ.foot i ≠ d) →
      ρ.IsMoved c d (Arrow.mk (D.colouring.coupon d)) (Arrow.mk (κ.coupon d))) :
    D.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB =
      (recoloured D κ h).presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB := by
  classical
  choose w hw hw' using ho
  let W : Fin D.graph.coupons → Arrow (KirbyFeet M) := fun d =>
    if hd : ∀ i, ρ.foot i ≠ d then Arrow.mk (w d hd) else Arrow.mk (𝟙 (𝟙_ _))
  have hWd : ∀ d hd, W d = Arrow.mk (w d hd) := fun d hd => dif_pos hd
  have hW : ∀ d, (∀ i, ρ.foot i ≠ d) →
      (W d).left = strands ((D.graph.legs d false).map fun b => width p q (ρ.mark b)).sum ∧
      (W d).right = strands ((D.graph.legs d true).map fun b => width p q (ρ.mark b)).sum :=
    fun d hd => by
      rw [hWd d hd]
      exact ⟨rfl, rfl⟩
  have hS : ∀ S, S = ∅ ∨ S = ρ.arcs → ∀ j top, ∀ b ∈ D.graph.legs (ρ.foot (j, false)) top,
      ρ.flag S (ρ.through b).1 = ρ.flag S b.1 := fun S hS j top b hb => by
    have := ρ.mem_arcs_iff j top b hb
    obtain rfl | rfl := hS <;> simp [flag, this]
  have hfree : ∀ b, D.graph.IsFree b → D.colouring.ribbon b.1 = strands 1 := fun b hb =>
    (h₁ b.1 fun hr => by
      obtain ⟨c, top, h'⟩ := ρ.exists_mem_legs b.1 hr b.2
      exact hb.2 c top h').1
  obtain ⟨l₀, w₀, hl₀, e₀⟩ := exists_eq_stage c (k := k) hW (hS ∅ (Or.inl rfl))
    (κ := D.colouring) (funext fun r => by
      by_cases hr : r ∈ ρ.arcs
      · rw [hp r hr, ρ.flag_of_notMem hr (Set.notMem_empty r)]
        rfl
      · rw [(h₁ r hr).1, flag, if_neg hr]
        rfl) (fun i => (hf i).1) fun d hd => ⟨w d hd, (hWd d hd).symm, hw d hd⟩
  obtain ⟨l₁, w₁, hl₁, e₁⟩ := exists_eq_stage c (k := k) hW (hS _ (Or.inr rfl)) (κ := κ)
    (funext fun r => by
      by_cases hr : r ∈ ρ.arcs
      · rw [hq r hr, ρ.flag_of_mem hr hr]
        rfl
      · rw [(h₁ r hr).2, flag, if_neg hr]
        rfl) (fun i => (hf i).2) fun d hd => ⟨w d hd, (hWd d hd).symm, hw' d hd⟩
  have key := presentedVal_stage_flag_eq hA hB c hW hfree hl₀ ρ.arcs subset_rfl
    (fun a _ b hb hb' => absurd hb hb') hl₁
  have e : ∀ {κ₀ κ₁ : D.graph.Colouring (KirbyFeet M)} (h : κ₀ = κ₁) (h₀ h₁),
      recoloured D κ₀ h₀ = recoloured D κ₁ h₁ := by
    rintro κ₀ _ rfl _ _
    rfl
  rw [e e₁ h (strands_width_flag hfree ρ.arcs), key,
    ← e e₀ (fun _ _ => rfl) (strands_width_flag hfree ∅)]
  rfl

end Route

end FurtherNotions.KirbyRoute
