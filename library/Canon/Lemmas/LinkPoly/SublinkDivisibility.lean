/-
Alternating sums of the brackets of the sublinks of a diagram are highly divisible.
-/
import Canon.Lemmas.StateCircles.SublinkTransfer
import Canon.Lemmas.LinkPoly.StackedBracket
import Canon.Lemmas.Diagram.StatesSubdiagram
import Canon.Lemmas.Diagram.Resolve
import Canon.Lemmas.Diagram.CircleCount

/-!
# Divisibility of the alternating sum over sublinks

For a planar diagram `D` and a set `S` of darts the alternating sum of the state sums of the
sublinks that contain `S` is divisible by `η` to the number of components that avoid `S`, for
every `η` that divides `1 + A` (`LinkPoly.pow_dvd_sublinkSum`).  For `S = ∅` this says that the
bracket of `D` with `z - δ` on each of `n` components lies in `(1 + A) ^ n`, the integrality of
`v`-coloured links of Gilmer, Masbaum and van Wamelen.

The proof follows the unknotting of the diagram by crossing changes: each change costs `A - A⁻¹`
and one component (`StateCircles.pow_dvd_sublinkSum_sub_swapAt`), and a stacked diagram gives
`δ ^ n` times a product over the components of `(-A³) ^ w - 1`
(`LinkPoly.stateSumAt_liveWithin_of_isStacking`).
-/

namespace Diagram.PD

open StateCircles

open LinkPoly.KauffmanDescent in
/-- A crossing change exchanges the two smoothings at the crossing. -/
theorem smooth_switch (D : PD) (c : D.Crossing) (b : Bool) :
    (switch D c).smooth (fun _ => b) =
      swapAt Prod.fst c (D.smooth fun _ => b) (D.smooth fun _ => !b) := by
  funext d
  refine (D.smooth_crossingChange c (fun _ => b) d).trans ?_
  obtain ⟨c', i⟩ := d
  rw [PD.smooth_apply]
  unfold swapAt
  by_cases hcc : c' = c
  · rw [if_pos hcc, PD.smooth_apply, hcc, Function.update_self]
  · rw [if_neg hcc, PD.smooth_apply, Function.update_of_ne hcc]

/-- The closed curves of the pairing that passes straight through are the components. -/
theorem triPairing_smooth_passOn_univ (D : PD) (g : D.Crossing → Fin 3) :
    triPairing (D.smooth fun _ => false) (D.smooth fun _ => true) Prod.fst
      (passOn g Finset.univ) = D.opp :=
  funext fun d => D.triPairing_smooth_two _ d (if_pos (Finset.mem_univ _))

/-- The Kauffman bracket is the state sum over all crossings, times the circles without
crossings. -/
theorem bracketAt_eq_stateSumAt {R : Type*} [CommRing R] (A : Rˣ) (D : PD)
    (g : D.Crossing → Fin 3) :
    LinkPoly.bracketAt A D =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ D.loops *
        stateSumAt A D.edge (D.smooth fun _ => false) (D.smooth fun _ => true) Prod.fst g
          Finset.univ := by
  unfold LinkPoly.bracketAt stateSumAt
  rw [Finset.mul_sum]
  refine Finset.sum_bij' (fun s _ => Finset.univ.filter fun c => s c = false)
    (fun T _ => fun c => decide (c ∉ T)) (fun s _ => Finset.mem_powerset.2 (Finset.subset_univ _))
    (fun T _ => Finset.mem_univ _) (fun s _ => funext fun c => by cases h : s c <;> simp [h])
    (fun T _ => by ext c; simp) fun s _ => ?_
  have hcard : (Finset.univ.filter fun c => s c = false).card +
      (Finset.univ.filter fun c => s c = true).card = (Finset.univ : Finset D.Crossing).card := by
    rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun c => s c = false)]
    simp only [Bool.not_eq_false]
  have hst : D.smooth s = triPairing (D.smooth fun _ => false) (D.smooth fun _ => true) Prod.fst
      (liveState g Finset.univ (Finset.univ.filter fun c => s c = false)) := by
    rw [smooth_eq_statePairing, statePairing_eq_triPairing]
    refine congrArg _ (funext fun c => ?_)
    simp [liveState]
  rw [numCircles_eq, hst, pow_add]
  have e : (Finset.univ : Finset D.Crossing).card -
      (Finset.univ.filter fun c => s c = false).card =
      (Finset.univ.filter fun c => s c = true).card := by omega
  rw [e]
  ring

end Diagram.PD

namespace LinkPoly

open Diagram StateCircles KauffmanDescent

variable {R : Type*} [CommRing R]

/-- The sum of the signs of the self-crossings of the components that meet the set `T`. -/
def selfWritheWithin (D : PD) (o : D.Orientation) (T : Finset D.Dart) : ℤ :=
  ∑ c : D.Crossing,
    if D.componentOf (c, 0) = D.componentOf (c, 1) ∧ (c, 0) ∈ T then D.sign o c else 0

open Classical in
/-- **The sublinks of a stacked diagram.**  For a diagram that agrees with the target of a
stacking and a union `T` of components, the state sum in which the crossings inside `T` are
smoothed and all others are passed through is that of circles with the framing of the
self-crossings in `T`. -/
theorem stateSumAt_liveWithin_of_isStacking (A : Rˣ) {D : PD} (o : D.Orientation)
    {h : D.Dart → ℕ} (hh : IsStacking D h) (hbad : badSet D (target D h) = ∅)
    {T : Finset D.Dart} (hT : (circleSetoid D.edge D.opp).IsSaturated (T : Set D.Dart)) :
    stateSumAt A D.edge (D.smooth fun _ => false) (D.smooth fun _ => true) Prod.fst
        (passOn (fun _ => 2) Finset.univ) (liveWithin Prod.fst Finset.univ T) =
      (((-A ^ 3) ^ selfWritheWithin D o T : Rˣ) : R) *
        (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ numCircles D.edge D.opp := by
  obtain ⟨cs, E, f, r, hcs, he, hrange, hsmooth, hret⟩ := D.exists_erases_sublink hT
  set φ : E.Dart → D.Dart := PD.relabelDart f r with hφ
  have hφdef : ∀ x : E.Dart, φ x = (f x.1, x.2 + r x.1) := fun _ => rfl
  have hφinj : Function.Injective φ := PD.relabelDart_injective he.2.1 r
  have hin : ∀ x, (φ x).1 ∈ liveWithin Prod.fst Finset.univ T := fun x => (hrange _).1 ⟨x, rfl⟩
  have hφopp : ∀ x, φ (E.opp x) = D.opp (φ x) := fun x =>
    (PD.opp_relabelDart f r x).symm
  have hlive : liveWithin Prod.fst Finset.univ T = (Finset.univ : Finset E.Crossing).image f := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hc
      obtain ⟨x, hx⟩ := (hrange (c, 0)).2 hc
      exact ⟨x.1, congrArg Prod.fst hx⟩
    · rintro ⟨x, rfl⟩
      exact hin (x, 0)
  rw [hlive, stateSumAt_subdiagram_of_pairing A D.isSmoothingPair E.isSmoothingPair hφinj
    (ι := f) he.2.1 (fun _ => rfl) (hsmooth false) (hsmooth true) _ (fun _ => 2) Finset.univ
    (fun c hc => absurd (Finset.mem_univ c) hc) ?_ D.opp ?_ ?_ hret]
  rotate_left
  · intro d hd hc
    obtain ⟨x, -, hx⟩ := Finset.mem_image.1 hc
    exact hd ((hrange d).2 (hx ▸ hin (x, 0)))
  · exact fun d _ => D.triPairing_smooth_two _ d (if_pos (Finset.mem_univ _))
  · rintro _ ⟨x, rfl⟩
    exact ⟨E.opp x, hφopp x⟩
  -- the smaller diagram is stacked
  let E₀ : PD := { E with loops := 0 }
  have hcomp : ∀ x y : E.Dart, E₀.componentOf x = E₀.componentOf y ↔
      E.componentOf x = E.componentOf y :=
    fun x y => (E₀.componentOf_eq_iff_rel x y).trans (E.componentOf_eq_iff_rel x y).symm
  have hE : IsStacking E (h ∘ φ) := hh.of_erasesVia hcs he
  have hE₀ : IsStacking E₀ (h ∘ φ) := by
    refine ⟨hE.opp, hE.injective, fun d => ?_, fun d₁ d₂ d' h2 h' hlt => ?_⟩
    · exact (hE.unimodal d).imp id (Or.imp id fun h1 d' hd' => h1 d' ((hcomp d' d).1 hd'))
    · exact hE.separated d₁ d₂ d' ((hcomp d₂ d₁).1 h2) (fun e => h' ((hcomp d' d₁).2 e)) hlt
  have hbad₀ : badSet E₀ (target E₀ (h ∘ φ)) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.2 fun x hx => by
      have := (mem_badSet_of_erasesVia he hh x).1 hx
      rw [hbad] at this
      exact absurd this (Finset.notMem_empty _)
  have hbr := bracketAt_of_isStacking A hE₀ hbad₀
  rw [PD.bracketAt_eq_stateSumAt A E₀ fun _ => 2, PD.numComponents_eq] at hbr
  have hbr' : stateSumAt A E.edge (E.smooth fun _ => false) (E.smooth fun _ => true) Prod.fst
      (fun _ => 2) Finset.univ = (((-A ^ 3) ^ selfWrithe E₀ : Rˣ) : R) *
        (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ numCircles E.edge E.opp := by
    have e : E₀.loops = 0 := rfl
    rw [e, pow_zero, one_mul, Nat.add_zero] at hbr
    exact hbr
  have hiff : ∀ x y, circleSetoid E.edge E.opp x y ↔ circleSetoid D.edge D.opp (φ x) (φ y) :=
    circleSetoid_subdiagram_iff (a := D.opp) (b := id) D.edge_edge E.edge_edge hφinj D.opp_opp
      E.opp_opp hφopp (fun _ _ => rfl) hret
  have hcount : numCircles D.edge D.opp =
      numCircles E.edge E.opp + curvesAvoiding D.edge D.opp (Set.range φ) := by
    rw [numCircles_subdiagram (a := D.opp) (b := id) D.edge_edge E.edge_edge hφinj
      (fun x ⟨x', hx'⟩ => ⟨E.opp x', by rw [hφopp, hx']; rfl⟩) D.opp_opp E.opp_opp hφopp
      (fun _ _ => rfl) hret, curvesAvoiding_eq_card_comap]
    congr 1
    refine Nat.card_congr (Quotient.congr (Equiv.subtypeEquivRight fun x => ?_) fun _ _ => Iff.rfl)
    exact ⟨fun h y => by obtain ⟨_, x', rfl⟩ := y; exact h x',
      fun h x' => h ⟨φ x', x', rfl⟩⟩
  have hwrithe : selfWrithe E₀ = selfWritheWithin D o T := by
    let oE : E₀.Orientation :=
      { out := fun x => o.out (φ x)
        out_edge := fun x => by
          obtain ⟨n, e, -⟩ := hret x
          have hn : ∀ k, o.out ((fun y => D.opp (D.edge y))^[k] (φ x)) = o.out (φ x) := by
            intro k
            induction k with
            | zero => rfl
            | succ k ih =>
              rw [Function.iterate_succ_apply', o.out_opp, o.out_edge, Bool.not_not, ih]
          show o.out (φ (E.edge x)) = !o.out (φ x)
          rw [e, o.out_edge, hn]
        out_opp := fun x => by
          show o.out (φ (E.opp x)) = !o.out (φ x)
          rw [hφopp, o.out_opp]
        loopDir := fun k => k.elim0 }
    rw [selfWrithe_eq E₀ oE]
    unfold selfWritheWithin
    have hterm : ∀ x : E.Crossing,
        (if E₀.componentOf (x, 0) = E₀.componentOf (x, 1) then E₀.sign oE x else 0) =
        if D.componentOf (f x, 0) = D.componentOf (f x, 1) ∧ (f x, 0) ∈ T then D.sign o (f x)
          else 0 := by
      intro x
      have hc0 : ∀ i : ZMod 4, D.componentOf (f x, i) = D.componentOf (f x, 0) ∨
          D.componentOf (f x, i) = D.componentOf (f x, 1) := by
        intro i
        have hfour : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 0 + 2 ∨ i = 1 + 2 := by decide
        rcases hfour i with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inl (D.componentOf_opp (f x, 0))
        · exact Or.inr (D.componentOf_opp (f x, 1))
      have hTx : (f x, 0) ∈ T := (Finset.mem_filter.1 (hin (x, 0))).2 (f x, 0) rfl
      have hsign : E₀.sign oE x = D.sign o (f x) := by
        rcases E₀.sign_eq_one_or oE x with h1 | h1
        · rw [h1]
          refine ((D.sign_eq_one_iff o (f x)).2 fun i => ?_).symm
          have := (E₀.sign_eq_one_iff oE x).1 h1 (i - r x)
          change o.out (φ (E.smooth (fun _ => false) (x, i - r x))) = !o.out (φ (x, i - r x))
            at this
          rwa [hsmooth, hφdef, sub_add_cancel] at this
        · rw [h1]
          refine ((D.sign_eq_neg_one_iff o (f x)).2 fun i => ?_).symm
          have := (E₀.sign_eq_neg_one_iff oE x).1 h1 (i - r x)
          change o.out (φ (E.smooth (fun _ => true) (x, i - r x))) = !o.out (φ (x, i - r x))
            at this
          rwa [hsmooth, hφdef, sub_add_cancel] at this
      rw [hsign]
      refine if_congr ?_ rfl rfl
      have e1 : E₀.componentOf (x, 0) = E₀.componentOf (x, 1) ↔
          D.componentOf (φ (x, 0)) = D.componentOf (φ (x, 1)) :=
        (hcomp _ _).trans (componentOf_relabelDart_eq_iff hcs he (x, 0) (x, 1)).symm
      rw [e1, and_iff_left hTx, hφdef, hφdef]
      have hrot : ∀ r : ZMod 4, ((0 + r = 0 ∨ 0 + r = 0 + 2) ∧ (1 + r = 1 ∨ 1 + r = 1 + 2)) ∨
          ((0 + r = 1 ∨ 0 + r = 1 + 2) ∧ (1 + r = 0 ∨ 1 + r = 0 + 2)) := by decide
      have hpar : ∀ i j : ZMod 4, (i = j ∨ i = j + 2) →
          D.componentOf (f x, i) = D.componentOf (f x, j) := by
        rintro i j (rfl | rfl)
        · rfl
        · exact D.componentOf_opp (f x, j)
      rcases hrot (r x) with ⟨p, q⟩ | ⟨p, q⟩
      · rw [hpar _ _ p, hpar _ _ q]
      · rw [hpar _ _ p, hpar _ _ q]
        exact eq_comm
    rw [show ∀ F : E.Crossing → ℤ, ∑ x : E₀.Crossing, F x = ∑ x : E.Crossing, F x from
      fun _ => rfl, Finset.sum_congr rfl fun x _ => hterm x]
    refine (Finset.sum_image (f := fun c => if D.componentOf (c, 0) = D.componentOf (c, 1) ∧
      (c, 0) ∈ T then D.sign o c else 0) fun a _ b _ hab => he.2.1 hab).symm.trans ?_
    refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => if_neg ?_
    rintro ⟨hself, hc0⟩
    refine hc ?_
    have hc1 := hT _ _ ((D.componentOf_eq_iff_rel _ _).1 hself) hc0
    have hopp : ∀ d, d ∈ T → D.opp d ∈ T := fun d hd =>
      hT d _ (circleSetoid_apply_right D.edge D.opp d) hd
    rw [← hlive]
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rintro ⟨c', i⟩ rfl
    have hfour : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 0 + 2 ∨ i = 1 + 2 := by decide
    rcases hfour i with rfl | rfl | rfl | rfl
    · exact hc0
    · exact hc1
    · exact hopp _ hc0
    · exact hopp _ hc1
  rw [hbr', hwrithe, hcount, pow_add]
  ring

open Classical in
/-- **The stacked case.**  A diagram that agrees with the target of a stacking has alternating
sums divisible by `η` to the number of avoiding components, for `η ∣ 1 + A`. -/
theorem pow_dvd_sublinkSum_of_isStacking (A : Rˣ) {η : R} (hA : η ∣ 1 + (A : R)) {D : PD}
    {h : D.Dart → ℕ} (hh : IsStacking D h) (hbad : badSet D (target D h) = ∅)
    (S : Finset D.Dart) :
    η ^ curvesAvoiding D.edge D.opp (S : Set D.Dart) ∣
      sublinkSum A D.edge (D.smooth fun _ => false) (D.smooth fun _ => true) Prod.fst
        (fun _ => 2) Finset.univ S := by
  obtain ⟨o⟩ := D.nonempty_orientation
  set r := circleSetoid D.edge D.opp with hr
  set u : Rˣ := -A ^ 3 with hu
  set w : Finset D.Dart → ℤ := fun T => selfWritheWithin D o T with hw
  have hu1 : η ∣ (u : R) - 1 := by
    refine hA.trans ⟨-((A : R) ^ 2 - A + 1), ?_⟩
    rw [hu, Units.val_neg, Units.val_pow_eq_pow_val]
    ring
  have hzpow : ∀ k : ℤ, η ∣ ((u ^ k : Rˣ) : R) - 1 := by
    intro k
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    have h1 : Units.map (Ideal.Quotient.mk (Ideal.span {η}) : R →* R ⧸ Ideal.span {η}) u = 1 := by
      ext
      refine Ideal.Quotient.mk_eq_mk_iff_sub_mem (u : R) 1 |>.2 ?_
      exact Ideal.mem_span_singleton.2 hu1
    have h2 := congrArg Units.val
      (map_zpow (Units.map (Ideal.Quotient.mk (Ideal.span {η}) : R →* R ⧸ Ideal.span {η})) u k)
    rw [h1, one_zpow, Units.coe_map, Units.val_one] at h2
    exact h2.trans (map_one _).symm
  have hπ : triPairing (D.smooth fun _ => false) (D.smooth fun _ => true) Prod.fst
      (passOn (fun _ => (2 : Fin 3)) Finset.univ) = D.opp := D.triPairing_smooth_passOn_univ _
  set F : Finset D.Dart → R := fun S => ∑ T ∈ saturatedOver D.edge D.opp S,
    (-1) ^ curvesAvoiding D.edge D.opp (T : Set D.Dart) * ((u ^ w T : Rˣ) : R) with hF
  have hsum : sublinkSum A D.edge (D.smooth fun _ => false) (D.smooth fun _ => true) Prod.fst
      (fun _ => 2) Finset.univ S =
        (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ numCircles D.edge D.opp * F S := by
    unfold sublinkSum sublinkTerm
    rw [hπ, hF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [stateSumAt_liveWithin_of_isStacking A o hh hbad (mem_saturatedOver.1 hT).2]
    ring
  rw [hsum]
  refine Dvd.dvd.mul_left ?_ _
  suffices H : ∀ n (S : Finset D.Dart), curvesAvoiding D.edge D.opp (S : Set D.Dart) = n →
      η ^ n ∣ F S from H _ S rfl
  intro n
  induction n with
  | zero => intro S _; rw [pow_zero]; exact one_dvd _
  | succ n ih =>
    intro S hn
    obtain ⟨x, hx⟩ : ∃ x, ∀ y ∈ S, ¬ r x y := by
      by_contra hcon
      have : IsEmpty {q : Quotient r // ∀ y ∈ (S : Set D.Dart), q ≠ Quotient.mk _ y} := by
        refine ⟨fun ⟨q, hq⟩ => ?_⟩
        induction q using Quotient.inductionOn with
        | h x => exact hcon ⟨x, fun y hy hxy => hq y hy (Quotient.sound hxy)⟩
      unfold curvesAvoiding at hn
      rw [Nat.card_of_isEmpty] at hn
      exact absurd hn (Nat.succ_ne_zero n).symm
    set K := Finset.univ.filter fun z => r x z with hK
    have hmemK : ∀ z, z ∈ K ↔ r x z := fun z => by simp [hK]
    have hxK : x ∈ K := (hmemK x).2 (r.refl' x)
    have havoid : ∀ X : Finset D.Dart, (∀ y ∈ X, ¬ r x y) →
        curvesAvoiding D.edge D.opp ((X ∪ K : Finset D.Dart) : Set D.Dart) + 1 =
          curvesAvoiding D.edge D.opp (X : Set D.Dart) := by
      intro X hX
      rw [← curvesAvoiding_insert_add_one (x := x) hX]
      congr 1
      refine curvesAvoiding_eq_of_meet (fun y hy => ?_) fun y hy => ⟨y, ?_, r.refl' y⟩
      · rw [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_coe, hmemK] at hy
        exact hy.elim (fun h => ⟨y, Set.mem_insert_of_mem _ h, r.refl' y⟩)
          fun h => ⟨x, Set.mem_insert _ _, r.symm' h⟩
      · rw [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_coe, hmemK]
        exact (Set.mem_insert_iff.1 hy).elim (fun e => Or.inr (e ▸ r.refl' y)) Or.inl
    have hwK : ∀ T : Finset D.Dart, r.IsSaturated (T : Set D.Dart) → x ∉ T →
        w (T ∪ K) = w T + w K := by
      intro T hT hxT
      rw [hw]
      unfold selfWritheWithin
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hs : D.componentOf (c, 0) = D.componentOf (c, 1)
      · by_cases hcK : (c, 0) ∈ K
        · have hcT : (c, 0) ∉ T := fun h => hxT (hT _ _ (r.symm' ((hmemK _).1 hcK)) h)
          simp [hs, hcK, hcT]
        · simp [hs, hcK]
      · simp [hs]
    have hsplit : F S = (1 - ((u ^ (-w K) : Rˣ) : R)) * F (S ∪ K) := by
      rw [hF, sub_mul, one_mul, Finset.mul_sum]
      beta_reduce
      rw [← Finset.sum_filter_add_sum_filter_not (saturatedOver D.edge D.opp S) (fun T => x ∈ T),
        sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext T
        simp only [Finset.mem_filter, mem_saturatedOver]
        constructor
        · rintro ⟨⟨hST, hT⟩, hxT⟩
          exact ⟨Finset.union_subset hST fun z hz => hT x z ((hmemK z).1 hz) hxT, hT⟩
        · rintro ⟨hST, hT⟩
          exact ⟨⟨Finset.subset_union_left.trans hST, hT⟩, hST (Finset.mem_union_right _ hxK)⟩
      · refine Finset.sum_bij' (fun T _ => T ∪ K) (fun T _ => T \ K) ?_ ?_ ?_ ?_ ?_
        · intro T hT
          simp only [Finset.mem_filter, mem_saturatedOver] at hT ⊢
          refine ⟨Finset.union_subset_union_left hT.1.1, fun a b hab ha => ?_⟩
          rw [Finset.mem_coe, Finset.mem_union, hmemK] at ha ⊢
          exact ha.imp (hT.1.2 a b hab) fun h => r.trans' h hab
        · intro T hT
          simp only [Finset.mem_filter, mem_saturatedOver] at hT ⊢
          refine ⟨⟨fun y hy => Finset.mem_sdiff.2 ⟨hT.1 (Finset.mem_union_left _ hy),
            fun h => hx y hy ((hmemK y).1 h)⟩, fun a b hab ha => ?_⟩,
            fun h => (Finset.mem_sdiff.1 h).2 hxK⟩
          rw [Finset.mem_coe, Finset.mem_sdiff, hmemK] at ha ⊢
          exact ⟨hT.2 a b hab ha.1, fun h => ha.2 (r.trans' h (r.symm' hab))⟩
        · intro T hT
          simp only [Finset.mem_filter, mem_saturatedOver] at hT
          rw [Finset.union_sdiff_right, Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_left]
          exact fun z hz hzK => hT.2 (hT.1.2 z x (r.symm' ((hmemK z).1 hzK)) hz)
        · intro T hT
          exact Finset.sdiff_union_of_subset
            (Finset.subset_union_right.trans (mem_saturatedOver.1 hT).1)
        · intro T hT
          simp only [Finset.mem_filter, mem_saturatedOver] at hT
          rw [hwK T hT.1.2 hT.2, ← havoid T fun y hy hxy => hT.2 (hT.1.2 y x (r.symm' hxy) hy),
            pow_succ, zpow_add, Units.val_mul]
          have hinv : ((u ^ (-w K) : Rˣ) : R) * ((u ^ w K : Rˣ) : R) = 1 := by
            rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
          linear_combination ((-1 : R) ^ curvesAvoiding D.edge D.opp
            ((T ∪ K : Finset D.Dart) : Set D.Dart) * ((u ^ w T : Rˣ) : R)) * hinv
    rw [hsplit, pow_succ']
    refine mul_dvd_mul (dvd_sub_comm.1 (hzpow _)) (ih _ ?_)
    have := havoid S hx
    omega

open Classical in
/-- **The alternating sums over sublinks are divisible.**  For a planar diagram, a set `S` of
darts and `η` dividing `1 + A`, the alternating sum over the sublinks that contain `S` is
divisible by `η` to the number of components avoiding `S`. -/
theorem pow_dvd_sublinkSum (A : Rˣ) {η : R} (hA : η ∣ 1 + (A : R)) (D : PD)
    (S : Finset D.Dart) :
    η ^ curvesAvoiding D.edge D.opp (S : Set D.Dart) ∣
      sublinkSum A D.edge (D.smooth fun _ => false) (D.smooth fun _ => true) Prod.fst
        (fun _ => 2) Finset.univ S := by
  suffices H : ∀ (n : ℕ) (D : PD), D.numCrossings = n → ∀ S : Finset D.Dart,
      η ^ curvesAvoiding D.edge D.opp (S : Set D.Dart) ∣
        sublinkSum A D.edge (D.smooth fun _ => false) (D.smooth fun _ => true) Prod.fst
          (fun _ => 2) Finset.univ S from H _ D rfl S
  have hz : η ∣ (A : R) - ((A⁻¹ : Rˣ) : R) := by
    refine hA.trans ⟨((A⁻¹ : Rˣ) : R) * ((A : R) - 1), ?_⟩
    have h : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    linear_combination (-(A : R)) * h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro D hn
  obtain ⟨h, hh⟩ := exists_isStacking D
  suffices H : ∀ (k : ℕ) (D : PD), D.numCrossings = n → ∀ h : D.Dart → ℕ, IsStacking D h →
      (badSet D (target D h)).card = k → ∀ S : Finset D.Dart,
      η ^ curvesAvoiding D.edge D.opp (S : Set D.Dart) ∣
        sublinkSum A D.edge (D.smooth fun _ => false) (D.smooth fun _ => true) Prod.fst
          (fun _ => 2) Finset.univ S from H _ D hn h hh rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
  intro D hn h hh hk S
  by_cases hne : (badSet D (target D h)).Nonempty
  swap
  · exact pow_dvd_sublinkSum_of_isStacking A hA hh (Finset.not_nonempty_iff_eq_empty.1 hne) S
  obtain ⟨c, hc⟩ := hne
  -- the changed diagram
  have hsw : sublinkSum A D.edge (swapAt Prod.fst c (D.smooth fun _ => false)
        (D.smooth fun _ => true)) (swapAt Prod.fst c (D.smooth fun _ => true)
        (D.smooth fun _ => false)) Prod.fst (fun _ => 2) Finset.univ S =
      sublinkSum A (switch D c).edge ((switch D c).smooth fun _ => false)
        ((switch D c).smooth fun _ => true) Prod.fst (fun _ => 2) Finset.univ S := by
    rw [PD.smooth_switch, PD.smooth_switch]
    rfl
  have h1 := ihk _ (hk ▸ card_badSet_switch hc) (switch D c) hn h (hh.switch c) rfl S
  -- the two smoothings
  have h2 := pow_dvd_sublinkSum_sub_swapAt A D.isSmoothingPair D.smooth_false_ne_smooth_true
    (fun _ => 2) (L := Finset.univ) (d₀ := ((c, 0) : D.Dart)) (Finset.mem_univ _) η hz
    (fun k hk' => ?_) S
  · rw [D.triPairing_smooth_passOn_univ] at h2
    have h1' : η ^ curvesAvoiding D.edge D.opp (S : Set D.Dart) ∣
        sublinkSum A D.edge (swapAt Prod.fst c (D.smooth fun _ => false)
          (D.smooth fun _ => true)) (swapAt Prod.fst c (D.smooth fun _ => true)
          (D.smooth fun _ => false)) Prod.fst (fun _ => 2) Finset.univ S := hsw ▸ h1
    have := dvd_add h2 h1'
    rwa [sub_add_cancel] at this
  intro S'
  obtain ⟨b, hb⟩ : ∃ b : Bool, k = if b then 1 else 0 := by
    rcases hk' with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  show η ^ _ ∣ sublinkSum A D.edge _ _ _ (Function.update _ c k) (Finset.univ.erase c) S'
  have himage : (Finset.univ : Finset D.Crossing).erase c =
      (Finset.univ : Finset (D.resolve c b).Crossing).image (PD.skip c) := by
    ext i
    constructor
    · intro hi
      obtain ⟨j, hj⟩ := PD.exists_skip_eq c i (Finset.mem_erase.1 hi).1
      exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩
    · intro hi
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hi
      exact Finset.mem_erase.2 ⟨hj ▸ PD.skip_ne c j, Finset.mem_univ _⟩
  show η ^ curvesAvoiding D.edge (triPairing _ _ _ (passOn (Function.update _ c k)
    (Finset.univ.erase c))) _ ∣ _
  rw [himage]
  refine pow_dvd_sublinkSum_subdiagram A η D.isSmoothingPair (D.resolve c b).isSmoothingPair
    (φ := D.resolveDart c b) (D.resolveDart_injective c b) (ι := PD.skip c) (PD.skip_injective c)
    (fun _ => rfl) (fun x => D.resolveDart_smooth c b (fun _ => false) x)
    (fun x => D.resolveDart_smooth c b (fun _ => true) x) ?_ (fun i => ⟨(i, 0), rfl⟩) _
    (fun _ => 2) Finset.univ (fun i hi => absurd (Finset.mem_univ i) hi) ?_ ?_ S'
  · intro x y hy
    exact D.exists_resolveDart_eq c b (hy ▸ PD.skip_ne c x.1)
  · intro x
    erw [← himage]
    obtain ⟨n, hn, hi⟩ := D.exists_iterate_resolveEdge c b
      (triPairing (D.smooth fun _ => false) (D.smooth fun _ => true) Prod.fst
        (passOn (Function.update (fun _ => (2 : Fin 3)) c k) (Finset.univ.erase c)))
      (fun y hy => by
        have e : passOn (Function.update (fun _ => (2 : Fin 3)) c k) (Finset.univ.erase c) y.1 =
            k := by
          rw [passOn_update_erase, hy, Function.update_self]
        cases b
        · exact triPairing_zero (by rw [e, hb]; rfl)
        · exact triPairing_one (by rw [e, hb]; rfl)) x
    refine ⟨n, hn, fun i hin ⟨z, hz⟩ => D.resolveDart_fst_ne c b z ?_⟩
    rw [hz]
    exact hi i hin
  · intro T
    rw [PD.triPairing_smooth_passOn_univ]
    exact ihn _ (by have := D.numCrossings_resolve_add_one c b; omega) (D.resolve c b) rfl T

end LinkPoly
