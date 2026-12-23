/-
The arcs, coupons and framing of a thickened ribbon graph.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph.Boxes
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Germ
import Canon.Lemmas.TopManifold.BoundaryCollar

/-!
# The framed graph in a thickened ribbon graph

The middle lines and the squares of the boxes of a thickened ribbon graph, with the directions of
the third coordinate, are a framed graph of arcs and coupons.
-/

open Set RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph

open FurtherTheorems.GraphHQFT FurtherTheorems.GraphHQFT.Thickening
open FieldTheoryResults.SurgeryHQFT (box)

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

/-- The middle line of the box of an arc, and the square of that of a coupon. -/
def plate : Γ.Stratum → Set (ℝ × ℝ × ℝ) :=
  Sum.elim (fun _ => {1 / 2} ×ˢ Icc 0 1 ×ˢ {0}) fun _ => Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0}

/-- The velocity along the framing. -/
def push (e : Γ.Stratum) (p : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin (2 + 1)) :=
  speed fun z => Γ.thick e (p.1, p.2.1, z)

variable {Γ}

theorem plate_subset (e : Γ.Stratum) : Γ.plate e ⊆ box := by
  rcases e with r | c
  · rintro ⟨s, t, z⟩ ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩
    exact ⟨by norm_num, ht, by norm_num⟩
  · rintro ⟨s, t, z⟩ ⟨hs, ht, rfl : z = 0⟩
    exact ⟨hs, ht, by norm_num⟩

theorem isCompact_plate (e : Γ.Stratum) : IsCompact (Γ.plate e) := by
  rcases e with r | c
  · exact isCompact_singleton.prod (isCompact_Icc.prod isCompact_singleton)
  · exact isCompact_Icc.prod (isCompact_Icc.prod isCompact_singleton)

theorem plate_height {e : Γ.Stratum} {p : ℝ × ℝ × ℝ} (hp : p ∈ Γ.plate e) : p.2.2 = 0 := by
  rcases e with r | c <;> exact hp.2.2

/-- An attached end of an arc is a point of a base, with the same framing. -/
theorem exists_attached {r : Fin Γ.arcs} {c : Fin Γ.coupons} {e top : Bool}
    (h : (r, e) ∈ Γ.legs c top) : ∃ x ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1,
      Γ.arc r (1 / 2, level e, z) = Γ.coupon c (x, level top, z) := by
  obtain ⟨i, hi⟩ := List.get_of_mem h
  refine ⟨_, portPlace_mem i (s := 1 / 2) (by norm_num), fun z hz => ?_⟩
  have h2 := Γ.arc_level c top i (s := 1 / 2) (by norm_num) hz
  rw [hi] at h2
  refine h2.trans (congrArg _ ?_)
  unfold joint
  split_ifs <;> norm_num

/-- Where an arc meets a coupon, an end of it is attached to a base. -/
theorem exists_place {r : Fin Γ.arcs} {c : Fin Γ.coupons} {p q : ℝ × ℝ × ℝ}
    (hp : p ∈ Γ.plate (.inl r)) (hq : q ∈ Γ.plate (.inr c)) (h : Γ.arc r p = Γ.coupon c q) :
    ∃ e top, (r, e) ∈ Γ.legs c top ∧ p = (1 / 2, level e, 0) ∧ ∃ x, q = (x, level top, 0) ∧
      ∀ z ∈ Icc (-1 : ℝ) 1, Γ.arc r (1 / 2, level e, z) = Γ.coupon c (x, level top, z) := by
  obtain ⟨e, top, hm, he⟩ := Γ.arc_coupon r c p (plate_subset _ hp) q (plate_subset _ hq) h
  obtain ⟨x, hx, h1⟩ := exists_attached hm
  obtain ⟨s, t, z⟩ := p
  obtain ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩ := hp
  obtain rfl : t = level e := he
  exact ⟨e, top, hm, rfl, x, Γ.injOn_thick (.inr c) (plate_subset _ hq)
    ⟨hx, level_mem top, by norm_num⟩ (h.symm.trans (h1 0 (by norm_num))), h1⟩

/-- The framing of an arc is that of the coupon to which it is attached. -/
theorem push_arc_eq {r : Fin Γ.arcs} {c : Fin Γ.coupons} {p q : ℝ × ℝ × ℝ}
    (hp : p ∈ Γ.plate (.inl r)) (hq : q ∈ Γ.plate (.inr c)) (h : Γ.arc r p = Γ.coupon c q) :
    Γ.push (.inl r) p = Γ.push (.inr c) q := by
  obtain ⟨e, top, -, rfl, x, rfl, h1⟩ := exists_place hp hq h
  have h2 : (fun z : ℝ => Γ.arc r (1 / 2, level e, z)) =ᶠ[𝓝 0] fun z => Γ.coupon c
      (x, level top, z) := Filter.eventually_of_mem (Icc_mem_nhds (by norm_num) (by norm_num)) h1
  exact DFunLike.congr_fun (h2.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ (2 + 1))) (1 : ℝ)

/-- **The velocity along the framing** depends on the point of the graph alone. -/
theorem push_eq {e e' : Γ.Stratum} {p q : ℝ × ℝ × ℝ} (hp : p ∈ Γ.plate e) (hq : q ∈ Γ.plate e')
    (h : Γ.thick e p = Γ.thick e' q) : Γ.push e p = Γ.push e' q := by
  have hb := plate_subset _ hp
  have hb' := plate_subset _ hq
  by_cases he : e = e'
  · subst he
    rw [Γ.injOn_thick e hb hb' h]
  rcases e with r | c <;> rcases e' with r' | c'
  · exact absurd h ((Γ.arc_disjoint r r' fun h => he (congrArg _ h)).ne_of_mem
      (mem_image_of_mem _ hb) (mem_image_of_mem _ hb'))
  · exact push_arc_eq hp hq h
  · exact (push_arc_eq hq hp h.symm).symm
  · exact absurd h ((Γ.coupon_disjoint c c' fun h => he (congrArg _ h)).ne_of_mem
      (mem_image_of_mem _ hb) (mem_image_of_mem _ hb'))

open Classical in
variable (Γ) in
/-- The framing of the graph: the velocity along the third coordinate of the boxes. -/
def framing (x : W.W) : EuclideanSpace ℝ (Fin (2 + 1)) :=
  if h : ∃ a : Γ.Stratum × ℝ × ℝ × ℝ, a.2 ∈ Γ.plate a.1 ∧ Γ.thick a.1 a.2 = x then
    Γ.push h.choose.1 h.choose.2 else 0

theorem framing_thick {e : Γ.Stratum} {p : ℝ × ℝ × ℝ} (hp : p ∈ Γ.plate e) :
    Γ.framing (Γ.thick e p) = Γ.push e p := by
  have h : ∃ a : Γ.Stratum × ℝ × ℝ × ℝ, a.2 ∈ Γ.plate a.1 ∧ Γ.thick a.1 a.2 = Γ.thick e p :=
    ⟨(e, p), hp, rfl⟩
  rw [framing, dif_pos h]
  exact push_eq h.choose_spec.1 hp h.choose_spec.2

/-- The derivative of a map into a box. -/
theorem mfderivWithin_comp_thick {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : Set Bool}
    {A : ℝ × ℝ × ℝ → W.W} {U : Set (ℝ × ℝ × ℝ)} (h : IsThickOn W F A U) (hU : IsOpen U) {S : Set V}
    {g : V → ℝ × ℝ × ℝ} {L : V →L[ℝ] ℝ × ℝ × ℝ} {a : V} (ha : g a ∈ U ∩ within F)
    (hg : HasFDerivWithinAt g L S a) (hS : UniqueDiffWithinAt ℝ S a) (hgS : MapsTo g S (within F))
    (v : V) : (show EuclideanSpace ℝ (Fin (2 + 1)) from
      mfderivWithin 𝓘(ℝ, V) (𝓡∂ (2 + 1)) (fun x => A (g x)) S a v) =
        derivUpTo F A (g a) (L v) := by
  have h1 := mfderivWithin_comp (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, ℝ × ℝ × ℝ)) (I'' := 𝓡∂ (2 + 1))
    (u := within F) (g := A) a ((h.contMDiffWithinAt hU ha).mdifferentiableWithinAt (by simp))
    hg.differentiableWithinAt.mdifferentiableWithinAt hgS hS.uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin, hg.fderivWithin hS] at h1
  exact DFunLike.congr_fun h1 v

theorem continuousOn_push (e : Γ.Stratum) : ContinuousOn
    (fun p => (⟨Γ.thick e p, Γ.push e p⟩ : TangentBundle (𝓡∂ (2 + 1)) W.W)) (Γ.plate e) := by
  obtain ⟨F, U, hU, hbU, h⟩ := Γ.exists_isThick e
  replace h : IsThickOn W F (Γ.thick e) U := h
  have hS : UniqueMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (U ∩ within F) := by
    rw [inter_comm]
    exact (uniqueMDiffOn_within F).inter hU
  have h1 := h.1.continuousOn_tangentMapWithin (by simp) hS
  have h2 : Continuous fun p : ℝ × ℝ × ℝ =>
      (⟨p, (0, 0, 1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)) :=
    (contMDiff_vectorSpace_iff_contDiff (n := 0) (V := fun _ => ((0, 0, 1) : ℝ × ℝ × ℝ))).2
      contDiff_const |>.continuous
  have hb : Γ.plate e ⊆ U ∩ within F := fun p hp =>
    ⟨hbU (plate_subset e hp), box_subset_within F (plate_subset e hp)⟩
  refine (h1.comp h2.continuousOn fun p hp => hb hp).congr fun p hp => ?_
  have h3 := h.speed_eq hU (hb hp) (plate_height hp)
  rw [derivUpTo, ← mfderivWithin_inter (hU.mem_nhds (hb hp).1), inter_comm] at h3
  exact congrArg (fun v : TangentSpace (𝓡∂ (2 + 1)) (Γ.thick e p) =>
    (⟨Γ.thick e p, v⟩ : TangentBundle (𝓡∂ (2 + 1)) W.W)) h3

theorem support_eq : Γ.support =
    (fun a : Γ.Stratum × ℝ × ℝ × ℝ => Γ.thick a.1 a.2) '' {a | a.2 ∈ Γ.plate a.1} := by
  ext x
  constructor
  · rintro (h | h) <;> obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 h
    exacts [⟨(.inr c, p), hp, rfl⟩, ⟨(.inl c, p), hp, rfl⟩]
  · rintro ⟨⟨r | c, p⟩, hp, rfl⟩
    exacts [.inr (mem_iUnion.2 ⟨r, p, hp, rfl⟩), .inl (mem_iUnion.2 ⟨c, p, hp, rfl⟩)]

/-- **The framing is continuous** on the graph. -/
theorem continuousOn_framing : ContinuousOn
    (fun x => (⟨x, Γ.framing x⟩ : TangentBundle (𝓡∂ (2 + 1)) W.W)) Γ.support := by
  have hK : IsCompact {a : Γ.Stratum × ℝ × ℝ × ℝ | a.2 ∈ Γ.plate a.1} := by
    have h : {a : Γ.Stratum × ℝ × ℝ × ℝ | a.2 ∈ Γ.plate a.1} = ⋃ e, {e} ×ˢ Γ.plate e := by
      ext ⟨e, p⟩
      simp
    exact h ▸ isCompact_iUnion fun e => isCompact_singleton.prod (isCompact_plate e)
  rw [support_eq]
  refine TopManifold.continuousOn_image_of_isCompact hK (continuousOn_prod_of_discrete_left.2
    fun e => (Γ.continuousOn_thick e).mono (plate_subset e)) (continuousOn_prod_of_discrete_left.2
      fun e => (continuousOn_push e).congr fun p hp => ?_)
  simp only [Function.comp_apply, framing_thick (show p ∈ Γ.plate e from hp)]

theorem line_mem_plate (r : Fin Γ.arcs) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (1 / 2, 1 - τ, 0) ∈ Γ.plate (.inl r) :=
  ⟨rfl, ⟨by linarith [hτ.2], by linarith [hτ.1]⟩, rfl⟩

theorem square_mem_plate (c : Fin Γ.coupons) {q : ℝ × ℝ} (hq : q ∈ couponSquare) :
    (q.1, q.2, 0) ∈ Γ.plate (.inr c) :=
  ⟨hq.1, hq.2, rfl⟩

/-- The points of an arc on the boundary are its ends that are on no coupon. -/
theorem line_mem_boundary_iff (r : Fin Γ.arcs) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    Γ.arc r (1 / 2, 1 - τ, 0) ∈ (𝓡∂ (2 + 1)).boundary W.W ↔
      ∃ e, (∀ c top, (r, e) ∉ Γ.legs c top) ∧ 1 - τ = level e := by
  obtain ⟨U, -, hbU, -, -, h⟩ := Γ.isThick_arc r
  have hb := plate_subset _ (line_mem_plate r hτ)
  exact (h _ ⟨hbU hb, box_subset_within _ hb⟩).2.1

theorem boundaryPoints_subset : boundaryPoints W ⊆ (𝓡∂ (2 + 1)).boundary W.W :=
  (union_subset_union (image_subset_range _ _) (image_subset_range _ _)).trans W.range_union.subset

variable (Γ) in
/-- **The framed graph** of the middle lines, run downwards, and the squares of the boxes. -/
def toFramedGraph : FramedGraph W (Fin Γ.arcs) (Fin Γ.coupons) where
  arc r τ := Γ.arc r (1 / 2, 1 - τ, 0)
  coupon c q := Γ.coupon c (q.1, q.2, 0)
  framing := Γ.framing
  contMDiffOn_arc r := by
    obtain ⟨U, -, hbU, h, -⟩ := Γ.isThick_arc r
    have h1 : ContDiff ℝ ∞ fun τ : ℝ => ((1 / 2, 1 - τ, 0) : ℝ × ℝ × ℝ) := by fun_prop
    exact h.comp h1.contMDiff.contMDiffOn fun τ hτ => ⟨hbU (plate_subset _ (line_mem_plate r hτ)),
      box_subset_within _ (plate_subset _ (line_mem_plate r hτ))⟩
  contMDiffOn_coupon c := by
    obtain ⟨U, -, hbU, h, -⟩ := Γ.isThick_coupon c
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((q.1, q.2, 0) : ℝ × ℝ × ℝ) := by fun_prop
    exact h.comp h1.contMDiff.contMDiffOn fun q hq => ⟨hbU (plate_subset _ (square_mem_plate c hq)),
      box_subset_within _ (plate_subset _ (square_mem_plate c hq))⟩
  arc_injective r r' τ hτ τ' hτ' h := by
    have hb := plate_subset _ (line_mem_plate r hτ)
    have hb' := plate_subset _ (line_mem_plate r' hτ')
    by_cases hr : r = r'
    · subst hr
      have h1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) (Γ.injOn_thick (.inl r) hb hb' h)
      exact ⟨rfl, by linarith⟩
    · exact absurd h ((Γ.arc_disjoint r r' hr).ne_of_mem (mem_image_of_mem _ hb)
        (mem_image_of_mem _ hb'))
  coupon_injective c c' q hq q' hq' h := by
    have hb := plate_subset _ (square_mem_plate c hq)
    have hb' := plate_subset _ (square_mem_plate c' hq')
    by_cases hc : c = c'
    · subst hc
      have h1 := Γ.injOn_thick (.inr c) hb hb' h
      exact ⟨rfl, Prod.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.1) h1)
        (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h1)⟩
    · exact absurd h ((Γ.coupon_disjoint c c' hc).ne_of_mem (mem_image_of_mem _ hb)
        (mem_image_of_mem _ hb'))
  arc_coupon r c τ hτ q hq h := by
    obtain ⟨e, top, -, h1, x, h2, -⟩ := exists_place (line_mem_plate r hτ) (square_mem_plate c hq) h
    have h3 : 1 - τ = level e := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h1
    have h4 : q.2 = level top := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h2
    refine ⟨?_, ?_⟩
    · cases e <;> simp only [level, Bool.false_eq_true, if_false, if_true] at h3
      exacts [.inr (by linarith), .inl (by linarith)]
    · cases top <;> simp only [level, Bool.false_eq_true, if_false, if_true] at h4
      exacts [.inl h4, .inr h4]
  arc_mem_boundary_iff r τ hτ := by
    rw [line_mem_boundary_iff r hτ]
    refine ⟨fun ⟨e, he, h⟩ => ⟨?_, fun c ⟨q, hq, h1⟩ => ?_⟩, fun ⟨h, h1⟩ => ?_⟩
    · cases e <;> simp only [level, Bool.false_eq_true, if_false, if_true] at h
      exacts [.inr (by linarith), .inl (by linarith)]
    · obtain ⟨e', top, hm, h2, -⟩ :=
        exists_place (line_mem_plate r hτ) (square_mem_plate c hq) h1.symm
      have h3 : level e = level e' := h.symm.trans (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h2)
      have h4 : e = e' := by cases e <;> cases e' <;> simp [level] at h3 ⊢
      exact he c top (h4 ▸ hm)
    · obtain ⟨e, he⟩ : ∃ e, 1 - τ = level e := by
        rcases h with rfl | rfl
        exacts [⟨true, by simp [level]⟩, ⟨false, by simp [level]⟩]
      refine ⟨e, fun c top hm => h1 c ?_, he⟩
      obtain ⟨x, hx, h2⟩ := exists_attached hm
      exact ⟨(x, level top), ⟨hx, level_mem top⟩, he ▸ (h2 0 (by norm_num)).symm⟩
  coupon_notMem_boundary c q hq h := by
    obtain ⟨U, -, hbU, -, -, h1⟩ := Γ.isThick_coupon c
    have hb := plate_subset _ (square_mem_plate c hq)
    obtain ⟨e, he, -⟩ := (h1 _ ⟨hbU hb, box_subset_within _ hb⟩).2.1.1 h
    exact he
  arc_notMem_boundaryPoints r τ hτ h := by
    obtain ⟨e, he, h1⟩ := (line_mem_boundary_iff r hτ).1 (boundaryPoints_subset h)
    exact Γ.end_notMem r e he (h1 ▸ h)
  continuousOn_framing := by
    refine Γ.continuousOn_framing.mono (union_subset (iUnion_subset fun r => ?_)
      (iUnion_subset fun c => ?_))
    · rintro _ ⟨τ, hτ, rfl⟩
      exact .inr (mem_iUnion.2 ⟨r, _, line_mem_plate r hτ, rfl⟩)
    · rintro _ ⟨q, hq, rfl⟩
      exact .inl (mem_iUnion.2 ⟨c, _, square_mem_plate c hq, rfl⟩)
  linearIndependent_arc r τ hτ := by
    obtain ⟨U, hU, hbU, h⟩ := Γ.isThick_arc r
    replace h : IsThickOn W _ (Γ.arc r) U := h
    have hp := line_mem_plate r hτ
    have hb := plate_subset _ hp
    have hpU := And.intro (hbU hb) (box_subset_within {e | ∀ c top, (r, e) ∉ Γ.legs c top} hb)
    have h1 : HasFDerivWithinAt (fun τ : ℝ => ((1 / 2, 1 - τ, 0) : ℝ × ℝ × ℝ))
        ((0 : ℝ →L[ℝ] ℝ).prod ((-ContinuousLinearMap.id ℝ ℝ).prod 0)) (Icc 0 1) τ :=
      ((hasFDerivAt_const _ τ).prodMk (((hasFDerivAt_id τ).const_sub 1).prodMk
        (hasFDerivAt_const _ τ))).hasFDerivWithinAt
    have h2 := mfderivWithin_comp_thick (g := fun τ : ℝ => (1 / 2, 1 - τ, 0)) h hU hpU h1
      (uniqueDiffOn_Icc_zero_one τ hτ) (fun τ hτ => box_subset_within _
        (plate_subset _ (line_mem_plate r hτ))) 1
    have h3 := (framing_thick hp).trans (h.speed_eq hU hpU rfl)
    have h4 : LinearIndependent ℝ ![((0, -1, 0) : ℝ × ℝ × ℝ), (0, 0, 1)] := by
      simp [LinearIndependent.pair_iff]
    have h5 := h4.map' (derivUpTo {e | ∀ c top, (r, e) ∉ Γ.legs c top} (Γ.arc r)
      (1 / 2, 1 - τ, 0)).toLinearMap (LinearMap.ker_eq_bot.2 (h.2.2 _ hpU).1)
    have h6 : (![arcDeriv (fun τ => Γ.arc r (1 / 2, 1 - τ, 0)) τ,
        Γ.framing (Γ.arc r (1 / 2, 1 - τ, 0))] : Fin 2 → EuclideanSpace ℝ (Fin (2 + 1))) =
        (derivUpTo {e | ∀ c top, (r, e) ∉ Γ.legs c top} (Γ.arc r) (1 / 2, 1 - τ, 0)).toLinearMap ∘
          ![((0, -1, 0) : ℝ × ℝ × ℝ), (0, 0, 1)] := by
      funext i
      fin_cases i
      · refine h2.trans ?_
        simp
      · exact h3
    rw [← h6] at h5
    exact h5
  isPositiveFrame_coupon c q hq := by
    obtain ⟨U, hU, hbU, h⟩ := Γ.isThick_coupon c
    replace h : IsThickOn W ∅ (Γ.coupon c) U := h
    have hp := square_mem_plate c hq
    have hb := plate_subset _ hp
    have hpU := And.intro (hbU hb) (box_subset_within ∅ hb)
    have h0 : within ∅ = univ := by simp [within]
    have h1 : HasFDerivWithinAt (fun q : ℝ × ℝ => ((q.1, q.2, 0) : ℝ × ℝ × ℝ))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0))
          couponSquare q :=
      (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const _ q))).hasFDerivWithinAt
    have h2 := mfderivWithin_comp_thick (g := fun q : ℝ × ℝ => (q.1, q.2, 0)) h hU hpU h1
      ((uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one) q hq)
      (fun q hq => box_subset_within _ (plate_subset _ (square_mem_plate c hq)))
    have h3 := (framing_thick hp).trans (h.speed_eq hU hpU rfl)
    have h4 := isPositiveFrame_iff_preservesAt.2 ((h.2.2 _ hpU).2.2 (by
      rw [← ModelWithCorners.compl_boundary]
      exact fun h5 => ((h.2.2 _ hpU).2.1.1 h5).choose_spec.1))
    rw [derivUpTo, h0, mfderivWithin_univ] at h2 h3
    have h5 : (![couponVelocity (fun q => Γ.coupon c (q.1, q.2, 0)) q (1, 0),
        couponVelocity (fun q => Γ.coupon c (q.1, q.2, 0)) q (0, 1),
          Γ.framing (Γ.coupon c (q.1, q.2, 0))] : Fin 3 → EuclideanSpace ℝ (Fin (2 + 1))) =
        ![mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.coupon c) (q.1, q.2, 0) (1, 0, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.coupon c) (q.1, q.2, 0) (0, 1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.coupon c) (q.1, q.2, 0) (0, 0, 1)] := by
      funext i
      fin_cases i
      exacts [h2 (1, 0), h2 (0, 1), h3]
    rw [← h5] at h4
    exact h4
  framing_tangent r τ hτ hb := by
    obtain ⟨U, hU, hbU, h⟩ := Γ.isThick_arc r
    replace h : IsThickOn W _ (Γ.arc r) U := h
    have hp := line_mem_plate r hτ
    have h1 := box_subset_within {e | ∀ c top, (r, e) ∉ Γ.legs c top} (plate_subset _ hp)
    have h2 : ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞ (fun z : ℝ => Γ.arc r (1 / 2, 1 - τ, z))
        univ 0 :=
      (h.contMDiffWithinAt hU ⟨hbU (plate_subset _ hp), h1⟩).comp 0
        (f := fun z : ℝ => ((1 / 2, 1 - τ, z) : ℝ × ℝ × ℝ)) (ContDiff.contMDiff (by fun_prop)
          |>.contMDiffAt.contMDiffWithinAt) fun _ _ => h1
    have h3 := _root_.Manifold.mfderiv_apply_zero_eq_zero
      ((contMDiffWithinAt_univ.1 h2).mdifferentiableAt (by simp))
      BoundarylessManifold.isInteriorPoint hb (1 : ℝ)
    exact (congrArg (fun v : EuclideanSpace ℝ (Fin (2 + 1)) => v 0) (framing_thick hp)).trans h3

end FurtherTheory.GraphHQFT.RibbonGraph
