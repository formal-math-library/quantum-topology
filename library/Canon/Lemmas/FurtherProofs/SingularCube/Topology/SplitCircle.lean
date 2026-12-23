/-
A circle split off from a strand of a link.
-/
import Canon.Lemmas.Knot.Circle
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.BridgeArcs
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.Pieces
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.StrandChart
import Canon.Lemmas.Topology.CircleArc

/-!
# A circle split off from a strand of a link

In the ball of the bridge under a strand a link is a smoothed crossing.  When it is replaced by the
other smoothing, a circle is split off.

## Main result

* `FurtherProofs.SingularCube.IsStrandChart.exists_equiv_option`: the new link has one more
  component.
-/

open Metric Set
open scoped Manifold

noncomputable section

namespace FurtherProofs.SingularCube

variable {n m : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
  {ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

namespace IsStrandChart

variable (h : IsStrandChart K ψ)
include h

/-- In the chart the link is the axis. -/
theorem eq_of_mem {p : EuclideanSpace ℝ (Fin 3)} (hp : ψ p ∈ K.carrier) : p = !₂[0, p 1, 0] := by
  obtain ⟨h0, h2⟩ := (h.mem_iff p).1 hp
  ext k
  fin_cases k
  exacts [h0, rfl, h2]

/-- The axis lies on one component. -/
theorem apply_mem_range {c : Fin n} (hc : ψ 0 ∈ range (K c)) (y : ℝ) :
    ψ !₂[0, y, 0] ∈ range (K c) := by
  obtain ⟨j, hj⟩ := K.exists_subset_range_of_subset_carrier
    (isPreconnected_range (f := fun y : ℝ => ψ !₂[0, y, 0])
      (h.isOrientedBall.1.continuous.comp (by fun_prop))) (range_nonempty _) (by
      rintro _ ⟨y, rfl⟩
      exact (h.mem_iff _).2 ⟨rfl, rfl⟩)
  have h1 : ψ 0 ∈ range (K j) :=
    hj ⟨_, (congrArg ψ (h.eq_of_mem (mem_iUnion.2 ⟨c, hc⟩))).symm⟩
  have h2 : j = c := by
    by_contra hne
    exact disjoint_left.1 (K.pairwise_disjoint_range hne) h1 hc
  exact h2 ▸ hj ⟨y, rfl⟩

/-- Only the component of the axis meets the chart. -/
theorem eq_of_mem_range {c : Fin n} (hc : ψ 0 ∈ range (K c)) {k : Fin n}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : ψ p ∈ range (K k)) : k = c := by
  by_contra hne
  rw [h.eq_of_mem (mem_iUnion.2 ⟨k, hp⟩)] at hp
  exact disjoint_left.1 (K.pairwise_disjoint_range hne) hp (h.apply_mem_range hc _)

/-- The component of the axis without the middle part of the axis. -/
private theorem exists_rest {c : Fin n} (hc : ψ 0 ∈ range (K c)) {r : ℝ} (hr : 0 < r) :
    ∃ R : Set (EuclideanSpace ℝ (Fin 3)), IsCompact R ∧ IsConnected R ∧ ψ !₂[0, r, 0] ∈ R ∧
      ∀ x, x ∈ R ↔ x ∈ range (K c) ∧ ∀ y, |y| < r → x ≠ ψ !₂[0, y, 0] := by
  let e : range (K c) ≃ₜ Circle :=
    ((K.isSmoothEmbedding_toCircle c).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (K.range_toCircle c))).symm
  obtain ⟨P, hP, -, hP1, -, hPl⟩ := Topology.exists_arc_compl e
    (l := fun u => ψ !₂[0, r * u, 0]) (h.isOrientedBall.1.continuous.comp (by fun_prop))
    (fun u v huv => mul_left_cancel₀ hr.ne' (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1)
      (h.injective huv))) fun u => h.apply_mem_range hc _
  refine ⟨P '' Icc 1 3, isCompact_Icc.image_of_continuousOn hP,
    (isConnected_Icc (by norm_num)).image _ hP, ⟨1, by norm_num, by rw [hP1, mul_one]⟩,
    fun x => ?_⟩
  rw [hPl]
  refine and_congr_right fun _ => ⟨fun hx y hy he => hx ⟨y / r, ?_, ?_⟩, ?_⟩
  · rwa [mem_Ioo, ← abs_lt, abs_div, abs_of_pos hr, div_lt_one hr]
  · beta_reduce
    rw [he, mul_div_cancel₀ _ hr.ne']
  · rintro hx ⟨u, hu, rfl⟩
    refine hx _ ?_ rfl
    rw [abs_mul, abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr (abs_lt.2 hu)

/-- In the ball of the bridge the link is a smoothed crossing. -/
theorem isBallSystem : IsBallSystem K (fun _ : Unit => ψ ∘ bridge) fun _ => 0 where
  isOrientedBall _ := h.comp_bridge.isOrientedBall
  eq_of_apply_eq _ _ _ _ he := ⟨rfl, h.comp_bridge.injective he⟩
  mem_iff _ q := (h.mem_iff _).trans (bridge_mem_iff q)

variable (hK' : K'.carrier = smoothing K (fun _ : Unit => ψ ∘ bridge) fun _ => 1)
include hK'

omit h in
/-- Outside the ball the link is not changed. -/
theorem mem_iff_of_notMem {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∉ (ψ ∘ bridge) '' closedBall 0 1) : x ∈ K'.carrier ↔ x ∈ K.carrier := by
  rw [hK']
  exact mem_smoothing_iff_of_notMem _ (by rwa [iUnion_const])

/-- In the ball the link is the other smoothing. -/
theorem bridge_mem_iff (q : EuclideanSpace ℝ (Fin 3)) :
    ψ (bridge q) ∈ K'.carrier ↔ (Knot.saddleTurn 1).symm q ∈ longArcs := by
  rw [hK']
  exact h.isBallSystem.mem_smoothing_iff _ () q

/-- **A circle is split off.**  When the link is changed in the ball of the bridge under one of its
strands, then one more component appears, which contains the middle of the strand. -/
theorem exists_equiv_option {c : Fin n} (hc : ψ 0 ∈ range (K c)) :
    ∃ F : Option (Fin n) ≃ Fin m, (∀ y : ℝ, |y| ≤ 2 → ψ !₂[0, y, 0] ∈ range (K' (F none))) ∧
      ψ '' bridgeArc true ⊆ range (K' (F none)) ∧ ψ '' bridgeArc false ⊆ range (K' (F (some c))) ∧
      ∀ k, range (K k) \ range ψ ⊆ range (K' (F (some k))) := by
  have hψ : Continuous ψ := h.isOrientedBall.1.continuous
  have hcar : K'.carrier = (K.carrier \ ψ '' (bridge '' ball 0 1)) ∪
      ψ '' (bridgeArc true ∪ bridgeArc false) := by
    rw [hK', smoothing, iUnion_const, iUnion_const, image_comp, image_comp, image_bridge_innerArcs]
  have hr := two_le_bridgeEnd
  obtain ⟨R, hRc, hRn, hRe, hR⟩ := h.exists_rest hc (two_pos.trans_le (hr.trans bridgeEnd_lt.le))
  set I : Set (EuclideanSpace ℝ (Fin 3)) :=
    (fun y : ℝ => !₂[0, y, 0]) '' Icc (-bridgeEnd true) (bridgeEnd true) with hI
  have hIc : Continuous fun y : ℝ => (!₂[0, y, 0] : EuclideanSpace ℝ (Fin 3)) := by fun_prop
  let S : Option (Fin n) → Set (EuclideanSpace ℝ (Fin 3)) := fun i => i.elim
    (ψ '' (I ∪ bridgeArc true)) fun k => if k = c then R ∪ ψ '' bridgeArc false else range (K k)
  have hSc : S (some c) = R ∪ ψ '' bridgeArc false := if_pos rfl
  have hSk : ∀ k ≠ c, S (some k) = range (K k) := fun k hk => if_neg hk
  have hI1 : !₂[0, bridgeEnd true, 0] ∈ I := ⟨_, right_mem_Icc.2 (by linarith), rfl⟩
  have hcomp : ∀ i, IsCompact (S i) ∧ IsConnected (S i) := by
    rintro (_ | k)
    · exact ⟨((isCompact_Icc.image hIc).union (isCompact_bridgeArc _).1).image hψ,
        (IsConnected.union ⟨_, hI1, end_mem_bridgeArc true⟩
          ((isConnected_Icc (by linarith)).image _ hIc.continuousOn)
          (isCompact_bridgeArc _).2).image _ hψ.continuousOn⟩
    · rcases eq_or_ne k c with rfl | hk
      · rw [hSc]
        exact ⟨hRc.union ((isCompact_bridgeArc _).1.image hψ),
          IsConnected.union ⟨_, hRe, mem_image_of_mem _ (end_mem_bridgeArc false)⟩ hRn
            ((isCompact_bridgeArc _).2.image _ hψ.continuousOn)⟩
      · rw [hSk k hk]
        exact ⟨K.isCompact_range k, K.isConnected_range k⟩
  have hball : ∀ y, ψ !₂[0, y, 0] ∈ ψ '' (bridge '' ball 0 1) ↔
      bridgeEnd true < |y| ∧ |y| < bridgeEnd false := fun y =>
    h.injective.mem_set_image.trans (mem_image_bridge_ball_iff y)
  have hunion : K'.carrier = ⋃ i, S i := by
    rw [hcar]
    ext x
    rw [mem_iUnion, Option.exists]
    constructor
    · rintro (⟨hx, hx'⟩ | ⟨p, hp | hp, rfl⟩)
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
        rcases eq_or_ne k c with rfl | hkc
        · by_cases hxR : x ∈ R
          · exact Or.inr ⟨k, hSc ▸ Or.inl hxR⟩
          · rw [hR] at hxR
            push Not at hxR
            obtain ⟨y, hy, rfl⟩ := hxR hk
            rw [hball] at hx'
            exact Or.inl ⟨_, Or.inl ⟨y, abs_le.1 (not_lt.1 fun h1 => hx' ⟨h1, hy⟩), rfl⟩, rfl⟩
        · exact Or.inr ⟨k, hSk k hkc ▸ hk⟩
      · exact Or.inl ⟨p, Or.inr hp, rfl⟩
      · exact Or.inr ⟨c, hSc ▸ Or.inr ⟨p, hp, rfl⟩⟩
    · have hout : ∀ k x, x ∈ range (K k) → (∀ y, x = ψ !₂[0, y, 0] →
          ¬ (bridgeEnd true < |y| ∧ |y| < bridgeEnd false)) →
          x ∈ K.carrier \ ψ '' (bridge '' ball 0 1) := fun k x hx hy => by
        refine ⟨mem_iUnion.2 ⟨k, hx⟩, ?_⟩
        rintro ⟨p, hp, rfl⟩
        have h1 := h.eq_of_mem (mem_iUnion.2 ⟨k, hx⟩)
        exact hy _ (congrArg ψ h1) ((hball _).1 (h1 ▸ mem_image_of_mem ψ hp))
      have hinj : ∀ {y y' : ℝ}, ψ !₂[0, y, 0] = ψ !₂[0, y', 0] → y = y' := fun he =>
        congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) (h.injective he)
      rintro (⟨p, ⟨y, hy, rfl⟩ | hp, rfl⟩ | ⟨k, hx⟩)
      · exact Or.inl (hout c _ (h.apply_mem_range hc y) fun y' he h1 =>
          (hinj he ▸ h1.1).not_ge (abs_le.2 hy))
      · exact Or.inr ⟨p, Or.inl hp, rfl⟩
      · rcases eq_or_ne k c with rfl | hkc
        · rw [hSc] at hx
          rcases hx with hx | ⟨p, hp, rfl⟩
          · rw [hR] at hx
            exact Or.inl (hout k x hx.1 fun y he h1 => hx.2 y h1.2 he)
          · exact Or.inr ⟨p, Or.inr hp, rfl⟩
        · rw [hSk k hkc] at hx
          exact Or.inl (hout k x hx fun y he _ => hkc (h.eq_of_mem_range hc (he ▸ hx)))
  have hdisj : ∀ p ∈ I ∪ bridgeArc true, ∀ k, ψ p ∉ S (some k) := by
    intro p hp k hpk
    rcases eq_or_ne k c with rfl | hkc
    · rw [hSc] at hpk
      rcases hpk with hpk | ⟨q, hq, he⟩
      · rw [hR] at hpk
        have h1 := h.eq_of_mem (mem_iUnion.2 ⟨k, hpk.1⟩)
        refine hpk.2 (p 1) ?_ (congrArg ψ h1)
        rcases hp with ⟨y, hy, rfl⟩ | hp
        · exact (abs_le.2 hy).trans_lt bridgeEnd_lt
        · exact abs_lt_of_mem_bridgeArc (h1 ▸ hp)
      · obtain rfl := h.injective he
        rcases hp with ⟨y, hy, rfl⟩ | hp
        · exact (lt_abs_of_mem_bridgeArc hq).not_ge (abs_le.2 hy)
        · exact disjoint_left.1 disjoint_bridgeArc hp hq
    · exact hkc (h.eq_of_mem_range hc (hSk k hkc ▸ hpk))
  have hdisj' : ∀ x, ∀ k ≠ c, x ∈ S (some c) → x ∉ S (some k) := by
    intro x k hkc hx hxk
    rw [hSk k hkc] at hxk
    rw [hSc] at hx
    rcases hx with hx | ⟨q, hq, rfl⟩
    · exact disjoint_left.1 (K.pairwise_disjoint_range hkc) hxk ((hR x).1 hx).1
    · exact hkc (h.eq_of_mem_range hc hxk)
  have h1 : ∀ i j, (S i ∩ S j).Nonempty → i = j := by
    rintro (_ | k) (_ | j) ⟨x, hx, hx'⟩
    · rfl
    · obtain ⟨p, hp, rfl⟩ := hx
      exact absurd hx' (hdisj p hp j)
    · obtain ⟨p, hp, rfl⟩ := hx'
      exact absurd hx (hdisj p hp k)
    · congr 1
      by_contra hne
      rcases eq_or_ne k c with rfl | hk
      · exact hdisj' x j (Ne.symm hne) hx hx'
      rcases eq_or_ne j c with rfl | hj
      · exact hdisj' x k hk hx' hx
      · rw [hSk k hk] at hx
        rw [hSk j hj] at hx'
        exact disjoint_left.1 (K.pairwise_disjoint_range hne) hx hx'
  obtain ⟨F, hF⟩ := exists_equiv_of_pieces K' (fun i => (hcomp i).1.isClosed) (fun i => (hcomp i).2)
    hunion (lab := id) Function.surjective_id h1 fun f _ i j hij => congrArg f hij
  refine ⟨F, fun y hy => hF none ⟨_, Or.inl ⟨y, abs_le.1 (hy.trans hr), rfl⟩, rfl⟩,
    (image_mono subset_union_right).trans (hF none),
    (subset_union_right.trans hSc.superset).trans (hF (some c)), fun k x hx => hF (some k) ?_⟩
  rcases eq_or_ne k c with rfl | hk
  · rw [hSc]
    exact Or.inl ((hR x).2 ⟨hx.1, fun y _ he => hx.2 ⟨_, he.symm⟩⟩)
  · rw [hSk k hk]
    exact hx.1

end IsStrandChart

end FurtherProofs.SingularCube
