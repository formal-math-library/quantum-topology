/-
Finite sets of points in general position in space, and triangles on such points.
-/
import Canon.Lemmas.LinkHomotopy.Config
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Thickening

/-!
# General position

Four points are coplanar exactly when their signed volume vanishes.  A finite set is in general
position when no four of its points are coplanar; such a set can be extended inside any non-empty
open set.  A segment between points of the set meets the triangle on three others at most once,
and never on an edge.

## Main definitions and results

* `LinkHomotopy.vol`, `LinkHomotopy.IsGeneric`, `LinkHomotopy.IsGeneric.exists_insert`,
  `LinkHomotopy.IsGeneric.exists_extend`.
* `LinkHomotopy.planePoint`, `LinkHomotopy.planePoint_inj`, `LinkHomotopy.mem_hull_iff`.
-/

open Set

noncomputable section

namespace LinkHomotopy

/-- The signed volume spanned by four points. -/
def vol (a b c d : ℂ × ℝ) : ℝ :=
  (b.1.re - a.1.re) * ((c.1.im - a.1.im) * (d.2 - a.2) - (c.2 - a.2) * (d.1.im - a.1.im)) -
    (b.1.im - a.1.im) * ((c.1.re - a.1.re) * (d.2 - a.2) - (c.2 - a.2) * (d.1.re - a.1.re)) +
    (b.2 - a.2) * ((c.1.re - a.1.re) * (d.1.im - a.1.im) - (c.1.im - a.1.im) * (d.1.re - a.1.re))

/-- Exchanging the last two points changes the sign of the volume. -/
theorem vol_swap_right (a b c d : ℂ × ℝ) : vol a b d c = -vol a b c d := by
  simp only [vol]; ring

/-- Exchanging the middle points changes the sign of the volume. -/
theorem vol_swap_middle (a b c d : ℂ × ℝ) : vol a c b d = -vol a b c d := by
  simp only [vol]; ring

/-- Exchanging the first two points changes the sign of the volume. -/
theorem vol_swap_left (a b c d : ℂ × ℝ) : vol b a c d = -vol a b c d := by
  simp only [vol]; ring

/-- The volume vanishes at a vertex. -/
theorem vol_self_first (a b c : ℂ × ℝ) : vol a b c a = 0 := by
  simp only [vol]; ring

/-- The volume is affine in the last point. -/
theorem vol_combo (a b c d e : ℂ × ℝ) {s t : ℝ} (h : s + t = 1) :
    vol a b c (s • d + t • e) = s * vol a b c d + t * vol a b c e := by
  obtain rfl : s = 1 - t := by linarith
  simp only [vol, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Complex.add_re,
    Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

/-- The volume changes linearly under translations of the last point. -/
theorem vol_add_smul (a b c x d : ℂ × ℝ) (ε : ℝ) :
    vol a b c (x + ε • (d - a)) = vol a b c x + ε * vol a b c d := by
  simp only [vol, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
    Prod.snd_sub, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.smul_re,
    Complex.smul_im, smul_eq_mul]
  ring

/-- The volume is continuous in the last point. -/
theorem continuous_vol (a b c : ℂ × ℝ) : Continuous (vol a b c) := by
  unfold vol; fun_prop

/-- No four points of the set are coplanar. -/
def IsGeneric (P : Finset (ℂ × ℝ)) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    vol a b c d ≠ 0

/-- A subset of a set in general position is in general position. -/
theorem IsGeneric.mono {P Q : Finset (ℂ × ℝ)} (h : IsGeneric Q) (hPQ : P ⊆ Q) : IsGeneric P :=
  fun a ha b hb c hc d hd => h a (hPQ ha) b (hPQ hb) c (hPQ hc) d (hPQ hd)

/-- A set in general position with at least four points can be extended inside any non-empty
open set. -/
theorem IsGeneric.exists_insert {P : Finset (ℂ × ℝ)} (hP : IsGeneric P) (h4 : 4 ≤ P.card)
    {O : Set (ℂ × ℝ)} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ x ∈ O, x ∉ P ∧ IsGeneric (insert x P) := by
  classical
  -- the planes to avoid
  let T : Finset ((ℂ × ℝ) × (ℂ × ℝ) × (ℂ × ℝ)) :=
    (P ×ˢ P ×ˢ P).filter fun z => z.1 ≠ z.2.1 ∧ z.1 ≠ z.2.2 ∧ z.2.1 ≠ z.2.2
  have key : ∀ U : Finset ((ℂ × ℝ) × (ℂ × ℝ) × (ℂ × ℝ)), U ⊆ T →
      ∃ W, IsOpen W ∧ W.Nonempty ∧ W ⊆ O ∧ ∀ z ∈ U, ∀ x ∈ W, vol z.1 z.2.1 z.2.2 x ≠ 0 := by
    intro U
    induction U using Finset.induction with
    | empty => exact fun _ => ⟨O, hO, hne, subset_rfl, by simp⟩
    | @insert z U _ ih =>
      intro hU
      obtain ⟨W, hW, ⟨x, hx⟩, hWO, hWU⟩ := ih ((Finset.subset_insert _ _).trans hU)
      obtain ⟨hzP, h12, h13, h23⟩ := Finset.mem_filter.1 (hU (Finset.mem_insert_self z U))
      simp only [Finset.mem_product] at hzP
      obtain ⟨d, hd, hdz⟩ : ∃ d ∈ P, d ∉ ({z.1, z.2.1, z.2.2} : Finset (ℂ × ℝ)) := by
        by_contra hc
        push Not at hc
        have := (Finset.card_le_card hc).trans Finset.card_le_three
        omega
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hdz
      have hvd : vol z.1 z.2.1 z.2.2 d ≠ 0 :=
        hP _ hzP.1 _ hzP.2.1 _ hzP.2.2 d hd h12 h13 (Ne.symm hdz.1) h23 (Ne.symm hdz.2.1)
          (Ne.symm hdz.2.2)
      refine ⟨W ∩ {y | vol z.1 z.2.1 z.2.2 y ≠ 0},
        hW.inter (isOpen_ne_fun (continuous_vol _ _ _) continuous_const), ?_,
        inter_subset_left.trans hWO, ?_⟩
      · rcases ne_or_eq (vol z.1 z.2.1 z.2.2 x) 0 with hv | hv
        · exact ⟨x, hx, hv⟩
        have hc : Continuous fun ε : ℝ => x + ε • (d - z.1) := by fun_prop
        obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 (hW.preimage hc) 0 (by simpa using hx)
        refine ⟨x + (η / 2) • (d - z.1), hball ?_, ?_⟩
        · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hη)]
          linarith
        · simp only [mem_ofPred_eq]
          rw [vol_add_smul, hv, zero_add]
          exact mul_ne_zero (half_pos hη).ne' hvd
      · intro w hw y hy
        rcases Finset.mem_insert.1 hw with rfl | hw
        · exact hy.2
        · exact hWU w hw y hy.1
  obtain ⟨W, -, ⟨x, hx⟩, hWO, hW⟩ := key T subset_rfl
  have hT : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → a ≠ c → b ≠ c → vol a b c x ≠ 0 :=
    fun a ha b hb c hc hab hac hbc => hW (a, b, c) (by simp [T, *]) x hx
  have hxP : x ∉ P := fun hxP => by
    obtain ⟨b, hb, hbx⟩ := Finset.exists_mem_ne (by omega : 1 < P.card) x
    obtain ⟨c, hc, hcx⟩ : ∃ c ∈ P, c ∉ ({x, b} : Finset (ℂ × ℝ)) := by
      by_contra hc
      push Not at hc
      have := (Finset.card_le_card hc).trans Finset.card_le_two
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcx
    exact hT x hxP b hb c hc (Ne.symm hbx) (Ne.symm hcx.1) (Ne.symm hcx.2) (vol_self_first x b c)
  refine ⟨x, hWO hx, hxP, fun a ha b hb c hc d hd hab hac had hbc hbd hcd => ?_⟩
  rcases Finset.mem_insert.1 ha with rfl | ha'
  · rw [vol_swap_left, neg_ne_zero, vol_swap_middle, neg_ne_zero, vol_swap_right, neg_ne_zero]
    exact hT b ((Finset.mem_insert.1 hb).resolve_left hab.symm) c
      ((Finset.mem_insert.1 hc).resolve_left hac.symm) d
      ((Finset.mem_insert.1 hd).resolve_left had.symm) hbc hbd hcd
  rcases Finset.mem_insert.1 hb with rfl | hb'
  · rw [vol_swap_middle, neg_ne_zero, vol_swap_right, neg_ne_zero]
    exact hT a ha' c ((Finset.mem_insert.1 hc).resolve_left hbc.symm) d
      ((Finset.mem_insert.1 hd).resolve_left hbd.symm) hac had hcd
  rcases Finset.mem_insert.1 hc with rfl | hc'
  · rw [vol_swap_right, neg_ne_zero]
    exact hT a ha' b hb' d ((Finset.mem_insert.1 hd).resolve_left hcd.symm) hab had hbd
  rcases Finset.mem_insert.1 hd with rfl | hd'
  · exact hT a ha' b hb' c hc' hab hac hbc
  · exact hP a ha' b hb' c hc' d hd' hab hac had hbc hbd hcd

/-- Finitely many new points in general position, each inside a given open set. -/
theorem IsGeneric.exists_extend {P : Finset (ℂ × ℝ)} (hP : IsGeneric P) (h4 : 4 ≤ P.card)
    {ι : Type*} [Finite ι] (O : ι → Set (ℂ × ℝ)) (hO : ∀ i, IsOpen (O i))
    (hne : ∀ i, (O i).Nonempty) :
    ∃ (v : ι → ℂ × ℝ) (Q : Finset (ℂ × ℝ)), IsGeneric Q ∧ P ⊆ Q ∧ Function.Injective v ∧
      ∀ i, v i ∈ O i ∧ v i ∈ Q ∧ v i ∉ P := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ S : Finset ι, ∃ (v : ι → ℂ × ℝ) (Q : Finset (ℂ × ℝ)), IsGeneric Q ∧ P ⊆ Q ∧
      InjOn v S ∧ ∀ i ∈ S, v i ∈ O i ∧ v i ∈ Q ∧ v i ∉ P := by
    intro S
    induction S using Finset.induction with
    | empty => exact ⟨fun _ => 0, P, hP, subset_rfl, by simp, by simp⟩
    | @insert a S ha ih =>
      obtain ⟨v, Q, hQ, hPQ, hinj, hv⟩ := ih
      obtain ⟨x, hxO, hxQ, hxg⟩ :=
        hQ.exists_insert (h4.trans (Finset.card_le_card hPQ)) (hO a) (hne a)
      have hne' : ∀ i ∈ S, i ≠ a := fun i hi e => ha (e ▸ hi)
      refine ⟨Function.update v a x, insert x Q, hxg, hPQ.trans (Finset.subset_insert _ _),
        ?_, fun i hi => ?_⟩
      · rw [Finset.coe_insert, injOn_insert (Finset.mem_coe.not.2 ha)]
        refine ⟨fun i hi j hj e => hinj hi hj ?_, ?_⟩
        · rwa [Function.update_of_ne (hne' i hi), Function.update_of_ne (hne' j hj)] at e
        · rintro ⟨i, hi, e⟩
          rw [Function.update_self, Function.update_of_ne (hne' i hi)] at e
          exact hxQ (e ▸ (hv i hi).2.1)
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [Function.update_self]
          exact ⟨hxO, Finset.mem_insert_self _ _, fun h => hxQ (hPQ h)⟩
        · rw [Function.update_of_ne (hne' i hi)]
          exact ⟨(hv i hi).1, Finset.mem_insert_of_mem (hv i hi).2.1, (hv i hi).2.2⟩
  obtain ⟨v, Q, hQ, hPQ, hinj, hv⟩ := key Finset.univ
  exact ⟨v, Q, hQ, hPQ, injOn_univ.1 (by simpa using hinj), fun i => hv i (Finset.mem_univ i)⟩

/-! ### Triangles -/

/-- The point with the coordinates `β`, `γ` in the plane of three points. -/
def planePoint (a v b : ℂ × ℝ) (β γ : ℝ) : ℂ × ℝ :=
  a + β • (v - a) + γ • (b - a)

/-- Coordinates in the plane of three points that span one are unique. -/
theorem planePoint_inj {a v b d : ℂ × ℝ} (h : vol a v b d ≠ 0) {β γ β' γ' : ℝ}
    (he : planePoint a v b β γ = planePoint a v b β' γ') : β = β' ∧ γ = γ' := by
  have h1 := congrArg (fun z : ℂ × ℝ => z.1.re) he
  have h2 := congrArg (fun z : ℂ × ℝ => z.1.im) he
  have h3 := congrArg (fun z : ℂ × ℝ => z.2) he
  simp only [planePoint, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
    Prod.snd_sub, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.smul_re,
    Complex.smul_im, smul_eq_mul] at h1 h2 h3
  have e1 : (β - β') * vol a v b d = 0 := by
    simp only [vol]
    linear_combination ((b.1.im - a.1.im) * (d.2 - a.2) - (b.2 - a.2) * (d.1.im - a.1.im)) * h1 -
      ((b.1.re - a.1.re) * (d.2 - a.2) - (b.2 - a.2) * (d.1.re - a.1.re)) * h2 +
      ((b.1.re - a.1.re) * (d.1.im - a.1.im) - (b.1.im - a.1.im) * (d.1.re - a.1.re)) * h3
  have e2 : (γ - γ') * vol a v b d = 0 := by
    simp only [vol]
    linear_combination -((v.1.im - a.1.im) * (d.2 - a.2) - (v.2 - a.2) * (d.1.im - a.1.im)) * h1 +
      ((v.1.re - a.1.re) * (d.2 - a.2) - (v.2 - a.2) * (d.1.re - a.1.re)) * h2 -
      ((v.1.re - a.1.re) * (d.1.im - a.1.im) - (v.1.im - a.1.im) * (d.1.re - a.1.re)) * h3
  exact ⟨sub_eq_zero.1 ((mul_eq_zero.1 e1).resolve_right h),
    sub_eq_zero.1 ((mul_eq_zero.1 e2).resolve_right h)⟩

/-- The points of a triangle in coordinates. -/
theorem mem_hull_iff {a v b x : ℂ × ℝ} : x ∈ convexHull ℝ {a, v, b} ↔
    ∃ β γ : ℝ, 0 ≤ β ∧ 0 ≤ γ ∧ β + γ ≤ 1 ∧ x = planePoint a v b β γ := by
  constructor
  · intro hx
    have hc : Convex ℝ {x | ∃ β γ : ℝ, 0 ≤ β ∧ 0 ≤ γ ∧ β + γ ≤ 1 ∧ x = planePoint a v b β γ} := by
      rintro _ ⟨β, γ, h1, h2, h3, rfl⟩ _ ⟨β', γ', h1', h2', h3', rfl⟩ s t hs ht hst
      refine ⟨s * β + t * β', s * γ + t * γ', by positivity, by positivity, by nlinarith, ?_⟩
      obtain rfl : s = 1 - t := by linarith
      simp only [planePoint]
      module
    refine convexHull_min ?_ hc hx
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨⟨0, 0, le_rfl, le_rfl, by norm_num, by simp [planePoint]⟩,
      ⟨1, 0, zero_le_one, le_rfl, by norm_num, by simp [planePoint]⟩,
      ⟨0, 1, le_rfl, zero_le_one, by norm_num, by simp [planePoint]⟩⟩
  · rintro ⟨β, γ, h1, h2, h3, rfl⟩
    have hm : ∀ z ∈ ({a, v, b} : Set (ℂ × ℝ)), z ∈ convexHull ℝ ({a, v, b} : Set (ℂ × ℝ)) :=
      fun z hz => subset_convexHull ℝ _ hz
    have := (convex_convexHull ℝ ({a, v, b} : Set (ℂ × ℝ))).sum_mem
      (t := (Finset.univ : Finset (Fin 3))) (w := ![1 - β - γ, β, γ]) (z := ![a, v, b])
      (fun i _ => by fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_three]; ring)
      (fun i _ => by fin_cases i <;> simp [hm a (by simp), hm v (by simp), hm b (by simp)])
    convert this using 1
    simp [Fin.sum_univ_three, planePoint]
    module

/-- Every point of the plane of three points has volume zero with them. -/
theorem vol_planePoint (a v b : ℂ × ℝ) (β γ : ℝ) : vol a v b (planePoint a v b β γ) = 0 := by
  simp only [vol, planePoint, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

/-- A point of the closed cylinder joined to one of the open cylinder by a segment sees the rest
of the segment in the open cylinder. -/
theorem combo_mem_innerCylinder {x y : ℂ × ℝ} (hx : x ∈ innerCylinder)
    (hy : y ∈ DiscStringLink.cylinder) {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hst : s + t = 1) :
    s • x + t • y ∈ innerCylinder := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  rw [mem_ball_zero_iff] at hx1
  rw [mem_closedBall_zero_iff] at hy1
  refine ⟨mem_ball_zero_iff.2 ?_, ?_, ?_⟩
  · calc ‖s • x.1 + t • y.1‖ ≤ s * ‖x.1‖ + t * ‖y.1‖ := by
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.le, Real.norm_of_nonneg ht]
      _ < 1 := by nlinarith
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    nlinarith
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    nlinarith

end LinkHomotopy
