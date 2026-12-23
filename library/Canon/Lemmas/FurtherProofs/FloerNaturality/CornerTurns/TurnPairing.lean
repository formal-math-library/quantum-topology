/-
The turns of one system of circles against a field from those of another with a common tuple.
-/
import Canon.Lemmas.FloerAnalysis.SpinPairing.EulerField
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerTurns.BandQuadrants
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerTurns.BandTurns
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerTurns.FieldFill
import Canon.Lemmas.FurtherProofs.LightFloer.Sutured.CountedSpinc.Phase

/-!
# Turns of two systems with a common tuple

Let two crossing families of circles be the cores of positive bands, with one common point chosen
for each number, and let a field have no zeros off discs about these points and a basepoint.  When
it continues into the discs with its zeros in given quarters of the crossings, the Euler measure of
a function on the regions is a sum over the zeros and the circles.  Comparing the quarters, the
turns of the horizontal lines beside the circles of the first family determine those beside the
circles of the second, when the Euler measure and the point measures of enough functions balance.

## Main definitions

* `FurtherProofs.FloerNaturality.IsCornerDiscs`: the discs.
* `FurtherProofs.FloerNaturality.HasBalancedDomain`: functions with balanced measures.

## Main results

* `FurtherProofs.FloerNaturality.eulerMeasure_eq_of_signs`: the Euler measure.
* `FurtherProofs.FloerNaturality.lineTurns_second`: the turns of the second family.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric PoleDegree HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Isotopy FloerAnalysis.SpinClass Sutured.CountedSpinc

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}

/-- Disjoint chart discs about the points `x k` and about `z`: that about `x k` lies at heights
below `d` in the bands `Γ k` and `Γ' (κ k)`, and that about `z` is off all bands up to this
height. -/
structure IsCornerDiscs (Γ Γ' : Fin g → ℝ × ℝ → S) (κ : Equiv.Perm (Fin g)) (x : Fin g → S)
    (z : S) (d : ℝ) (ρ : Option (Fin g) → ℝ) : Prop where
  /-- The radii are positive. -/
  pos : ∀ k, 0 < ρ k
  /-- The closed discs are in the charts. -/
  subset_target : ∀ k : Option (Fin g), closedBall (chartAt ℂ (k.elim z x) (k.elim z x)) (ρ k) ⊆
    (chartAt ℂ (k.elim z x)).target
  /-- The closed discs are disjoint. -/
  disjoint : Pairwise fun k l : Option (Fin g) =>
    Disjoint ((chartAt ℂ (k.elim z x)).symm ''
        closedBall (chartAt ℂ (k.elim z x) (k.elim z x)) (ρ k))
      ((chartAt ℂ (l.elim z x)).symm '' closedBall (chartAt ℂ (l.elim z x) (l.elim z x)) (ρ l))
  /-- The discs about the tuple are low in the bands. -/
  subset_band : ∀ k, (chartAt ℂ (x k)).symm '' closedBall (chartAt ℂ (x k) (x k)) (ρ (some k)) ⊆
    Γ k '' {p | |p.2| < d} ∩ Γ' (κ k) '' {p | |p.2| < d}
  /-- The disc about the basepoint is off the bands. -/
  notMem_disc : ∀ i (p : ℝ × ℝ), |p.2| ≤ d →
    Γ i p ∉ (chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) (ρ none) ∧
      Γ' i p ∉ (chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) (ρ none)

/-- The union of the open discs. -/
def cornerDiscs (x : Fin g → S) (z : S) (ρ : Option (Fin g) → ℝ) : Set S :=
  ⋃ k : Option (Fin g), (chartAt ℂ (k.elim z x)).symm ''
    ball (chartAt ℂ (k.elim z x) (k.elim z x)) (ρ k)

/-- Some function on the regions that vanishes at `z` has the jumps `A` and `A'` across the circles,
and its Euler measure balances twice its point measures at `x`. -/
def HasBalancedDomain (a b : Fin g → Circle → S) (x : Fin g → S) (z : S) (A A' : Fin g → ℤ) :
    Prop :=
  ∃ P : S → ℤ, (∀ y ∈ offCurves (range ∘ a) (range ∘ b),
      ∀ y' ∈ connectedComponentIn (offCurves (range ∘ a) (range ∘ b)) y, P y' = P y) ∧ P z = 0 ∧
    (∀ i θ, (∀ k, a i (Circle.exp θ) ∉ range (b k)) → HasJump P (a i) θ (A i)) ∧
    (∀ i θ, (∀ k, b i (Circle.exp θ) ∉ range (a k)) → HasJump P (b i) θ (A' i)) ∧
    eulerMeasure (range ∘ a) (range ∘ b) P +
      2 * ∑ k, pointMeasureAt (range ∘ a) (range ∘ b) P (x k) = 0

variable [RiemannSurface S] {a b : Fin g → Circle → S} {Γ Γ' : Fin g → ℝ × ℝ → S}
  {κ : Equiv.Perm (Fin g)} {x : Fin g → S} {z : S} {d : ℝ} {ρ : Option (Fin g) → ℝ}

omit [RiemannSurface S] in
/-- Lines at the height of the discs miss them. -/
theorem IsCornerDiscs.notMem (hD : IsCornerDiscs Γ Γ' κ x z d ρ) (hd1 : d < 1)
    (hΓ : Sutured.CountedSpinc.IsBandFamily' a Γ) (hΓ' : Sutured.CountedSpinc.IsBandFamily' b Γ')
    (i : Fin g) {p : ℝ × ℝ} (hp : |p.2| = d) :
    Γ i p ∉ cornerDiscs x z ρ ∧ Γ' i p ∉ cornerDiscs x z ρ := by
  have hp1 : |p.2| < 1 := hp ▸ hd1
  constructor
  all_goals
    intro h
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    replace hk := image_mono ball_subset_closedBall hk
    rcases k with _ | k
  · exact (hD.notMem_disc i p hp.le).1 hk
  · obtain ⟨⟨p', hp', e⟩, -⟩ := hD.subset_band k hk
    have hp'1 : |p'.2| < 1 := lt_trans hp' hd1
    obtain rfl := hΓ.eq_of_apply_eq k i p' p hp'1 hp1 e
    have := ((hΓ.isBand k).injective p' p hp'1 hp1 e).1
    exact (show |p'.2| < d from hp').ne (this ▸ hp)
  · exact (hD.notMem_disc i p hp.le).2 hk
  · obtain ⟨-, ⟨p', hp', e⟩⟩ := hD.subset_band k hk
    have hp'1 : |p'.2| < 1 := lt_trans hp' hd1
    obtain rfl := hΓ'.eq_of_apply_eq (κ k) i p' p hp'1 hp1 e
    have := ((hΓ'.isBand (κ k)).injective p' p hp'1 hp1 e).1
    exact (show |p'.2| < d from hp').ne (this ▸ hp)

/-- The turns of a core against a field with one zero in each disc: those of the line on the other
side of the zero. -/
theorem winds_velocity_of_lineTurns (hΓ : Sutured.CountedSpinc.IsBandFamily' a Γ) (hd0 : 0 < d)
    (hd1 : d < 1) {q : Option (Fin g) → S} {D : Option (Fin g) → Set S} (hqD : ∀ k, q k ∈ D k)
    (hDk : ∀ k, D (some k) ⊆ Γ k '' {p | |p.2| < d})
    (hDz : ∀ i (p : ℝ × ℝ), |p.2| ≤ d → Γ i p ∉ D none) {Y Y₀ : S → ℂ}
    (hYc : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (TransverseField.component Y φ) (φ.source \ range q))
    (hY0 : ∀ p ∉ range q, Y p ≠ 0) (k : Fin g) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hq : ∃ θ t, |t| < 1 ∧ 0 < (σ : ℝ) * t ∧ q (some k) = Γ k (θ, t))
    (hYY : ∀ t, Y (Γ k (t, (-σ : ℤ) * d)) = Y₀ (Γ k (t, (-σ : ℤ) * d)))
    (ha : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun φ : ℝ => a k (Circle.exp φ)) {n : ℤ}
    (hn : LineTurns (Γ k) Y₀ ((-σ : ℤ) * d) n) :
    Winds (fun θ => velocity (a k) (Circle.exp θ) / Y (a k (Circle.exp θ))) n := by
  have habs : |((-σ : ℤ) : ℝ) * d| = d := by
    rcases hσ with rfl | rfl <;> simp [abs_of_pos hd0]
  refine LineTurns.winds_velocity (hΓ.isBand k) ha (hΓ.core k) ((lineTurns_iff (hΓ.isBand k)
    (O := (range q)ᶜ) hYc hY0 (by simp) (habs.trans_lt hd1) fun t l hl => ?_).2 (hn.congr hYY))
  rintro ⟨j, hj⟩
  have hle : |(1 - l) * 0 + l * ((-σ : ℤ) * d)| ≤ d := by
    rw [mul_zero, zero_add, abs_mul, habs, abs_of_nonneg hl.1]
    exact mul_le_of_le_one_left hd0.le hl.2
  rcases j with _ | j
  · exact hDz k _ hle (hj ▸ hqD none)
  · obtain ⟨p', hp', e⟩ := hDk j (hqD (some j))
    obtain rfl := hΓ.eq_of_apply_eq j k p' _ (lt_trans hp' hd1) (hle.trans_lt hd1) (e.trans hj)
    obtain ⟨θ, h, hh, hpos, hqh⟩ := hq
    have e' := ((hΓ.isBand j).injective (θ, h) _ hh (hle.trans_lt hd1) (hqh.symm.trans hj)).1
    simp only [] at e'
    rw [e'] at hpos
    rcases hσ with rfl | rfl <;> push_cast at hpos <;> nlinarith [mul_nonneg hl.1 hd0.le]

variable [CompactSpace S] (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
  (hsa : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a i (Circle.exp θ))
  (hsb : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b i (Circle.exp θ))
  (hΓ : Sutured.CountedSpinc.IsBandFamily' a Γ) (hΓ' : Sutured.CountedSpinc.IsBandFamily' b Γ')
  (hxa : ∀ k, x k ∈ range (a k)) (hxb : ∀ k, x k ∈ range (b (κ k))) (hd0 : 0 < d) (hd1 : d < 1)
  (hD : IsCornerDiscs Γ Γ' κ x z d ρ) {Y₀ : S → ℂ}
  (hY₀c : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
    ContinuousOn (TransverseField.component Y₀ φ) (φ.source ∩ (cornerDiscs x z ρ)ᶜ))
  (hY₀ : ∀ p ∉ cornerDiscs x z ρ, Y₀ p ≠ 0) {m : Option (Fin g) → ℤ}
  (hm : ∀ k : Option (Fin g), Winds (fun θ => TransverseField.component Y₀
    (chartAt ℂ (k.elim z x)) ((chartAt ℂ (k.elim z x)).symm
      (chartAt ℂ (k.elim z x) (k.elim z x) + ρ k * rim θ))) (m k))
  {u v : Fin g → ℤ → ℤ}
  (hu : ∀ k (σ : ℤ), σ = 1 ∨ σ = -1 → LineTurns (Γ k) Y₀ (σ * d) (u k σ))
  (hv : ∀ k (σ : ℤ), σ = 1 ∨ σ = -1 → LineTurns (Γ' k) Y₀ (σ * d) (v k σ))
include ha hb hab hsa hsb hΓ hΓ' hxa hxb hd0 hd1 hD hY₀c hY₀ hm hu hv

/-- **The Euler measure** of a function on the regions, for a continued field with its zeros at the
sides `σ k` of the circles of the first family and `σ' k` of those of the second. -/
theorem eulerMeasure_eq_of_signs {P : S → ℤ}
    (hP : ∀ y ∈ offCurves (range ∘ a) (range ∘ b),
      ∀ y' ∈ connectedComponentIn (offCurves (range ∘ a) (range ∘ b)) y, P y' = P y)
    (hPz : P z = 0) {A A' : Fin g → ℤ}
    (hA : ∀ i θ, (∀ k, a i (Circle.exp θ) ∉ range (b k)) → HasJump P (a i) θ (A i))
    (hA' : ∀ i θ, (∀ k, b i (Circle.exp θ) ∉ range (a k)) → HasJump P (b i) θ (A' i))
    {σ σ' : Fin g → ℤ} (hσ : ∀ k, σ k = 1 ∨ σ k = -1) (hσ' : ∀ k, σ' k = 1 ∨ σ' k = -1) :
    eulerMeasure (range ∘ a) (range ∘ b) P =
      ∑ k, (m (some k) * (pointMeasureAt (range ∘ a) (range ∘ b) P (x k) + (σ k * A k : ℤ) / 2 +
        (σ' k * A' (κ k) : ℤ) / 2) +
          (A k * u k (-σ k) + A' (κ k) * v (κ k) (-σ' k) : ℤ)) := by
  classical
  set c : Option (Fin g) → S := fun k => k.elim z x
  set B : Option (Fin g) → Set S := fun k =>
    (chartAt ℂ (c k)).symm '' ball (chartAt ℂ (c k) (c k)) (ρ k)
  set D : Option (Fin g) → Set S := fun k =>
    (chartAt ℂ (c k)).symm '' closedBall (chartAt ℂ (c k) (c k)) (ρ k)
  have hBD : ∀ k, B k ⊆ D k := fun k => image_mono ball_subset_closedBall
  have hcB : ∀ k, B k ∈ 𝓝 (c k) := fun k =>
    ((chartAt ℂ (c k)).symm.isOpen_image_of_subset_source isOpen_ball
      (ball_subset_closedBall.trans (hD.subset_target k))).mem_nhds ⟨_, mem_ball_self (hD.pos k),
        (chartAt ℂ (c k)).left_inv (mem_chart_source ℂ _)⟩
  choose q hq hqa hqb hpm using fun k => exists_quarter ha hb hab hP (hΓ.isBand k) (hΓ.positive k)
    (hΓ.core k) (hΓ'.isBand (κ k)) (hΓ'.positive (κ k)) (hΓ'.core (κ k)) (hA k) (hA' (κ k)) (hxa k)
    (hxb k)
    (hcB (some k)) (hσ k) (hσ' k)
  set q' : Option (Fin g) → S := fun k => k.elim z q
  have hzB : z ∈ B none := ⟨_, mem_ball_self (hD.pos none),
    (chartAt ℂ z).left_inv (mem_chart_source ℂ _)⟩
  have hqB : ∀ k, q' k ∈ B k := by
    rintro (_ | k)
    exacts [hzB, (hq k).1]
  have hqinj : Injective q' := fun k l h => not_ne_iff.1 fun hne =>
    disjoint_left.1 (hD.disjoint hne) (hBD k (hqB k)) (hBD l (h ▸ hqB l))
  obtain ⟨Y, hYc, hY0, hYO, hYi⟩ := exists_field_fill hD.subset_target hD.disjoint hqB hY₀c hY₀ hm
  have hline : ∀ (s : ℤ), (s = 1 ∨ s = -1) → |(s : ℝ) * d| = d := fun s hs => by
    rcases hs with rfl | rfl <;> simp [abs_of_pos hd0]
  have hneg : ∀ {s : ℤ}, (s = 1 ∨ s = -1) → (-s = 1 ∨ -s = -1) := fun hs => by
    rcases hs with rfl | rfl <;> simp
  have hTa : ∀ k, Winds (fun θ => velocity (a k) (Circle.exp θ) / Y (a k (Circle.exp θ)))
      (u k (-σ k)) := fun k =>
    winds_velocity_of_lineTurns hΓ hd0 hd1 (fun k => hBD k (hqB k))
      (fun k => (hD.subset_band k).trans inter_subset_left)
      (fun i p hp => (hD.notMem_disc i p hp).1) hYc hY0 k (hσ k) (hqa k)
      (fun t => hYO _ (hD.notMem hd1 hΓ hΓ' k (hline _ (hneg (hσ k)))).1) (ha.contMDiff k)
      (hu k _ (hneg (hσ k)))
  have hTb : ∀ k, Winds (fun θ => velocity (b (κ k)) (Circle.exp θ) / Y (b (κ k) (Circle.exp θ)))
      (v (κ k) (-σ' k)) := fun k =>
    winds_velocity_of_lineTurns (a := b ∘ κ) (Γ := Γ' ∘ κ) ⟨fun k => hΓ'.isBand _,
        fun k => hΓ'.core _, fun k => hΓ'.positive _, fun k l p q hp hq e =>
          κ.injective (hΓ'.eq_of_apply_eq _ _ p q hp hq e)⟩ hd0 hd1 (fun k => hBD k (hqB k))
      (fun k => (hD.subset_band k).trans inter_subset_right)
      (fun i p hp => (hD.notMem_disc (κ i) p hp).2) hYc hY0 k (hσ' k) (hqb k)
      (fun t => hYO _ (hD.notMem hd1 hΓ hΓ' (κ k) (hline _ (hneg (hσ' k)))).2)
      (hb.contMDiff (κ k)) (hv (κ k) _ (hneg (hσ' k)))
  have hzoff : z ∈ offCurves (range ∘ a) (range ∘ b) := by
    rintro (h | h) <;> obtain ⟨i, w, hw⟩ := mem_iUnion.1 h <;>
      obtain ⟨s, rfl⟩ := Circle.exp_surjective w
    · have h := (hD.notMem_disc i (s, 0) (by simpa using hd0.le)).1
      rw [hΓ.core, hw] at h
      exact h (hBD none hzB)
    · have h := (hD.notMem_disc i (s, 0) (by simpa using hd0.le)).2
      rw [hΓ'.core, hw] at h
      exact h (hBD none hzB)
  set Z : Finset S := Finset.univ.image q'
  have hZ : (Z : Set S) = range q' := by simp [Z]
  have hT := eulerMeasure_eq_sum_of_field ha hb hab hsa hsb (g := P)
    (fun R hR p hp => by
      rw [regionValue, dif_pos ⟨p, hp⟩]
      obtain ⟨y, hy, rfl⟩ := hR
      exact (hP y hy p hp).trans (hP y hy _ (Set.Nonempty.some_mem ⟨p, hp⟩)).symm)
    (Z := Z) (hZ ▸ range_subset_iff.2 (by
      rintro (_ | k)
      exacts [hzoff, (hq k).2])) (fun φ hφ => by rw [hZ]; exact hYc φ hφ)
    (fun p hp => hY0 p fun h => hp (Finset.mem_coe.1 (hZ.ge h))) (j := extend q' m 0)
    (fun p hp => by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hp
      rw [hqinj.extend_apply]
      exact hYi k)
    hTa (Tb := fun i => v i (-σ' (κ.symm i))) (fun i => by simpa using hTb (κ.symm i)) hA hA'
  rw [hT, Finset.sum_image fun k _ l _ h => hqinj h, Fintype.sum_option,
    ← Equiv.sum_comp κ fun i => A' i * v i (-σ' (κ.symm i))]
  simp only [hqinj.extend_apply]
  rw [show q' none = z from rfl, hPz]
  simp only [show ∀ k, q' (some k) = q k from fun _ => rfl, hpm, Equiv.symm_apply_apply]
  push_cast
  simp only [mul_zero, zero_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

omit hu in
/-- **The turns of the second family.**  When the lines beside the circles of the first family turn
by the opposite of their sides and enough functions are balanced, so do those beside the circles of
the second. -/
theorem lineTurns_second
    (hu : ∀ k (σ : ℤ), σ = 1 ∨ σ = -1 → LineTurns (Γ k) Y₀ (σ * d) (-σ))
    (h₁ : ∀ k, ∃ A', HasBalancedDomain a b x z (Pi.single k 1) A')
    (h₂ : ∀ k, ∃ A, HasBalancedDomain a b x z A (Pi.single k 1)) (k : Fin g) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) : LineTurns (Γ' k) Y₀ (σ * d) (-σ) := by
  have key := @eulerMeasure_eq_of_signs S _ _ g _ a b Γ Γ' κ x z d ρ _ ha hb hab hsa hsb hΓ hΓ' hxa
    hxb hd0 hd1 hD Y₀ hY₀c hY₀ m hm (fun _ σ => -σ) v hu hv
  have hm2 : ∀ k, m (some k) = -2 := fun k => by
    obtain ⟨A', P, hP, hPz, hA, hA', -⟩ := h₁ k
    have e := (key hP hPz hA hA' (σ := fun _ => 1) (σ' := fun _ => 1) (fun _ => Or.inl rfl)
      fun _ => Or.inl rfl).symm.trans (key hP hPz hA hA' (σ := fun _ => -1) (σ' := fun _ => 1)
        (fun _ => Or.inr rfl) fun _ => Or.inl rfl)
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_eq_single k
      (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)] at e
    rw [Pi.single_eq_same] at e
    push_cast at e
    have : (m (some k) : ℚ) = -2 := by linarith
    exact_mod_cast this
  obtain ⟨A, P, hP, hPz, hA, hA', he⟩ := h₂ k
  have hneg : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
  have e := key hP hPz hA hA' (σ := fun _ => 1) (σ' := fun _ => -σ) (fun _ => Or.inl rfl)
    fun _ => hneg
  rw [eq_neg_of_add_eq_zero_left he, ← sub_eq_zero, Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_sub_distrib, Finset.sum_eq_single (κ.symm k) (fun j _ hj => by
      rw [Pi.single_eq_of_ne (fun h => hj (κ.injective (h.trans (κ.apply_symm_apply k).symm))), hm2]
      push_cast
      ring) (by simp), κ.apply_symm_apply, Pi.single_eq_same, hm2] at e
  push_cast at e
  have : (v k σ : ℚ) = -σ := by
    rw [neg_neg] at e
    linarith
  exact (show v k σ = -σ by exact_mod_cast this) ▸ hv k σ hσ

end FurtherProofs.FloerNaturality
