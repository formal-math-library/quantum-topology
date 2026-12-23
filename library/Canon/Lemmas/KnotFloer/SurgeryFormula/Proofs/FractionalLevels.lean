/-
The cut lifts of a fractional family at the generators of its diagrams.
-/
import Canon.Lemmas.FloerAnalysis.SURG.PolygonLabel
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.FractionalClasses

/-!
# The cut lifts of a fractional family

The curve of slope `N / q` is cut between the windows `i` and `i + 1`.  Its lift less the turns
past the cut is, at the point of the strand `j` over a generator of the knot, the turns of that
generator plus a number that depends only on `j`: `q` times it is `-j` plus `N` times a number of
the residue of `j` modulo `q`, and over `q` consecutive cuts these numbers add up to `q N - j`.
At a common point of the curve and the meridian on the strand `j` the cut sum along the cores
exceeds that along the family by one, less the turns of the middle of the strand, less that
number.

## Main definitions

* `KnotFloer.SurgeryFormula.cutPosition`: the cuts.
* `KnotFloer.SurgeryFormula.cutTurns`: the number of a strand.
* `KnotFloer.SurgeryFormula.familyLifts`, `familyDegree`, `familySum`: the lifts and their sum.

## Main results

* `KnotFloer.SurgeryFormula.cutTurns_add_mul`, `sum_cutTurns`.
* `KnotFloer.SurgeryFormula.IsFractionalSystem.exists_cutBase`: cuts off the lower circles exist.
* `KnotFloer.SurgeryFormula.IsFractionalSystem.familySum_eq`.
* `KnotFloer.SurgeryFormula.IsFractionalSystem.coreSum_sub_familySum`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function HeegaardFloer Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Diag

noncomputable section

namespace KnotFloer.SurgeryFormula

/-- The cut between the windows `i` and `i + 1` at the position `x₀` of the first gap. -/
def cutPosition (x₀ : ℝ) (q : ℕ) (i : ℤ) : ℝ :=
  (x₀ + i * (2 * π)) / q

/-- The turns of the cut lift at the strand `j` less those of the level. -/
def cutTurns (q : ℕ) (N : ℤ) (i j : ℤ) : ℤ :=
  -strandTurns q N j - N * ((strandWindow q N j - i - 1) / q)

/-- One turn further on the number is one less. -/
theorem cutTurns_add_mul {q : ℕ} (hq : 0 < q) {N : ℤ} (h : IsCoprime (q : ℤ) N) (i j k : ℤ) :
    cutTurns q N i (j + k * q) = cutTurns q N i j - k := by
  have e := Int.gcd_eq_gcd_ab (q : ℤ) N
  rw [Int.isCoprime_iff_gcd_eq_one.1 h] at e
  push_cast at e
  simp only [cutTurns, strandTurns, strandWindow]
  rw [show (j + k * q) * Int.gcdB q N - i - 1 = j * Int.gcdB q N - i - 1 +
      k * Int.gcdB q N * q by ring,
    Int.add_mul_ediv_right _ _ (by exact_mod_cast hq.ne')]
  linear_combination k * e

/-- The `q` quotients of consecutive numbers by `q` add up to the last but `q - 1`. -/
theorem sum_sub_ediv {q : ℕ} (hq : 0 < q) (w : ℤ) :
    ∑ i ∈ Finset.range q, (w - (i : ℤ) - 1) / q = w - q := by
  have hqz : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have hsucc : ∀ v : ℤ, ∑ i ∈ Finset.range q, (v + 1 - (i : ℤ) - 1) / q =
      (∑ i ∈ Finset.range q, (v - (i : ℤ) - 1) / q) + 1 := fun v => by
    have h1 := Finset.sum_range_succ (fun i : ℕ => (v - (i : ℤ)) / q) q
    have h2 := Finset.sum_range_succ' (fun i : ℕ => (v - (i : ℤ)) / q) q
    rw [show (v - ((q : ℕ) : ℤ)) / q = v / q - 1 by
      rw [show v - ((q : ℕ) : ℤ) = v + (-1) * q by ring, Int.add_mul_ediv_right _ _ hqz]
      ring] at h1
    simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one] at h2
    have e : ∀ i : ℕ, v - ((i : ℤ) + 1) = v - i - 1 := fun i => by ring
    simp only [e] at h2
    simp only [show ∀ i : ℕ, v + 1 - (i : ℤ) - 1 = v - i from fun i => by ring]
    linarith
  induction w using Int.induction_on with
  | zero =>
    rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℤ)) fun i hi => ?_]
    · simp
    · have : (i : ℤ) < q := by exact_mod_cast Finset.mem_range.1 hi
      have hi0 : (0 : ℤ) ≤ i := Nat.cast_nonneg i
      rw [show (0 : ℤ) - i - 1 = ((q : ℤ) - i - 1) + (-1) * q by ring,
        Int.add_mul_ediv_right _ _ hqz, Int.ediv_eq_zero_of_lt (by omega) (by omega)]
      ring
  | succ n ih => rw [hsucc, ih]; ring
  | pred n ih =>
    have := hsucc (-(n : ℤ) - 1)
    rw [sub_add_cancel, ih] at this
    linarith

/-- **Over `q` consecutive cuts the numbers add up to `q N - j`.** -/
theorem sum_cutTurns {q : ℕ} (hq : 0 < q) {N : ℤ} (h : IsCoprime (q : ℤ) N) (j : ℤ) :
    ∑ i ∈ Finset.range q, cutTurns q N i j = q * N - j := by
  simp only [cutTurns, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_sub_ediv hq,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linear_combination -strandWindow_spec h j

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φ : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ}
  {q : ℕ} {N : ℤ} {ε b η : ℝ} {L : ℤ → ℝ → ℝ} {γ : Circle → S}
  {Hb H : Fin (t + 1) → ℝ → ℝ} {M : Fin (t + 1) → ℝ × ℝ → ℝ} {R : ℝ × ℝ → ℝ} {Hw : ℝ → ℝ}

/-- The lifts along the family: on the curve `Hw`, on the translates those of the bands. -/
def familyLifts (F : WindingFrame S (t + 1)) (M : Fin (t + 1) → ℝ × ℝ → ℝ) (Hw : ℝ → ℝ) :
    Fin (t + 1) → ℝ → ℝ :=
  update (fun j s => M j (s, translateHeight s)) F.μ Hw

/-- Their degrees. -/
def familyDegree (F : WindingFrame S (t + 1)) (N : ℤ) (j : Fin (t + 1)) : ℤ :=
  if j = F.μ then N else 0

/-- The sum of the lifts along the family, cut between the windows `i` and `i + 1`. -/
def familySum (F : WindingFrame S (t + 1)) (γ : Circle → S) (M : Fin (t + 1) → ℝ × ℝ → ℝ)
    (Hw : ℝ → ℝ) (q : ℕ) (N : ℤ) (x₀ : ℝ) (i : ℤ) : SymmetricProductSpace S (t + 1) → ℝ :=
  pointSum (fractionalFamily F γ) fun j =>
    cutLift (familyLifts F M Hw j) (familyDegree F N j) (cutPosition x₀ q i)

/-- The lifts along the family are lifts. -/
theorem isCircleLift_familyLifts (hM : F.IsBandLifts Hb M)
    (hHw : IsCircleLift F.map γ Hw) (j : Fin (t + 1)) :
    IsCircleLift F.map (fractionalFamily F γ j) (familyLifts F M Hw j) := by
  rcases eq_or_ne j F.μ with rfl | hj
  · rwa [familyLifts, update_self, fractionalFamily_self]
  · rw [familyLifts, update_of_ne hj]
    exact ⟨(hM.continuous j).comp (continuous_id.prodMk translateHeight_spec.1.continuous),
      fun s => by rw [hM.exp_eq, fractionalFamily_exp γ hj]⟩

/-- Their periods. -/
theorem familyLifts_add_two_pi (hM : F.IsBandLifts Hb M)
    (hHw : ∀ y, Hw (y + 2 * π) = Hw y + N * (2 * π)) (j : Fin (t + 1)) (s : ℝ) :
    familyLifts F M Hw j (s + 2 * π) =
      familyLifts F M Hw j s + familyDegree F N j * (2 * π) := by
  rcases eq_or_ne j F.μ with rfl | hj
  · rw [familyLifts, update_self, familyDegree, if_pos rfl, hHw]
  · simp [familyLifts, familyDegree, hj, translateHeight_spec.2.1 s, hM.add_two_pi,
      WindingFrame.coreDegree]

/-- The turns past a cut at the point of a window. -/
theorem floor_window_sub_cut {x₀ θ : ℝ} (hq : 0 < q)
    (hx₀ : x₀ + δ₀ * θ ∈ Ioo a₀ (a₀ + 2 * π)) (w i : ℤ) :
    ⌊((a₀ + w * (2 * π) - δ₀ * θ) / q - cutPosition x₀ q i) / (2 * π)⌋ = (w - i - 1) / q := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  set r : ℝ := (a₀ - x₀ - δ₀ * θ) / (2 * π) + 1
  have hr : r ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · have : -1 < (a₀ - x₀ - δ₀ * θ) / (2 * π) := by
        rw [lt_div_iff₀ Real.two_pi_pos]
        linarith [hx₀.2]
      linarith
    · have : (a₀ - x₀ - δ₀ * θ) / (2 * π) < 0 :=
        div_neg_of_neg_of_pos (by linarith [hx₀.1]) Real.two_pi_pos
      linarith
  have e : ((a₀ + w * (2 * π) - δ₀ * θ) / q - cutPosition x₀ q i) / (2 * π) =
      (((w - i - 1 : ℤ) : ℝ) + r) / q := by
    simp only [cutPosition, r]
    push_cast
    field_simp
    ring
  rw [e, Int.floor_eq_iff]
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  have g1 : ((((w - i - 1) / q * q : ℤ)) : ℝ) ≤ ((w - i - 1 : ℤ) : ℝ) := by
    exact_mod_cast Int.ediv_mul_le _ hqz.ne'
  have g2 : ((w - i - 1 : ℤ) : ℝ) + 1 ≤ (((w - i - 1) / q + 1) * q : ℤ) := by
    exact_mod_cast Int.lt_ediv_add_one_mul_self _ hqz
  constructor
  · rw [le_div_iff₀ hqr]
    push_cast at g1 ⊢
    linarith [hr.1]
  · rw [div_lt_iff₀ hqr]
    push_cast at g2 ⊢
    linarith [hr.2]

namespace IsFractionalSystem

variable [RiemannSurface S] (D : IsFractionalSystem T φ ι F a₀ δ₀ σ q N ε b η L γ)

include D

/-- **Positions of cuts off the lower circles exist.** -/
theorem exists_cutBase : ∃ x₀ ∈ Ioo (a₀ + δ₀ * (7 / 8)) (a₀ + 2 * π - δ₀ * (7 / 8)),
    ∀ i : ℤ, γ (Circle.exp (cutPosition x₀ q i)) ∉ circleSet F.lower := by
  have hπ := Real.pi_gt_three
  have hqr : (0 : ℝ) < q := by exact_mod_cast D.strands.pos
  have hcross : CurveFamily.Crosses F.lower (fractionalFamily F γ) :=
    D.curve.crosses_lower_family D.strands D.frame D.injective D.gap D.slots D.steep
  have hfam := D.curve.isCurveFamily D.strands D.frame D.injective D.gap D.slots
  have hfin : {u | γ u ∈ circleSet F.lower}.Finite := by
    refine ((finite_iUnion fun l => finite_crossings F.isCurveFamily_lower
      hfam hcross l F.μ).image Prod.snd).subset ?_
    intro u hu
    obtain ⟨l, z, hz⟩ := mem_iUnion.1 hu
    exact ⟨(z, u), mem_iUnion.2 ⟨l, hz.trans (congrFun (fractionalFamily_self γ).symm u)⟩, rfl⟩
  set bad : Set ℝ := {x | ∃ i : ℤ, γ (Circle.exp (cutPosition x q i)) ∈ circleSet F.lower}
  have hbad : bad.Countable := by
    refine (Set.countable_iUnion fun i : ℤ => ?_).mono
      (show bad ⊆ ⋃ i : ℤ, {x | γ (Circle.exp (cutPosition x q i)) ∈ circleSet F.lower} from
        fun x ⟨i, hi⟩ => mem_iUnion.2 ⟨i, hi⟩)
    have hpre : (Circle.exp ⁻¹' {u | γ u ∈ circleSet F.lower}).Countable := by
      rw [← biUnion_preimage_singleton]
      refine hfin.countable.biUnion fun u _ => ?_
      obtain ⟨y, rfl⟩ := Circle.exp_surjective u
      refine (Set.countable_range fun k : ℤ => y + k * (2 * π)).mono fun z hz => ?_
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (mem_singleton_iff.1 (mem_preimage.1 hz))
      exact ⟨k, hk.symm⟩
    refine Set.MapsTo.countable_of_injOn (f := fun x => cutPosition x q i)
      (fun x hx => mem_preimage.2 hx) ?_ hpre
    intro x _ y _ e
    simp only [cutPosition, div_left_inj' hqr.ne'] at e
    linarith
  have hlt : a₀ + δ₀ * (7 / 8) < a₀ + 2 * π - δ₀ * (7 / 8) := by
    nlinarith [D.frame.le_one, D.frame.pos]
  obtain ⟨x, hx, hxb⟩ : ∃ x ∈ Ioo (a₀ + δ₀ * (7 / 8)) (a₀ + 2 * π - δ₀ * (7 / 8)), x ∉ bad := by
    by_contra! hall
    exact Cardinal.Real.Ioo_countable_iff.not.2 (not_le.2 hlt) (hbad.mono hall)
  exact ⟨x, hx, fun i hi => hxb ⟨i, hi⟩⟩

omit [RiemannSurface S] in
/-- A cut out of the band of the meridian is inside the period. -/
theorem mem_period {x₀ θ : ℝ} (hx₀ : x₀ ∈ Ioo (a₀ + δ₀ * (3 / 4)) (a₀ + 2 * π - δ₀ * (3 / 4)))
    (hθ : |θ| ≤ 3 / 4) : x₀ + δ₀ * θ ∈ Ioo a₀ (a₀ + 2 * π) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hθ
  have hδ := D.frame.pos
  constructor <;> nlinarith [hx₀.1, hx₀.2]

variable {x₀ : ℝ} (hgap : x₀ ∈ Ioo (a₀ + δ₀ * (3 / 4)) (a₀ + 2 * π - δ₀ * (3 / 4)))
  (hx₀ : x₀ ∈ Ioo a₀ (a₀ + 2 * π))
  (hM : F.IsBandLifts Hb M) (hHw : IsFractionalLift F a₀ δ₀ q N ε b L γ (M F.μ) R Hw)

include hM hHw

omit [RiemannSurface S] in
/-- The cut lift at the point of a strand in a window that the cut is out of. -/
theorem cutLift_strandParam {x θ : ℝ} {j : ℤ} (hθ : |θ| ≤ 3 / 4)
    (hxθ : x₀ + δ₀ * θ ∈ Ioo a₀ (a₀ + 2 * π)) (he : L j θ = x) (i : ℤ) :
    cutLift Hw N (cutPosition x₀ q i) ((a₀ + strandWindow q N j * (2 * π) - δ₀ * θ) / q) =
      M F.μ (x, θ) + cutTurns q N i j * (2 * π) := by
  have hLj := D.strands.add_mul (N * strandWindow q N j) (strandTurns q N j) θ
  rw [strandWindow_spec D.strands.coprime, he] at hLj
  have hMl := hM.add_int_mul F.μ x θ (-strandTurns q N j)
  rw [WindingFrame.coreDegree, if_pos rfl, mul_one] at hMl
  rw [cutLift, floor_window_sub_cut D.strands.pos hxθ, hHw.window _ θ hθ,
    show L (N * strandWindow q N j) θ = x + ((-strandTurns q N j : ℤ) : ℝ) * (2 * π) by
      push_cast; linarith, hMl, cutTurns]
  push_cast
  ring

include hgap in
/-- **The sum at the generator on a strand over a generator of the knot.** -/
theorem familySum_eq {ρ : Fin (t + 1) → Circle}
    (hρ : IsCrossingTuple (range ∘ F.lower) F.core ρ) {j : ℤ} {θ : ℝ} (hθ : |θ| < 3 / 4)
    (he : L j θ = coreLevel F.s₀ (ρ F.μ)) (i : ℤ) :
    familySum F γ M Hw q N x₀ i (SymmetricProductSpace.mk fun k => fractionalFamily F γ k
        (update ρ F.μ (strandParam a₀ δ₀ q N j θ) k)) =
      (baseTurns F.s₀ F.μ Hb ρ + cutTurns q N i j : ℤ) * (2 * π) := by
  obtain ⟨e, hρe⟩ := hρ
  have hfam := D.curve.isCurveFamily D.strands D.frame D.injective D.gap D.slots
  set y : ℝ := (a₀ + strandWindow q N j * (2 * π) - δ₀ * θ) / q
  rw [familySum, pointSum_eq hfam.injective hfam.disjoint
    (fun k => periodic_cutLift (familyLifts_add_two_pi hM hHw.degree k) _)
    (s := fun k => if k = F.μ then y else Complex.arg (ρ k : ℂ)) (congrArg _ (funext fun k => by
      split_ifs with hk
      · subst hk; rw [update_self]; rfl
      · rw [update_of_ne hk, Circle.exp_arg])),
    Finset.sum_congr rfl fun k _ => show cutLift (familyLifts F M Hw k) (familyDegree F N k)
      (cutPosition x₀ q i) (if k = F.μ then y else Complex.arg (ρ k : ℂ)) =
        (turns (Hb k) (F.coreAngle k (ρ k)) +
          if k = F.μ then cutTurns q N i j else 0 : ℤ) * (2 * π) from ?_,
    F.baseTurns_eq_sum]
  · simp only [← Finset.sum_mul, ← Int.cast_sum, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  · rw [familyDegree]
    split_ifs with hk
    · subst hk
      have h := hM.apply_crossing F.μ (e F.μ) (ρ F.μ) (hρe F.μ) θ (hθ.trans (by norm_num))
      rw [WindingFrame.coreAngle, if_pos rfl] at h ⊢
      rw [familyLifts, update_self, D.cutLift_strandParam hM hHw hθ.le (D.mem_period hgap hθ.le) he,
        h]
      push_cast
      ring
    · have hsm := (translateHeight_spec.2.2 (Complex.arg (ρ k : ℂ))).trans_lt
        (by norm_num : (1 / 4 : ℝ) < 1)
      have h := hM.apply_crossing k (e k) (ρ k) (hρe k) (translateHeight (Complex.arg (ρ k : ℂ)))
      rw [WindingFrame.coreAngle, if_neg hk] at h ⊢
      rw [cutLift_zero, familyLifts, update_of_ne hk, h hsm, add_zero]

variable {a : ℕ} (hmid : ∀ j, L j 0 = b + slotLevel q ε j - π * (2 * a + 1))
  (hε : 0 < ε) (hb₀ : F.s₀ - π ≤ b) (hb₁ : b + ε * q ≤ F.s₀ + π)

include hx₀ hmid hε hb₀ hb₁

/-- **At a common point of the family and the cores** on a strand among the `q` whose middle is in
the period left of the longitude the two sums differ by one less its cut turns. -/
theorem coreSum_sub_familySum {x : SymmetricProductSpace S (t + 1)}
    (hx : x ∈ torus (range ∘ fractionalFamily F γ) ∩ torus (range ∘ F.core)) :
    ∃ r : ℤ, 0 ≤ r ∧ r < q ∧
      torusParam (fractionalFamily F γ) x F.μ = strandParam a₀ δ₀ q N (q * a + r) 0 ∧
      ∀ i, F.coreSum M x - familySum F γ M Hw q N x₀ i x =
        (1 - cutTurns q N i (q * a + r) : ℤ) * (2 * π) := by
  have hfam := D.curve.isCurveFamily D.strands D.frame D.injective D.gap D.slots
  have hq := D.strands.pos
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  set u := torusParam (fractionalFamily F γ) x
  have hmk := mk_torusParam hx.1
  obtain ⟨e, he⟩ := mk_mem_torus_iff.1 (hmk.symm ▸ hx.2 :
    SymmetricProductSpace.mk (fun k => fractionalFamily F γ k (u k)) ∈ torus (range ∘ F.core))
  -- the point on the meridian
  obtain ⟨v, hv⟩ := he F.μ
  have hh0 := D.curve.family_core_cases D.strands D.frame D.injective D.gap D.slots hv.symm
  obtain ⟨-, s₁, r₁, -, hcase⟩ := hh0
  rcases hcase with ⟨h, -⟩ | ⟨-, hu, l, hl⟩
  · exact absurd rfl h
  set r := (l - q * a) % q with hr
  set k := (l - q * a) / q
  have hlk : l = q * a + r + k * q := by
    have := Int.mul_ediv_add_emod (l - q * a) q
    rw [hr]
    linarith
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hqz.ne'
  have hr1 : r < q := Int.emod_lt_of_pos _ hqz
  set c : ℝ := b + ε * r - π
  have hslot : slotLevel q ε (q * a + r) = a * (2 * π) + ε * r := by
    have h0 := slotLevel_add_mul hq ε r a
    rw [show r + (a : ℤ) * q = q * a + r by ring] at h0
    rw [h0, slotLevel, Int.ediv_eq_zero_of_lt hr0 hr1, Int.emod_eq_of_lt hr0 hr1]
    push_cast
    ring
  have hLr : L (q * a + r) 0 = c := by rw [hmid, hslot]; ring
  have hu' : u F.μ = strandParam a₀ δ₀ q N (q * a + r) 0 := by
    refine hfam.injective F.μ ?_
    rw [fractionalFamily_self, hu, D.apply_strandParam _ (by norm_num), hLr, hl, hlk,
      D.strands.add_mul, hLr, (F.isBand F.μ).periodic_int]
  have hcI : c ∈ Ico (F.s₀ - 2 * π) F.s₀ := by
    have h0 : (0 : ℝ) ≤ r := by exact_mod_cast hr0
    have h1 : (r : ℝ) + 1 ≤ q := by exact_mod_cast hr1
    constructor <;> nlinarith
  refine ⟨r, hr0, hr1, hu', fun i => ?_⟩
  set y₀ : ℝ := (a₀ + strandWindow q N (q * a + r) * (2 * π) - δ₀ * 0) / q
  have hdiff : ∀ m, ∃ s z : ℝ, u m = Circle.exp s ∧
      fractionalFamily F γ m (u m) = F.core m (Circle.exp z) ∧
      cutLift (fun p => M m (p, 0)) (F.coreDegree m) F.s₀ z -
          cutLift (familyLifts F M Hw m) (familyDegree F N m) (cutPosition x₀ q i) s =
        (if m = F.μ then 1 - cutTurns q N i (q * a + r) else 0 : ℤ) * (2 * π) := by
    intro m
    rcases eq_or_ne m F.μ with rfl | hm
    · refine ⟨y₀, c, hu', ?_, ?_⟩
      · rw [F.core_exp, fractionalFamily_self, hu', D.apply_strandParam _ (by norm_num), hLr]
      · rw [if_pos rfl, WindingFrame.coreDegree, if_pos rfl, familyDegree, if_pos rfl,
          familyLifts, update_self, cutLift_of_mem hcI,
          D.cutLift_strandParam hM hHw (by norm_num) (by simpa using hx₀) hLr]
        push_cast
        ring
    · obtain ⟨w, hw⟩ := he m
      obtain ⟨hme, s, z, hz, h⟩ :=
        D.curve.family_core_cases D.strands D.frame D.injective D.gap D.slots hw.symm
      rcases h with ⟨-, hs, hh, p, hp⟩ | ⟨h, -⟩
      · refine ⟨s, z, hs, ?_, ?_⟩
        · rw [← hw, ← hme, hz]
        · rw [WindingFrame.coreDegree, familyDegree, if_neg hm, if_neg hm, if_neg hm,
            familyLifts, update_of_ne hm, cutLift_zero, cutLift_zero, hh,
            show s = z + p * (2 * π) by linarith, hM.add_int_mul, WindingFrame.coreDegree,
            if_neg hm]
          simp
      · exact absurd h hm
  choose s z hs hz hd using hdiff
  rw [WindingFrame.coreSum, familySum,
    pointSum_eq F.isCurveFamily_core.injective F.isCurveFamily_core.disjoint
      (fun m => periodic_cutLift (fun θ => hM.add_two_pi m θ 0) F.s₀) (s := z)
      (by rw [← hmk]; exact congrArg _ (funext fun m => (hz m).symm)),
    pointSum_eq hfam.injective hfam.disjoint
      (fun m => periodic_cutLift (familyLifts_add_two_pi hM hHw.degree m) _) (s := s)
      (by rw [← hmk]; exact congrArg _ (funext fun m => congrArg _ (hs m).symm)),
    ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun m _ => hd m, ← Finset.sum_mul,
    ← Int.cast_sum, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

end IsFractionalSystem

end KnotFloer.SurgeryFormula

end
