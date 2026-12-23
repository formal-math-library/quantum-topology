/-
Strips over the short chords of a thin knot while the waves slide along its strands.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Symmetry.CarriedDifferentials
import Canon.Lemmas.FurtherProofs.KnotContact.Symmetry.CarriedStructures
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ModelCaps
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.SteepStrips
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.StrandPaths
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.TameFamilies

/-!
# Sliding waves

The waves of a thin knot may slide along its strands.  When they have moved by a whole number of
waves, the knot is the same again, but its chords have moved on to other slices.  So for structures
near that of the quadric the number of strips between two short chords is the same, up to sign, at
all slices.

## Main definition

* `KnotContact.Thin.IsShortChord`: the ends of short chords.

## Main result

* `KnotContact.Thin.exists_wave_associated`
-/

open Filter Set
open scoped ContDiff Topology

noncomputable section

namespace KnotContact.Thin

open Braid Braid.ClosedBraid

variable {n : ℕ} {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}

/-- The short chord `c` leads from the strand `i` of a thin knot to the strand `j` at the angle
`θ`. -/
def IsShortChord (r z : Fin n → ℝ → ℝ) (ε : ℝ) {K : SpaceKnot} (c : ReebChord K) (i j : Fin n)
    (θ : ℝ) : Prop :=
  c.start.1 = point r z ε i θ ∧ c.finish.1 = point r z ε j θ

/-- Strands that meet up to whole turns do so for all strands with one permutation. -/
private theorem point_eq_of_point_eq {r' z' : Fin n → ℝ → ℝ} {ε : ℝ} (h : IsConfLoop ρ r z)
    (h' : IsConfLoop ρ r' z') (hε : 0 < ε) {i j : Fin n} {a b : ℝ}
    (e : point r z ε i a = point r z ε j b) : point r' z' ε i a = point r' z' ε j b := by
  obtain ⟨⟨h1, h2⟩, k, hk⟩ := eq_of_point_eq h hε e
  obtain rfl : a = b + k * (2 * Real.pi) := by linarith
  rw [h.shift_r_int] at h1
  rw [h.shift_z_int] at h2
  rw [point_add h', h.inj _ _ _ h1 h2]

/-- Short chords are short. -/
private theorem IsShortChord.length_lt_one {m : ℕ} {C ε : ℝ} (h : IsSteep m C ρ r z) (hε : 0 < ε)
    (hεC : ε * C ≤ 1 / 8) {K : SpaceKnot} {c : ReebChord K} {i j : Fin n} {θ : ℝ}
    (hc : IsShortChord r z ε c i j θ) : c.length < 1 := by
  have h1 := h.dist_point_lt hε hεC i j θ
  obtain ⟨-, -, h2, -⟩ := c.start_mem
  rw [← hc.1, ← hc.2, dist_eq_norm'] at h1
  simpa [ReebChord.finish, reebFlow, norm_smul, h2, abs_of_pos c.length_pos] using h1

private theorem axisTurn_cyl (a : ℝ) (p : ℝ × ℝ) (θ : ℝ) :
    axisTurn a (cyl p θ) = cyl p (θ + a) := by
  ext i
  fin_cases i <;> simp [axisTurn_apply, cyl, Real.cos_add, Real.sin_add] <;> ring

/-- Waves that have slid on by `l` waves. -/
private theorem ripple_add {m : ℕ} (hm : 0 < m) (a b : ℝ) (f : Fin n → ℝ → ℝ) (i : Fin n) (l : ℕ)
    (θ : ℝ) : ripple m a b (fun i θ => f i (θ + l * (Real.pi / m))) i θ =
      ripple m a b f i (θ + l * (Real.pi / m)) := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have h1 : 2 * m * (θ + l * (Real.pi / m)) = 2 * m * θ + l * (2 * Real.pi) := by
    field_simp
  have h2 : 4 * m * (θ + l * (Real.pi / m)) = 4 * m * θ + (2 * l : ℕ) * (2 * Real.pi) := by
    push_cast
    field_simp
    ring
  simp only [ripple, h1, h2, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  ring_nf

/-- **The strips over short chords do not change when the waves slide along the strands**, up to
sign. -/
theorem exists_wave_associated (h : IsConfLoop ρ r z) : ∃ a₀ : ℝ, ∀ a ≥ a₀, ∀ᶠ m : ℕ in atTop,
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ K : SpaceKnot, IsKnot (ripple m a (a ^ 2) r) (ripple m a 0 z) ε K →
      ∀ {R : ℝ} {J J' : ℕ → Phase → Phase →L[ℝ] Phase}
        {d d' : ℕ → ReebChord K → FreeAlgebra Coefficient (ReebChord K)},
      StructureTendsto R J modelStructure → StructureTendsto R J' modelStructure →
      (∀ k, IsFramedDifferential K (J k) (d k)) → (∀ k, IsFramedDifferential K (J' k) (d' k)) →
      ∀ l ≤ 2 * m, ∀ {i j i' j' : Fin n} {θ θ' : ℝ} {c e c' e' : ReebChord K},
      IsShortChord (ripple m a (a ^ 2) r) (ripple m a 0 z) ε c i j θ →
      IsShortChord (ripple m a (a ^ 2) r) (ripple m a 0 z) ε e i' j' θ' →
      IsShortChord (ripple m a (a ^ 2) r) (ripple m a 0 z) ε c' i j (θ + l * (Real.pi / m)) →
      IsShortChord (ripple m a (a ^ 2) r) (ripple m a 0 z) ε e' i' j' (θ' + l * (Real.pi / m)) →
      ∀ᶠ k in atTop, Associated (wordTotal [e] (d k c)) (wordTotal [e'] (d' k c')) := by
  obtain ⟨a₀, ha₀⟩ := exists_isWavy h
  refine ⟨a₀, fun a ha => ?_⟩
  filter_upwards [ha₀ a ha, eventually_gt_atTop 0] with m hwavy hm
  -- the sliding waves
  let G (b : ℝ) (f : Fin n → ℝ → ℝ) (i : Fin n) (x : ℝ × ℝ) : ℝ :=
    ripple m a b (fun i θ => f i (θ + x.1)) i x.2
  have hG (b : ℝ) {f : Fin n → ℝ → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) (i : Fin n) :
      ContDiff ℝ ∞ (G b f i) := by
    have := hf i
    simp only [G, ripple]
    fun_prop
  obtain ⟨C, hC⟩ := (eventually_forall_isSteep hm (isCompact_Icc (a := 0) (b := 2 * Real.pi))
    (hG (a ^ 2) h.contDiff_r) (hG 0 h.contDiff_z) fun t _ => hwavy t).exists
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * C ≤ 1 / 8 := nhdsWithin_le_nhds
    (((continuous_mul_const C).tendsto' 0 0 (zero_mul C)).eventually_le_const (by norm_num))
  filter_upwards [self_mem_nhdsWithin, hsmall, IsSteep.eventually_isDirect (n := n) hm C,
    IsSteep.eventually_exists_chords (n := n) hm C,
    IsSteep.eventually_exists_isNaming (n := n) hm C] with ε (hε : 0 < ε) hεC hdir hch hname K hK
      R J J' d d' hJ hJ' hd hd' l hl i j i' j' θ θ' c e c' e' hc he hc' he'
  -- the slices move on by `l` waves
  let t₀ : ℝ := l * (Real.pi / m)
  have ht₀ {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t * t₀ ∈ Icc 0 (2 * Real.pi) := by
    have h2 : 0 ≤ t₀ := by positivity
    have h3 : t₀ ≤ 2 * Real.pi := by
      have h4 : (l : ℝ) ≤ 2 * m := by exact_mod_cast hl
      refine (mul_le_mul_of_nonneg_right h4 (by positivity)).trans_eq ?_
      field_simp
    exact ⟨mul_nonneg ht.1 h2, (mul_le_of_le_one_left h2 ht.2).trans h3⟩
  have h0 : IsSteep m C ρ (ripple m a (a ^ 2) r) (ripple m a 0 z) := by
    simpa [G] using hC 0 ⟨le_rfl, Real.two_pi_pos.le⟩
  have hρ := hK.sameCycle h0.toIsConfLoop
  obtain ⟨i₀, hi₀⟩ := hK
  let r' (i : Fin n) (x : ℝ × ℝ) := G (a ^ 2) r i (x.1 * t₀, x.2)
  let z' (i : Fin n) (x : ℝ × ℝ) := G 0 z i (x.1 * t₀, x.2)
  have hsteep {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      IsSteep m C ρ (fun i θ => r' i (t, θ)) fun i θ => z' i (t, θ) := hC _ (ht₀ ht)
  have hr' (i) : ContDiff ℝ ∞ (r' i) := (hG _ h.contDiff_r i).comp (by fun_prop)
  have hz' (i) : ContDiff ℝ ∞ (z' i) := (hG _ h.contDiff_z i).comp (by fun_prop)
  obtain ⟨N, hN⟩ := hname h0 hρ (fun _ => 1) K ⟨i₀, hi₀⟩
  obtain ⟨x, rfl⟩ := hN.bijective.2 c
  obtain ⟨y, rfl⟩ := hN.bijective.2 e
  -- the knot at the end of the path
  have h1 := hsteep (right_mem_Icc.2 zero_le_one)
  obtain ⟨K', hK'⟩ := exists_knot
    (confHomotopic_shrink h1.toIsConfLoop hε).symm.isConfLoop_right hρ i₀
  have hturn (i : Fin n) (θ : ℝ) : point (fun i θ => r' i (1, θ)) (fun i θ => z' i (1, θ)) ε i θ =
      axisTurn (-t₀) (point (ripple m a (a ^ 2) r) (ripple m a 0 z) ε i (θ + t₀)) := by
    rw [point, point, axisTurn_cyl, add_neg_cancel_right]
    simp only [r', z', G, one_mul, t₀, ripple_add hm]
  let σ : KnotIsometry K K' :=
    { map := axisTurn (-t₀)
      sign := 1
      sign_mul_self := one_mul 1
      map_cross := fun v w => by rw [cross_axisTurn, one_smul]
      slope := 1
      slope_mul_self := one_mul 1
      shift := -(t₀ / n)
      map_knot := fun s => by
        have h2 : n * (s - t₀ / n) + t₀ = n * s := by
          rw [mul_sub, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 i₀.pos.ne'), sub_add_cancel]
        rw [hi₀, ← h2, ← hturn, Units.val_one, one_mul, ← sub_eq_add_neg, hK']
        rfl }
  choose d₁ hd₁ h₁ using fun k => (hd' k).exists_carry σ
  have hσ : σ.carry modelStructure = modelStructure :=
    σ.carry_quadricStructure fun r => Real.smoothTransition (5 - r ^ 2)
  have hJ₁ : StructureTendsto R (fun k => σ.carry (J' k)) modelStructure := hσ ▸ hJ'.carry σ
  obtain ⟨N', hN'⟩ := hname h1 hρ (fun _ => 1) K' ⟨i₀, hK'⟩
  have hr0 : (fun i θ => r' i (0, θ)) = ripple m a (a ^ 2) r := by simp [r', G]
  have hz0 : (fun i θ => z' i (0, θ)) = ripple m a 0 z := by simp [z', G]
  -- the chords keep their strands
  have hjoin {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {K' : SpaceKnot} {M : SlicedChord n m → ReebChord K'}
      (hM : IsNaming (fun i θ => r' i (t, θ)) (fun i θ => z' i (t, θ)) ε (fun _ => 1) M)
      {x : SlicedChord n m} {i j : Fin n} {θ : ℝ}
      (hx : IsShortChord (ripple m a (a ^ 2) r) (ripple m a 0 z) ε (N x) i j θ) :
      IsShortChord (fun i θ => r' i (t, θ)) (fun i θ => z' i (t, θ)) ε (M x) i j θ := by
    have h2 {i j a b} := point_eq_of_point_eq (i := i) (j := j) (a := a) (b := b)
      h0.toIsConfLoop (hsteep ht).toIsConfLoop hε
    exact ⟨(hM.start x).trans (h2 ((hN.start x).symm.trans hx.1)),
      (hM.finish x).trans (h2 ((hN.finish x).symm.trans hx.2))⟩
  have hend {x : SlicedChord n m} {c' : ReebChord K} {i j : Fin n} {θ : ℝ}
      (hx : IsShortChord (ripple m a (a ^ 2) r) (ripple m a 0 z) ε (N x) i j θ)
      (hc' : IsShortChord (ripple m a (a ^ 2) r) (ripple m a 0 z) ε c' i j (θ + t₀)) :
      N' x = σ.chord c' := by
    have h2 := hjoin (right_mem_Icc.2 zero_le_one) hN' hx
    obtain ⟨-, -, h3, -⟩ := (N' x).start_mem
    obtain ⟨-, -, h4, -⟩ := (σ.chord c').start_mem
    obtain ⟨h5, h6⟩ := eq_of_ends_eq (N' x).length_pos (σ.chord c').length_pos h3 h4
      (h2.1.trans ((hturn i θ).trans (congrArg _ hc'.1.symm)))
      (h2.2.trans ((hturn j θ).trans ((congrArg _ hc'.2.symm).trans (by
        simp [ReebChord.finish, KnotIsometry.chord, reebFlow, KnotIsometry.lift_apply, σ]))))
    exact ReebChord.ext h5 h6
  have key := eventually_associated_wordCoeff_of_strands hr' hz' hε hρ
    (fun t ht => (hsteep ht).toIsConfLoop) isAdmissible_modelStructure (x := x) (w := [y]) le_rfl
    (fun t ht K' hK' => ⟨(hch (hsteep ht) hρ K' hK').1, by
      obtain ⟨M, hM⟩ := hname (hsteep ht) hρ (fun _ => 1) K' hK'
      exact ⟨M, hM, hdir (hsteep ht) K' hK' _ _ ((hjoin ht hM hc).length_lt_one (hsteep ht) hε hεC)
        le_rfl⟩⟩) (hr0 ▸ hz0 ▸ hi₀) hK' (hr0 ▸ hz0 ▸ hN) hN' hJ hJ₁ hd hd₁
  filter_upwards [key] with k hk
  rw [List.map_singleton, List.map_singleton, hend hc hc', hend he he'] at hk
  exact h₁ k c' [e'] ▸ hk.map total

end KnotContact.Thin

end
