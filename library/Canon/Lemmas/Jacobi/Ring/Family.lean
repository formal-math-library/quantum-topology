/-
Thin rings that realise the closed braids of one cycle around one retraced unknot.
-/
import Canon.Lemmas.Braid.ConfLoop.Polygon
import Canon.Lemmas.Jacobi.Ring.Curve
import Canon.Lemmas.Jacobi.Strands.BraidWord.Letters
import Canon.Lemmas.Knot.RingKnot.ClosedBraid
import Canon.Lemmas.Knot.RingKnot.Retraced

/-!
# Thin rings around a retraced unknot

One unknot with a straight part, a tangent that is a function of one periodic real function and an
orthonormal frame of the same kind carries all closed braids of one cycle: with `m` its Gauss
integral, the feet that follow the polygons of a word of the braid less `m` full twists, moving
only on the straight part, give thin rings isotopic to the closed braid.

## Main results

* `Jacobi.ThinRing.exists_ring_family`
* `Jacobi.Strands.turnFeet_eq`: the corners are those of the half turns of the letters.
-/

open scoped Manifold ContDiff InnerProductSpace Topology
open Filter Braid

noncomputable section

namespace Jacobi.ThinRing

/-- **Rings for all closed braids of one cycle.** -/
theorem exists_ring_family :
    ∃ (K : Knot.Link 𝓘(ℝ, Space) Space 1) (φ : ℝ → ℝ) (V N : ℝ → Space) (δ : ℝ) (m : ℤ),
      ContDiff ℝ ∞ φ ∧ Function.Periodic φ (2 * Real.pi) ∧ ContDiff ℝ ∞ V ∧ ContDiff ℝ ∞ N ∧
      (∀ x, ⟪V x, V x⟫_ℝ = 1 ∧ ⟪N x, N x⟫_ℝ = 1 ∧ ⟪N x, V x⟫_ℝ = 0) ∧
      (∀ t, Knot.unitTangent (K 0) t = V (φ t)) ∧ 0 < δ ∧ δ < Real.pi ∧
      (∀ t, |t| ≤ δ → φ t = φ 0 ∧ K 0 t = K 0 0 + t • deriv (K 0) 0) ∧
      gaussSelfLinking K = m ∧
      ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (f : Fin 1 → Fin n)
        (C : Knot.Link 𝓘(ℝ, Space) Space 1), IsClosedBraidFrom w f C →
        ∃ w' : List (Fin (n - 1) × Bool),
          BraidGroup.mk n (FreeGroup.mk w') =
            BraidGroup.mk n (FreeGroup.mk w) * dualGarside n ^ ((n : ℤ) * -m) ∧
          strandPerm w' = strandPerm w ∧
          ∃ R : RingData, R.base = K 0 ∧ R.laps = n ∧
            (∀ θ, R.shift θ =
              (Polygon.feetLoop w' δ (f 0) (n * θ)).re • N (φ (n * θ)) +
              (Polygon.feetLoop w' δ (f 0) (n * θ)).im •
                Knot.cross (V (φ (n * θ))) (N (φ (n * θ)))) ∧
            ∃ L : ℝ → Knot.Link 𝓘(ℝ, Space) Space 1, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
              (∀ θ, L ε 0 θ = ringCurve R ε θ) ∧ C.IsotopicB (L ε) := by
  obtain ⟨K, φ, V, N, δ, hK, hφ, hφp, hV, hN, horth, hT, htw, hpos, hδ, hδπ, hflat⟩ :=
    Knot.exists_retraced_unknot
  have he₁ : ContDiff ℝ ∞ fun t => N (φ t) := hN.comp hφ
  have he₂ : ContDiff ℝ ∞ fun t => Knot.cross (V (φ t)) (N (φ t)) :=
    Knot.contDiff_cross (hV.comp hφ) (hN.comp hφ)
  obtain ⟨m, hm, hring⟩ := Knot.exists_turns_isClosure_ring hK he₁ he₂
    (fun t => by simp only [hφp t]) (fun t => by simp only [hφp t]) hpos
  rw [htw, add_zero] at hm
  refine ⟨K, φ, V, N, δ, m, hφ, hφp, hV, hN, horth, hT, hδ, hδπ, hflat, hm,
    fun n w f C hC => ?_⟩
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 1 :=
    Nat.exists_eq_add_one_of_ne_zero fun h => (h ▸ f 0).elim0
  -- the word less the twists
  set T := dualGarside (M + 1) ^ (((M + 1 : ℕ) : ℤ) * -m) with hTdef
  obtain ⟨x, hx⟩ := BraidGroup.mk_surjective (M + 1)
    (BraidGroup.mk (M + 1) (FreeGroup.mk w) * T)
  set w' := x.toWord
  have hw' : BraidGroup.mk (M + 1) (FreeGroup.mk w') =
      BraidGroup.mk (M + 1) (FreeGroup.mk w) * T := by
    rw [FreeGroup.mk_toWord, hx]
  have hperm : BraidGroup.toPerm (M + 1) T = 1 := by
    have h2 : (Fin.revPerm : Equiv.Perm (Fin (M + 1))) ^ 2 = 1 := by
      ext i
      simp [pow_two]
    rw [hTdef, zpow_mul, zpow_natCast, dualGarside_pow_card, map_zpow, map_pow, toPerm_garside,
      h2, one_zpow]
  have hwp : strandPerm w' = strandPerm w := by
    rw [strandPerm_eq_toPerm_inv, strandPerm_eq_toPerm_inv, hw', map_mul, hperm, mul_one]
  have hcyc : ∀ a b, (strandPerm w').SameCycle a b := fun a b => by
    obtain ⟨c, hc, -⟩ := hC.1 a
    obtain ⟨d, hd, -⟩ := hC.1 b
    rw [Subsingleton.elim c 0] at hc
    rw [Subsingleton.elim d 0] at hd
    exact hwp ▸ hc.symm.trans hd
  -- the feet
  set z := Polygon.feetLoop w' δ with hz
  have hzs : ∀ a, ContDiff ℝ ∞ (z a) := Polygon.contDiff_feetLoop w' hδ (by linarith)
  have hzshift : ∀ a θ, z a (θ + 2 * Real.pi) = z (strandPerm w' a) θ :=
    fun a θ => Polygon.feetLoop_add_two_pi w' δ a θ
  obtain ⟨g, hg, hgw⟩ := Polygon.exists_holonomy_feetLoop w' hδ (by linarith)
  obtain ⟨ε₀, hε₀, hknot⟩ := hring hzs (Polygon.feetLoop_injective w' δ) hzshift hcyc hg (f 0)
  have hshift : ∀ (k : ℤ) θ, z (f 0) (θ + k * (2 * Real.pi)) =
      z ((strandPerm w' ^ k) (f 0)) θ := fun k θ => by
    induction k using Int.induction_on generalizing θ with
    | zero => simp
    | succ i ih =>
      rw [show θ + ((i : ℤ) + 1 : ℤ) * (2 * Real.pi) = θ + 2 * Real.pi + (i : ℤ) * (2 * Real.pi)
        by push_cast; ring, ih, hzshift, add_comm ((i : ℤ)) 1, zpow_one_add]
      rfl
    | pred i ih =>
      have e := hzshift ((strandPerm w' ^ (-(i : ℤ) - 1)) (f 0)) (θ - 2 * Real.pi)
      rw [sub_add_cancel, ← Equiv.Perm.mul_apply, ← zpow_one_add, add_sub_cancel] at e
      rw [e, ← ih]
      congr 1
      push_cast
      ring
  have hmin : Function.minimalPeriod (strandPerm w') (f 0) = M + 1 :=
    minimalPeriod_eq_of_forall_sameCycle hcyc (f 0)
  have hzper : Function.Periodic (z (f 0)) ((M + 1 : ℕ) * (2 * Real.pi)) := fun s => by
    have h := hshift (M + 1 : ℕ) s
    have hpow := ClosedBraid.pow_minimalPeriod_apply (strandPerm w') (f 0)
    rw [hmin] at hpow
    rwa [Int.cast_natCast, zpow_natCast, hpow] at h
  set shift : ℝ → Space := fun θ => (z (f 0) ((M + 1 : ℕ) * θ)).re • N (φ ((M + 1 : ℕ) * θ)) +
    (z (f 0) ((M + 1 : ℕ) * θ)).im •
      Knot.cross (V (φ ((M + 1 : ℕ) * θ))) (N (φ ((M + 1 : ℕ) * θ)))
  have hmul : ContDiff ℝ ∞ fun θ : ℝ => ((M + 1 : ℕ) : ℝ) * θ := contDiff_const.mul contDiff_id
  let R : RingData :=
    { base := K 0
      laps := M + 1
      shift := shift
      laps_pos := M.succ_pos
      base_smooth := K.contDiff 0
      base_periodic := K.periodic 0
      base_immersed := K.deriv_ne_zero 0
      base_injective := fun _ _ h => (K.injective h).2
      shift_smooth := (((Complex.reCLM.contDiff.comp ((hzs (f 0)).comp hmul))).smul
          (he₁.comp hmul)).add
        ((Complex.imCLM.contDiff.comp ((hzs (f 0)).comp hmul)).smul (he₂.comp hmul))
      shift_periodic := fun θ => by
        have hp : Function.Periodic φ ((M + 1 : ℕ) * (2 * Real.pi)) := hφp.nat_mul _
        simp only [shift, mul_add, hzper _, hp _]
      shift_apart := fun θ j hj x h => hj <| by
        set s : ℝ := ((M + 1 : ℕ) : ℝ) * θ with hs
        have hsj : ((M + 1 : ℕ) : ℝ) * (θ + j * (2 * Real.pi / (M + 1 : ℕ))) =
            s + j * (2 * Real.pi) := by
          have : ((M + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M.succ_ne_zero
          rw [hs]
          field_simp
        have hp : φ (s + j * (2 * Real.pi)) = φ s := (hφp.int_mul j) s
        simp only [shift, hsj, hp] at h
        set p := z (f 0) (s + j * (2 * Real.pi))
        set q := z (f 0) s
        obtain ⟨-, h1, h2⟩ := Knot.eq_zero_of_inner_cross_ne_zero (hpos s).ne'
          (p := -x) (q := p.re - q.re) (r := p.im - q.im)
          (by rw [neg_smul, ← h]; module)
        have e : z ((strandPerm w' ^ j) (f 0)) s = z (f 0) s := by
          rw [← hshift]
          exact Complex.ext (sub_eq_zero.1 h1) (sub_eq_zero.1 h2)
        rw [← hmin]
        exact ClosedBraid.minimalPeriod_dvd_of_zpow_apply _ _
          (Polygon.feetLoop_injective w' δ s e) }
  refine ⟨w', hw', hwp, R, rfl, rfl, fun θ => rfl,
    fun ε => if h : 0 < ε ∧ ε ≤ ε₀ then (hknot ε h.1 h.2).choose else C, ?_⟩
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ ε₀ := Ioc_mem_nhdsGT hε₀
  filter_upwards [hev] with ε hε
  rw [dif_pos hε]
  obtain ⟨hL, hcl⟩ := (hknot ε hε.1 hε.2).choose_spec
  refine ⟨fun θ => ?_, ?_⟩
  · rw [hL]
    simp [ringCurve, R, shift, Knot.ringPoint, hz, smul_smul, add_assoc]
  -- conjugate braids with the same twists have isotopic closures
  have hTc : T ∈ Subgroup.center (BraidGroup (M + 1)) := dualGarside_zpow_mul_mem_center (M + 1) _
  have hTinv : dualGarside (M + 1) ^ ((M + 1 : ℤ) * m) = T⁻¹ := by
    rw [hTdef, ← zpow_neg]
    congr 1
    push_cast
    ring
  have hCcl : IsClosure (BraidGroup.mk (M + 1) (FreeGroup.mk w)) C :=
    ⟨w, C, rfl, ⟨f, hC⟩, Knot.Link.IsotopicB.refl C⟩
  obtain ⟨d, hd⟩ := isConj_iff.1 hgw
  have hgc : d * (g * dualGarside (M + 1) ^ ((M + 1 : ℤ) * m)) * d⁻¹ =
      BraidGroup.mk (M + 1) (FreeGroup.mk w) := by
    rw [hTinv, ← mul_assoc, mul_assoc (d * g),
      ← Subgroup.mem_center_iff.1 (inv_mem hTc) d⁻¹, ← mul_assoc, hd, hw', mul_inv_cancel_right]
  exact Knot.Link.equivalent_iff_isotopic.1 (hCcl.equivalent (hgc ▸ hcl.conj d))

end Jacobi.ThinRing

namespace Jacobi.Strands

variable {n : ℕ}

/-- The feet at rest are the starting points of the paths along polygons. -/
theorem lineFeet_eq (c : Fin n) : lineFeet n c = ![(c.val : ℂ).re, (c.val : ℂ).im] := by
  simp [lineFeet]

/-- The feet in the middle of a half turn are the corners of the paths along polygons: for a
positive letter the left line passes below, so that the turn is anticlockwise. -/
theorem turnFeet_eq (l : Fin (n - 1) × Bool) (c : Fin n) :
    turnFeet n l c = ![(Polygon.turnVertex l c).re, (Polygon.turnVertex l c).im] := by
  unfold turnFeet Polygon.turnVertex
  split_ifs <;> simp [lineFeet]

end Jacobi.Strands

end
