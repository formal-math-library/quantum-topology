/-
The slam dunk on the key chain.
-/
import Canon.Lemmas.FloerTheory.SurgeryChain.KnotStep
import Canon.Lemmas.FloerAnalysis.SURG.FramingShift
import Canon.Lemmas.Kirby.HopfSlide
import Canon.Lemmas.Knot.MeridianKeys
import Canon.Lemmas.Manifold3.KeyChainSurgery
import Canon.Lemmas.Manifold3.LensSurgery
import Canon.Lemmas.Manifold3.SlamDunk.MeridianUnique
import Canon.Lemmas.Manifold3.SlamDunk.Step
import Canon.Lemmas.Manifold3.SurgeryMapDiffeomorph

/-!
# The slam dunk on the key chain

A key of the key chain is a meridian of the circle, so it may be removed from a surgery
presentation: the coefficients `a` on the circle and `c / d` on the key amount to the coefficient
`a - d / c` on the circle.  Keys of order one disappear in this way, and with at most two keys there
remains a surgery on the unknot.

## Main definitions and results

* `FurtherTheory.KeyChain.IsSurgeryOn`: surgery on a link of space, along a zero-framed tube.
* `FurtherTheory.KeyChain.isSurgeryOn_keyChain_succAbove_iff`: the slam dunk of a key.
* `FurtherTheory.KeyChain.IsSurgeryOn.exists_seifertFibration`: the surgeries on the key chain are
  Seifert fibred, and the keys of order one give no exceptional fibre.
* `FurtherTheory.KeyChain.IsSurgeryOn.exists_unknot_of_le_two`: with at most two keys they are
  surgeries on the unknot.
-/

open scoped Manifold ContDiff
open Metric Manifold3 Knot.MeridianKeys

noncomputable section

namespace FurtherTheory.KeyChain

/-- The oriented manifold is the surgery with coefficients `P i / Q i` on a link of space, along
a zero-framed tube of it in the 3-sphere. -/
def IsSurgeryOn {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (P Q : Fin n → ℤ)
    (M : BordismB.ClosedOrientedManifold 3) : Prop :=
  ∃ T : Knot.Tube L.toSphere, T.IsZeroFramed ∧
    IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T P Q M.orientation

variable {n m : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {P Q : Fin n → ℤ} {P' Q' : Fin m → ℤ}
  {M M' : BordismB.ClosedOrientedManifold 3}

/-- Surgeries follow isotopies of the link. -/
theorem IsSurgeryOn.of_isotopicB {L₁ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : IsSurgeryOn L P Q M) (hL : L.IsotopicB L₁) : IsSurgeryOn L₁ P Q M := by
  obtain ⟨T, hT, hM⟩ := h
  exact hM.exists_of_isotopicB hT hL.toSphere

/-- The results of one surgery are diffeomorphic, so they have the same surgery presentations. -/
theorem IsSurgeryOn.of_common (h : IsSurgeryOn L P Q M) (hN : IsSurgeryOn L P Q M')
    (hN' : IsSurgeryOn L' P' Q' M') : IsSurgeryOn L' P' Q' M := by
  obtain ⟨T, hT, hM⟩ := h
  obtain ⟨T', hT', hM'⟩ := hN
  obtain ⟨U, hU, hs⟩ := hN'
  obtain ⟨φ, hφ⟩ := (hM'.of_isZeroFramed_sphere hT' hT hM.2.1).exists_diffeomorph hM
  obtain ⟨g, hg⟩ := (isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1 hs
  exact ⟨U, hU, (hg.comp_diffeomorph φ hφ).isOrientedDehnSurgery⟩

/-- **The slam dunk on a link of keys.**  The coefficient `(a c - d) / c` on the circle may be
traded for `a` on it and `c / d` on one more key. -/
theorem IsSurgeryOn.keys_snoc {θ : Fin (m + 1) → ℝ} (hθ : Apart θ)
    (hi : Apart (Fin.init θ)) (hr : IsSmall fun _ : Fin (m + 1) => (1 / 2 : ℝ))
    (hr' : IsSmall fun _ : Fin m => (1 / 2 : ℝ)) {a c d : ℤ} {P Q : Fin m → ℤ}
    (h : IsSurgeryOn (keys (Fin.init θ) _ 0 hi hr') (Fin.cons (a * c - d) P) (Fin.cons c Q) M) :
    IsSurgeryOn (keys θ _ 0 hθ hr) (Fin.cons a (Fin.snoc P c : Fin (m + 1) → ℤ))
      (Fin.cons 1 (Fin.snoc Q d : Fin (m + 1) → ℤ)) M := by
  obtain ⟨T, hT, hM⟩ := h
  set θ' : Fin (m + 1) → ℝ := fun i => θ i + -θ (Fin.last m) with hθ'
  obtain ⟨r, e, hr₁, h₁, h₂, hmer⟩ :=
    exists_hasMeridian_keys (θ := θ') (hθ.add_const _) (by simp [hθ'])
  obtain ⟨T₂, hT₂, hM₂⟩ := hM.exists_of_hasMeridian hT (j := 0) (a := a) (c := c) (d := d) rfl rfl
    (isotopicB_add_const hi hr' (-θ (Fin.last m))) hmer
  have h3 : IsSurgeryOn (keys θ' r e (hθ.add_const _) hr₁) _ _ M := ⟨T₂, hT₂, hM₂⟩
  have h4 := h3.of_isotopicB ((isotopicB_radii (hθ.add_const _) hr₁ hr).trans
    (isotopicB_add_const (c := 0) hθ hr _).symm)
  rw [Fin.update_cons_zero, Fin.update_cons_zero, ← Fin.cons_snoc_eq_snoc_cons,
    ← Fin.cons_snoc_eq_snoc_cons] at h4
  exact h4

/-- The angles of the keys of a key chain are apart, also when they are pushed together. -/
theorem apart_angles {s : ℝ} (h0 : 0 < s) (h1 : s * m ≤ 1) :
    Apart fun i : Fin m => 2 * Real.pi * (i : ℕ) * s := fun i j hij k hk => by
  have hπ := Real.pi_pos
  have h2 : (((i : ℕ) : ℝ) - (j : ℕ)) * s = k := by
    have : 2 * Real.pi * ((((i : ℕ) : ℝ) - (j : ℕ)) * s - k) = 0 := by linear_combination hk
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by positivity)
    · linarith
  have hi : ((i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
  have hj : ((j : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast j.isLt
  have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  have hk1 : (k : ℝ) < 1 := by rw [← h2]; nlinarith
  have hk2 : (-1 : ℝ) < k := by rw [← h2]; nlinarith
  have hk0 : k = 0 := by
    have h3 : k < 1 := by exact_mod_cast hk1
    have h4 : -1 < k := by exact_mod_cast hk2
    omega
  rw [hk0, Int.cast_zero, mul_eq_zero, or_iff_left h0.ne', sub_eq_zero] at h2
  exact hij (Fin.ext (by exact_mod_cast h2))

/-- The keys of a key chain may be pushed together. -/
theorem isotopicB_keys_angles {s t : ℝ} (hs : 0 < s) (hs1 : s * m ≤ 1) (ht : 0 < t)
    (ht1 : t * m ≤ 1) (hr : IsSmall fun _ : Fin m => (1 / 2 : ℝ)) :
    (keys _ _ 0 (apart_angles hs hs1) hr).IsotopicB (keys _ _ 0 (apart_angles ht ht1) hr) := by
  have hσ := fun u => Real.smoothTransition.nonneg u
  have hσ1 := fun u => Real.smoothTransition.le_one u
  have h := isotopicB_keys (m := m)
    (Θ := fun u i => 2 * Real.pi * (i : ℕ) *
      ((1 - Real.smoothTransition u) * s + Real.smoothTransition u * t))
    (R := fun _ _ => 1 / 2) (C := fun _ => 0)
    (fun i => contDiff_const.mul (((contDiff_const.sub Real.smoothTransition.contDiff).mul
      contDiff_const).add (Real.smoothTransition.contDiff.mul contDiff_const)))
    (fun _ => contDiff_const) (fun _ => contDiff_const)
    (fun u => apart_angles
      (by rcases (hσ u).eq_or_lt with h | h
          · rw [← h]; simpa using hs
          · have := mul_pos h ht
            have := mul_nonneg (sub_nonneg.2 (hσ1 u)) hs.le
            linarith)
      (by have h1 := mul_le_mul_of_nonneg_left hs1 (sub_nonneg.2 (hσ1 u))
          have h2 := mul_le_mul_of_nonneg_left ht1 (hσ u)
          nlinarith)) fun _ => hr
  simpa [Real.smoothTransition.zero, Real.smoothTransition.one] using h

/-- The key chain with its keys pushed together. -/
theorem isotopicB_keyChain {s : ℝ} (hs : 0 < s) (hs1 : s * m ≤ 1)
    (hr : IsSmall fun _ : Fin m => (1 / 2 : ℝ)) :
    (Knot.keyChain m).IsotopicB (keys _ _ 0 (apart_angles hs hs1) hr) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · rw [keyChain_eq_keys 0 (fun i => i.elim0) hr]
    convert Knot.Link.IsotopicB.refl _ using 2
    refine Knot.Link.ext fun a t => ?_
    obtain rfl : a = 0 := Fin.fin_one_eq_zero a
    rfl
  · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have h := isotopicB_keys_angles (m := m) (s := 1 / m) (by positivity)
      (by rw [one_div_mul_cancel hm'.ne']) hs hs1 hr
    simp only [mul_one_div] at h
    rwa [keyChain_eq_keys m]

/-- One more key, at the last place. -/
theorem IsSurgeryOn.keyChain_snoc {a c d : ℤ} {P Q : Fin m → ℤ}
    (h : IsSurgeryOn (Knot.keyChain m) (Fin.cons (a * c - d) P) (Fin.cons c Q) M) :
    IsSurgeryOn (Knot.keyChain (m + 1)) (Fin.cons a (Fin.snoc P c : Fin (m + 1) → ℤ))
      (Fin.cons 1 (Fin.snoc Q d : Fin (m + 1) → ℤ)) M := by
  have hr : ∀ k, IsSmall fun _ : Fin k => (1 / 2 : ℝ) := fun k _ => by norm_num
  have h0 : (0 : ℝ) < 1 / (m + 1) := by positivity
  have h1 : 1 / (m + 1 : ℝ) * m ≤ 1 := by
    rw [one_div_mul_eq_div, div_le_one (by positivity)]
    linarith
  have h2 : 1 / (m + 1 : ℝ) * ((m + 1 : ℕ) : ℝ) ≤ 1 := by
    push_cast
    rw [one_div_mul_cancel (by positivity)]
  exact ((h.of_isotopicB (isotopicB_keyChain h0 h1 (hr m))).keys_snoc (apart_angles h0 h2)
    (apart_angles h0 h1) (hr _) (hr _)).of_isotopicB (isotopicB_keyChain h0 h2 (hr _)).symm

/-- The tubes of a sublink of a zero-framed tube are zero-framed. -/
theorem isZeroFramed_sublink {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {T : Knot.Tube L} (hT : T.IsZeroFramed) (f : Fin m ↪ Fin n) : (T.sublink f).IsZeroFramed := by
  rw [Knot.Tube.isZeroFramed_iff_sphereLinkingNumber_corePair] at hT ⊢
  exact fun i => hT (f i)

/-- Surgeries do not depend on the order of the components. -/
theorem IsSurgeryOn.reindex (h : IsSurgeryOn L P Q M) (σ : Equiv.Perm (Fin n)) :
    IsSurgeryOn (L.reindex σ) (P ∘ σ) (Q ∘ σ) M := by
  obtain ⟨T, hT, hM⟩ := h
  exact (FloerTheory.SurgeryChain.isOrientedDehnSurgery_sublink_perm hM σ).exists_of_isotopicB
    (isZeroFramed_sublink hT σ.toEmbedding) (.refl _)

/-- Keys may be moved to any other angles, as each of them is a meridian of the circle. -/
theorem isotopicB_keys_of_apart : ∀ {m : ℕ} {θ θ' : Fin m → ℝ} (hθ : Apart θ) (hθ' : Apart θ')
    (hr : IsSmall fun _ : Fin m => (1 / 2 : ℝ)),
    (keys θ _ 0 hθ hr).IsotopicB (keys θ' _ 0 hθ' hr)
  | 0, θ, θ', hθ, hθ', hr => by
    obtain rfl : θ = θ' := Subsingleton.elim _ _
    exact .refl _
  | m + 1, θ, θ', hθ, hθ', hr => by
    obtain ⟨r, c, hr₁, h₁, h₂, hmer⟩ := exists_hasMeridian_keys
      (θ := fun i => θ i + -θ (Fin.last m)) (hθ.add_const _) (by simp)
    obtain ⟨r', c', hr₁', h₁', h₂', hmer'⟩ := exists_hasMeridian_keys
      (θ := fun i => θ' i + -θ' (Fin.last m)) (hθ'.add_const _) (by simp)
    exact (isotopicB_add_const hθ hr _).trans <| (isotopicB_radii (hθ.add_const _) hr hr₁).trans <|
      (hmer.isotopicB (isotopicB_keys_of_apart h₁ h₁' h₂) hmer').trans <|
      (isotopicB_radii (hθ'.add_const _) hr₁' hr).trans (isotopicB_add_const hθ' hr _).symm

/-- The keys of a key chain may be permuted. -/
theorem IsSurgeryOn.perm_keys {m : ℕ} {a b : ℤ} {P Q : Fin m → ℤ}
    (h : IsSurgeryOn (Knot.keyChain m) (Fin.cons a P : Fin (m + 1) → ℤ)
      (Fin.cons b Q : Fin (m + 1) → ℤ) M) (σ : Equiv.Perm (Fin m)) :
    IsSurgeryOn (Knot.keyChain m) (Fin.cons a (P ∘ σ) : Fin (m + 1) → ℤ)
      (Fin.cons b (Q ∘ σ) : Fin (m + 1) → ℤ) M := by
  have hr : IsSmall fun _ : Fin m => (1 / 2 : ℝ) := fun _ => by norm_num
  have h0 : Apart fun i : Fin m => 2 * Real.pi * (i : ℕ) / m := fun i j hij k hk =>
    hij (Knot.KeyChainRound.eq_of_angle_sub_eq (k := k) hk)
  have h0' : Apart fun i : Fin m => 2 * Real.pi * (σ i : ℕ) / m := fun i j hij =>
    h0 (σ i) (σ j) fun e => hij (σ.injective e)
  let τ : Equiv.Perm (Fin (m + 1)) := Equiv.Perm.decomposeFin.symm (0, σ)
  have hrot : ((Knot.keyChain m).reindex τ).IsotopicB (Knot.keyChain m) := by
    rw [keyChain_eq_keys m h0 hr]
    refine Eq.subst (motive := fun K => Knot.Link.IsotopicB K _)
      (Knot.Link.ext fun i t => ?_) (isotopicB_keys_of_apart h0' h0 hr)
    change keysCurve _ _ 0 i t = keysCurve _ _ 0 (τ i) t
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [τ, keysCurve]
  have h1 := (h.reindex τ).of_isotopicB hrot
  convert h1 using 1 <;> funext i <;> refine Fin.cases ?_ (fun i => ?_) i <;> simp [τ]

/-- **The slam dunk on the key chain.**  A key may be removed: the coefficients `a` on the circle
and `c / d` on the key amount to `a - d / c` on the circle. -/
theorem isSurgeryOn_keyChain_succAbove_iff {a : ℤ} {P Q : Fin (m + 1) → ℤ}
    (hPQ : ∀ i, IsCoprime (P i) (Q i)) (i : Fin (m + 1)) :
    IsSurgeryOn (Knot.keyChain (m + 1)) (Fin.cons a P : Fin (m + 2) → ℤ)
        (Fin.cons 1 Q : Fin (m + 2) → ℤ) M ↔
      IsSurgeryOn (Knot.keyChain m)
        (Fin.cons (a * P i - Q i) (P ∘ i.succAbove) : Fin (m + 1) → ℤ)
        (Fin.cons (P i) (Q ∘ i.succAbove) : Fin (m + 1) → ℤ) M := by
  have hall : ∀ N, IsSurgeryOn (Knot.keyChain m)
      (Fin.cons (a * P i - Q i) (P ∘ i.succAbove) : Fin (m + 1) → ℤ)
      (Fin.cons (P i) (Q ∘ i.succAbove) : Fin (m + 1) → ℤ) N →
      IsSurgeryOn (Knot.keyChain (m + 1)) (Fin.cons a P : Fin (m + 2) → ℤ)
        (Fin.cons 1 Q : Fin (m + 2) → ℤ) N := fun N hN => by
    obtain ⟨σ, hσi, hσ⟩ := FloerTheory.SurgeryChain.exists_perm_last i
    have hs : ∀ f : Fin (m + 1) → ℤ,
        (Fin.snoc (f ∘ i.succAbove) (f i) : Fin (m + 1) → ℤ) ∘ σ.symm = f := fun f => by
      rw [Equiv.comp_symm_eq]
      funext j
      refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [hσ, hσi]
    have h := hN.keyChain_snoc.perm_keys σ.symm
    rwa [hs, hs] at h
  refine ⟨fun h => ?_, hall M⟩
  have hc : IsCoprime (a * P i - Q i) (P i) := by
    rw [sub_eq_neg_add]
    exact IsCoprime.add_mul_right_left (hPQ i).symm.neg_left _
  obtain ⟨T, N, hT, hN⟩ := KeyChainSurgery.exists_closed_surgery_keyChain m
    (P := Fin.cons (a * P i - Q i) (P ∘ i.succAbove)) (Q := Fin.cons (P i) (Q ∘ i.succAbove))
    (Fin.cases hc fun j => hPQ _)
  exact h.of_common (hall N ⟨T, hT, hN⟩) ⟨T, hT, hN⟩

/-- The circle and the key of a key chain with one key may be exchanged. -/
theorem IsSurgeryOn.swap_circle {a b p q : ℤ}
    (h : IsSurgeryOn (Knot.keyChain 1) ![a, p] ![b, q] M) :
    IsSurgeryOn (Knot.keyChain 1) ![p, a] ![q, b] M := by
  have hH : (Knot.keyChain 1).toSphere.IsotopicB Kirby.complexHopf := by
    have hr : IsSmall fun _ : Fin 1 => (1 / 2 : ℝ) := fun _ => by norm_num
    have hθ : Apart fun i : Fin 1 => 2 * Real.pi * (i : ℕ) / ((1 : ℕ) : ℝ) := fun i j hij =>
      absurd (Subsingleton.elim i j) hij
    obtain ⟨r, c, hr₁, h₁, h₂, hmer⟩ := exists_hasMeridian_keys hθ (by simp)
    rw [keyChain_eq_keys 1 hθ hr]
    refine (isotopicB_radii hθ hr hr₁).toSphere.trans (hmer.isotopicB_complexHopf ?_)
    convert Knot.Link.IsotopicB.refl _ using 1
    refine Knot.Link.ext fun a t => ?_
    obtain rfl : a = 0 := Fin.fin_one_eq_zero a
    rfl
  obtain ⟨T, hT, hM⟩ := h
  obtain ⟨T₁, hT₁, h₁⟩ := hM.exists_of_isotopicB hT
    (hH.trans Kirby.isotopic_reindex_swap_complexHopf.symm)
  obtain ⟨T₂, hT₂, h₂⟩ := (FloerTheory.SurgeryChain.isOrientedDehnSurgery_sublink_perm h₁
    (Equiv.swap 0 1)).exists_of_isotopicB
      (isZeroFramed_sublink hT₁ (Equiv.swap 0 1).toEmbedding)
      (L' := (Knot.keyChain 1).toSphere) (by
        convert hH.symm using 1
        refine Knot.Link.ext fun i t => ?_
        revert i
        exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  refine ⟨T₂, hT₂, ?_⟩
  convert h₂ using 1 <;> funext i <;> fin_cases i <;> rfl

/-- **A surgery on the Hopf link is a surgery on the unknot**, and the numerator of the
coefficient is the determinant of the surgery. -/
theorem IsSurgeryOn.exists_unknot : ∀ (k : ℕ) {a b p q : ℤ}, 0 < b → b.toNat ≤ k →
    IsCoprime a b → IsCoprime p q → IsSurgeryOn (Knot.keyChain 1) ![a, p] ![b, q] M →
      ∃ r s : ℤ, IsCoprime r s ∧ |r| = |a * p - b * q| ∧
        IsSurgeryOn (Knot.keyChain 0) ![r] ![s] M
  | 0, a, b, p, q, hb, hk, _, _, _ => by omega
  | k + 1, a, b, p, q, hb, hk, hab, hpq, h => by
    have hcop : ∀ c : ℤ, IsCoprime (c * p - q) p := fun c => by
      rw [sub_eq_neg_add]
      exact IsCoprime.add_mul_right_left hpq.symm.neg_left _
    rcases (show 1 ≤ b from hb).eq_or_lt with rfl | hb1
    · refine ⟨a * p - q, p, hcop a, by rw [one_mul], ?_⟩
      have h1 := (isSurgeryOn_keyChain_succAbove_iff (P := ![p]) (Q := ![q])
        (Fin.forall_fin_one.2 hpq) 0).1 h
      convert h1 using 1 <;> funext i <;> fin_cases i <;> rfl
    · set c := a / b + 1
      set d := c * b - a with hd
      have hmod := Int.emod_add_mul_ediv a b
      have hm0 := Int.emod_nonneg a hb.ne'
      have hmb := Int.emod_lt_of_pos a hb
      have hne : a % b ≠ 0 := fun h0 => by
        have h1 := hab.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero h0) dvd_rfl
        rcases Int.isUnit_iff.1 h1 with h2 | h2 <;> omega
      have hdv : d = b - a % b := by rw [hd]; simp only [c]; linear_combination hmod
      have hbd : IsCoprime b d := by
        rw [hd, sub_eq_neg_add]
        exact (IsCoprime.add_mul_right_left hab.neg_left _).symm
      have hcd : ∀ i : Fin 2, IsCoprime (![b, p] i) (![d, q] i) := Fin.forall_fin_two.2 ⟨hbd, hpq⟩
      have h1 : IsSurgeryOn (Knot.keyChain 2) (Fin.cons c ![b, p] : Fin 3 → ℤ)
          (Fin.cons 1 ![d, q] : Fin 3 → ℤ) M := by
        refine (isSurgeryOn_keyChain_succAbove_iff hcd 0).2 ?_
        convert h using 1 <;> funext i <;> fin_cases i
        · exact (sub_sub_cancel _ _ : c * b - d = a)
        all_goals rfl
      have h2 : IsSurgeryOn (Knot.keyChain 1) ![c * p - q, b] ![p, d] M := by
        convert (isSurgeryOn_keyChain_succAbove_iff hcd 1).1 h1 using 1 <;> funext i <;>
          fin_cases i <;> rfl
      obtain ⟨r, s, hrs, hr, hM⟩ := IsSurgeryOn.exists_unknot k (a := b) (b := d)
        (p := c * p - q) (q := p) (by omega) (by omega) hbd (hcop c) h2.swap_circle
      refine ⟨r, s, hrs, hr.trans ?_, hM⟩
      rw [hd]
      congr 1
      ring

/-- **Surgery on the key chain is Seifert fibred, for all orders of the keys.**  With `p i ≥ 1` the
result is Seifert fibred over the 2-sphere, and the exceptional fibres are those with `p i ≠ 1`,
with multiplicities `p i`: a key of order one is removed by a slam dunk. -/
theorem IsSurgeryOn.exists_seifertFibration : ∀ {n : ℕ} {a : ℤ} {p : Fin n → ℕ} {q : Fin n → ℤ},
    (∀ i, 1 ≤ p i) → (∀ i, IsCoprime (p i : ℤ) (q i)) →
    IsSurgeryOn (Knot.keyChain n) (Fin.cons a fun i => (p i : ℤ) : Fin (n + 1) → ℤ)
      (Fin.cons 1 q : Fin (n + 1) → ℤ) M →
    ∃ (r : ℕ) (S : SeifertFibration M.carrier) (V : Fin (r + 1) → S.FibredTube)
      (e : Fin r ≃ {i : Fin n // p i ≠ 1}),
      S.IsTubeSystem V ∧ Surface.IsOfType (Quotient S.fibres) 0 0 0 ∧
        ∀ j : Fin r, (V j.succ).α = p (e j)
  | n, a, p, q, hp, hpq, h => by
    by_cases h2 : ∀ i, 2 ≤ p i
    · obtain ⟨T, hT, hM⟩ := h
      obtain ⟨S, V, hV, hS, hα⟩ := KeyChainSurgery.exists_seifertFibration_keyChain h2 hT hM
      exact ⟨n, S, V, (Equiv.subtypeUnivEquiv fun i => by have := h2 i; omega).symm, hV, hS, hα⟩
    · obtain ⟨i, hi⟩ := not_forall.1 h2
      have hi1 : p i = 1 := by have := hp i; omega
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.pos; omega⟩
      have h1 := (isSurgeryOn_keyChain_succAbove_iff hpq i).1 h
      rw [hi1, Nat.cast_one] at h1
      obtain ⟨r, S, V, e, hV, hS, hα⟩ := IsSurgeryOn.exists_seifertFibration
        (fun j => hp (i.succAbove j)) (fun j => hpq _) h1
      refine ⟨r, S, V, e.trans (Equiv.ofBijective (fun j => ⟨i.succAbove j, j.2⟩)
        ⟨fun j k hjk => Subtype.ext (Fin.succAbove_right_injective (congrArg Subtype.val hjk)),
          fun k => ?_⟩), hV, hS, hα⟩
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (x := k.1) (y := i) fun e => k.2 (e ▸ hi1)
      exact ⟨⟨j, hj ▸ k.2⟩, Subtype.ext hj⟩

/-- The key chain without keys is the unknot. -/
theorem keyChain_zero : Knot.keyChain 0 = Knot.unknot := Knot.Link.ext fun i t => by
  obtain rfl : i = 0 := Fin.fin_one_eq_zero i
  rfl

/-- **Surgeries on key chains with at most two keys are surgeries on the unknot**, and the
numerator of the coefficient is the order of the first homology. -/
theorem IsSurgeryOn.exists_unknot_of_le_two {n : ℕ} (hn : n ≤ 2) {a : ℤ} {p : Fin n → ℕ}
    {q : Fin n → ℤ} (hp : ∀ i, 1 ≤ p i) (hpq : ∀ i, IsCoprime (p i : ℤ) (q i))
    (h : IsSurgeryOn (Knot.keyChain n) (Fin.cons a fun i => (p i : ℤ) : Fin (n + 1) → ℤ)
      (Fin.cons 1 q : Fin (n + 1) → ℤ) M) :
    ∃ r s : ℤ, IsCoprime r s ∧ |(r : ℚ)| = |(a : ℚ) - ∑ i, (q i : ℚ) / p i| * ∏ i, (p i : ℚ) ∧
      IsSurgeryOn Knot.unknot ![r] ![s] M := by
  rw [← keyChain_zero]
  have hp' : ∀ i, (p i : ℚ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (by have := hp i; omega)
  interval_cases n
  · refine ⟨a, 1, isCoprime_one_right, by simp, ?_⟩
    convert h using 1 <;> funext i <;> fin_cases i <;> rfl
  · obtain ⟨r, s, hrs, hr, hM⟩ := IsSurgeryOn.exists_unknot 1 (a := a) (p := p 0) (q := q 0)
      one_pos le_rfl isCoprime_one_right (hpq 0) (by
        convert h using 1 <;> funext i <;> fin_cases i <;> rfl)
    refine ⟨r, s, hrs, ?_, hM⟩
    have hr' : |(r : ℚ)| = |(a * p 0 - 1 * q 0 : ℚ)| := by exact_mod_cast hr
    rw [hr', Fin.sum_univ_one, Fin.prod_univ_one, ← abs_of_nonneg (Nat.cast_nonneg (α := ℚ) (p 0)),
      ← abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℚ) (p 0)), sub_mul,
      div_mul_cancel₀ _ (hp' 0), one_mul]
  · have h1 := (isSurgeryOn_keyChain_succAbove_iff hpq 1).1 h
    have hc : IsCoprime (a * p 1 - q 1) (p 1 : ℤ) := by
      rw [sub_eq_neg_add]
      exact IsCoprime.add_mul_right_left (hpq 1).symm.neg_left _
    obtain ⟨r, s, hrs, hr, hM⟩ := IsSurgeryOn.exists_unknot _
      (by have := hp 1; omega) le_rfl hc (hpq 0) (by
        convert h1 using 1 <;> funext i <;> fin_cases i <;> rfl)
    refine ⟨r, s, hrs, ?_, hM⟩
    have hr' : |(r : ℚ)| = |((a * p 1 - q 1) * p 0 - p 1 * q 0 : ℚ)| := by exact_mod_cast hr
    rw [hr', Fin.sum_univ_two, Fin.prod_univ_two,
      ← abs_of_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℚ) (p 0)) (Nat.cast_nonneg (p 1))),
      ← abs_mul]
    congr 1
    have := hp' 0
    have := hp' 1
    field_simp
    ring

/-- **The 3-sphere as surgery on the unknot**, with coefficient `-1 / a`. -/
theorem isSurgeryOn_unknot_sphere (a : ℤ) : IsSurgeryOn Knot.unknot ![-1] ![a]
    ⟨sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Manifold.sphereOrientation 3⟩ := by
  obtain ⟨T, N, hT, hN⟩ := KeyChainSurgery.exists_closed_surgery_keyChain 0
    (P := ![1]) (Q := ![0]) (Fin.forall_fin_one.2 isCoprime_one_left)
  have h0 : IsSurgeryOn (Knot.keyChain 0) ![-1] ![0]
      ⟨sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Manifold.sphereOrientation 3⟩ :=
    ⟨T, hT, (isOrientedDehnSurgery_one_zero _ T hN.2.1).neg_coefficients
      (Fin.forall_fin_one.2 (Or.inr ⟨rfl, rfl⟩))⟩
  have h1 : IsSurgeryOn (Knot.keyChain 1) ![a, 0] ![1, 1]
      ⟨sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Manifold.sphereOrientation 3⟩ := by
    refine (isSurgeryOn_keyChain_succAbove_iff (P := ![0]) (Q := ![1])
      (Fin.forall_fin_one.2 isCoprime_one_right) 0).2 ?_
    convert h0 using 1 <;> funext i <;> fin_cases i <;> simp
  rw [← keyChain_zero]
  convert (isSurgeryOn_keyChain_succAbove_iff (P := ![a]) (Q := ![1])
    (Fin.forall_fin_one.2 isCoprime_one_right) 0).1 h1.swap_circle using 1 <;>
    funext i <;> fin_cases i <;> simp

/-- **The 3-sphere as surgery on the key chain**, with at most two keys and trivial first
homology. -/
theorem isSurgeryOn_keyChain_sphere {n : ℕ} (hn : n ≤ 2) {a : ℤ} {p : Fin n → ℕ} {q : Fin n → ℤ}
    (hp : ∀ i, 1 ≤ p i) (hpq : ∀ i, IsCoprime (p i : ℤ) (q i))
    (h1 : |(a : ℚ) - ∑ i, (q i : ℚ) / p i| * ∏ i, (p i : ℚ) = 1) :
    IsSurgeryOn (Knot.keyChain n) (Fin.cons a fun i => (p i : ℤ) : Fin (n + 1) → ℤ)
      (Fin.cons 1 q : Fin (n + 1) → ℤ)
      ⟨sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Manifold.sphereOrientation 3⟩ := by
  obtain ⟨T, N, hT, hN⟩ := KeyChainSurgery.exists_closed_surgery_keyChain n
    (P := Fin.cons a fun i => (p i : ℤ)) (Q := Fin.cons 1 q) (Fin.cases isCoprime_one_right hpq)
  obtain ⟨r, s, -, hr, h⟩ := IsSurgeryOn.exists_unknot_of_le_two hn hp hpq ⟨T, hT, hN⟩
  have hr1 : |r| = 1 := by exact_mod_cast hr.trans h1
  refine IsSurgeryOn.of_common ?_ h ⟨T, hT, hN⟩
  rcases (abs_eq zero_le_one).1 hr1 with rfl | rfl
  · obtain ⟨U, hU, hs⟩ := isSurgeryOn_unknot_sphere (-s)
    exact ⟨U, hU, hs.neg_coefficients (Fin.forall_fin_one.2 (Or.inr ⟨rfl, (neg_neg s).symm⟩))⟩
  · exact isSurgeryOn_unknot_sphere s

section Lens

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- **The lens space of order four as surgery on the unknot.**  With the orientation of the
3-sphere that covers it, the coefficient is `-4`. -/
theorem isSurgeryOn_unknot_quarter : IsSurgeryOn Knot.unknot ![-4] ![1]
    ⟨SphereQuotient Quaternion.quarterSubgroup,
      SphereQuotient.orientation Quaternion.quarterSubgroup⟩ := by
  have h := LensSurgery.isOrientedDehnSurgery_lens
  rw [Knot.SphereTube.tube_eq_twist, FloerAnalysis.Surgery.isOrientedDehnSurgery_twist_iff] at h
  have h0 := (Knot.SphereTube.tube_isZeroFramed_iff 0).2 rfl
  revert h h0
  generalize Knot.SphereTube.tube 0 = T
  revert T
  rw [Knot.SphereTube.greatCircle_eq_unknot_toSphere]
  intro T h h0
  refine ⟨T, h0, ?_⟩
  convert h using 1 <;> funext i <;> fin_cases i <;> rfl

end Lens

end FurtherTheory.KeyChain
