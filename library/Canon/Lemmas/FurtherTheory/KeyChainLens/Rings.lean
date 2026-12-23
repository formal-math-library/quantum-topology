/-
Adding a ring to a key chain, and the symmetries of short key chains.
-/
import Canon.Lemmas.Kirby.HopfSlide
import Canon.Lemmas.Knot.MeridianKeys
import Canon.Lemmas.Manifold3.SlamDunk.MeridianHopf

/-!
# Rings of key chains

The key chain with `n + 1` rings is, up to isotopy, the one with `n` rings and a further meridian
of its circle.  With one ring, its two components can be exchanged, and with two rings the rings.

## Main results

* `FurtherTheory.KeyChainLens.exists_hasMeridian_keyChain`: one more ring.
* `FurtherTheory.KeyChainLens.isotopicB_keyChain_one_swap`: circle and ring.
* `FurtherTheory.KeyChainLens.isotopicB_keyChain_two_swap`: two rings.
-/

open scoped Manifold
open Knot Knot.MeridianKeys

noncomputable section

namespace FurtherTheory.KeyChainLens

/-- Angles in increasing order within one turn stay apart. -/
theorem apart_of_lt {m : ℕ} {θ : Fin m → ℝ}
    (h : ∀ i j : Fin m, i < j → θ i < θ j ∧ θ j < θ i + 2 * Real.pi) : Apart θ := by
  have key : ∀ i j : Fin m, i < j → ∀ k : ℤ, θ j - θ i ≠ k * (2 * Real.pi) := fun i j hij k hk => by
    obtain ⟨h1, h2⟩ := h i j hij
    have hk0 : (0 : ℝ) < k := by nlinarith [Real.pi_pos]
    have hk1 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have h3 : (0 : ℤ) < k := by exact_mod_cast hk0
    have h4 : k < 1 := by exact_mod_cast hk1
    omega
  intro i j hij k hk
  rcases lt_or_gt_of_ne hij with h1 | h1
  · exact key i j h1 (-k) (by push_cast; linarith)
  · exact key j i h1 k hk

/-- Keys at angles in increasing order within one turn form one isotopy class. -/
theorem isotopicB_keys_of_lt {m : ℕ} {θ θ' r r' c c' : Fin m → ℝ}
    (h : ∀ i j : Fin m, i < j → θ i < θ j ∧ θ j < θ i + 2 * Real.pi)
    (h' : ∀ i j : Fin m, i < j → θ' i < θ' j ∧ θ' j < θ' i + 2 * Real.pi)
    (hr : IsSmall r) (hr' : IsSmall r') :
    (keys θ r c (apart_of_lt h) hr).IsotopicB (keys θ' r' c' (apart_of_lt h') hr') := by
  refine (isotopicB_radii (c' := c') (apart_of_lt h) hr hr').trans ?_
  have hmix : ∀ u : ℝ, ∀ i j : Fin m, i < j →
      (1 - Real.smoothTransition u) * θ i + Real.smoothTransition u * θ' i <
        (1 - Real.smoothTransition u) * θ j + Real.smoothTransition u * θ' j ∧
      (1 - Real.smoothTransition u) * θ j + Real.smoothTransition u * θ' j <
        (1 - Real.smoothTransition u) * θ i + Real.smoothTransition u * θ' i + 2 * Real.pi := by
    intro u i j hij
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    set s := Real.smoothTransition u
    obtain ⟨a, b⟩ := h i j hij
    obtain ⟨a', b'⟩ := h' i j hij
    have hab : ∀ x y : ℝ, 0 < x → 0 < y → 0 < (1 - s) * x + s * y := fun x y hx hy => by
      rcases h0.eq_or_lt with e | e
      · rw [← e]; simpa using hx
      · have : 0 ≤ (1 - s) * x := mul_nonneg (by linarith) hx.le
        have : 0 < s * y := mul_pos e hy
        linarith
    have e1 := hab (θ j - θ i) (θ' j - θ' i) (by linarith) (by linarith)
    have e2 := hab (θ i + 2 * Real.pi - θ j) (θ' i + 2 * Real.pi - θ' j) (by linarith)
      (by linarith)
    constructor <;> nlinarith
  have key := isotopicB_keys
    (Θ := fun u i => (1 - Real.smoothTransition u) * θ i + Real.smoothTransition u * θ' i)
    (R := fun _ => r') (C := fun _ => c')
    (fun i => ((contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_const).add
      (Real.smoothTransition.contDiff.mul contDiff_const))
    (fun _ => contDiff_const) (fun _ => contDiff_const) (fun u => apart_of_lt (hmix u))
    fun _ => hr'
  simpa [Real.smoothTransition.zero, Real.smoothTransition.one] using key

/-- The angles of the key chain are in increasing order within one turn. -/
theorem keyChain_angle_lt (n : ℕ) (i j : Fin n) (h : i < j) :
    2 * Real.pi * (i : ℕ) / n < 2 * Real.pi * (j : ℕ) / n ∧
      2 * Real.pi * (j : ℕ) / n < 2 * Real.pi * (i : ℕ) / n + 2 * Real.pi := by
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  have h1 : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast h
  have h2 : ((j : ℕ) : ℝ) < n := by exact_mod_cast j.isLt
  have h3 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hp := Real.pi_pos
  constructor
  · gcongr
  · rw [← sub_pos]
    have e : 2 * Real.pi * (i : ℕ) / n + 2 * Real.pi - 2 * Real.pi * (j : ℕ) / n =
        2 * Real.pi * ((i : ℕ) + n - (j : ℕ)) / n := by
      field_simp
    rw [e]
    apply div_pos _ hn
    apply mul_pos (by positivity)
    linarith

/-- **One more ring.**  The key chain with `n + 1` rings is the one with `n` rings and a meridian
of its circle added. -/
theorem exists_hasMeridian_keyChain (n : ℕ) :
    ∃ (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1))
      (K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 2)),
      (keyChain n).IsotopicB K ∧ K.HasMeridian 0 K' ∧ K'.IsotopicB (keyChain (n + 1)) := by
  have hhalf : ∀ m, IsSmall fun _ : Fin m => (1 / 2 : ℝ) := fun m _ => by norm_num
  set φ : ℝ := 2 * Real.pi / ((n + 1 : ℕ) : ℝ) - 2 * Real.pi
  set θ : Fin (n + 1) → ℝ := fun i => 2 * Real.pi * (i : ℕ) / ((n + 1 : ℕ) : ℝ) + φ with hθ
  have hlt : ∀ i j : Fin (n + 1), i < j → θ i < θ j ∧ θ j < θ i + 2 * Real.pi := fun i j hij => by
    obtain ⟨h1, h2⟩ := keyChain_angle_lt (n + 1) i j hij
    exact ⟨by simp only [hθ]; linarith, by simp only [hθ]; linarith⟩
  have hlast : θ (Fin.last n) = 0 := by
    simp only [hθ, φ, Fin.val_last]
    have : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
    push_cast
    ring
  obtain ⟨r, c, hr, h, h', hmer⟩ := exists_hasMeridian_keys (apart_of_lt hlt) hlast
  refine ⟨_, _, ?_, hmer, ?_⟩
  · rw [keyChain_eq_keys n (apart_of_lt (keyChain_angle_lt n)) (hhalf n)]
    exact isotopicB_keys_of_lt (keyChain_angle_lt n)
      (fun i j hij => hlt i.castSucc j.castSucc hij) _ _
  · rw [keyChain_eq_keys (n + 1) (apart_of_lt (keyChain_angle_lt (n + 1))) (hhalf (n + 1))]
    exact isotopicB_keys_of_lt hlt (keyChain_angle_lt (n + 1)) _ _

/-- The key chain without rings is the unknot. -/
theorem keyChain_zero : keyChain 0 = unknot :=
  Link.ext (Fin.forall_fin_one.2 fun _ => rfl)

/-- In the sphere the key chain with one ring is the Hopf link. -/
theorem isotopicB_keyChain_one_complexHopf :
    (keyChain 1).toSphere.IsotopicB Kirby.complexHopf := by
  obtain ⟨K, K', hK, hm, hK'⟩ := exists_hasMeridian_keyChain 0
  rw [keyChain_zero] at hK
  exact hK'.symm.toSphere.trans (hm.isotopicB_complexHopf hK.symm)

/-- **Circle and ring.**  The two components of the key chain with one ring can be exchanged. -/
theorem isotopicB_keyChain_one_swap :
    ((keyChain 1).toSphere.sublink (Equiv.swap 0 1).toEmbedding).IsotopicB
      (keyChain 1).toSphere :=
  (isotopicB_keyChain_one_complexHopf.sublink _).trans
    (Kirby.isotopic_reindex_swap_complexHopf.trans isotopicB_keyChain_one_complexHopf.symm)

/-- **Two rings.**  The rings of the key chain with two rings can be exchanged. -/
theorem isotopicB_keyChain_two_swap :
    ((keyChain 2).sublink (Equiv.swap 1 2).toEmbedding).IsotopicB (keyChain 2) := by
  have hr : IsSmall fun _ : Fin 2 => (1 / 2 : ℝ) := fun _ => by norm_num
  have hθ : Apart (![Real.pi, 0] : Fin 2 → ℝ) := fun i j hij k hk => by
    refine apart_of_lt (keyChain_angle_lt 2) j i hij.symm k ?_
    revert hk
    fin_cases i <;> fin_cases j <;> simp
  have h1 : (keyChain 2).sublink (Equiv.swap 1 2).toEmbedding = keys ![Real.pi, 0] _ 0 hθ hr := by
    refine Link.ext fun a t => ?_
    change keyChainCurve 2 (Equiv.swap 1 2 a) t = keysCurve _ _ 0 a t
    refine Fin.cases rfl (fun i => ?_) a
    fin_cases i
    · change HopfChainWitness.meridian _ _ _ = HopfChainWitness.meridian _ _ _
      simp
    · change HopfChainWitness.meridian _ _ _ = HopfChainWitness.meridian _ _ _
      simp
  have h2 : keyChain 2 = keys (fun i => (![Real.pi, 0] : Fin 2 → ℝ) i + Real.pi) _ 0
      (hθ.add_const _) hr := by
    refine Link.ext fun a t => ?_
    change keyChainCurve 2 a t = keysCurve _ _ 0 a t
    refine Fin.cases rfl (fun i => ?_) a
    fin_cases i
    · change HopfChainWitness.meridian _ _ _ = HopfChainWitness.meridian _ _ _
      simp [HopfChainWitness.meridian, ← two_mul]
    · change HopfChainWitness.meridian _ _ _ = HopfChainWitness.meridian _ _ _
      simp
  rw [h1]
  conv_rhs => rw [h2]
  exact isotopicB_add_const hθ hr _

end FurtherTheory.KeyChainLens

end
