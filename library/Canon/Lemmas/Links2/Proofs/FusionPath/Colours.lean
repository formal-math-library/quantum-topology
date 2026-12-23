import Canon.Bridge.Proofs.GilmerMasbaum.TreeColours
import Canon.Lemmas.Links2.Proofs.TemperleyLieb.TruncatedRule
import Canon.Published2.FusionPath
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Paths of colours

The proofs count the paths of colours at level `k` whose steps obey the truncated Clebsch–Gordan
rule. These are the official fusion paths for the fusion rules of affine `sl₂` at level `k`, and the
numbers that the proofs attach to them are official fusion multiplicities.

## Main results

* `bijOn_colourPaths`: the paths from the colour `0`.
* `pathCount_eq`: the number of ways from one colour to another.
* `petalMultiplicity_eq`: the multiplicity of a colour in a row of petals.
-/

namespace Published2.Links.FusionPath

open Canon.TL (colourPaths pathCount petalMultiplicity truncatedCG)
open Published2.FusionPath Published2.Links.TemperleyLieb

variable {k n : ℕ}

/-- A path of colours is a path of the proofs exactly if it is an official fusion path. -/
theorem mem_colourPaths_iff {b : Fin n → ℕ} {c : ℕ} {p : Fin (n + 1) → Fin (k + 1)} :
    p ∈ colourPaths k b c ↔ (fun i => (p i : ℕ)) ∈ paths (AffineSl2.fusionCoeff k) b 0 c := by
  have h (x y z : ℕ) : truncatedCG k x y z = 1 ↔ AffineSl2.fusionCoeff k x y z ≠ 0 := by
    rw [← truncatedCG_eq_fusionCoeff]
    have := Canon.TL.truncatedCG_le_one k x y z
    omega
  simp only [colourPaths, Finset.mem_filter, Finset.mem_univ, true_and, h]
  rfl

/-- The paths of colours at level `k` that the proofs use are the official fusion paths of affine
`sl₂` from the charge `0`, for all colours. -/
theorem bijOn_colourPaths (b : Fin n → ℕ) (c : ℕ) :
    Set.BijOn (fun p i => (p i : ℕ)) (colourPaths k b c : Set (Fin (n + 1) → Fin (k + 1)))
      (paths (AffineSl2.fusionCoeff k) b 0 c) := by
  refine ⟨fun p hp => mem_colourPaths_iff.1 hp, fun p _ q _ h => funext fun i =>
    Fin.ext (congrFun h i), fun p hp => ?_⟩
  have hlt (i : Fin (n + 1)) : p i < k + 1 := by
    induction i using Fin.cases with
    | zero => rw [hp.1]; exact k.succ_pos
    | succ i =>
      have := hp.2.2 i
      rw [AffineSl2.fusionCoeff] at this
      split_ifs at this <;> omega
  exact ⟨fun i => ⟨p i, hlt i⟩, mem_colourPaths_iff.2 hp, rfl⟩

/-- If two charges fuse to a third one in at most one way, then the official multiplicity is the
number of the fusion paths. -/
theorem multiplicity_eq_ncard {I : Type*} {N : I → I → I → ℕ} (hN : ∀ x y z, N x y z ≤ 1)
    (b : Fin n → I) (d c : I) : multiplicity N b d c = (paths N b d c).ncard := by
  rw [← finsum_one]
  refine finsum_mem_congr rfl fun p hp => Finset.prod_eq_one fun i _ => ?_
  have := hp.2.2 i
  have := hN (p i.castSucc) (b i) (p i.succ)
  omega

/-- The official multiplicity from the charge `0` is the number of the paths of the proofs. -/
theorem multiplicity_zero_eq_card (b : Fin n → ℕ) (c : ℕ) :
    multiplicity (AffineSl2.fusionCoeff k) b 0 c = (colourPaths k b c).card := by
  rw [multiplicity_eq_ncard fun x y z => ?_, ← (bijOn_colourPaths b c).image_eq,
    (bijOn_colourPaths b c).injOn.ncard_image, Set.ncard_coe_finset]
  rw [← truncatedCG_eq_fusionCoeff]
  exact Canon.TL.truncatedCG_le_one k x y z

/-- The multiplicity of a colour in a row of petals is the official fusion multiplicity of the
colours of the petals, each taken twice, in this order, starting from the charge `0`. -/
theorem petalMultiplicity_eq {g : ℕ} (a : Fin g → ℕ) (c : ℕ) :
    petalMultiplicity k a c = multiplicity (AffineSl2.fusionCoeff k)
      (fun t : Fin (2 * g) => a ⟨t / 2, by omega⟩) 0 c := by
  rw [multiplicity_zero_eq_card]
  by_cases hc : c ≤ k
  · exact Canon.TL.petalMultiplicity_eq_card_colourPaths a hc
  · have h₂ (p : Fin (2 * g + 1) → Fin (k + 1)) : (p (Fin.last (2 * g)) : ℕ) ≠ c := by omega
    rw [colourPaths, Finset.card_eq_zero.2
      (Finset.filter_eq_empty_iff.2 fun p _ hp => h₂ p hp.2.1)]
    cases g with
    | zero => exact if_neg (by omega)
    | succ g =>
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [truncatedCG, if_neg (by omega), mul_zero]

/-- A fusion path from a charge up to `k` is a fusion path from `0`, where the charge is fused with
`0` first. -/
theorem multiplicity_cons {d : ℕ} (hd : d ≤ k) (b : Fin n → ℕ) (c : ℕ) :
    multiplicity (AffineSl2.fusionCoeff k) (Fin.cons d b : Fin (n + 1) → ℕ) 0 c =
      multiplicity (AffineSl2.fusionCoeff k) b d c := by
  have h₁ (x y z : ℕ) : AffineSl2.fusionCoeff k x y z ≤ 1 := by
    rw [← truncatedCG_eq_fusionCoeff]
    exact Canon.TL.truncatedCG_le_one k x y z
  have h (e : ℕ) : AffineSl2.fusionCoeff k 0 d e ≠ 0 ↔ e = d := by
    rw [AffineSl2.fusionCoeff]
    split_ifs with h <;> simp <;> omega
  have hbij : Set.BijOn (fun p => (Fin.cons 0 p : Fin (n + 2) → ℕ))
      (paths (AffineSl2.fusionCoeff k) b d c)
      (paths (AffineSl2.fusionCoeff k) (Fin.cons d b : Fin (n + 1) → ℕ) 0 c) := by
    refine ⟨fun p hp => ⟨rfl, ?_, fun i => ?_⟩, fun p _ q _ h => ?_, fun q hq => ?_⟩
    · beta_reduce
      rw [← Fin.succ_last, Fin.cons_succ, hp.2.1]
    · induction i using Fin.cases with
      | zero => simpa using (h _).2 hp.1
      | succ i =>
        beta_reduce
        rw [Fin.cons_succ, Fin.cons_succ, ← Fin.succ_castSucc, Fin.cons_succ]
        exact hp.2.2 i
    · exact Fin.cons_right_injective 0 h
    · refine ⟨Fin.tail q, ⟨?_, ?_, fun i => ?_⟩, ?_⟩
      · have := hq.2.2 0
        rw [Fin.castSucc_zero, hq.1, Fin.cons_zero, h] at this
        exact this
      · exact hq.2.1
      · have := hq.2.2 i.succ
        rwa [Fin.cons_succ, ← Fin.succ_castSucc] at this
      · have := Fin.cons_self_tail q
        rwa [hq.1] at this
  rw [multiplicity_eq_ncard h₁, multiplicity_eq_ncard h₁, ← hbij.image_eq, hbij.injOn.ncard_image]

/-- A charge that is fused with no charge stays what it is. -/
theorem multiplicity_zero {I : Type*} [DecidableEq I] (N : I → I → I → ℕ) (b : Fin 0 → I)
    (d c : I) : multiplicity N b d c = if d = c then 1 else 0 := by
  rw [Published2.FusionPath.multiplicity]
  split_ifs with h
  · have : paths N b d c = {fun _ => d} := Set.ext fun p =>
      ⟨fun hp => funext fun i => (congrArg p (Fin.eq_zero i)).trans hp.1, fun hp => by
        obtain rfl : p = fun _ => d := hp
        exact ⟨rfl, h, fun i => i.elim0⟩⟩
    rw [this, finsum_mem_singleton, Fin.prod_univ_zero]
  · have : paths N b d c = ∅ := Set.eq_empty_iff_forall_notMem.2 fun p hp =>
      h (hp.1.symm.trans hp.2.1)
    rw [this, finsum_mem_empty]

/-- No path leads from a charge above the level to one up to the level. -/
theorem pathCount_eq_zero (b : ℕ → ℕ) {d : ℕ} (hd : k < d) :
    ∀ (N : ℕ) {e : ℕ}, e ≤ k → pathCount k b N d e = 0
  | 0, e, he => if_neg (by omega)
  | N + 1, e, _ => Finset.sum_eq_zero fun f hf => by
    rw [pathCount_eq_zero b hd N (Nat.le_of_lt_succ (Finset.mem_range.1 hf)), zero_mul]

/-- The number of ways from `d` to `c` of the proofs is the official fusion multiplicity at level
`k`, for all colours. -/
theorem pathCount_eq (b : ℕ → ℕ) (N d c : ℕ) :
    pathCount k b N d c = multiplicity (AffineSl2.fusionCoeff k) (fun t : Fin N => b t) d c := by
  by_cases h : d ≤ k ∧ c ≤ k
  · let b' : ℕ → ℕ := fun t => Nat.casesOn t d b
    have hb : (Fin.cons d fun t : Fin N => b t : Fin (N + 1) → ℕ) =
        fun t : Fin (N + 1) => b' t := by
      funext t
      induction t using Fin.cases <;> rfl
    have hb' : (fun t => b' (1 + t)) = b := funext fun t => by rw [Nat.add_comm]
    have h₁ (f : ℕ) (hf : f ∈ Finset.range (k + 1)) :
        pathCount k b' 1 0 f = if d = f then 1 else 0 := by
      have := Finset.mem_range.1 hf
      rw [pathCount, Finset.sum_eq_single 0]
      · rw [pathCount, if_pos rfl, one_mul, truncatedCG, show b' 0 = d from rfl]
        split_ifs <;> omega
      · exact fun e _ he => by rw [pathCount, if_neg he.symm, zero_mul]
      · exact fun he => absurd (Finset.mem_range.2 k.succ_pos) he
    rw [← multiplicity_cons h.1, multiplicity_zero_eq_card, hb,
      ← Canon.TL.pathCount_zero_eq_card b' h.2, Nat.add_comm, Canon.TL.pathCount_add b' 1 N h.2,
      hb', Finset.sum_congr rfl fun f hf => by rw [h₁ f hf]]
    simp [Nat.lt_succ_of_le h.1]
  · cases N with
    | zero => rw [pathCount, multiplicity_zero]
    | succ N =>
      have h₁ : paths (AffineSl2.fusionCoeff k) (fun t : Fin (N + 1) => b t) d c = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.2 fun p hp => h ?_
        have e₁ := hp.2.2 0
        have e₂ := hp.2.2 (Fin.last N)
        rw [Fin.castSucc_zero, hp.1, AffineSl2.fusionCoeff] at e₁
        rw [Fin.succ_last, hp.2.1, AffineSl2.fusionCoeff] at e₂
        split_ifs at e₁ e₂ <;> omega
      rw [Published2.FusionPath.multiplicity, h₁, finsum_mem_empty, pathCount]
      refine Finset.sum_eq_zero fun e he => ?_
      by_cases hd : d ≤ k
      · rw [truncatedCG, if_neg (by omega), mul_zero]
      · rw [pathCount_eq_zero b (by omega) N (Nat.le_of_lt_succ (Finset.mem_range.1 he)), zero_mul]

end Published2.Links.FusionPath
