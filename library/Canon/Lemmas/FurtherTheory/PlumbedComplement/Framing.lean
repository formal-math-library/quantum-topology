import Canon.ChernSimons.UnitaryPlumbing
import Canon.GukovManolescu.PlumbedComplement
import Canon.Lemmas.FurtherTheory.PlumbedComplement.Existence
import Canon.Lemmas.FurtherTheory.PlumbedComplement.Linking
import Canon.Lemmas.GukovManolescu.AttachChain
import Canon.Lemmas.GukovManolescu.PushedKnot
import Canon.Lemmas.GukovManolescu.SeifertFraming

/-!
# The graph framing of a plumbed knot of the 3-sphere

The parallel of a plumbed knot `K` of the 3-sphere has a linking number `n` with `K`.  The linking
matrix `M` of the tree determines it: `M β = n e_{v₀}` for an integral vector `β` with `β v₀ = 1`.
For a leaf of weight `m` at the vertex `v` of a tree with invertible matrix this gives
`n = m - (M⁻¹)_{vv}`, so that surgeries given by chains have the coefficients of the source.

## Main results

* `FurtherTheory.IsPlumbedKnotComplement.isPlumbedKnot`: the knot of a plumbed knot complement.
* `FurtherTheory.IsPlumbedKnotComplement.exists_mulVec_eq_single`: the graph framing.
* `FurtherTheory.IsPlumbedKnotComplement.eq_seifertCoefficient`: the coefficient of a chain.
-/

open Metric Knot Matrix
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

/-- The numerator and the denominator of a continued fraction do not both vanish. -/
theorem chainPair_ne_zero : ∀ l : List ℤ, (Plumbing.chainPair l).2 = 0 →
    (Plumbing.chainPair l).1 ≠ 0
  | [], _ => one_ne_zero
  | x :: l, h => fun h' => by
    simp only [Plumbing.chainPair] at h h'
    rw [h, mul_zero, zero_sub, neg_eq_zero] at h'
    exact chainPair_ne_zero l h' h

variable {s : ℕ} {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {U : Tube K}

section Vertex

variable {Γ : Plumbing.Graph (s + 1)} {v₀ : Fin (s + 1)}

/-- The knot of a plumbed knot complement in the 3-sphere is the plumbed knot of the tree. -/
theorem IsPlumbedKnotComplement.isPlumbedKnot
    (h : IsPlumbedKnotComplement Γ v₀ (Manifold.sphereOrientation 3) U) :
    Plumbing.IsPlumbedKnot Γ v₀ K := by
  obtain ⟨L, T, φ, hp, hU⟩ := isPlumbedKnotComplement_iff.1 h
  refine ⟨L, T, φ, hp, ?_⟩
  rw [carrier_knot, carrier_knot, ← Set.range_comp]
  refine congrArg Set.range (funext fun t => ?_)
  rw [← U.core, hU t 0 (by simp), T.core]
  rfl

/-- **The graph framing.**  The linking number `n` of a plumbed knot of the 3-sphere with its
parallel is determined by the linking matrix `M` of the tree: `M β = n e_{v₀}`, `β v₀ = 1`. -/
theorem IsPlumbedKnotComplement.exists_mulVec_eq_single
    (h : IsPlumbedKnotComplement Γ v₀ (Manifold.sphereOrientation 3) U) :
    ∃ β : Fin (s + 1) → ℤ, β v₀ = 1 ∧
      Γ.linkingMatrix *ᵥ β = Pi.single v₀ ((U.corePair 0).sphereLinkingNumber 0 1) := by
  obtain ⟨L, T, φ, hL, hT, hφ, hU⟩ := h
  obtain ⟨K', U', hU', hUg⟩ := hφ.exists_pushedTube hT (Fin.succAbove_ne v₀)
  have hpair : U.corePair 0 = U'.corePair 0 := by
    refine Link.ext fun j t => ?_
    change U 0 (t, ((j : ℕ) : ℂ)) = U' 0 (t, ((j : ℕ) : ℂ))
    rw [hUg]
    refine hU t _ ?_
    fin_cases j <;> simp
  obtain ⟨β, hβ1, hβ⟩ := hφ.exists_mulVec_eq_single hT U' hU' hUg
  obtain ⟨ε, hε, hεL⟩ := exists_signs_of_isPlumbingLink hL
  rw [hpair]
  refine ⟨fun i => ε v₀ * (ε i * β i), by simp only [hβ1, mul_one, hε], funext fun i => ?_⟩
  have h1 := congrFun hβ i
  simp only [mulVec, dotProduct, hεL] at h1 ⊢
  calc ∑ j, Γ.linkingMatrix i j * (ε v₀ * (ε j * β j))
      = ε v₀ * ε i * ∑ j, ε i * ε j * Γ.linkingMatrix i j * β j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        linear_combination (-(ε v₀ * ε j * Γ.linkingMatrix i j * β j)) * hε i
    _ = _ := by
        rw [h1]
        rcases eq_or_ne i v₀ with rfl | hi
        · rw [hε, one_mul]
        · simp [Pi.single_eq_of_ne hi]

end Vertex

variable {Γ : Plumbing.Graph s} {v : Fin s}

/-- The graph framing of the fibre over `v`, given by a leaf of weight `m`, is `m - (M⁻¹)_{vv}`. -/
theorem IsPlumbedKnotComplement.framing_eq {m : ℤ}
    (h : IsPlumbedKnotComplement (Γ.attachChain v ![m]) (Fin.last s)
      (Manifold.sphereOrientation 3) U) (hdet : Γ.linkingMatrix.det ≠ 0) :
    ((U.corePair 0).sphereLinkingNumber 0 1 : ℚ) =
      m - (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ v v := by
  classical
  obtain ⟨β, hβ1, hβ⟩ := h.exists_mulVec_eq_single
  set k := (U.corePair 0).sphereLinkingNumber 0 1
  set M : Matrix (Fin s) (Fin s) ℚ := Γ.linkingMatrix.map (Int.cast : ℤ → ℚ) with hM
  have hu : IsUnit M.det := by
    rw [isUnit_iff_ne_zero, show M.det = ((Γ.linkingMatrix.det : ℤ) : ℚ) from
      ((Int.castRingHom ℚ).map_det Γ.linkingMatrix).symm]
    exact Int.cast_ne_zero.2 hdet
  set x : Fin s → ℚ := fun i => (β i.castSucc : ℚ) with hx
  have happ : (fun i => (β i : ℚ)) = Fin.append x ![1] := funext fun i => by
    induction i using Fin.lastCases with
    | last => simpa [Fin.append, Fin.addCases] using hβ1
    | cast i => exact (Fin.append_left x ![1] i).symm
  have hβ' : ((Γ.attachChain v ![m]).linkingMatrix.map (Int.cast : ℤ → ℚ)) *ᵥ Fin.append x ![1] =
      Pi.single (Fin.last s) (k : ℚ) := by
    rw [← happ]
    funext i
    have := congrArg (Int.cast : ℤ → ℚ) (congrFun hβ i)
    rcases eq_or_ne i (Fin.last s) with rfl | hi
    · rw [Pi.single_eq_same] at this ⊢
      simpa [mulVec, dotProduct] using this
    · rw [Pi.single_eq_of_ne hi] at this ⊢
      simpa [mulVec, dotProduct] using this
  have hxv : M *ᵥ (-x) = Pi.single v 1 := funext fun i => by
    have h1 := congrFun hβ' (Fin.castAdd 1 i)
    rw [Plumbing.Graph.linkingMatrix_attachChain_mulVec_castAdd,
      Pi.single_eq_of_ne (show Fin.castAdd 1 i ≠ Fin.last s from (Fin.castSucc_lt_last i).ne)] at h1
    rw [mulVec_neg, Pi.neg_apply, eq_neg_of_add_eq_zero_left h1, neg_neg, Pi.single_apply]
    rfl
  have hlast := congrFun hβ' (Fin.natAdd s 0)
  rw [Plumbing.Graph.linkingMatrix_attachChain_mulVec_natAdd, Plumbing.chainRow,
    show Fin.natAdd s (0 : Fin 1) = Fin.last s from rfl, Pi.single_eq_same] at hlast
  have hinv : -x = M⁻¹ *ᵥ Pi.single v 1 := by
    rw [← hxv, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
  have hv : -x v = M⁻¹ v v := by
    rw [show -x v = (-x) v from rfl, hinv]
    simp [mulVec_single]
  rw [← hv, ← hlast]
  simp [Fin.snoc]

/-- **The surgery coefficient of a chain.**  If the chain `w` expands the coefficient `p / r`
measured from the graph framing `n` of a leaf of weight `0`, that is `p / r - n`, then `p / r` is
its coefficient from the Seifert framing. -/
theorem IsPlumbedKnotComplement.eq_seifertCoefficient
    (h : IsPlumbedKnotComplement (Γ.attachChain v ![0]) (Fin.last s)
      (Manifold.sphereOrientation 3) U) (hdet : Γ.linkingMatrix.det ≠ 0) {p : ℤ} {r : ℕ}
    (hr : 0 < r) {n : ℕ} {w : Fin (n + 1) → ℤ}
    (hw : ChernSimons.IsSurgeryChain
      (p - r * (U.corePair 0).sphereLinkingNumber 0 1) r (List.ofFn w)) :
    (((p : ℚ) / r : ℚ) : WithTop ℚ) = Γ.seifertCoefficient v w := by
  have hf := h.framing_eq hdet
  obtain ⟨-, -, hcross⟩ := hw
  have hr' : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  have hQ : (Plumbing.chainPair (List.ofFn w)).2 ≠ 0 := fun h0 => by
    rw [h0, mul_zero, eq_comm, mul_eq_zero] at hcross
    exact chainPair_ne_zero _ h0 (hcross.resolve_left hr')
  rw [Γ.seifertCoefficient_eq_of_det_ne_zero hdet, if_neg hQ, WithTop.coe_inj,
    Plumbing.chainFraction]
  have hrQ : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
  have hQ' : ((Plumbing.chainPair (List.ofFn w)).2 : ℚ) ≠ 0 := by exact_mod_cast hQ
  have hcross' : ((p : ℚ) - r * (U.corePair 0).sphereLinkingNumber 0 1) *
      (Plumbing.chainPair (List.ofFn w)).2 = r * (Plumbing.chainPair (List.ofFn w)).1 := by
    exact_mod_cast hcross
  rw [hf] at hcross'
  field_simp
  push_cast at hcross'
  linarith

end FurtherTheory

end
