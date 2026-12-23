/-
Slice terms on the product of the line with a three-manifold which change their sign.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Basic
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.Layer

/-!
# Slice terms which change their sign

Let `M` be the product of the line with a closed three-manifold, and let `h` be a function of the
connections on the slices which is largest at a flat connection `B`.  The equation of
anti-self-duality on `M` is perturbed by the gradient of `ρ h`, where the function `ρ` of the time
falls from `1` to `-1`.  Then the constant path `B` is a solution, and the perturbation pushes
towards `B` on both ends.

## Main definitions

* `FurtherProofs.PropertyP.IsFlatFamily L c B ε`: layers of loops round which the flat connection
  `B` has the holonomy `c`, where `c` is `1` or `-1`, with small weights.
* `FurtherProofs.PropertyP.IsTurn ρ`: the function of the time.
* `FurtherProofs.PropertyP.Perturbation.IsProductTerm P S R j ρ`: the perturbation `P` is the
  slice term `S` multiplied by `ρ`.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The function `ρ` falls from `1` to `-1` between the times `-5` and `5` and vanishes near `0`. -/
structure IsTurn (ρ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ ρ
  antitone : Antitone ρ
  eq_one {t : ℝ} : t ≤ -5 → ρ t = 1
  eq_zero {t : ℝ} : |t| ≤ 1 / 2 → ρ t = 0
  eq_neg_one {t : ℝ} : 5 ≤ t → ρ t = -1

theorem IsTurn.deriv_eq_zero {ρ : ℝ → ℝ} (hρ : IsTurn ρ) {t : ℝ} (ht : t ∉ Icc (-5) 5) :
    deriv ρ t = 0 := by
  rcases lt_or_ge t (-5) with h | h
  · exact (Filter.EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)) (by
      filter_upwards [gt_mem_nhds h] with s hs using hρ.eq_one hs.le)).trans (deriv_const t 1)
  · have h1 : 5 < t := not_le.1 fun h1 => ht ⟨h, h1⟩
    exact (Filter.EventuallyEq.deriv_eq (f := fun _ => (-1 : ℝ)) (by
      filter_upwards [lt_mem_nhds h1] with s hs using hρ.eq_neg_one hs.le)).trans
        (deriv_const t (-1))

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E' ∞ f univ}

/-- Layers of loops of speed one round which the flat connection `B` has the holonomy `c`.  The sign
of the weights is that of `c`, so the function of the layers is largest at `B`. -/
structure IsFlatFamily {κ : Type*} (L : κ → LoopLayer hf q) (c : ℝ) (B : Fin 3 → N → ℍ[ℝ])
    (ε : ℝ) : Prop where
  sq_eq_one : c ^ 2 = 1
  isConnection : IsConnection J q B
  curvature_eq_zero (i k : Fin 3) (y : N) : curvature hf B i k y = 0
  speed_eq_one (k : κ) : (L k).speed = 1
  holonomy_eq (k : κ) (y : N) : y ∈ (L k).region → (L k).holonomy B y = c
  weight_mem (k : κ) (y : N) : c * (L k).weight y ∈ Icc 0 ε

variable [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N]
  [BorelSpace N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [MulAction G M] {e : Fin 4 → (x : M) → TangentSpace I x}

/-- The perturbation `P` is the term `S` of the connections on the slices, multiplied by the
function `ρ` of the time. -/
structure Perturbation.IsProductTerm (P : Perturbation (I := I) e q) (S : SliceTerm hf q)
    (R : N → Matrix (Fin 4) (Fin 4) ℝ) (j : ℝ × N → M) (ρ : ℝ → ℝ) : Prop where
  toFun_eq {A : Fin 4 → M → ℍ[ℝ]} (t : ℝ) (i : Fin 3) (y : N) : IsConnection I q A →
    ∑ k, selfDualTurn (R y) i k • P.toFun A k (j (t, y)) = ρ t • S.toFun (sliceForm R j A t) i y
  deriv_eq {A a : Fin 4 → M → ℍ[ℝ]} (t : ℝ) (i : Fin 3) (y : N) : IsConnection I q A →
    IsConnection I q a → ∑ k, selfDualTurn (R y) i k • P.deriv A a k (j (t, y)) =
      ρ t • S.deriv (sliceForm R j A t) (sliceForm R j a t) i y

end FurtherProofs.PropertyP
