/-
Coefficients of direct words along paths of thin knots.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.DirectPaths
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Closure
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Naming

/-!
# Direct words along paths of thin knots

When the strands of a thin knot move, its chords keep their names.  A word to which the buildings
lead directly at all times has the same coefficient at both ends of the path, up to a unit.

## Main result

* `KnotContact.Thin.eventually_associated_wordCoeff_of_strands`
-/

open Braid Braid.ClosedBraid Filter Set Topology
open scoped ContDiff

noncomputable section

namespace KnotContact.Thin

variable {n m : ℕ} {ρ : Equiv.Perm (Fin n)}

/-- The names of the chords are unique. -/
theorem IsNaming.eq {r z : Fin n → ℝ → ℝ} {ε : ℝ} {σ : ZMod (2 * m) → Equiv.Perm (Fin n)}
    {K : SpaceKnot} {N N' : SlicedChord n m → ReebChord K} (h : IsNaming r z ε σ N)
    (h' : IsNaming r z ε σ N') : N = N' := by
  funext x
  obtain ⟨-, -, h1, -⟩ := (N x).start_mem
  obtain ⟨-, -, h2, -⟩ := (N' x).start_mem
  obtain ⟨h3, h4⟩ := eq_of_ends_eq (N x).length_pos (N' x).length_pos h1 h2
    ((h.start x).trans (h'.start x).symm) ((h.finish x).trans (h'.finish x).symm)
  exact ReebChord.ext h3 h4

section

variable {r z : Fin n → ℝ × ℝ → ℝ} (hr : ∀ i, ContDiff ℝ ∞ (r i)) (hz : ∀ i, ContDiff ℝ ∞ (z i))
  {ε : ℝ}
include hr hz

private theorem contDiff_point (i : Fin n) : ContDiff ℝ ∞ fun x : ℝ × ℝ =>
    point (fun i θ => r i (x.1, θ)) (fun i θ => z i (x.1, θ)) ε i x.2 :=
  contDiff_cyl ((contDiff_const.add (contDiff_const.mul (hr i))).prodMk
    (contDiff_const.mul (hz i))) contDiff_snd

/-- The chords of moving strands are continuous. -/
private theorem continuous_chord {τ : ℝ → ℝ} (hτ : Continuous τ)
    {σ : ZMod (2 * m) → Equiv.Perm (Fin n)} {K : ℝ → SpaceKnot}
    {N : ∀ t, SlicedChord n m → ReebChord (K t)}
    (hN : ∀ t, IsNaming (fun i θ => r i (τ t, θ)) (fun i θ => z i (τ t, θ)) ε σ (N t))
    (x : SlicedChord n m) : Continuous fun t => ((N t x).start, (N t x).length) := by
  have h1 (y : Fin n × ℝ) : Continuous fun t =>
      point (fun i θ => r i (τ t, θ)) (fun i θ => z i (τ t, θ)) ε y.1 y.2 :=
    (contDiff_point hr hz y.1).continuous.comp (hτ.prodMk continuous_const)
  have h2 : Continuous fun t => (N t x).start.1 := by
    simpa only [(hN _).start x] using h1 (x.startAt σ)
  have h3 : Continuous fun t => (N t x).length • (N t x).start.2 := by
    refine ((h1 (x.finishAt σ)).sub h2).congr fun t => ?_
    exact (sub_eq_iff_eq_add'.2 ((hN t).finish x).symm)
  have h4 : Continuous fun t => (N t x).length := h3.norm.congr fun t => by
    obtain ⟨-, -, h5, -⟩ := (N t x).start_mem
    rw [norm_smul, h5, mul_one, Real.norm_of_nonneg (N t x).length_pos.le]
  refine (h2.prodMk (((h4.inv₀ fun t => (N t x).length_pos.ne').smul h3).congr fun t => ?_)).prodMk
    h4
  exact inv_smul_smul₀ (N t x).length_pos.ne' _

/-- **Direct words along paths of thin knots.** -/
theorem eventually_associated_wordCoeff_of_strands (hε : 0 < ε) (hρ : ∀ i j, ρ.SameCycle i j)
    (hloop : ∀ t ∈ Icc (0 : ℝ) 1, IsConfLoop ρ (fun i θ => r i (t, θ)) fun i θ => z i (t, θ))
    {i₀ : Fin n} {J₀ : Phase → Phase →L[ℝ] Phase} (hJ₀ : IsAdmissible J₀)
    {σ : ZMod (2 * m) → Equiv.Perm (Fin n)} {x : SlicedChord n m} {w : List (SlicedChord n m)}
    (hw : w.length ≤ 1)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ K : SpaceKnot,
      IsKnot (fun i θ => r i (t, θ)) (fun i θ => z i (t, θ)) ε K → HasMorseChords K ∧
        ∃ N : SlicedChord n m → ReebChord K,
          IsNaming (fun i θ => r i (t, θ)) (fun i θ => z i (t, θ)) ε σ N ∧
            IsDirect J₀ (N x) (w.map N))
    {K K' : SpaceKnot}
    (hK : ∀ a, K 0 a = point (fun i θ => r i (0, θ)) (fun i θ => z i (0, θ)) ε i₀ (n * a))
    (hK' : ∀ a, K' 0 a = point (fun i θ => r i (1, θ)) (fun i θ => z i (1, θ)) ε i₀ (n * a))
    {N : SlicedChord n m → ReebChord K} {N' : SlicedChord n m → ReebChord K'}
    (hN : IsNaming (fun i θ => r i (0, θ)) (fun i θ => z i (0, θ)) ε σ N)
    (hN' : IsNaming (fun i θ => r i (1, θ)) (fun i θ => z i (1, θ)) ε σ N') {R : ℝ}
    {J J' : ℕ → Phase → Phase →L[ℝ] Phase} (hJ : StructureTendsto R J J₀)
    (hJ' : StructureTendsto R J' J₀) {d : ℕ → ReebChord K → FreeAlgebra Coefficient (ReebChord K)}
    {d' : ℕ → ReebChord K' → FreeAlgebra Coefficient (ReebChord K')}
    (hd : ∀ j, IsFramedDifferential K (J j) (d j))
    (hd' : ∀ j, IsFramedDifferential K' (J' j) (d' j)) :
    ∀ᶠ j in atTop, Associated (wordCoeff (w.map N) (d j (N x)))
      (wordCoeff (w.map N') (d' j (N' x))) := by
  have hτ (t : ℝ) : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  choose F hF using fun t => exists_knot
    (confHomotopic_shrink (hloop _ (hτ t)) hε).symm.isConfLoop_right hρ i₀
  choose hnd M hM hdir using fun t => h _ (hτ t) (F t) ⟨i₀, hF t⟩
  obtain rfl : F 0 = K := Knot.Link.ext fun i a => by
    rw [Subsingleton.elim i 0, hF, hK, Real.smoothTransition.zero]
    rfl
  obtain rfl : F 1 = K' := Knot.Link.ext fun i a => by
    rw [Subsingleton.elim i 0, hF, hK', Real.smoothTransition.one]
    rfl
  have hFc : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 0 x.2 := by
    simp only [hF]
    exact (contDiff_point hr hz i₀).comp ((Real.smoothTransition.contDiff.comp
      contDiff_fst).prodMk (contDiff_const.mul contDiff_snd))
  obtain rfl : M 0 = N := (Real.smoothTransition.zero ▸ hM 0).eq hN
  obtain rfl : M 1 = N' := (Real.smoothTransition.one ▸ hM 1).eq hN'
  exact eventually_associated_wordCoeff_of_family hFc (fun t _ => hnd t) hJ₀
    (fun x => (continuous_chord hr hz Real.smoothTransition.continuous hM x).continuousOn)
    hw (fun t _ => hdir t) hJ hJ' hd hd'

end

end KnotContact.Thin

end
