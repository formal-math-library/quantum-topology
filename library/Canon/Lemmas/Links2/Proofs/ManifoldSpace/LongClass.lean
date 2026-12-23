import Canon.CobordismProgram.CobordismCategory.Proofs.Smoothing.LongSmoothing
import Canon.Lemmas.Links2.ManifoldSpace.Proper
import Canon.Lemmas.Links2.Proofs.ManifoldSpace.Levels

/-!
# Long manifolds

The proofs have a class of families of long manifolds: submanifolds of `ℝ^(r + 1)` with a field that
are proper over the line, along the first coordinate, with prescribed regular levels.  Properness is
meant locally uniformly in the parameter, as officially.  The official space of the long manifolds
in `ℝ × (-1, 1)^r` consists of the families of this class with members in that set.

## Main results

* `Published2.Links.ManifoldSpace.isMember_longClass_iff`: families of long manifolds.
* `Published2.Links.ManifoldSpace.longClassIso`: the space of the long manifolds in
  `ℝ × (-1, 1)^r`.
-/

open CategoryTheory CobordismProgram.Smoothing CobordismProgram.Submanifolds HigherBord Set
open Published2.ManifoldSpace
open scoped Topology

namespace Published2.Links.ManifoldSpace

variable {r d : ℕ} {P : Type} [TopologicalSpace P]
  {D : FieldKind (EuclideanSpace ℝ (Fin (r + 1)))} {B : Set ℝ} {v : P → Member D}

/-- Submanifolds are confined from the coordinate `1` on exactly when their parts of bounded height
are bounded, locally uniformly in the parameter. -/
theorem isConfined_one_iff : IsConfined 1 v ↔
    ∀ s₀ R, ∃ C, ∀ᶠ s in 𝓝 s₀, ∀ e ∈ carrier (v s), ‖e 0‖ ≤ R → ‖e‖ ≤ C := by
  refine forall₂_congr fun s₀ R => ⟨fun ⟨C, hC⟩ => ?_, fun ⟨C, hC⟩ => ⟨C, ?_⟩⟩
  · let f := (EuclideanSpace.equiv (Fin (r + 1)) ℝ).symm.toContinuousLinearMap
    refine ⟨‖f‖ * max R C, hC.mono fun s hs e he hR => ?_⟩
    refine f.le_opNorm_of_le (x := e.ofLp) ((pi_norm_le_iff_of_nonempty _).2
      (Fin.cases ?_ fun i => ?_))
    · exact hR.trans (le_max_left R C)
    · refine (hs e he (fun j hj => ?_) i.succ (by simp)).trans (le_max_right R C)
      obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.1 hj)
      exact hR
  · exact hC.mono fun s hs e he hR i _ => (PiLp.norm_apply_le e i).trans (hs e he (hR 0 one_pos))

/-- **Families of long manifolds.**  The families of long manifolds of the proofs, with the regular
levels `B`, are officially the continuous families of submanifolds of `ℝ^(r + 1)` with a field that
are proper over the line, along the first coordinate, and have the regular levels `B`. -/
theorem isMember_longClass_iff : (longClass D d B).IsMember v ↔
    IsFamily D d univ v ∧ IsProperFamily ⊤ d (EuclideanSpace.proj 0) (fun s => carrier (v s)) ∧
      ∀ s, graph d (v s) ∈ regularAt d univ planeOf (EuclideanSpace.proj 0).toLinearMap B := by
  rw [isProperFamily_iff]
  exact ⟨fun ⟨⟨hv, hc⟩, hB⟩ => ⟨hv, ⟨(isFamily_iff.1 hv).1, isConfined_one_iff.1 hc⟩,
      fun s => (isRegularAt_iff hv s B).1 (hB s)⟩,
    fun ⟨hv, ⟨_, hc⟩, hB⟩ => ⟨⟨hv, isConfined_one_iff.2 hc⟩,
      fun s => (isRegularAt_iff hv s B).2 (hB s)⟩⟩

/-- **Long manifolds in `ℝ × (-1, 1)^r`.**  The families of long manifolds of the proofs, with the
regular levels `B`, of which the members lie in `ℝ × (-1, 1)^r` form the official space of these
manifolds, by the graphs. -/
noncomputable def longClassIso (D : FieldKind (EuclideanSpace ℝ (Fin (r + 1)))) (d : ℕ)
    (B : Set ℝ) :
    RepresentingSpace.families ((longClass D d B).sub fun μ =>
      ∀ e ∈ carrier μ, ∀ i : Fin (r + 1), 1 ≤ (i : ℕ) → |e i| < 1) ≅
    (confined ⊤ d 1 (planeOf : ValuePlane D d → _) ⊓ subspace ⊤ d univ planeOf
      (regularAt d univ planeOf (EuclideanSpace.proj 0).toLinearMap B)).toFunctor :=
  familiesIso (fun v => by
    constructor
    · rintro ⟨⟨⟨hv, -⟩, hB⟩, h⟩
      exact ⟨hv, fun s => ⟨fun z hz => h s _ ((fst_image_graph hv s).le ⟨z, hz, rfl⟩),
        (isRegularAt_iff hv s B).1 (hB s)⟩⟩
    · rintro ⟨hv, h⟩
      have h' : ∀ s, ∀ e ∈ carrier (v s), ∀ i : Fin (r + 1), 1 ≤ (i : ℕ) → |e i| < 1 := by
        intro s e he
        obtain ⟨z, hz, rfl⟩ := (fst_image_graph hv s).ge he
        exact (h s).1 z hz
      exact ⟨⟨⟨hv, fun _ _ => ⟨1, .of_forall fun s e he _ i hi => (h' s e he i hi).le⟩⟩,
        fun s => (isRegularAt_iff hv s B).2 (h s).2⟩, h'⟩) ≪≫
    eqToIso (congrArg Subfunctor.toFunctor (subspace_inter ⊤ d univ planeOf _ _))

end Published2.Links.ManifoldSpace
