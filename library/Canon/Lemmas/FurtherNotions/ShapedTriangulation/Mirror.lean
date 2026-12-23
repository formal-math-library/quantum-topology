/-
Mirror images of hyperbolic structures and of shapes that develop to them.
-/
import Canon.Hyperbolic.ChernSimons
import Canon.Hyperbolic.StructureHolonomy
import Canon.KnotResurgence.ShapeHolonomy
import Canon.Lemmas.Hyperbolic.CommutingPair
import Canon.Lemmas.Hyperbolic.FibreLift
import Canon.Lemmas.Hyperbolic.IdealCycleVolume
import Canon.Lemmas.Hyperbolic.Reflection.TileSphere
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.ShortProofs.TuraevViro.Transport.PositiveOrdering
import Canon.Skein.Cluster.FockGoncharov.Polygon

/-!
# Mirror images of hyperbolic structures

The reflection of hyperbolic space moves a complete hyperbolic structure of a manifold to one whose
projection carries the other orientation.  Its holonomy has the complex conjugate matrices, and
shapes that develop with a holonomy have conjugates that develop with the conjugate holonomy.

## Main results

* `FurtherNotions.Mirror.isPositive_moved`: the mirror image is positive for the other orientation.
* `FurtherNotions.Mirror.isHolonomy_moved`: its holonomy.
* `FurtherNotions.Mirror.hasDevelopingHolonomy_conj`: conjugate shapes.
* `FurtherNotions.Mirror.blochWigner_neg`: the dilogarithm of shapes in the lower half-plane.
-/

noncomputable section

open Filter FiniteTypeFoundations Hyperbolic Matrix TuraevViro
open scoped ComplexConjugate Manifold MatrixGroups OnePoint

namespace FurtherNotions.Mirror

universe u

variable {M : Type u} [TopologicalSpace M] {S : CompleteStructure M} {x : M}

theorem reflection_reflection (p : Hyperbolic.UpperHalfSpace) : reflection (reflection p) = p :=
  DFunLike.congr_fun reflection_mul_reflection p

/-- Complex conjugation of the entries of a matrix, up to sign. -/
def conjPSL : ProjectiveSpecialLinearGroup (Fin 2) ℂ →* ProjectiveSpecialLinearGroup (Fin 2) ℂ :=
  QuotientGroup.map _ _ (SpecialLinearGroup.map (starRingEnd ℂ)) fun A hA =>
    Subgroup.mem_center_iff.2 fun B => by
      have h := congrArg (SpecialLinearGroup.map (starRingEnd ℂ)) (Subgroup.mem_center_iff.1 hA
        (SpecialLinearGroup.map (starRingEnd ℂ) B))
      have hB : SpecialLinearGroup.map (starRingEnd ℂ) (SpecialLinearGroup.map (starRingEnd ℂ) B) =
          B := by ext; simp
      rwa [map_mul, map_mul, hB] at h

/-- Complex conjugation of the entries conjugates an isometry by the reflection. -/
theorem pslIsometry_conj (A : ProjectiveSpecialLinearGroup (Fin 2) ℂ) :
    pslIsometry (conjPSL A) = MulAut.conj reflection (pslIsometry A) := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective A
  rw [MulAut.conj_apply, inv_eq_of_mul_eq_one_right reflection_mul_reflection]
  exact (reflection_mul_moebius_mul_reflection A).symm

/-- **The holonomy of the mirror image.** -/
theorem isHolonomy_moved {ρ : FundamentalGroup M x →* ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (h : S.IsHolonomy ρ) : (S.moved reflection).IsHolonomy (conjPSL.comp ρ) := by
  obtain ⟨q, hq, h⟩ := h
  refine ⟨reflection q, (proj_moved_apply S _ q).trans hq, fun γ => ⟨?_, fun L h0 hL => ?_⟩⟩
  · exact ⟨_, (h γ).1, (pslIsometry_conj _).symm⟩
  · have h1 := (h γ).2 ⟨fun t => reflection (L t), reflection.continuous.comp L.continuous⟩
      (by simp [h0, reflection_reflection]) fun t => by
        rw [← hL, ← proj_moved_apply S reflection]
        simp [reflection_reflection]
    rw [MonoidHom.comp_apply, pslIsometry_conj, ← map_inv]
    show _ = reflection ((pslIsometry _)⁻¹ (reflection⁻¹ (reflection q)))
    rw [IsometryEquiv.inv_apply_self, ← h1]
    exact (reflection_reflection _).symm

/-- **The orientation of the mirror image.** -/
theorem isPositive_moved [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    {o : Manifold.Orientation (𝓡 3) M} (h : S.IsPositive o) :
    (S.moved reflection).IsPositive (-o) := by
  set v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1 with hv
  have hf : (fun y : EuclideanSpace ℝ (Fin 3) => (S.moved reflection).proj
      (UpperHalfSpace.mk (y 0 + y 1 * Complex.I) (Real.exp (y 2)) (Real.exp_pos _))) =
        (fun y : EuclideanSpace ℝ (Fin 3) => S.proj
          (UpperHalfSpace.mk (y 0 + y 1 * Complex.I) (Real.exp (y 2)) (Real.exp_pos _))) ∘
            (Submodule.span ℝ {v})ᗮ.reflection := funext fun y => by
    have h1 : ∀ i, (Submodule.span ℝ {v})ᗮ.reflection y i = ![y 0, -y 1, y 2] i := fun i => by
      rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
      fin_cases i <;> simp [hv, EuclideanSpace.inner_single_left]
      ring
    rw [← reflection_reflection (UpperHalfSpace.mk _ _ _), proj_moved_apply]
    refine congrArg S.proj (UpperHalfSpace.ext ?_ ?_)
    · simp [h1, reflection_apply_z]
    · simp [h1, reflection_apply_t]
  intro y
  rw [hf]
  have h2 := Manifold.Orientation.preservesAt_neg_neg_iff.2
    (h ((Submodule.span ℝ {v})ᗮ.reflection y))
  exact h2.comp (Manifold.Orientation.euclidean_reverses_reflection v (by simp [hv]) y)
    (ShortProofs.TuraevViroExtended.mdifferentiableAt_of_preservesAt h2)
    (LinearIsometryEquiv.differentiableAt _).mdifferentiableAt

/-- Complex conjugation of the entries conjugates the action on the points at infinity. -/
theorem moebiusAtInfinity_conj (A : SL(2, ℂ)) (w : OnePoint ℂ) :
    moebiusAtInfinity (SpecialLinearGroup.map (starRingEnd ℂ) A) (w.map conj) =
      (moebiusAtInfinity A w).map conj := by
  refine eq_of_tendsto_idealNhds ((tendsto_smul_idealNhds
    (SpecialLinearGroup.map (starRingEnd ℂ) A) _).comp (tendsto_reflection_idealNhds w))
    (((tendsto_reflection_idealNhds _).comp (tendsto_smul_idealNhds A w)).congr fun p => ?_)
  have h := DFunLike.congr_fun (reflection_mul_moebius_mul_reflection A) (reflection p)
  rw [IsometryEquiv.mul_apply, reflection_reflection] at h
  exact h

/-- **Conjugate shapes** develop with the conjugate holonomy. -/
theorem hasDevelopingHolonomy_conj {N : Type*} [TopologicalSpace N] {T : GluedTetrahedra N}
    {z : T.Tet → ℂ} {y : N} {ρ : FundamentalGroup N y →* ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (h : T.HasDevelopingHolonomy z ρ) :
    T.HasDevelopingHolonomy (fun t => conj (z t)) (conjPSL.comp ρ) := by
  have hi : ∀ (w : ℂ) a, GluedTetrahedra.idealVertices (conj w) a =
      (GluedTetrahedra.idealVertices w a).map conj := fun w a => by
    fin_cases a <;> simp [GluedTetrahedra.idealVertices]
  obtain ⟨hz, γ, g, h⟩ := h
  refine ⟨fun t => ⟨by simpa using (hz t).1, fun e => (hz t).2 (by
    simpa using congrArg conj e)⟩, γ, fun t => SpecialLinearGroup.map (starRingEnd ℂ) (g t),
    fun f => ?_⟩
  obtain ⟨A, hA, hb⟩ := h f
  refine ⟨SpecialLinearGroup.map (starRingEnd ℂ) A, ?_, fun b h => ?_⟩
  · rw [MonoidHom.comp_apply, ← hA]
    rfl
  · rw [hi, hi, ← map_mul, moebiusAtInfinity_conj, moebiusAtInfinity_conj, hb b h]

/-- The Bloch–Wigner dilogarithm is negative on the lower half-plane. -/
theorem blochWigner_neg {w : ℂ} (h : w.im < 0) : Complex.blochWigner w < 0 := by
  have h0 : w ≠ 0 ∧ w ≠ 1 := ⟨fun e => by simp [e] at h, fun e => by simp [e] at h⟩
  have h1 := sign_blochWignerHom_symbol ⟨w, h0⟩
  rw [blochWignerHom_symbol, wignerShape_eq_dilog _ (Complex.mem_slitPlane_iff.2
    (.inr (by simpa using h.ne))), sign_neg h, sign_eq_neg_one_iff, Complex.log_re,
    Complex.log_im] at h1
  rwa [Complex.blochWigner, mul_comm]

end FurtherNotions.Mirror

end
