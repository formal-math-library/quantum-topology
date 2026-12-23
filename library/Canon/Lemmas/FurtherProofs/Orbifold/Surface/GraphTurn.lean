/-
Quaternions made of functions and forms on a cylinder, along graphs.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.GraphNeck
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FormAlgebra
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Line

/-!
# Quaternions along graphs

A cylinder which is read from the graph of a function has new frames.  The quaternions made of
functions and self-dual forms are turned accordingly, or they are not turned at all, and with a
cut-off function one may pass from one to the other.

## Main result

* `FurtherProofs.Orbifold.MetricFrame.isCovered_graphLine`
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (polarTurn)
open InstantonKnot.Join OrbifoldSpace

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

/-- The derivative of the map which reads a cylinder from a graph changes the frames along one
line. -/
theorem derivMatrix_graphLine (T : InstantonKnot.MetricFrame I M n) {h : C(M, ℝ)}
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) {ε : ℝ} (hε : 0 < ε) (p : ℝ × M) :
    T.cylinder.derivMatrix T.cylinder (graphLine h hε) p = 1 + Matrix.vecMulVec
      (Fin.cons (ε - 1) fun i => mfderiv I 𝓘(ℝ, ℝ) h p.2 (T.frame i p.2)) (Pi.single 0 1) := by
  let L : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) h p.2
  let C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of (Fin.cons (Fin.cons ε 0)
    fun i => Fin.cons (L (T.frame i p.2)) ((1 : Matrix _ _ ℝ) i))
  have hC : 1 + Matrix.vecMulVec (Fin.cons (ε - 1) fun i => L (T.frame i p.2)) (Pi.single 0 1) =
      C := by
    ext i k
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k <;>
      simp [C, Matrix.vecMulVec_apply, Matrix.one_apply, (Fin.succ_ne_zero _).symm]
  refine Eq.trans ?_ hC.symm
  refine T.cylinder.eq_of_sum_smul_frame_eq (x := graphLine h hε p) fun i => ?_
  refine (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum _ _ _ p i).symm.trans ?_
  have h1 := (((((hh.mdifferentiable (by simp)) p.2).hasMFDerivAt.comp p (hasMFDerivAt_snd p)).add
    ((hasMFDerivAt_fst p).const_smul ε)).prodMk (hasMFDerivAt_snd p)).mfderiv
  refine (congrArg (fun L : ℝ × E →L[ℝ] ℝ × E => L (InstantonKnot.cylinderFrame T.frame i p))
    h1).trans ?_
  refine Eq.trans ?_ (InstantonKnot.sum_smul_cylinderFrame _ _).symm
  refine Fin.cases (Prod.ext ?_ ?_) (fun i => Prod.ext ?_ ?_) i
  · show L 0 + ε * 1 = ε
    simp
  · show (0 : E) = ∑ l, (0 : ℝ) • (T.frame l p.2 : E)
    exact (Finset.sum_eq_zero fun l _ => zero_smul ℝ (T.frame l p.2 : E)).symm
  · show L (T.frame i p.2) + ε * 0 = L (T.frame i p.2)
    simp
  · show (T.frame i p.2 : E) = ∑ l, (1 : Matrix (Fin n) (Fin n) ℝ) i l • (T.frame l p.2 : E)
    simp [Matrix.one_apply]

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {K : Type*} [TopologicalSpace K]
  [OrbifoldSpace J K] {h : C(K, ℝ)} {ε : ℝ}

/-- The map of the manifold over the cylinder which lies over the one of the cylinder. -/
def coverGraph (J : ModelWithCorners ℝ E H) [OrbifoldSpace J K] (h : C(K, ℝ)) (hε : 0 < ε) :
    OpenPartialHomeomorph (ℝ × Cover J K) (ℝ × Cover J K) :=
  (graphLine (h.comp ⟨proj, continuous_proj⟩) hε).toOpenPartialHomeomorph

theorem isLift_coverGraph (hh : IsSmoothFunction J h) (hε : 0 < ε) (p : ℝ × K) :
    OrbifoldSpace.IsLift (I := 𝓘(ℝ, ℝ).prod J) (I' := 𝓘(ℝ, ℝ).prod J)
      (graphLine h hε).toOpenPartialHomeomorph p (coverGraph J h hε) where
  contMDiffOn := ContMDiff.contMDiffOn
    (((ContMDiff.comp hh contMDiff_snd).add (contMDiff_const.mul contMDiff_fst)).prodMk
      contMDiff_snd)
  contMDiffOn_symm := ContMDiff.contMDiffOn
    (((contMDiff_fst.sub (ContMDiff.comp hh contMDiff_snd)).div₀ contMDiff_const
      fun _ => hε.ne').prodMk contMDiff_snd)
  lift_mem_source := mem_univ _
  apply_lift := Prod.ext (congrArg (fun x => h x + ε * p.1) (proj_lift p.2)) rfl
  proj_mem_source _ := mem_univ _
  proj_apply _ := rfl
  mem_regular_iff _ := Iff.rfl

/-- The derivative in the frames. -/
def graphMatrix {n : ℕ} (S : MetricFrame J K n) (h : C(K, ℝ)) (hε : 0 < ε) (p : ℝ × K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  S.cover.cylinder.derivMatrix S.cover.cylinder (coverGraph J h hε) (p.1, lift p.2)

/-- **The quaternions of functions and self-dual forms are turned** along the graph of a function,
or they are not, and a cut-off function leads from one to the other. -/
theorem MetricFrame.isCovered_graphLine (S : MetricFrame J K 3) (hh : IsSmoothFunction J h)
    (hε : 0 < ε) {χ : ℝ × K → ℝ} (hχ : IsSmoothFunction (𝓘(ℝ, ℝ).prod J) χ)
    (h01 : ∀ p, χ p ∈ Icc (0 : ℝ) 1) :
    S.cylinder.selfDualAlgebra.IsCovered S.cylinder.selfDualAlgebra.toMetricBundle
      (graphLine h hε).toOpenPartialHomeomorph fun p => polarTurn
        ((1 - χ p) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + χ p • graphMatrix S h hε p) := by
  intro p _
  have h1 := isLift_coverGraph hh hε p
  let A (q : ℝ × Cover J K) : Matrix (Fin 4) (Fin 4) ℝ :=
    S.cover.cylinder.derivMatrix S.cover.cylinder (coverGraph J h hε) q
  have hs (q : ℝ × Cover J K) : IsStraight (A q) := by
    have h2 := derivMatrix_graphLine S.cover (h := h.comp ⟨proj, continuous_proj⟩) hh hε q
    refine (congrArg IsStraight h2).mpr (isStraight_one_add_vecMulVec ?_)
    rw [single_one_dotProduct]
    exact hε.trans_eq (add_sub_cancel 1 ε).symm
  refine ⟨_, fun q => polarTurn ((1 - χ (q.1, proj q.2)) • (1 : Matrix (Fin 4) (Fin 4) ℝ) +
    χ (q.1, proj q.2) • A q), h1, InstantonKnot.isCovered_polarTurn (T := S.cover.cylinder)
      (T' := S.cover.cylinder) (fun q _ => hs q _ (h01 _)) fun k l q hq hk hl a b => ?_,
        fun {q} hq hq' => ?_⟩
  · have hχ' : ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) ∞ (fun q => χ (q.1, proj q.2)) q := hχ q
    -- the frames of the cylinder do not depend on the time
    have h2 := InstantonKnot.MetricFrame.contMDiffAt_turn_derivMatrix (T := S.cover.cylinder)
      (T' := S.cover.cylinder) (j := .refl _) contMDiffOn_id contMDiffOn_id (mem_univ q)
      (show q ∈ S.cover.cylinder.source k from hk) hl a b
    have h3 := InstantonKnot.MetricFrame.contMDiffAt_turn_derivMatrix (T := S.cover.cylinder)
      (T' := S.cover.cylinder) h1.contMDiffOn h1.contMDiffOn_symm hq hk hl a b
    have h4 (q : ℝ × Cover J K) : S.cover.cylinder.derivMatrix S.cover.cylinder
        (OpenPartialHomeomorph.refl (ℝ × Cover J K)) q = 1 := by
      refine S.cover.cylinder.eq_of_sum_smul_frame_eq (x := q) fun i => ?_
      refine (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum _ _ _ q i).symm.trans ?_
      show mfderiv (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) id q _ = _
      rw [mfderiv_id]
      simp [Matrix.one_apply]
    refine ((((contMDiffAt_const (c := (1 : ℝ))).sub hχ').mul h2).add
      (hχ'.mul h3)).congr_of_eventuallyEq (.of_forall fun z => ?_)
    set c := χ (z.1, proj z.2)
    set R := S.cover.cylinder.turn k z
    set L := S.cover.cylinder.turn l z
    show (L * ((1 - c) • 1 + c • A z) * Rᵀ) a b = (1 - c) * (L * S.cover.cylinder.derivMatrix
      S.cover.cylinder (OpenPartialHomeomorph.refl (ℝ × Cover J K)) z * Rᵀ) a b +
        c * (L * A z * Rᵀ) a b
    rw [h4, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul]
    rfl
  · refine congrArg (fun B => polarTurn ((1 - χ (q.1, proj q.2)) •
      (1 : Matrix (Fin 4) (Fin 4) ℝ) + χ (q.1, proj q.2) • B)) ?_
    rcases hq' with rfl | hq'
    · exact congrArg (fun x => A (p.1, lift x)) (proj_lift p.2).symm
    · exact h1.derivMatrix_eq S.cylinder S.cylinder hq hq' (isLift_coverGraph hh hε _)

end FurtherProofs.Orbifold
