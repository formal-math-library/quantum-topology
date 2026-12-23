/-
The integral of a form over a moduli space of trajectories does not depend on the pieces.
-/
import Canon.Lemmas.InstantonFloer.Admissible.TangentVectors
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.Pieces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.BasisSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Solutions

/-!
# Integrals over moduli spaces of trajectories

The operators `μ` on the instanton homology of an admissible bundle are integrals over the spaces of
parametrised trajectories, computed through parametrised pieces.  At a common point of two pieces
the kernels of the linearised operator have two bases, and the change of parameters is the change of
these bases, because a decaying solution which is pure gauge vanishes.  So two families of pieces
give the same integral.

## Main results

* `eq_zero_of_fderiv_evaluation`: the derivatives of the values of a piece determine a direction.
* `eq_sum_of_fderiv_evaluation`: the change of the bases.
* `eq_tsum_of_isModuliIntegral`: the integral can be computed in any family of pieces.
* `eq_of_isModuliIntegral`: two families of pieces give the same integral.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb GaugeAnalysis InstantonFloer.Admissible MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- An alternating map on combinations of vectors. -/
theorem map_sum_smul_eq_det_mul {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}
    (f : V [⋀^Fin k]→ₗ[ℝ] ℝ) (L : Matrix (Fin k) (Fin k) ℝ) (b : Fin k → V) :
    f (fun j => ∑ i, L i j • b i) = L.det * f b := by
  have h := AlternatingMap.congr_fun ((f.compLinearMap
    (Fintype.linearCombination ℝ b)).eq_smul_basis_det (Pi.basisFun ℝ (Fin k))) L.transpose
  have h1 (j : Fin k) : Fintype.linearCombination ℝ b (Pi.basisFun ℝ (Fin k) j) = b j := by simp
  have h2 : (Pi.basisFun ℝ (Fin k)).det L.transpose = L.det :=
    (Pi.basisFun_det_apply _).trans L.det_transpose
  exact h.trans ((congrArg₂ (· * ·) (congrArg f (funext h1)) h2).trans (mul_comm _ _))

namespace Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {w : Set M} {a : FloerData o w} {d : OrientationData a}
  {x y : a.CriticalClass} {k : ℕ}

/-- A sum over the optional indices. -/
private theorem sum_option_elim {W : Type*} [AddCommGroup W] [Module ℝ W] (x : W) (c : Fin k → ℝ)
    (y : Fin k → W) : ∑ l : Option (Fin k), (l.elim 1 fun i => -c i : ℝ) • (l.elim x y : W) =
      x - ∑ i, c i • y i := by
  simp [Fintype.sum_option, sub_eq_add_neg]

/-- The combination with the coefficients of a basis vector. -/
private theorem sum_single_smul {W : Type*} [AddCommGroup W] [Module ℝ W] (j : Fin k)
    (f : Fin k → W) :
    ∑ i, (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin k)) i • f i = f j := by
  simp

/-- A linear function of the value of a path of one-forms at a time and a point of a chart. -/
def evaluation (A : BifoldAtlas 3 I M (∅ : Set M))
    (q : ℝ × (_ : A.Index) × Coord 3 × Fin 3 × (End3 →L[ℝ] ℝ)) (B : ℝ → FrameOneForm A) : ℝ :=
  q.2.2.2.2 (B q.1 q.2.1 q.2.2.1 q.2.2.2.1)

section Piece

variable {V : Set (EuclideanSpace ℝ (Fin k))}
  {φ : EuclideanSpace ℝ (Fin k) → ℝ → FrameOneForm a.atlas}
  {v : EuclideanSpace ℝ (Fin k) → Fin k → FramePairPath a.atlas} {σ : EuclideanSpace ℝ (Fin k) → ℤ}
  (h : d.IsParametrisation x y V φ v σ) {s : EuclideanSpace ℝ (Fin k)} (hs : s ∈ V)

include h hs

/-- The points of a piece are paths of connections. -/
theorem isConnection_of_mem (t : ℝ) : (d.rep x).bundle.IsConnection (φ s t) := by
  obtain ⟨τ, β, -, hB, -⟩ := (h.2.2.2 s hs).1
  exact hB.1 t

/-- A piece is smooth in its parameter. -/
theorem contDiffAt_piece (t : ℝ) {i : a.atlas.Index} {r : Coord 3} (hr : r ∈ a.atlas.domain i)
    (μ : Fin 3) : ContDiffAt ℝ ∞ (fun s => φ s t i r μ) s := by
  have h1 := (h.2.2.1 i μ).contDiffAt
    ((h.1.prod (isOpen_univ.prod (a.atlas.isOpen_domain i))).mem_nhds
      (⟨hs, mem_univ t, hr⟩ : (s, t, r) ∈ V ×ˢ univ ×ˢ a.atlas.domain i))
  exact ContDiffAt.comp (f := fun s => (s, t, r)) s h1 (contDiffAt_id.prodMk contDiffAt_const)

/-- The linear functions of the values are smooth along a piece. -/
theorem contDiffAt_evaluation (q : ℝ × (_ : a.atlas.Index) × Coord 3 × Fin 3 × (End3 →L[ℝ] ℝ)) :
    ContDiffAt ℝ ∞ (fun s => evaluation a.atlas q (φ s)) s := by
  obtain ⟨t, i, r, μ, l⟩ := q
  by_cases hr : r ∈ a.atlas.domain i
  · exact l.contDiff.contDiffAt.comp s (contDiffAt_piece h hs t hr μ)
  · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [h.1.mem_nhds hs] with s hs
    have h1 : φ s t i r = 0 := (isConnection_of_mem h hs t).2.1 i r hr
    simp [evaluation, h1]

/-- The derivatives of the linear functions of the values. -/
theorem fderiv_evaluation {t : ℝ} {i : a.atlas.Index} {r : Coord 3} (hr : r ∈ a.atlas.domain i)
    (μ : Fin 3) (l : End3 →L[ℝ] ℝ) (c : EuclideanSpace ℝ (Fin k)) :
    fderiv ℝ (fun s => evaluation a.atlas ⟨t, i, r, μ, l⟩ (φ s)) s c =
      l (∑ j, c j • fderiv ℝ (fun s => φ s t i r μ) s (EuclideanSpace.single j 1)) := by
  have h1 := (l.hasFDerivAt.comp s ((contDiffAt_piece h hs t hr μ).differentiableAt
    (by simp)).hasFDerivAt).fderiv
  refine (congrArg (· c) h1).trans (congrArg l ?_)
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin k) ℝ).sum_repr c, map_sum]
  simp

/-- The basis of the tangent space consists of decaying solutions of the linearised equation. -/
theorem mem_solutions_of_mem (j : Fin k) : v s j ∈ cylinderSections (d.rep x).bundle ∧
    pathOperator d.field a.perturbation (d.rep x).spin (φ s) (fun _ => 0) (v s j) = 0 := by
  obtain ⟨p, hp, -⟩ := (h.2.2.2 s hs).2.1
  exact ⟨(hp.1 j).1, (hp.1 j).2.1⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- The derivatives of the linear functions of the values vanish together in no direction. -/
theorem eq_zero_of_fderiv_evaluation {c : EuclideanSpace ℝ (Fin k)}
    (hc : ∀ q, fderiv ℝ (fun s => evaluation a.atlas q (φ s)) s c = 0) : c = 0 := by
  obtain ⟨-, h1, h2⟩ := (OrientationData.isParametrisation_iff.1 h).2.2.2 s hs
  have h3 := sum_smul_eq_zero a.isOriented d.field a.perturbation (d.rep x).spin
    (isConnection_of_mem h hs) (fun i => (a.isPositive i).1) (v := v s) (c := c)
    (b := fun j t i r μ => fderiv ℝ (fun s' => φ s' t i r μ) s (EuclideanSpace.single j 1))
    (fun j => (mem_solutions_of_mem h hs j).1) (fun j => (mem_solutions_of_mem h hs j).2) h2
    fun t i r hr μ => ?_
  · exact PiLp.ext (Fintype.linearIndependent_iff.1 (linearIndependent_of_isFrameSign h1) c h3)
  · refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun l => ?_
    exact (fderiv_evaluation h hs hr μ l c).symm.trans (hc ⟨t, i, r, μ, l⟩)

end Piece

variable [I.Boundaryless] [T2Space M] [CompactSpace M]
  {V V' : Set (EuclideanSpace ℝ (Fin k))}
  {φ φ' : EuclideanSpace ℝ (Fin k) → ℝ → FrameOneForm a.atlas}
  {v v' : EuclideanSpace ℝ (Fin k) → Fin k → FramePairPath a.atlas}
  {σ σ' : EuclideanSpace ℝ (Fin k) → ℤ}

/-- **The change of the bases** of the kernel at a common point of two pieces. -/
theorem eq_sum_of_fderiv_evaluation (h : d.IsParametrisation x y V φ v σ)
    (h' : d.IsParametrisation x y V' φ' v' σ') {s s' : EuclideanSpace ℝ (Fin k)} (hs : s ∈ V)
    (hs' : s' ∈ V') (e : φ s = φ' s')
    {L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)}
    (hL : ∀ q, fderiv ℝ (fun s => evaluation a.atlas q (φ s)) s =
      (fderiv ℝ (fun s => evaluation a.atlas q (φ' s)) s').comp L) (j : Fin k) :
    v s j = ∑ i, L (EuclideanSpace.single j 1) i • v' s' i := by
  have h1 := mem_solutions_of_mem h hs
  have h2 := mem_solutions_of_mem h' hs'
  have h3 := sum_smul_eq_zero a.isOriented d.field a.perturbation (d.rep x).spin
    (isConnection_of_mem h hs) (fun i => (a.isPositive i).1)
    (v := fun l : Option (Fin k) => l.elim (v s j) (v' s'))
    (c := fun l => l.elim 1 fun i => -L (EuclideanSpace.single j 1) i)
    (b := fun l t i r μ => l.elim
      (fderiv ℝ (fun s' => φ s' t i r μ) s (EuclideanSpace.single j 1)) fun l =>
        fderiv ℝ (fun s => φ' s t i r μ) s' (EuclideanSpace.single l 1))
    (Option.rec (h1 j).1 fun i => (h2 i).1) (Option.rec (h1 j).2 fun i => e ▸ (h2 i).2)
    (Option.rec ((h.2.2.2 s hs).2.2 j) fun i => e ▸ (h'.2.2.2 s' hs').2.2 i)
      fun t i r hr μ => ?_
  · have h4 := sum_option_elim (v s j) (fun i => L (EuclideanSpace.single j 1) i) (v' s')
    exact sub_eq_zero.1 (h4.symm.trans h3)
  · refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun l => ?_
    have h4 := congrArg (· (EuclideanSpace.single j 1)) (hL ⟨t, i, r, μ, l⟩)
    simp only [ContinuousLinearMap.comp_apply, fderiv_evaluation h hs hr,
      fderiv_evaluation h' hs' hr] at h4
    refine (congrArg l ((Finset.sum_congr rfl fun l _ => ?_).trans (sum_option_elim
      (fderiv ℝ (fun s' => φ s' t i r μ) s (EuclideanSpace.single j 1))
      (L (EuclideanSpace.single j 1)) fun l => fderiv ℝ (fun s => φ' s t i r μ) s'
        (EuclideanSpace.single l 1)))).trans ?_
    · cases l <;> rfl
    · rw [map_sub, ← h4]
      exact sub_eq_zero.2 (congrArg l (sum_single_smul j fun i' =>
        fderiv ℝ (fun s' => φ s' t i r μ) s (EuclideanSpace.single i' 1)).symm)

variable {Ω Ω' : TrajectoryForm a.atlas k} (hΩ : ∀ B ∈ d.trajectories x y k,
  ∀ v : Fin k → FramePairPath a.atlas, (∀ j, d.IsTangent x B (v j)) → Ω B v = Ω' B v)

include hΩ

/-- **The integral over a moduli space** can be computed in any family of pieces, and depends only
on the values of the form on tangent vectors. -/
theorem eq_tsum_of_isModuliIntegral {r : ℝ} (h : d.IsModuliIntegral x y Ω r)
    {V K : ℕ → Set (EuclideanSpace ℝ (Fin k))}
    {φ : ℕ → EuclideanSpace ℝ (Fin k) → ℝ → FrameOneForm a.atlas}
    {v : ℕ → EuclideanSpace ℝ (Fin k) → Fin k → FramePairPath a.atlas}
    {σ : ℕ → EuclideanSpace ℝ (Fin k) → ℤ}
    (h1 : ∀ n, d.IsParametrisation x y (V n) (φ n) (v n) (σ n) ∧ K n ⊆ V n ∧ MeasurableSet (K n))
    (h2 : ∀ B ∈ d.trajectories x y k, ∃! p : ℕ × EuclideanSpace ℝ (Fin k),
      p.2 ∈ K p.1 ∧ φ p.1 p.2 = B) :
    (∀ n, IntegrableOn (fun s => σ n s * Ω' (φ n s) (v n s)) (K n)) ∧
      (Summable fun n => ∫ s in K n, |σ n s * Ω' (φ n s) (v n s)|) ∧
        r = ∑' n, ∫ s in K n, σ n s * Ω' (φ n s) (v n s) := by
  obtain ⟨V', K', φ', v', σ', h1', h2', h3', h4', rfl⟩ := h
  have hp : IsPieces (d.trajectories x y k) V K φ :=
    ⟨fun n => (h1 n).1.1, fun n => (h1 n).2.1, fun n => (h1 n).2.2, fun n => (h1 n).1.2.1,
      fun n s hs => ((h1 n).1.2.2.2 s hs).1, h2⟩
  have hp' : IsPieces (d.trajectories x y k) V' K' φ' :=
    ⟨fun n => (h1' n).1.1, fun n => (h1' n).2.1, fun n => (h1' n).2.2, fun n => (h1' n).1.2.1,
      fun n s hs => ((h1' n).1.2.2.2 s hs).1, h2'⟩
  refine (hp.tsum_integral_eq hp' (e := evaluation a.atlas) ?_
    (fun n q s hs => ((contDiffAt_evaluation (h1 n).1 hs q).of_le (by simp)).contDiffWithinAt)
    (fun n q s hs => ((contDiffAt_evaluation (h1' n).1 hs q).of_le (by simp)).contDiffWithinAt)
    (fun n s hs c hc => eq_zero_of_fderiv_evaluation (h1' n).1 hs hc) ?_ h3' h4').imp_right
      fun h => ⟨h.1, h.2.symm⟩
  · intro B _ B' _ hBB'
    funext t i r μ
    refine sub_eq_zero.1 (SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun l => ?_)
    rw [map_sub]
    exact sub_eq_zero.2 (hBB' ⟨t, i, r, μ, l⟩)
  · intro n m s hs s' hs' e L hL
    have hsV := (h1 n).2.1 hs
    have hsV' := (h1' m).2.1 hs'
    obtain ⟨-, hf, -⟩ := (h1 n).1.2.2.2 s hsV
    obtain ⟨hB, hf', -⟩ := (h1' m).1.2.2.2 s' hsV'
    set N : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => L (EuclideanSpace.single j 1) i
    have hv : ∀ j, v n s j = ∑ i, N i j • v' m s' i :=
      eq_sum_of_fderiv_evaluation (h1 n).1 (h1' m).1 hsV hsV' e hL
    have hN : L.det = N.det := by
      refine (LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin k) ℝ).toBasis _).symm.trans
        (congrArg _ (Matrix.ext fun i j => ?_))
      simp [LinearMap.toMatrix_apply, N]
    beta_reduce
    rw [isFrameSign_eq_mul hv hf (e ▸ hf'), e, funext hv, map_sum_smul_eq_det_mul, hN,
      hΩ _ hB _ hf'.isTangent, ← sign_mul_self]
    push_cast
    ring

/-- **The integral over a moduli space** is unique. -/
theorem eq_of_isModuliIntegral {r r' : ℝ} (h : d.IsModuliIntegral x y Ω r)
    (h' : d.IsModuliIntegral x y Ω' r') : r = r' := by
  obtain ⟨V, K, φ, v, σ, h1, h2, -, -, rfl⟩ := h'
  exact (eq_tsum_of_isModuliIntegral hΩ h h1 h2).2.2

end FurtherProofs.InstantonKnot.Official
