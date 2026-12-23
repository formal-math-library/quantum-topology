/-
Oriented frames of integral homology three-spheres exist.
-/
import Canon.InstantonFloer.Closed.Connection
import Canon.Lemmas.FloerAnalysis.EN.RiemannianMetric
import Canon.Lemmas.GaugeAnalysis.HomologySphereFrame.FrameSystem
import Canon.Lemmas.GaugeAnalysis.HomologySphereFrame.GenericSection
import Canon.Lemmas.GaugeAnalysis.HomologySphereFrame.Proofs.ModTwoCohomology
import Canon.Lemmas.Manifold.SpincFour.Existence.SmallTuples
import Canon.Lemmas.Manifold.StandardFraming.Smoothing
import Mathlib.Algebra.Field.ZMod

/-!
# Frames of integral homology spheres

On an integral homology three-sphere the signs of the quaternion lifts of the frame changes form
a coboundary, so the lifts can be corrected to a cocycle.  A nowhere zero section `s` of that
cocycle gives the coframe `v ↦ s̄ v s` in the coordinates of the local frames, and so an oriented
frame.

* `GaugeAnalysis.HomologySphereFrame.exists_coframe`: the coframe.
* `GaugeAnalysis.HomologySphereFrame.nonempty_orientedFrame`: the frame.
-/

open Bundle Function Matrix Module Set Quaternion SeibergWitten
open scoped Manifold ContDiff Topology Quaternion

noncomputable section

namespace GaugeAnalysis.HomologySphereFrame

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- Conjugation keeps the imaginary quaternions. -/
theorem star_mul_imQ_mul_re (s : ℍ[ℝ]) (v : Fin 3 → ℝ) : (star s * imQ v * s).re = 0 := by
  rw [Quaternion.re_mul, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul]
  simp [imQ]
  ring

/-- Multiplying a unit quaternion by a sign does not change the conjugation by it. -/
theorem star_mul_mul_smul {c : ℝ} (hc : c * c = 1) {P q q' s : ℍ[ℝ]} (hP : ‖P‖ = 1)
    (h : q * P = P * q') : star (c • P * s) * q * (c • P * s) = star s * q' * s := by
  have hPP : star P * P = 1 := by
    simp [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hP]
  calc star (c • P * s) * q * (c • P * s) = (c * c) • (star s * (star P * (q * P)) * s) := by
        simp only [Quaternion.star_smul, star_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
          mul_assoc]
    _ = star s * q' * s := by
        rw [hc, one_smul, h, ← mul_assoc (star P), hPP, one_mul]

/-- **An integral homology sphere has a continuous coframe.** -/
theorem exists_coframe (o : Manifold.Orientation (𝓡 3) M)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) :
    ∃ A : (x : M) → TangentSpace (𝓡 3) x →ₗ[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ x, Bijective (A x)) ∧ Continuous fun v : TangentBundle (𝓡 3) M => A v.proj v.2 := by
  classical
  obtain ⟨-, _, _, -, _, -⟩ := id hM
  obtain ⟨R⟩ := CechDeRham.Retract.nonempty (n := 3) (M := M)
  obtain ⟨g⟩ := FloerAnalysis.exists_riemannianMetric (E := EuclideanSpace ℝ (Fin 3)) (M := M)
  obtain ⟨δ, U, e, P, sgn, hδ, he, hU, hP, hmul, hsgn⟩ := exists_frameSystem g o R
  obtain ⟨c, hc, hcs⟩ :=
    R.exists_cocycle_eq_toSingular hδ (fun w : Fin 3 → M => sgn (w 0) (w 1) (w 2)) hsgn
  obtain ⟨ψ, hψ⟩ := exists_coboundary_eq_modTwo o hM hc
  obtain ⟨ε, hε, hεR, hsmall⟩ := R.exists_isSmallSimplex_straight hδ
  let b : M → M → ZMod 2 := fun p q => R.pull ψ ![p, q]
  have hsign : ∀ v : Fin 3 → M, R.Near ε v →
      sgn (v 0) (v 1) (v 2) = b (v 1) (v 2) + b (v 0) (v 2) + b (v 0) (v 1) := by
    intro v hv
    have h := R.coboundary_pull ψ (hv.mono hεR)
    have hpull : R.pull c v = sgn (v 0) (v 1) (v 2) :=
      (hcs _ (hsmall 2 v hv)).trans (CechDeRham.Retract.pull_toSingular R
        (fun w : Fin 3 → M => sgn (w 0) (w 1) (w 2)) (hv.mono hεR))
    rw [hψ, hpull] at h
    rw [← h]
    have h0 : (0 : Fin 3).removeNth v = ![v 1, v 2] := by
      funext i; fin_cases i <;> rfl
    have h1 : (1 : Fin 3).removeNth v = ![v 0, v 2] := by
      funext i; fin_cases i <;> rfl
    have h2 : (2 : Fin 3).removeNth v = ![v 0, v 1] := by
      funext i; fin_cases i <;> rfl
    simp [CechDeRham.coboundary, Fin.sum_univ_three, h0, h1, h2, b, ZMod.neg_eq_self_mod_two]
  have hr : 0 < min ε δ / 2 := half_pos (lt_min hε hδ)
  obtain ⟨ι, _, p, ρ, hρ, hρp⟩ := R.exists_isPartition hr
  let O : ι → Set M := fun i => {x | dist (R.emb x) (R.emb (p i)) < min ε δ / 2}
  have hOo : ∀ i, IsOpen (O i) := fun i =>
    isOpen_lt (R.smooth_emb.continuous.dist continuous_const) continuous_const
  have hlt : ∀ {i x}, x ∈ O i → dist (R.emb (p i)) (R.emb x) < δ := fun {i x} hx => by
    rw [dist_comm]
    linarith [show dist (R.emb x) (R.emb (p i)) < min ε δ / 2 from hx, min_le_right ε δ,
      lt_min hε hδ]
  have hself : ∀ x : M, dist (R.emb x) (R.emb x) < δ := fun x => by rwa [dist_self]
  have hOU : ∀ i, O i ⊆ U (p i) := fun i x hx => hU x (p i) (hlt hx) x (hself x)
  let Q : ι → ι → M → ℍ[ℝ] := fun i j x => (-1 : ℝ) ^ (b (p i) (p j)).val • P (p i) (p j) x
  have hQ := fun i j x (hx : x ∈ O i ∩ O j) => hP x (p i) (p j) x (hlt hx.1) (hlt hx.2) (hself x)
  have hsq : ∀ u : ZMod 2, (-1 : ℝ) ^ u.val * (-1) ^ u.val = 1 := fun u => by
    simp [← mul_pow]
  obtain ⟨s, hs, hs0, hsQ⟩ := exists_nonvanishing_section (ρ := ρ) (O := O) (P := Q) hρ.smooth
    hρ.sum_eq hOo (fun i x hx => hρp i x hx)
    (fun i j x hx => by
      have hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun _ : M => (-1 : ℝ) ^ (b (p i) (p j)).val :=
        contMDiff_const
      exact (hk x).contMDiffWithinAt.smul (hQ i j x hx).2.1.contMDiffWithinAt)
    (fun i j x hx h0 => by
      have h1 := (hQ i j x hx).1
      simp [Q] at h0
      simp [h0] at h1)
    fun i j k x hx => by
      have hv : R.Near ε ![p i, p j, p k] := fun a a' => by
        have hd : ∀ a : Fin 3, dist (R.emb x) (R.emb (![p i, p j, p k] a)) < min ε δ / 2 := fun a =>
          by fin_cases a <;> first | exact hx.1.1 | exact hx.1.2 | exact hx.2
        linarith [dist_triangle_left (R.emb (![p i, p j, p k] a)) (R.emb (![p i, p j, p k] a'))
          (R.emb x), hd a, hd a', min_le_left ε δ]
      have hsg := hsign _ hv
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] at hsg
      simp only [Q, smul_mul_assoc, mul_smul_comm, smul_smul,
        hmul x (p i) (p j) (p k) x (hlt hx.1.1) (hlt hx.1.2) (hlt hx.2) (hself x), sign_add, hsg]
      congr 3
      generalize b (p i) (p j) = u, b (p j) (p k) = w, b (p i) (p k) = z
      revert u w z
      decide
  -- the coframe on each member
  let T : ι → (x : M) → TangentSpace (𝓡 3) x →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := fun i x =>
    { toFun := fun v => WithLp.toLp 2 (imVec (star (s i x) * imQ (coord g (e (p i)) x v) * s i x))
      map_add' := fun v w => by
        have h : coord g (e (p i)) x (v + w) = coord g (e (p i)) x v + coord g (e (p i)) x w :=
          funext fun k => map_add _ _ _
        rw [h, imQ_add, mul_add, add_mul]
        ext k
        fin_cases k <;> simp [imVec]
      map_smul' := fun a v => by
        have h : coord g (e (p i)) x (a • v) = a • coord g (e (p i)) x v :=
          funext fun k => map_smul _ _ _
        rw [h, imQ_smul, mul_smul_comm, smul_mul_assoc]
        ext k
        fin_cases k <;> simp [imVec] }
  have hT : ∀ i j x, x ∈ O i ∩ O j → T i x = T j x := fun i j x hx => LinearMap.ext fun v => by
    refine congrArg (WithLp.toLp 2) (congrArg imVec ?_)
    rw [hsQ i j x hx]
    exact star_mul_mul_smul (hsq _) (hQ i j x hx).1 ((hQ i j x hx).2.2 v)
  have hinj : ∀ i x, x ∈ O i → Injective (T i x) := fun i x hx => by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h0 : star (s i x) * imQ (coord g (e (p i)) x v) * s i x = 0 :=
      ext_re_imVec (star_mul_imQ_mul_re _ _)
        ((congrArg WithLp.ofLp hv : imVec _ = 0).trans (by ext k; fin_cases k <;> rfl))
    have h1 : imQ (coord g (e (p i)) x v) = 0 := by
      simpa [hs0 i x hx] using h0
    have h2 : coord g (e (p i)) x v = 0 := by
      rw [← imVec_imQ (coord g (e (p i)) x v), h1]
      ext k
      fin_cases k <;> rfl
    obtain ⟨B, hB, hBo, -⟩ := (he (p i)).basis x (hOU i hx)
    exact B.forall_coord_eq_zero_iff.1 fun k => by
      rw [Basis.coord_apply, ← inner_eq_repr hBo, hB]
      exact congrFun h2 k
  have hcover : ∀ x, ∃ i, x ∈ O i := fun x => by
    by_contra hx
    have h0 : ∀ i, ρ i x = 0 := fun i => image_eq_zero_of_notMem_tsupport fun h =>
      hx ⟨i, hρp i x h⟩
    simpa [h0] using hρ.sum_eq x
  choose idx hidx using hcover
  have hcont : ∀ i, ContinuousOn (fun v : TangentBundle (𝓡 3) M => T i v.proj v.2)
      (TotalSpace.proj ⁻¹' O i) := fun i => by
    have hs' : ContinuousOn (fun v : TangentBundle (𝓡 3) M => s i v.proj)
        (TotalSpace.proj ⁻¹' O i) :=
      (hs i).comp (FiberBundle.continuous_proj _ _).continuousOn fun v hv => hv
    have hi : Continuous imVec := continuous_pi fun k => by
      fin_cases k
      exacts [Quaternion.continuous_imI, Quaternion.continuous_imJ, Quaternion.continuous_imK]
    have hq : Continuous imQ :=
      LinearMap.continuous_of_finiteDimensional
        ({ toFun := imQ, map_add' := imQ_add, map_smul' := imQ_smul } : (Fin 3 → ℝ) →ₗ[ℝ] ℍ[ℝ])
    exact ((PiLp.continuous_toLp 2 _).comp hi).comp_continuousOn ((hs'.star.mul
      (hq.comp_continuousOn
        (((he _).continuousOn_coord).mono fun v hv => hOU _ hv))).mul hs')
  clear_value T
  refine ⟨fun x => T (idx x) x, fun x => ?_, continuous_iff_continuousAt.2 fun v₀ => ?_⟩
  · have hd : finrank ℝ (TangentSpace (𝓡 3) x) = finrank ℝ (EuclideanSpace ℝ (Fin 3)) := rfl
    have : FiniteDimensional ℝ (TangentSpace (𝓡 3) x) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
    exact ⟨hinj _ x (hidx x),
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 (hinj _ x (hidx x))⟩
  · have hmem : TotalSpace.proj ⁻¹' O (idx v₀.proj) ∈ 𝓝 v₀ :=
      ((hOo _).preimage (FiberBundle.continuous_proj _ _)).mem_nhds (hidx v₀.proj)
    exact ((hcont (idx v₀.proj)).continuousAt hmem).congr (Filter.eventuallyEq_of_mem hmem
      fun v hv => LinearMap.congr_fun (hT _ _ v.proj ⟨hv, hidx v.proj⟩) v.2)

/-- **An integral homology sphere has an oriented frame.** -/
theorem nonempty_orientedFrame (o : Manifold.Orientation (𝓡 3) M)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) :
    Nonempty (InstantonFloer.Closed.OrientedFrame o) := by
  obtain ⟨A, hA, hc⟩ := exists_coframe o hM
  obtain ⟨-, _, _, -, _, -⟩ := hM
  obtain ⟨σ, hσ, hσo⟩ := Manifold.exists_smooth_positive_frame o A hA hc
  let b : ∀ x : M, Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x) := fun x =>
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (σ x)
  have hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (fun i x => b x i) univ :=
    ⟨fun {x} _ => (b x).linearIndependent, fun {x} _ => (b x).span_eq.ge,
      fun i => by simpa [b] using (hσ (EuclideanSpace.basisFun (Fin 3) ℝ i)).contMDiffOn⟩
  refine ⟨⟨_, hframe, fun x => ?_⟩⟩
  rw [show hframe.toBasisAt (mem_univ x) = b x from Module.Basis.eq_of_apply_eq fun i =>
    IsLocalFrameOn.toBasisAt_coe hframe (mem_univ x) i, ← hσo x]
  show _ = _root_.Orientation.map _ (σ x) (_root_.Orientation.reindex ℝ _ _ _)
  rw [← Basis.orientation_reindex, ← Basis.orientation_map]
  refine congrArg Basis.orientation ?_
  ext i
  simp [b]

end GaugeAnalysis.HomologySphereFrame

end
