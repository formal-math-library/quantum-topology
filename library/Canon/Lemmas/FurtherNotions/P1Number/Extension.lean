/-
Extension of p₁-structures from a neighbourhood of a closed set.
-/
import Canon.Lemmas.Manifold.P1Structure
import Canon.Lemmas.FurtherNotions.P1Number.IndependentRows
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Extension of p₁-structures

A p₁-structure on a neighbourhood of a closed subset of a compact oriented manifold of dimension
three extends from the closed set to the manifold, since the group of complex matrices of positive
real determinant has no homotopy in dimensions up to two.  The first two of the three complex
one-forms are extended by general position, the third by a partition of unity.

## Main results

* `FurtherNotions.P1.exists_p1Structure_eq`: the extension.
-/

open scoped Manifold ContDiff Topology
open Module Set Manifold Matrix
open scoped ComplexOrder

noncomputable section

namespace FurtherNotions.P1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {D : TangentData I M F} {o : Orientation I M}

/-- The left inverses give continuous vector fields. -/
theorem continuous_proj (D : TangentData I M F) (w : F) :
    Continuous fun x => (⟨x, D.proj x w⟩ : TangentBundle I M) := by
  refine continuous_iff_continuousAt.2 fun x₀ => (FiberBundle.continuousAt_totalSpace _ _).2
    ⟨continuousAt_id, ?_⟩
  exact (D.smooth_proj x₀).continuousAt.clm_apply continuousAt_const

/-- The injection is continuous on the tangent bundle. -/
theorem continuous_incl (D : TangentData I M F) :
    Continuous fun q : TangentBundle I M => D.incl q.proj q.2 := by
  refine continuous_iff_continuousAt.2 fun q₀ => ?_
  have hπ : Continuous fun q : TangentBundle I M => q.proj := FiberBundle.continuous_proj E _
  have h1 : ContinuousAt (fun q : TangentBundle I M =>
      (trivializationAt E (TangentSpace I) q₀.proj q).2) q₀ :=
    ((FiberBundle.continuousAt_totalSpace E (id : TangentBundle I M → TangentBundle I M)).1
      continuousAt_id).2
  have h2 : ContinuousAt (fun q : TangentBundle I M =>
      (D.incl q.proj).comp (tangentCoordChange I q₀.proj q.proj q.proj)) q₀ :=
    (D.smooth_incl q₀.proj).continuousAt.comp hπ.continuousAt
  refine (h2.clm_apply h1).congr ?_
  filter_upwards [hπ.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) q₀.proj)]
    with q hq
  refine congrArg (D.incl q.proj) ?_
  exact (tangentCoordChange_comp (I := I) (w := q.proj) (x := q₀.proj) (y := q.proj) (z := q.proj)
    (v := q.2) ⟨⟨mem_extChartAt_source _, hq⟩, mem_extChartAt_source _⟩).trans
      (tangentCoordChange_self (mem_extChartAt_source _))

omit [IsManifold I ∞ M] in
/-- Without a stabilising line the stabilised frame is the frame. -/
theorem stabilizedFrame_zero_snd (h : 0 + finrank ℝ E = 3) {x : M}
    (v : Fin (finrank ℝ E) → TangentSpace I x) (j : Fin 3) :
    (stabilizedFrame h v j).2 = v (Fin.cast (by omega) j) := by
  have hj : Fin.cast h.symm j = Fin.natAdd 0 (Fin.cast (by omega) j : Fin (finrank ℝ E)) :=
    Fin.ext (by simp)
  rw [stabilizedFrame, hj, Fin.append_right]

/-- **Positive frames near a point**, put into the trivial bundle. -/
theorem exists_frames (D : TangentData I M F) (o : Orientation I M) (h : 0 + finrank ℝ E = 3)
    (x₀ : M) : ∃ f : M → Fin 3 → F, ∀ᶠ x in 𝓝 x₀, ContinuousAt f x ∧
      ∃ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x), b.orientation = o.toFun x ∧
        ∀ j, D.incl x (stabilizedFrame h b j).2 = f x j := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  have hfin : ∀ x : M, FiniteDimensional ℝ (TangentSpace I x) := fun _ => this
  have : Nonempty (Fin (finrank ℝ E)) := ⟨⟨0, by omega⟩⟩
  let e : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x₀) :=
    (o.toFun x₀).someBasis (Fintype.card_fin _)
  refine ⟨fun x j => D.incl x (tangentCoordChange I x₀ x x (e (Fin.cast (by omega) j))), ?_⟩
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).1
    ((D.smooth_incl x₀).of_le (m := 1) (by simp)),
    o.locally_const x₀, extChartAt_source_mem_nhds (I := I) x₀] with x hx hA hs
  obtain ⟨A, hA, hAo⟩ := hA
  refine ⟨continuousAt_pi.2 fun j => hx.continuousAt.clm_apply continuousAt_const, e.map A.symm, ?_,
    fun j => ?_⟩
  · have he : e.orientation = o.toFun x₀ := (o.toFun x₀).someBasis_orientation (Fintype.card_fin _)
    rw [Basis.orientation_map, he, ← hAo]
    exact (_root_.Orientation.map (Fin (finrank ℝ E)) A).symm_apply_apply (o.toFun x)
  · rw [stabilizedFrame_zero_snd]
    refine congrArg (D.incl x) (A.symm_apply_eq.2 ?_)
    have := tangentCoordChange_comp (I := I) (w := x₀) (x := x) (y := x₀) (z := x)
      (v := e (Fin.cast (by omega) j)) ⟨⟨hs, mem_extChartAt_source x⟩, hs⟩
    exact ((hA _).trans (this.trans (tangentCoordChange_self hs))).symm

/-- Independent functionals have no linear relation on the tangent space. -/
theorem IsIndepAt.eq_zero {x : M} {v : (F →L[ℝ] ℂ) × (F →L[ℝ] ℂ)} (hv : IsIndepAt D x v) {s t : ℂ}
    (h : ∀ u : TangentSpace I x, s * v.1 (D.incl x u) + t * v.2 (D.incl x u) = 0) :
    s = 0 ∧ t = 0 := by
  by_contra hst
  rcases le_or_gt ‖t‖ ‖s‖ with hle | hlt
  · have hs : s ≠ 0 := fun h0 => hst ⟨h0, by simpa [h0] using hle⟩
    refine hv.1 (x, t / s) ⟨rfl, ?_⟩ (ContinuousLinearMap.ext fun w => ?_)
    · simpa using div_le_one_of_le₀ hle (norm_nonneg _)
    · refine mul_left_cancel₀ hs ?_
      rw [tangentSum_apply, mul_add, ← mul_assoc, mul_div_cancel₀ _ hs]
      exact (h (D.proj x w)).trans (mul_zero s).symm
  · have ht : t ≠ 0 := fun h0 => by simp [h0] at hlt; linarith [norm_nonneg s]
    refine hv.2 (x, s / t) ⟨rfl, ?_⟩ (ContinuousLinearMap.ext fun w => ?_)
    · simpa using div_le_one_of_le₀ hlt.le (norm_nonneg _)
    · refine mul_left_cancel₀ ht ?_
      rw [tangentSum_apply, mul_add, ← mul_assoc, mul_div_cancel₀ _ ht, add_comm]
      exact (h (D.proj x w)).trans (mul_zero t).symm

/-- Independent functionals have independent values on a basis. -/
theorem IsIndepAt.cross_ne_zero (h : 0 + finrank ℝ E = 3) {x : M}
    {v : (F →L[ℝ] ℂ) × (F →L[ℝ] ℂ)} (hv : IsIndepAt D x v)
    (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)) :
    crossProduct (fun j => v.1 (D.incl x (stabilizedFrame h b j).2))
      (fun j => v.2 (D.incl x (stabilizedFrame h b j).2)) ≠ 0 := by
  rw [crossProduct_ne_zero_iff_linearIndependent, LinearIndependent.pair_iff]
  refine fun s t hst => hv.eq_zero fun u => ?_
  let f : TangentSpace I x →ₗ[ℝ] ℂ := (s • (v.1 : F →ₗ[ℝ] ℂ) + t • (v.2 : F →ₗ[ℝ] ℂ)) ∘ₗ
    (D.incl x : E →ₗ[ℝ] F)
  have hf : f = 0 := b.ext fun j => by
    have := congrFun hst (Fin.cast (by omega) j)
    simp only [stabilizedFrame_zero_snd] at this
    exact this
  exact LinearMap.congr_fun hf u

/-- Functionals with independent values on three vectors are independent. -/
theorem isIndepAt_of_cross_ne_zero {x : M} {v : (F →L[ℝ] ℂ) × (F →L[ℝ] ℂ)}
    {w : Fin 3 → TangentSpace I x}
    (h : crossProduct (fun j => v.1 (D.incl x (w j))) (fun j => v.2 (D.incl x (w j))) ≠ 0) :
    IsIndepAt D x v := by
  rw [crossProduct_ne_zero_iff_linearIndependent, LinearIndependent.pair_iff] at h
  have hP : ∀ j, D.projector x (D.incl x (w j)) = D.incl x (w j) := fun j =>
    congrArg (D.incl x) (D.proj_incl x (w j))
  constructor
  · rintro ⟨y, c⟩ ⟨hy, -⟩ h0
    obtain rfl : y = x := hy
    refine one_ne_zero (h 1 c (funext fun j => ?_)).1
    have := DFunLike.congr_fun h0 (D.incl y (w j))
    rw [tangentSum_apply, hP] at this
    simpa using this
  · rintro ⟨y, c⟩ ⟨hy, -⟩ h0
    obtain rfl : y = x := hy
    refine one_ne_zero (h c 1 (funext fun j => ?_)).2
    have := DFunLike.congr_fun h0 (D.incl y (w j))
    rw [tangentSum_apply, hP, add_comm] at this
    simpa using this

/-- The linear map to `ℂ³` made of three functionals. -/
def tripleMap (D : TangentData I M F) (x : M) (v : (F →L[ℝ] ℂ) × (F →L[ℝ] ℂ)) (γ : F →L[ℝ] ℂ) :
    (Fin 0 → ℝ) × TangentSpace I x →ₗ[ℝ] Fin 3 → ℂ :=
  (LinearMap.pi fun i => (![v.1, v.2, γ] i : F →ₗ[ℝ] ℂ)) ∘ₗ (D.incl x : E →ₗ[ℝ] F) ∘ₗ
    LinearMap.snd ℝ (Fin 0 → ℝ) (TangentSpace I x)

/-- The determinant of three functionals on a frame. -/
theorem det_tripleMap (h : 0 + finrank ℝ E = 3) {x : M} (v : (F →L[ℝ] ℂ) × (F →L[ℝ] ℂ))
    (γ : F →L[ℝ] ℂ) (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)) :
    (Matrix.of fun i j => tripleMap D x v γ (stabilizedFrame h b j) i).det =
      (fun j => γ (D.incl x (stabilizedFrame h b j).2)) ⬝ᵥ
        crossProduct (fun j => v.1 (D.incl x (stabilizedFrame h b j).2))
          (fun j => v.2 (D.incl x (stabilizedFrame h b j).2)) := by
  rw [triple_product_permutation, triple_product_eq_det]
  refine congrArg Matrix.det ?_
  ext i j
  fin_cases i <;> rfl

omit [IsManifold I ∞ M] in
/-- Three functionals of positive determinant on one positive frame have positive determinant on
all. -/
theorem exists_pos_det (h : 0 + finrank ℝ E = 3) {x : M}
    {L : (Fin 0 → ℝ) × TangentSpace I x →ₗ[ℝ] Fin 3 → ℂ}
    {b b' : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)} (hb : b.orientation = b'.orientation)
    (hr : ∃ r : ℝ, 0 < r ∧ (Matrix.of fun i j => L (stabilizedFrame h b j) i).det = (r : ℂ)) :
    ∃ r : ℝ, 0 < r ∧ (Matrix.of fun i j => L (stabilizedFrame h b' j) i).det = (r : ℂ) := by
  obtain ⟨r, hr, hd⟩ := hr
  refine ⟨b.det b' * r, mul_pos ((b.orientation_eq_iff_det_pos b').1 hb) hr, ?_⟩
  rw [det_stabilizedFrame h L b b', hd, Complex.ofReal_mul]

variable [FiniteDimensional ℝ F]

/-- A row of a linear map on a tangent space, extended by the left inverse. -/
def rowOf (D : TangentData I M F) {x : M} (L : TangentSpace I x →ₗ[ℝ] Fin 3 → ℂ) (i : Fin 3) :
    F →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (LinearMap.proj i ∘ₗ L ∘ₗ (D.proj x : F →ₗ[ℝ] E))

theorem rowOf_incl {x : M} (L : TangentSpace I x →ₗ[ℝ] Fin 3 → ℂ) (i : Fin 3)
    (u : TangentSpace I x) : rowOf D L i (D.incl x u) = L u i :=
  congrArg (fun w => L w i) (D.proj_incl x u)

variable {U C : Set M} {φ : ∀ x : M, TangentSpace I x →ₗ[ℝ] Fin 3 → ℂ}

theorem continuousOn_rowOf
    (hφ : ContinuousOn (fun q : TangentBundle I M => φ q.proj q.2) (Bundle.TotalSpace.proj ⁻¹' U))
    (i : Fin 3) : ContinuousOn (fun x => rowOf D (φ x) i) U := by
  refine continuousOn_clm_apply.2 fun w => ?_
  exact (continuous_apply i).comp_continuousOn
    (hφ.comp (continuous_proj D w).continuousOn fun x hx => hx)

/-- **Extension of p₁-structures** from a neighbourhood `U` of a closed set `C`. -/
theorem exists_p1Structure_eq [CompactSpace M] [T2Space M] (o : Orientation I M)
    [FiniteDimensional ℝ E] (h : 0 + finrank ℝ E = 3) (hU : IsOpen U) (hC : IsClosed C)
    (hCU : C ⊆ U)
    (hφ : ContinuousOn (fun q : TangentBundle I M => φ q.proj q.2) (Bundle.TotalSpace.proj ⁻¹' U))
    (hdet : ∀ x ∈ U, ∀ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x),
      b.orientation = o.toFun x →
        ∃ r : ℝ, 0 < r ∧ (Matrix.of fun i j => φ x (stabilizedFrame h b j).2 i).det = (r : ℂ)) :
    ∃ ψ : P1Lift o 0, ∀ x ∈ C, ∀ u, ψ.toFun x u = φ x u.2 := by
  obtain ⟨n, ⟨D⟩⟩ := nonempty_tangentData I M
  have hbasis : ∀ x, ∃ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x),
      b.orientation = o.toFun x := fun x => by
    obtain ⟨f, hf⟩ := exists_frames D o h x
    obtain ⟨-, b, hb, -⟩ := hf.self_of_nhds
    exact ⟨b, hb⟩
  have hU3 : ∀ x (u : (Fin 0 → ℝ) × TangentSpace I x),
      tripleMap D x (rowOf D (φ x) 0, rowOf D (φ x) 1) (rowOf D (φ x) 2) u = φ x u.2 := by
    intro x u
    ext i
    fin_cases i <;> exact rowOf_incl _ _ _
  have hi : ∀ x ∈ U, IsIndepAt D x (rowOf D (φ x) 0, rowOf D (φ x) 1) := by
    intro x hx
    obtain ⟨b, hb⟩ := hbasis x
    obtain ⟨r, hr, hrb⟩ := hdet x hx b hb
    refine isIndepAt_of_cross_ne_zero (w := fun j => (stabilizedFrame h b j).2) fun h0 => ?_
    have := det_tripleMap h (D := D) (rowOf D (φ x) 0, rowOf D (φ x) 1) (rowOf D (φ x) 2) b
    simp only [hU3] at this
    rw [hrb, h0, dotProduct_zero] at this
    exact hr.ne' (Complex.ofReal_eq_zero.1 this)
  obtain ⟨B, hB, hBi, hBA⟩ := exists_isIndepAt_eq (D := D) (by omega) hU hC hCU
    ((continuousOn_rowOf hφ 0).prodMk (continuousOn_rowOf hφ 1)) hi
  let t : M → Set (ℝ × (Fin n → E) →L[ℝ] ℂ) := fun x => {γ |
    (∀ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x), b.orientation = o.toFun x →
      ∃ r : ℝ, 0 < r ∧
        (Matrix.of fun i j => tripleMap D x (B x) γ (stabilizedFrame h b j) i).det = r) ∧
    (x ∈ C → ∀ u, γ (D.incl x u) = φ x u 2)}
  have ht : ∀ x, Convex ℝ (t x) := by
    intro x γ hγ γ' hγ' a a' ha ha' haa
    refine ⟨fun b hb => ?_, fun hx u => ?_⟩
    · obtain ⟨r, hr, hrb⟩ := hγ.1 b hb
      obtain ⟨r', hr', hrb'⟩ := hγ'.1 b hb
      refine ⟨a • r + a' • r', convex_Ioi (𝕜 := ℝ) (0 : ℝ) hr hr' ha ha' haa, ?_⟩
      rw [det_tripleMap] at hrb hrb' ⊢
      refine (add_dotProduct _ _ _).trans ?_
      rw [Complex.ofReal_add]
      exact congrArg₂ (· + ·)
        ((smul_dotProduct a _ _).trans ((congrArg (a • ·) hrb).trans (by simp)))
        ((smul_dotProduct a' _ _).trans ((congrArg (a' • ·) hrb').trans (by simp)))
    · have h1 : a • γ (D.incl x u) + a' • γ' (D.incl x u) = φ x u 2 := by
        rw [hγ.2 hx, hγ'.2 hx, ← add_smul, haa, one_smul]
      exact h1
  have hloc : ∀ x, ∃ V ∈ 𝓝 x, ∃ g : M → ℝ × (Fin n → E) →L[ℝ] ℂ, ContinuousOn g V ∧
      ∀ y ∈ V, g y ∈ t y := by
    intro x
    by_cases hx : x ∈ C
    · refine ⟨_, Filter.inter_mem (hBA.filter_mono (nhds_le_nhdsSet hx)) (hU.mem_nhds (hCU hx)),
        fun y => rowOf D (φ y) 2, (continuousOn_rowOf hφ 2).mono inter_subset_right, ?_⟩
      rintro y ⟨hy, hyU⟩
      refine ⟨fun b hb => ?_, fun _ u => rowOf_incl _ _ _⟩
      obtain ⟨r, hr, hrb⟩ := hdet y hyU b hb
      refine ⟨r, hr, ?_⟩
      rw [show B y = _ from hy]
      simp only [hU3]
      exact hrb
    · obtain ⟨f, hf⟩ := exists_frames D o h x
      obtain ⟨hfx, b₀, hb₀, hbf⟩ := hf.self_of_nhds
      let w : Fin 3 → ℂ := crossProduct (fun j => (B x).1 (D.incl x (stabilizedFrame h b₀ j).2))
        fun j => (B x).2 (D.incl x (stabilizedFrame h b₀ j).2)
      let q : TangentSpace I x →ₗ[ℝ] ℂ := b₀.constr ℝ fun i => star (w (Fin.cast (by omega) i))
      let q' : E →ₗ[ℝ] ℂ := q
      let γ₀ : ℝ × (Fin n → E) →L[ℝ] ℂ := (LinearMap.toContinuousLinearMap q').comp (D.proj x)
      have hγ₀ : (fun j => γ₀ (D.incl x (stabilizedFrame h b₀ j).2)) = star w := by
        ext j
        rw [stabilizedFrame_zero_snd]
        exact (congrArg q (D.proj_incl x _)).trans (b₀.constr_basis ℝ _ (Fin.cast (by omega) j))
      let d : M → ℂ := fun y => (Matrix.of fun i j => (![(B y).1, (B y).2, γ₀] i) (f y j)).det
      have hd : ∀ y, ContinuousAt f y → ContinuousAt d y := by
        intro y hy
        let Φ : (Fin 3 → ℝ × (Fin n → E)) ×
          ((ℝ × (Fin n → E) →L[ℝ] ℂ) × (ℝ × (Fin n → E) →L[ℝ] ℂ)) → ℂ := fun p =>
            (Matrix.of fun i j => (![p.2.1, p.2.2, γ₀] i) (p.1 j)).det
        have hΦ : Continuous Φ := by
          refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
          fin_cases i
          · exact (continuous_fst.comp continuous_snd).clm_apply
              ((continuous_apply j).comp continuous_fst)
          · exact (continuous_snd.comp continuous_snd).clm_apply
              ((continuous_apply j).comp continuous_fst)
          · exact γ₀.continuous.comp ((continuous_apply j).comp continuous_fst)
        exact hΦ.continuousAt.comp (f := fun y => (f y, B y)) (hy.prodMk hB.continuousAt)
      have hdb : ∀ y, ∀ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I y),
          (∀ j, D.incl y (stabilizedFrame h b j).2 = f y j) →
          (fun j => γ₀ (D.incl y (stabilizedFrame h b j).2)) ⬝ᵥ
            crossProduct (fun j => (B y).1 (D.incl y (stabilizedFrame h b j).2))
              (fun j => (B y).2 (D.incl y (stabilizedFrame h b j).2)) = d y := by
        intro y b hb
        rw [← det_tripleMap]
        refine congrArg Matrix.det ?_
        ext i j
        exact congrArg (![(B y).1, (B y).2, γ₀] i) (hb j)
      have hdx : d x ≠ 0 := by
        rw [← hdb x b₀ hbf, hγ₀]
        exact fun h0 => (hBi x).cross_ne_zero h b₀ (dotProduct_star_self_eq_zero.1 h0)
      refine ⟨_, Filter.inter_mem (hf.and ((hd x hfx).eventually_ne hdx))
        (hC.isOpen_compl.mem_nhds hx),
        fun y => star (d y) • γ₀, fun y hy => ?_, ?_⟩
      · exact (((hd y hy.1.1.1).star).smul continuousAt_const).continuousWithinAt
      · rintro y ⟨⟨⟨-, b, hb, hbf⟩, hdy⟩, hyC⟩
        refine ⟨fun b' hb' => exists_pos_det h (hb.trans hb'.symm) ⟨‖d y‖ ^ 2, by positivity, ?_⟩,
          fun h => (hyC h).elim⟩
        rw [det_tripleMap]
        refine (smul_dotProduct (star (d y)) _ _).trans ((congrArg (star (d y) • ·)
          (hdb y b hbf)).trans ?_)
        rw [Complex.ofReal_pow]
        exact Complex.conj_mul' _
  obtain ⟨γ, hγ⟩ := exists_continuous_forall_mem_convex_of_local ht hloc
  refine ⟨⟨fun x => tripleMap D x (B x) (γ x), ?_, h, fun x b => ?_⟩, fun x hx u => ?_⟩
  · have hπ : Continuous fun q : (Fin 0 → ℝ) × TangentBundle I M => q.2.proj :=
      (FiberBundle.continuous_proj E _).comp continuous_snd
    have hincl : Continuous fun q : (Fin 0 → ℝ) × TangentBundle I M => D.incl q.2.proj q.2.2 :=
      (continuous_incl D).comp continuous_snd
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact ((continuous_fst.comp hB).comp hπ).clm_apply hincl
    · exact ((continuous_snd.comp hB).comp hπ).clm_apply hincl
    · exact (γ.continuous.comp hπ).clm_apply hincl
  · obtain ⟨b₀, hb₀⟩ := hbasis x
    obtain ⟨r, hr, hrb⟩ := (hγ x).1 b₀ hb₀
    exact P1Lift.det_sign_of_basis h _ b₀ hr.ne' (iff_of_true hr hb₀) hrb b
  · have hBx : B x = _ := (hBA.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds
    ext i
    fin_cases i
    · exact (congrArg (fun v => v.1 (D.incl x u.2)) hBx).trans (rowOf_incl _ _ _)
    · exact (congrArg (fun v => v.2 (D.incl x u.2)) hBx).trans (rowOf_incl _ _ _)
    · exact (hγ x).2 hx u.2

end FurtherNotions.P1
