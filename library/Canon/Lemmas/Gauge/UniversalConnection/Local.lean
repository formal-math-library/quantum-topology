/-
Local frames that pull the canonical connection of a Stiefel manifold back to a connection.
-/
import Canon.Lemmas.Gauge.ConnectionPullback
import Canon.Lemmas.Gauge.UniversalConnection.Primitive
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Local classifying frames of a connection

Let `ρ` be a smooth unitary representation of a Lie group `G` and `A` a connection on a smooth
principal `G`-bundle `Q`. Near every point of the base there are finitely many smooth equivariant
maps `f : Q → Mat` with `Σ f⋆ f = 1` and `Σ f⋆ df = dρ ∘ A`: the isometric primitives of the
connection form of a section, moved by the group coordinate of a trivialisation.

## Main results

* `UniversalConnection.star_mfderiv_rep`: the differential of `ρ` at `1` is skew-Hermitian.
* `UniversalConnection.mfderiv_rep_connection`: `dρ ∘ A` on the velocity of `r · h`.
* `UniversalConnection.exists_local_frames`: the frames, given by their rows.
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff ComplexConjugate Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace UniversalConnection

variable {k : Type*} [Fintype k] [DecidableEq k]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {ρ : G →* Matrix k k ℂ}

/-- A matrix-valued map with smooth entries is smooth. -/
theorem contMDiffOn_matrix {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
    [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M]
    [ChartedSpace HM M] {s : Set M} {f : M → Matrix k k ℂ}
    (hf : ∀ b c, ContMDiffOn J 𝓘(ℝ, ℂ) ∞ (fun x => f x b c) s) :
    ContMDiffOn J 𝓘(ℝ, Matrix k k ℂ) ∞ f s :=
  (LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ (m := k) (n := k)
    (α := ℂ)).toLinearMap).contMDiff.comp_contMDiffOn
      (contMDiffOn_pi_space.2 fun b => contMDiffOn_pi_space.2 fun c => hf b c)

omit [LieGroup I ∞ G] in
/-- A representation with smooth entries is smooth as a map into the matrices. -/
theorem contMDiff_rep (hρ : ∀ b c, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun g => ρ g b c) :
    ContMDiff I 𝓘(ℝ, Matrix k k ℂ) ∞ ρ :=
  contMDiffOn_univ.1 (contMDiffOn_matrix fun b c => (hρ b c).contMDiffOn)

omit [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G] in
/-- A unitary representation sends inverses to adjoints. -/
theorem rep_inv (hρu : ∀ g, star (ρ g) * ρ g = 1) (g : G) : ρ g⁻¹ = star (ρ g) := by
  have h : ρ g⁻¹ * ρ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have h' : ρ g * ρ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  exact (left_inv_eq_right_inv (hρu g) h').symm

omit [LieGroup I ∞ G] in
/-- The differential at `1` of a unitary representation is skew-Hermitian. -/
theorem star_mfderiv_rep (hρ : ContMDiff I 𝓘(ℝ, Matrix k k ℂ) ∞ ρ)
    (hρu : ∀ g, star (ρ g) * ρ g = 1) (ξ : E) :
    star (@id (Matrix k k ℂ) (mfderiv I 𝓘(ℝ, Matrix k k ℂ) ρ 1 ξ)) =
      -@id (Matrix k k ℂ) (mfderiv I 𝓘(ℝ, Matrix k k ℂ) ρ 1 ξ) := by
  have hd := (hρ.mdifferentiableAt (x := (1 : G)) (by simp)).hasMFDerivAt
  let S : Matrix k k ℂ →L[ℝ] Matrix k k ℂ :=
    ((starL' ℝ : Matrix k k ℂ ≃L[ℝ] Matrix k k ℂ) : Matrix k k ℂ →L[ℝ] Matrix k k ℂ)
  have hs := HasMFDerivAt.comp (1 : G) (S.hasMFDerivAt (x := ρ 1)) hd
  have hp := hs.mul' hd
  have he : (⇑S ∘ ⇑ρ) * ⇑ρ = fun _ => 1 := funext hρu
  rw [he] at hp
  have := DFunLike.congr_fun (hasMFDerivAt_unique hp (hasMFDerivAt_const 1 1)) ξ
  have e : star (ρ 1) * @id (Matrix k k ℂ) (mfderiv I 𝓘(ℝ, Matrix k k ℂ) ρ 1 ξ) +
      star (@id (Matrix k k ℂ) (mfderiv I 𝓘(ℝ, Matrix k k ℂ) ρ 1 ξ)) * ρ 1 = 0 := this
  rw [map_one, star_one, one_mul, mul_one, add_comm] at e
  exact eq_neg_iff_add_eq_zero.2 e

/-- The differential of a unitary representation in terms of the one at `1`. -/
theorem mfderiv_rep_left (hρ : ContMDiff I 𝓘(ℝ, Matrix k k ℂ) ∞ ρ)
    (hρu : ∀ g, star (ρ g) * ρ g = 1) (g : G) (w : E) :
    @id (Matrix k k ℂ) (mfderiv I 𝓘(ℝ, Matrix k k ℂ) ρ 1 (mfderiv I I (fun z => g⁻¹ * z) g w : E)) =
      star (ρ g) * @id (Matrix k k ℂ) (mfderiv I 𝓘(ℝ, Matrix k k ℂ) ρ g w) := by
  have hd : ∀ x, MDifferentiableAt I 𝓘(ℝ, Matrix k k ℂ) ρ x :=
    fun x => hρ.mdifferentiableAt (by simp)
  have e1 := mfderiv_comp_apply_of_eq (g := ⇑ρ) (f := fun z : G => g⁻¹ * z) g (hd 1)
    ((contMDiff_mul_left (I := I) (n := ∞)).mdifferentiableAt (by simp)) (inv_mul_cancel g) w
  have e2 : (⇑ρ ∘ fun z : G => g⁻¹ * z) =
      ⇑(ContinuousLinearMap.mul ℝ (Matrix k k ℂ) (star (ρ g))) ∘ ⇑ρ :=
    funext fun z => (map_mul ρ _ _).trans (congrArg (· * ρ z) (rep_inv hρu g))
  have e3 := mfderiv_comp_apply_of_eq
    (g := ⇑(ContinuousLinearMap.mul ℝ (Matrix k k ℂ) (star (ρ g)))) (f := ⇑ρ) g
    (ContinuousLinearMap.mdifferentiableAt _) (hd g) rfl w
  rw [e2, e3, ContinuousLinearMap.mfderiv_eq] at e1
  exact e1.symm

/-- The differential of a unitary representation intertwines `Ad` with conjugation. -/
theorem mfderiv_rep_adjoint (hρ : ContMDiff I 𝓘(ℝ, Matrix k k ℂ) ∞ ρ)
    (hρu : ∀ g, star (ρ g) * ρ g = 1) (g : G) (ξ : E) :
    @id (Matrix k k ℂ) (mfderiv I 𝓘(ℝ, Matrix k k ℂ) ρ 1 (LieGroup.adjoint I G g⁻¹ ξ : E)) =
      star (ρ g) * @id (Matrix k k ℂ) (mfderiv I 𝓘(ℝ, Matrix k k ℂ) ρ 1 ξ) * ρ g := by
  have hd : ∀ x, MDifferentiableAt I 𝓘(ℝ, Matrix k k ℂ) ρ x :=
    fun x => hρ.mdifferentiableAt (by simp)
  have hc : ContMDiff I I ∞ fun h : G => g⁻¹ * h * g⁻¹⁻¹ :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have e1 := mfderiv_comp_apply_of_eq (g := ⇑ρ) (f := fun h : G => g⁻¹ * h * g⁻¹⁻¹) 1 (hd 1)
    (hc.mdifferentiableAt (by simp)) (by simp) ξ
  let C : Matrix k k ℂ →L[ℝ] Matrix k k ℂ :=
    ((ContinuousLinearMap.mul ℝ (Matrix k k ℂ)).flip (ρ g)) ∘L
      ContinuousLinearMap.mul ℝ (Matrix k k ℂ) (star (ρ g))
  have e2 : (⇑ρ ∘ fun h : G => g⁻¹ * h * g⁻¹⁻¹) = ⇑C ∘ ⇑ρ :=
    funext fun h => by simp [C, rep_inv hρu]
  have e3 := mfderiv_comp_apply_of_eq (g := ⇑C) (f := ⇑ρ) 1 C.mdifferentiableAt (hd 1) rfl ξ
  rw [e2, e3, C.mfderiv_eq] at e1
  exact e1.symm

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*}
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B]
  [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type*} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle G B} [ChartedSpace HQ Q.E]
  [IsManifold IQ ∞ Q.E] {hQ : Q.IsSmooth IB I IQ}
  {A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G}

/-- The image `dρ ∘ A` of a connection on the velocity of `y ↦ r y · h y`. -/
theorem mfderiv_rep_connection (hA : Q.IsConnection I IQ hQ A)
    (hρ : ContMDiff I 𝓘(ℝ, Matrix k k ℂ) ∞ ρ) (hρu : ∀ g, star (ρ g) * ρ g = 1)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
    {J : ModelWithCorners ℝ F K} {N : Type*} [TopologicalSpace N] [ChartedSpace K N]
    {r : N → Q.E} {h : N → G} {y : N} (hr : MDifferentiableAt J IQ r y)
    (hh : MDifferentiableAt J I h y) (v : F) :
    @id (Matrix k k ℂ) (mfderiv I 𝓘(ℝ, Matrix k k ℂ) ρ 1
      (A (op (h y) • r y) (mfderiv J IQ (fun z => op (h z) • r z) y v) : E)) =
      star (ρ (h y)) * @id (Matrix k k ℂ) (mfderiv I 𝓘(ℝ, Matrix k k ℂ) ρ 1
          (A (r y) (mfderiv J IQ r y v) : E)) * ρ (h y) +
        star (ρ (h y)) *
          @id (Matrix k k ℂ) (mfderiv J 𝓘(ℝ, Matrix k k ℂ) (fun z => ρ (h z)) y v) := by
  let D : E →L[ℝ] Matrix k k ℂ := mfderiv I 𝓘(ℝ, Matrix k k ℂ) ρ 1
  have e1 := congrArg (⇑D) (hA.apply_mfderiv_smul hr hh v)
  have e2 := mfderiv_comp_apply_of_eq (g := ⇑ρ) (f := h) y
    (hρ.mdifferentiableAt (by simp)) hh rfl v
  refine e1.trans ((map_add D _ _).trans (congrArg₂ (· + ·)
    (mfderiv_rep_adjoint hρ hρu _ _) ((mfderiv_rep_left hρ hρu _ _).trans ?_)))
  exact congrArg (star (ρ (h y)) * ·) e2.symm

/-- Near every point of the base there are frames, given by finitely many rows `u`, that are
smooth, equivariant and orthonormal and whose canonical connection form is `dρ ∘ A`. -/
theorem exists_local_frames [FiniteDimensional ℝ EB] (hA : Q.IsConnection I IQ hQ A)
    (hρ : ∀ b c, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun g => ρ g b c) (hρu : ∀ g, star (ρ g) * ρ g = 1)
    (x₀ : B) :
    ∃ U : Set B, IsOpen U ∧ x₀ ∈ U ∧ ∃ (m : ℕ) (u : Fin m → Q.E → k → ℂ),
      (∀ j c, ContMDiffOn IQ 𝓘(ℝ, ℂ) ∞ (fun q => u j q c) (Q.proj ⁻¹' U)) ∧
      (∀ j (g : G), ∀ q ∈ Q.proj ⁻¹' U, u j (op g • q) = Matrix.vecMul (u j q) (ρ g)) ∧
      (∀ q ∈ Q.proj ⁻¹' U, ∀ b c,
        ∑ j, conj (u j q b) * u j q c = (1 : Matrix k k ℂ) b c) ∧
      ∀ q ∈ Q.proj ⁻¹' U, ∀ (v : TangentSpace IQ q) (b c : k),
        ∑ j, conj (u j q b) * @id ℂ (mfderiv IQ 𝓘(ℝ, ℂ) (fun p => u j p c) q v) =
          @id ℂ (mfderiv I 𝓘(ℝ, ℂ) (fun g => ρ g b c) 1 (A q v : E)) := by
  classical
  have hρm := contMDiff_rep hρ
  obtain ⟨e, hxe, he, hes, hess⟩ := hQ.exists_trivialization x₀
  let φ := extChartAt IB x₀
  let U : Set B := φ.source ∩ e.baseSet
  have hU : IsOpen U := (isOpen_extChartAt_source (I := IB) x₀).inter e.open_baseSet
  let K : Set EB := φ.target ∩ φ.symm ⁻¹' e.baseSet
  have hK : UniqueDiffOn ℝ K := by
    obtain ⟨V, hVo, hV⟩ :=
      (continuousOn_iff'.1 (continuousOn_extChartAt_symm (I := IB) x₀)) e.baseSet e.open_baseSet
    have : K = φ.target ∩ V := by
      rw [inter_comm φ.target V, ← hV, inter_comm]
    rw [this]
    exact (uniqueDiffOn_extChartAt_target (I := IB) x₀).inter hVo
  let s : EB → Q.E := fun z => e.toOpenPartialHomeomorph.symm (φ.symm z, 1)
  have hs : ContMDiffOn 𝓘(ℝ, EB) IQ ∞ s K :=
    hess.comp (((contMDiffOn_extChartAt_symm (I := IB) x₀).mono inter_subset_left).prodMk contMDiffOn_const)
      fun z hz => e.mem_target.2 hz.2
  have hUM : UniqueMDiffOn 𝓘(ℝ, EB) K := uniqueMDiffOn_iff_uniqueDiffOn.2 hK
  let D : E →L[ℝ] Matrix k k ℂ := mfderiv I 𝓘(ℝ, Matrix k k ℂ) ρ 1
  let a : EB → EB →L[ℝ] Matrix k k ℂ := fun z =>
    D ∘L ((A (s z) : EQ →L[ℝ] E) ∘L (mfderivWithin 𝓘(ℝ, EB) IQ s K z : EB →L[ℝ] EQ))
  have ha : ContDiffOn ℝ ∞ a K := by
    refine contDiffOn_clm_apply.2 fun v => contMDiffOn_iff_contDiffOn.1 ?_
    have hsec : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EB).tangent ∞
        fun z : EB => (⟨z, v⟩ : TangentBundle 𝓘(ℝ, EB) EB) :=
      contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
    exact D.contMDiff.comp_contMDiffOn (hA.contMDiff.comp_contMDiffOn
      ((hs.contMDiffOn_tangentMapWithin le_rfl hUM).comp hsec.contMDiffOn fun z hz => hz))
  obtain ⟨m, hm⟩ := exists_isometric_primitive (EX := EB) (k := k)
  obtain ⟨h, hh, hh'⟩ := hm K hK a ha fun z _ v => star_mfderiv_rep hρm hρu _
  let pr : Q.E → EB := fun q => φ (Q.proj q)
  let τ : Q.E → G := fun q => (e q).2
  let W : Set Q.E := Q.proj ⁻¹' U
  have hW : IsOpen W := hU.preimage Q.continuous_proj
  have hWe : ∀ q ∈ W, q ∈ e.source := fun q hq => e.mem_source.2 hq.2
  have hpr : ContMDiffOn IQ 𝓘(ℝ, EB) ∞ pr W :=
    (contMDiffOn_extChartAt (x := x₀)).comp hQ.contMDiff_proj.contMDiffOn
      fun q hq => extChartAt_source IB x₀ ▸ hq.1
  have hτ : ContMDiffOn IQ I ∞ τ W := contMDiff_snd.comp_contMDiffOn (hes.mono hWe)
  have hprK : MapsTo pr W K := fun q hq => ⟨φ.map_source hq.1, by
    show φ.symm (φ (Q.proj q)) ∈ e.baseSet
    rw [φ.left_inv hq.1]
    exact hq.2⟩
  have hsq : ∀ q ∈ W, op (τ q) • s (pr q) = q := fun q hq => by
    show op (e q).2 • e.toOpenPartialHomeomorph.symm (φ.symm (φ (Q.proj q)), 1) = q
    rw [φ.left_inv hq.1, ← Q.symm_mk_eq_smul he hq.2, e.symm_apply_mk_proj (hWe q hq)]
  let f : Fin m → Q.E → Matrix k k ℂ := fun t q => h t (pr q) * ρ (τ q)
  have hf : ∀ t, ContMDiffOn IQ 𝓘(ℝ, Matrix k k ℂ) ∞ (f t) W := fun t =>
    (((ContinuousLinearMap.mul ℝ (Matrix k k ℂ)).contMDiff.comp_contMDiffOn
      ((hh t).contMDiffOn.comp hpr hprK)).clm_apply (hρm.comp_contMDiffOn hτ))
  have hkey : ∀ q ∈ W, ∀ v : EQ, (∑ t, star (f t q) * f t q = 1) ∧
      ∑ t, star (f t q) * @id (Matrix k k ℂ) (mfderiv IQ 𝓘(ℝ, Matrix k k ℂ) (f t) q v) =
        @id (Matrix k k ℂ) (mfderiv I 𝓘(ℝ, Matrix k k ℂ) ρ 1 (A q v : E)) := by
    intro q hq v
    obtain ⟨h1, h2⟩ := hh' (pr q) (hprK hq)
    have hWn : W ∈ nhds q := hW.mem_nhds hq
    have hprd := ((hpr.contMDiffAt hWn).mdifferentiableAt (by simp)).hasMFDerivAt
    have hτd : MDifferentiableAt IQ I τ q := (hτ.contMDiffAt hWn).mdifferentiableAt (by simp)
    have hρτ := (((hρm.comp_contMDiffOn hτ).contMDiffAt hWn).mdifferentiableAt
      (by simp)).hasMFDerivAt
    refine ⟨?_, ?_⟩
    · simp only [f, star_mul, mul_assoc]
      rw [← Finset.mul_sum]
      simp only [← mul_assoc (star (h _ _)), ← Finset.sum_mul, h1, one_mul, hρu]
    · let dpr : EB := mfderiv IQ 𝓘(ℝ, EB) pr q v
      let dρτ : Matrix k k ℂ := mfderiv IQ 𝓘(ℝ, Matrix k k ℂ) (fun p => ρ (τ p)) q v
      have hft : ∀ t, @id (Matrix k k ℂ) (mfderiv IQ 𝓘(ℝ, Matrix k k ℂ) (f t) q v) =
          h t (pr q) * dρτ + fderivWithin ℝ (h t) K (pr q) dpr * ρ (τ q) := by
        intro t
        have hht := ((hh t (pr q) (hprK hq)).differentiableWithinAt (by simp)).hasFDerivWithinAt
          |>.hasMFDerivWithinAt
        have hc := (hht.comp q hprd.hasMFDerivWithinAt
          (fun p hp => hprK hp : W ⊆ pr ⁻¹' K)).hasMFDerivAt hWn
        have hc' : HasMFDerivAt IQ 𝓘(ℝ, Matrix k k ℂ) (f t) q _ := hc.mul' hρτ
        exact DFunLike.congr_fun hc'.mfderiv v
      have hsd := ((hs (pr q) (hprK hq)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
      have hr := (hsd.comp q hprd.hasMFDerivWithinAt
        (fun p hp => hprK hp : W ⊆ pr ⁻¹' K)).hasMFDerivAt hWn
      have hev : (fun p => op (τ p) • (s ∘ pr) p) =ᶠ[nhds q] id :=
        Filter.eventually_of_mem hWn fun p hp => hsq p hp
      have hv : (mfderiv IQ IQ (fun p => op (τ p) • (s ∘ pr) p) q v : EQ) = v := by
        rw [hev.mfderiv_eq, mfderiv_id]
        rfl
      have hA' := mfderiv_rep_connection hA hρm hρu hr.mdifferentiableAt hτd v
      have hAq : @id (Matrix k k ℂ) (mfderiv I 𝓘(ℝ, Matrix k k ℂ) ρ 1 (A q v : E)) =
          star (ρ (τ q)) * a (pr q) dpr * ρ (τ q) + star (ρ (τ q)) * dρτ := by
        let A' : EQ →L[ℝ] E := A (op (τ q) • (s ∘ pr) q)
        have e1 := (PrincipalBundle.form_apply_congr A (hsq q hq).symm v).trans
          (congrArg A' hv.symm)
        refine (congrArg (⇑D) e1).trans (hA'.trans ?_)
        rw [hr.mfderiv]
        rfl'
      rw [hAq, ← h2 dpr]
      simp only [hft, f, star_mul, mul_add, Finset.sum_add_distrib]
      rw [add_comm]
      congr 1
      · simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      · simp only [mul_assoc]
        rw [← Finset.mul_sum]
        simp only [← mul_assoc (star (h _ _)), ← Finset.sum_mul, h1, one_mul]
  let e' := (Fintype.equivFin (Fin m × k)).symm
  refine ⟨U, hU, ⟨mem_extChartAt_source x₀, hxe⟩, Fintype.card (Fin m × k),
    fun j q c => f (e' j).1 q (e' j).2 c, fun j c => ?_, fun j g q hq => ?_,
    fun q hq b c => ?_, fun q hq v b c => ?_⟩
  · exact (LinearMap.toContinuousLinearMap
      (Matrix.entryLinearMap ℝ ℂ (e' j).2 c)).contMDiff.comp_contMDiffOn (hf _)
  · funext c
    simp only [f, pr, τ, Q.proj_smul, he q (hWe q hq) g, map_mul, ← mul_assoc]
    rfl
  · rw [e'.sum_comp fun tr : Fin m × k => conj (f tr.1 q tr.2 b) * f tr.1 q tr.2 c,
      Fintype.sum_prod_type, ← (hkey q hq (0 : EQ)).1, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun t _ => rfl
  · have hentry : ∀ (M : Q.E → Matrix k k ℂ) (r : k),
        MDifferentiableAt IQ 𝓘(ℝ, Matrix k k ℂ) M q →
        @id ℂ (mfderiv IQ 𝓘(ℝ, ℂ) (fun p => M p r c) q v) =
          @id (Matrix k k ℂ) (mfderiv IQ 𝓘(ℝ, Matrix k k ℂ) M q v) r c := by
      intro M r hM
      let L := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ r c)
      exact DFunLike.congr_fun
        (HasMFDerivAt.comp q (L.hasMFDerivAt (x := M q)) hM.hasMFDerivAt).mfderiv v
    have hρe : @id ℂ (mfderiv I 𝓘(ℝ, ℂ) (fun g => ρ g b c) 1 (A q v : E)) =
        @id (Matrix k k ℂ) (mfderiv I 𝓘(ℝ, Matrix k k ℂ) ρ 1 (A q v : E)) b c := by
      let L := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ b c)
      exact DFunLike.congr_fun (HasMFDerivAt.comp (1 : G) (L.hasMFDerivAt (x := ρ 1))
        ((hρm.mdifferentiableAt (by simp)).hasMFDerivAt)).mfderiv _
    rw [hρe, ← (hkey q hq v).2, Matrix.sum_apply]
    simp only [hentry _ _ (((hf _).contMDiffAt (hW.mem_nhds hq)).mdifferentiableAt (by simp))]
    rw [e'.sum_comp fun tr : Fin m × k => conj (f tr.1 q tr.2 b) *
      @id (Matrix k k ℂ) (mfderiv IQ 𝓘(ℝ, Matrix k k ℂ) (f tr.1) q v) tr.2 c,
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun t _ => rfl

end UniversalConnection
