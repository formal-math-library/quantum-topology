/-
The homomorphisms from a flat bundle to the flat bundles over a chart of the moduli space.
-/
import Canon.Lemmas.FurtherProofs.LaszloGluing.Coordinates.Deformation
import Canon.Lemmas.FurtherProofs.LaszloGluing.DualForms
import Canon.Lemmas.FurtherProofs.LaszloGluing.Extension
import Canon.Lemmas.FurtherProofs.LaszloGluing.MirrorFamily
import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# Homomorphisms of flat bundles over a chart and a family of surfaces

The homomorphisms from a flat bundle to the bundles of a chart of the moduli space, tensored with
flat line bundles, over the conjugates of the curves of a smooth family of markings form a smooth
family of flat bundles.  So the homomorphisms with poles of high order extend to smooth families.

## Main definitions

* `LaszloRoute.IsPolarHom`: homomorphisms of flat bundles with a pole at the marked point.
* `LaszloRoute.IsPolarHomFamily`: their smooth families.

## Main result

* `LaszloRoute.exists_isPolarHomFamily`
-/

noncomputable section

open Complex Filter Set Topology Metric FlatConnection QuantumRep.SUn
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge FurtherProofs.LaszloSection
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Kronecker MatrixGroups Matrix.Norms.L2Operator

namespace LaszloRoute

variable {g N : ℕ} {d : ZMod N}

/-- The homomorphism `f`, from the flat bundle with the multipliers `U` to the one with the
multipliers `V`, is holomorphic off the marked point and has there a pole of order at most `n`: on
the disc of radius `r` its product with `s ^ n` is the holomorphic function `k`. -/
structure IsPolarHom (ι : RelatorGroup g →* SL(2, ℝ))
    (U V : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ) (r : ℝ) (n : ℕ)
    (f k : ℂ → Matrix (Fin N) (Fin N) ℂ) : Prop where
  differentiableAt : ∀ z ∈ offMarked ι, DifferentiableAt ℂ f z
  apply_moebius : ∀ x, ∀ z ∈ offMarked ι,
    f (moebius (ι (PresentedGroup.of x)) z) * U x = V x * f z
  differentiableOn : DifferentiableOn ℂ k (ball 0 r)
  eq_smul : ∀ s ∈ ball (0 : ℂ) r, s ≠ 0 → k s = s ^ n • f (I + s)

/-- A family of homomorphisms with poles that is smooth at the parameter `x₀`, in the parameter and
the point together. -/
structure IsPolarHomFamily {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x₀ : E)
    (ι : E → RelatorGroup g →* SL(2, ℝ)) (U : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ)
    (V : E → Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ) (r : ℝ) (n : ℕ)
    (F G : E → ℂ → Matrix (Fin N) (Fin N) ℂ) : Prop where
  contDiffAt : ∀ z ∈ offMarked (ι x₀), ContDiffAt ℝ ∞ (fun q : E × ℂ => F q.1 q.2) (x₀, z)
  contDiffAt_disc : ∀ s ∈ ball (0 : ℂ) r, ContDiffAt ℝ ∞ (fun q : E × ℂ => G q.1 q.2) (x₀, s)
  eventually : ∀ᶠ x in 𝓝 x₀, IsPolarHom (ι x) U (V x) r n (F x) (G x)

/-- The tensor products of the conjugate of a matrix in `SU(N)` with another one. -/
def tensorHom (N : ℕ) :
    Matrix.specialUnitaryGroup (Fin N) ℂ × Matrix.specialUnitaryGroup (Fin N) ℂ →*
      Matrix.unitaryGroup (Fin N × Fin N) ℂ where
  toFun p := ⟨p.1.1.map star ⊗ₖ p.2.1, Matrix.kronecker_mem_unitary
    (Matrix.UnitaryGroup.map_star ⟨_, (Matrix.mem_specialUnitaryGroup_iff.1 p.1.2).1⟩).2
    (Matrix.mem_specialUnitaryGroup_iff.1 p.2.2).1⟩
  map_one' := Subtype.ext (by simp)
  map_mul' p q := Subtype.ext (by simp [Matrix.map_mul, Matrix.mul_kronecker_mul])

theorem tensorHom_centre (d : ZMod N) :
    tensorHom N ((specialUnitaryCentre N d).1, (specialUnitaryCentre N d).1) = 1 := by
  have h1 : ∀ c : ℂ, conj c * c = 1 → (c • (1 : Matrix (Fin N) (Fin N) ℂ)).map star ⊗ₖ
      (c • (1 : Matrix (Fin N) (Fin N) ℂ)) = 1 := fun c hc => by
    simp only [Matrix.smul_one_eq_diagonal, Matrix.diagonal_map (star_zero ℂ),
      Matrix.diagonal_kronecker_diagonal]
    exact (congrArg Matrix.diagonal (funext fun _ => hc)).trans Matrix.diagonal_one
  refine Subtype.ext (h1 _ ?_)
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp [conj_ofNat]

/-- The character of the surface group with the angles `τ`. -/
def angleHom (τ : Fin g × Fin 2 → ℝ) : RelatorGroup g →* Circle :=
  PresentedGroup.toGroup (f := fun x => Circle.exp (τ x)) fun w hw => by
    rw [Set.mem_singleton_iff.1 hw]
    exact lift_surfaceWord_comm mul_comm _

section Hom

variable {a : Tuple g N}
  (ha : FreeGroup.lift a (FreeGroup.mk (surfaceWord g)) = (specialUnitaryCentre N d).1)

/-- The flat bundle of the homomorphisms from the bundle of `a` to that of `ρ`. -/
def homHom (ρ : IrreducibleRep g N d) : RelatorGroup g →* Matrix.unitaryGroup (Fin N × Fin N) ℂ :=
  PresentedGroup.toGroup (f := fun x => tensorHom N (a x, tuple ρ x)) <| by
    rintro r rfl
    rw [show (FreeGroup.lift fun x => tensorHom N (a x, tuple ρ x)) =
      (tensorHom N).comp ((FreeGroup.lift a).prod (FreeGroup.lift (tuple ρ))) from
        FreeGroup.ext_hom _ _ fun x => by simp, MonoidHom.comp_apply, MonoidHom.prod_apply, ha,
      lift_tuple, tensorHom_centre]

/-- The flat bundles of the homomorphisms to the bundles over a chart. -/
def chartHom (c : ModuliChart g N d) (y : ChartParam g N) :
    RelatorGroup g →* Matrix.unitaryGroup (Fin N × Fin N) ℂ where
  toFun γ := ⟨(angleHom y.2 γ : ℂ) • (homHom ha (c.family y.1) γ).1, by
    have h2 : (angleHom y.2 γ : ℂ) * conj (angleHom y.2 γ : ℂ) = 1 := by
      rw [mul_conj, Circle.normSq_coe, ofReal_one]
    rw [Matrix.mem_unitaryGroup_iff, star_smul, smul_mul_smul_comm,
      Matrix.mem_unitaryGroup_iff.1 (homHom ha _ γ).2, RCLike.star_def, h2, one_smul]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' γ δ := Subtype.ext (by
    simp only [map_mul, Circle.coe_mul, Submonoid.coe_mul]
    exact (smul_mul_smul_comm _ _ _ _).symm)

/-- The values at the generators. -/
theorem chartHom_of (c : ModuliChart g N d) (y : ChartParam g N) (x : Fin g × Fin 2) :
    (chartHom ha c y (PresentedGroup.of x)).1 = (a x).1.map star ⊗ₖ chartValue c y x := by
  have h1 : angleHom y.2 (PresentedGroup.of x) = Circle.exp (y.2 x) := PresentedGroup.toGroup.of _
  have h2 : homHom ha (c.family y.1) (PresentedGroup.of x) =
    tensorHom N (a x, tuple (c.family y.1) x) := PresentedGroup.toGroup.of _
  change (angleHom y.2 (PresentedGroup.of x) : ℂ) • (homHom ha _ (PresentedGroup.of x)).1 = _
  rw [h1, h2, Circle.coe_exp, chartValue, ← values_tuple, Matrix.kronecker_smul]
  rfl

variable {h : SurfaceGroupExtension g →* SL(2, ℝ)} {c : ModuliChart g N d}
  {u₀ : EuclideanSpace ℝ (Fin (moduliDim g N))}

/-- The family over a chart is smooth. -/
theorem contDiffAt_chartHom (hu : u₀ ∈ c.target) (τ : Fin g × Fin 2 → ℝ) (γ : RelatorGroup g) :
    ContDiffAt ℝ ∞ (fun y => (chartHom ha c y γ).1) (u₀, τ) := by
  let p : RelatorGroup g → Prop := fun γ => ContDiffAt ℝ ∞ (fun y => (chartHom ha c y γ).1) (u₀, τ)
  let H : Subgroup (RelatorGroup g) :=
    { carrier := {γ | p γ}
      one_mem' := by
        change ContDiffAt ℝ ∞ (fun y => (chartHom ha c y 1).1) (u₀, τ)
        simpa only [map_one] using contDiffAt_const
      mul_mem' := fun {γ δ} (hγ : p γ) (hδ : p δ) => by
        change ContDiffAt ℝ ∞ (fun y => (chartHom ha c y (γ * δ)).1) (u₀, τ)
        simpa only [map_mul, Submonoid.coe_mul] using hγ.mul hδ
      inv_mem' := fun {γ} (hγ : p γ) => by
        change ContDiffAt ℝ ∞ (fun y => (chartHom ha c y γ⁻¹).1) (u₀, τ)
        simp only [map_inv]
        exact (starL' ℝ : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ ≃L[ℝ]
          Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ).contDiff.contDiffAt.comp (u₀, τ) hγ }
  refine PresentedGroup.generated_by _ H (fun x => ?_) γ
  change ContDiffAt ℝ ∞ (fun y => (chartHom ha c y (PresentedGroup.of x)).1) (u₀, τ)
  simp only [chartHom_of]
  let L : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
    Matrix.kroneckerBilinear (R := ℝ) ((a x).1.map star)
  exact L.toContinuousLinearMap.contDiff.contDiffAt.comp (u₀, τ) (contDiffAt_chartValue hu τ x)

/-- **The family of flat bundles.** -/
theorem isFactorFamily_chartHom {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} {t₀ : T} (hg : 2 ≤ g)
    (hh : ∀ t, IsTeichmullerPoint (h t))
    (hs : ∀ x i j, ContDiffAt ℝ ∞ (fun t => (markedGenerator (h t) x).1 i j) t₀)
    (hu : u₀ ∈ c.target) :
    IsFactorFamily univ (t₀, u₀, (0 : Fin g × Fin 2 → ℝ)) (fun x => mirrorHom (h x.1))
      (fun γ x => moebius (mirrorHom (h x.1) γ)) fun γ x _ => star (chartHom ha c x.2 γ).1 where
  mem := mem_univ _
  isProperCocompact := isProperCocompact_mirrorHom hg (hh t₀)
  continuousWithinAt γ i k := by
    have h1 : ContinuousAt (fun t => mirrorHom (h t) γ i k) t₀ :=
      (contDiffAt_mirrorHom hg hh hs γ i k).continuousAt
    exact (h1.tendsto.comp (continuous_fst.tendsto (t₀, u₀, 0))).mono_left nhdsWithin_le_nhds
  contDiffAt_moebius γ z hz := by
    have h1 : ContDiffAt ℝ ∞ (fun q : (T × ChartParam g N) × ℂ => (q.1.1, q.2))
        ((t₀, u₀, 0), z) := by fun_prop
    exact (contDiffAt_moebius_mirrorHom hg hh hs γ hz).comp ((t₀, u₀, 0), z) h1
  contDiffAt_factor γ z hz := by
    have h1 : ContDiffAt ℝ ∞ (fun q : (T × ChartParam g N) × ℂ => q.1.2)
        ((t₀, u₀, 0), z) := by fun_prop
    exact (starL' ℝ : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ ≃L[ℝ]
      Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ).contDiff.contDiffAt.comp _
        (ContDiffAt.comp ((t₀, u₀, 0), z) (g := fun y => (chartHom ha c y γ).1)
          (contDiffAt_chartHom ha hu 0 γ) h1)
  eq_moebius _ _ _ _ _ := rfl
  isFactor x _ := ⟨fun z _ => by simp, fun γ δ z _ => by simp⟩
  differentiableOn x _ γ := differentiableOn_const _

end Hom

section Section

variable {ι : RelatorGroup g →* SL(2, ℝ)}

/-- A function off the orbit with the factors of a representation under the generators has those
factors under the whole group. -/
theorem apply_moebius_of_generators {M X : Type*} [Monoid M] [MulAction M X]
    {σ : RelatorGroup g →* M} {S : ℂ → X} (hS : ∀ x, ∀ z ∈ offMarked ι,
      S (moebius (ι (PresentedGroup.of x)) z) = σ (PresentedGroup.of x) • S z)
    (γ : RelatorGroup g) {z : ℂ} (hz : z ∈ offMarked ι) : S (moebius (ι γ) z) = σ γ • S z := by
  let p : RelatorGroup g → Prop := fun γ => ∀ z ∈ offMarked ι, S (moebius (ι γ) z) = σ γ • S z
  let H : Subgroup (RelatorGroup g) :=
    { carrier := {γ | p γ}
      one_mem' := fun z hz => by rw [map_one, map_one, moebius_one hz.1, one_smul]
      mul_mem' := fun {γ δ} (hγ : p γ) (hδ : p δ) z hz => by
        rw [map_mul, map_mul, moebius_mul _ _ hz.1, hγ _ (moebius_mem_offMarked δ hz), hδ z hz,
          mul_smul]
      inv_mem' := fun {γ} (hγ : p γ) z hz => by
        have h1 := hγ _ (moebius_mem_offMarked γ⁻¹ hz)
        rw [← moebius_mul _ _ hz.1, ← map_mul, mul_inv_cancel, map_one, moebius_one hz.1] at h1
        rw [h1, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] }
  exact PresentedGroup.generated_by _ H (fun x => hS x) γ z hz

variable {n : Type*} [Fintype n] [DecidableEq n] {σ : RelatorGroup g →* Matrix.unitaryGroup n ℂ}
  {S : ℂ → Matrix n n ℂ}

/-- A section off the orbit, continued by zero. -/
theorem isAutomorphic_indicator
    (hS : ∀ γ, ∀ z ∈ offMarked ι, S (moebius (ι γ) z) = (σ γ).1 * S z) :
    IsAutomorphic ι (fun γ _ => star (σ γ).1) ((offMarked ι).indicator S) := fun γ z hz => by
  by_cases hz' : z ∈ offMarked ι
  · rw [indicator_of_mem (moebius_mem_offMarked γ hz'), indicator_of_mem hz', hS γ z hz',
      ← mul_assoc, Matrix.mem_unitaryGroup_iff'.1 (σ γ).2, one_mul]
  · have h1 : moebius (ι γ) z ∉ offMarked ι := fun hn => hz' (by
      have h2 := moebius_mem_offMarked γ⁻¹ hn
      rwa [← moebius_mul _ _ hz, ← map_mul, inv_mul_cancel, map_one, moebius_one hz] at h2)
    rw [indicator_of_notMem h1, indicator_of_notMem hz', mul_zero]

end Section

/-- A matrix as the column of a larger one. -/
def spread : Matrix (Fin N) (Fin N) ℂ →L[ℂ] Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => Matrix.vecMulVec A.vec 1
      map_add' := fun A B => by rw [Matrix.vec_add, Matrix.add_vecMulVec]
      map_smul' := fun c A => by rw [Matrix.vec_smul, Matrix.smul_vecMulVec, RingHom.id_apply] }

theorem spread_mul (A B C : Matrix (Fin N) (Fin N) ℂ) :
    spread (B * C * star A) = (A.map star ⊗ₖ B) * spread C := by
  refine Eq.trans ?_ (Matrix.mul_vecMulVec _ _ _).symm
  exact congrArg (Matrix.vecMulVec · 1) (Matrix.kronecker_mulVec_vec B C (A.map star)).symm

variable [NeZero N]

/-- The first column of a matrix, as a smaller matrix. -/
def fold : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ →L[ℂ] Matrix (Fin N) (Fin N) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => Matrix.of fun i j => A (j, i) (0, 0)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem fold_spread (A : Matrix (Fin N) (Fin N) ℂ) : fold (spread A) = A := by
  ext i j
  exact mul_one _

theorem fold_kronecker_mul (A B : Matrix (Fin N) (Fin N) ℂ)
    (C : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) :
    fold ((A.map star ⊗ₖ B) * C) = B * fold C * star A := by
  refine Matrix.vec_inj.1 ?_
  exact Matrix.kronecker_mulVec_vec B (fold C) (A.map star)

/-- **Extension of homomorphisms.**  Homomorphisms with poles of sufficiently high order extend to
smooth families of homomorphisms to the flat bundles over a chart. -/
theorem exists_isPolarHomFamily {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} {t₀ : T} {a : Tuple g N}
    (ha : FreeGroup.lift a (FreeGroup.mk (surfaceWord g)) = (specialUnitaryCentre N d).1)
    {c : ModuliChart g N d} {u₀ : EuclideanSpace ℝ (Fin (moduliDim g N))} (hg : 2 ≤ g)
    (hh : ∀ t, IsTeichmullerPoint (h t))
    (hs : ∀ x i j, ContDiffAt ℝ ∞ (fun t => (markedGenerator (h t) x).1 i j) t₀)
    (hu : u₀ ∈ c.target) :
    ∃ n₀ : ℕ, ∃ r₀ > 0, ∀ n ≥ n₀, ∀ r > 0, r ≤ r₀ → ∀ f k : ℂ → Matrix (Fin N) (Fin N) ℂ,
      IsPolarHom (mirrorHom (h t₀)) (values a) (chartValue c (u₀, 0)) r n f k →
        ∃ F G, IsPolarHomFamily (t₀, u₀, (0 : Fin _ × Fin 2 → ℝ)) (fun x => mirrorHom (h x.1))
          (values a) (fun x => chartValue c x.2) r n F G ∧
          ∀ z ∈ offMarked (mirrorHom (h t₀)), F (t₀, u₀, 0) z = f z := by
  have hF := isFactorFamily_chartHom ha (c := c) hg hh hs hu
  have hpc := isProperCocompact_mirrorHom hg (hh t₀)
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  obtain ⟨n₀, hn₀⟩ := exists_detecting hpc (chartHom ha c (u₀, 0))
    (j := fun γ _ => star (chartHom ha c (u₀, 0) γ).1) (fun _ _ _ => rfl) hI
  obtain ⟨r₀, hr₀, hr₀U, hr₀'⟩ := exists_radius hF hI fun γ hγ =>
    eq_one_of_moebius_eq_self hpc (fun _ => isOfFinOrder_relatorGroup hg) hI hγ
  refine ⟨n₀, r₀, hr₀, fun n hn r hr hrr f k hf => ?_⟩
  have hrU : ball I r ⊆ upperHalfPlaneSet := (ball_subset_ball hrr).trans hr₀U
  have hr' := hr₀'.mono fun x hx w hw γ hγ =>
    hx w (ball_subset_ball hrr hw) γ (ball_subset_ball hrr hγ)
  have hfs : IsPolarSection (mirrorHom (h t₀)) (fun γ _ => star (chartHom ha c (u₀, 0) γ).1) I r n
      ((offMarked (mirrorHom (h t₀))).indicator fun z => spread (f z)) fun s => spread (k s) := by
    refine ⟨isAutomorphic_indicator fun γ z hz => apply_moebius_of_generators
      (σ := chartHom ha c (u₀, 0)) (S := fun z => spread (f z)) (fun x z hz => ?_) γ hz,
      fun z hz hne => ?_, spread.differentiable.comp_differentiableOn hf.differentiableOn,
      fun s hs h0 => ?_⟩
    · change _ = (chartHom ha c (u₀, 0) (PresentedGroup.of x)).1 * spread (f z)
      rw [chartHom_of, ← spread_mul, ← hf.apply_moebius x z hz, mul_assoc]
      exact congrArg spread (((mul_one _).symm).trans (congrArg _
        (Matrix.mem_specialUnitaryGroup_iff.1 (a x).2).1.2.symm))
    · exact (spread.differentiableAt.comp z (hf.differentiableAt z ⟨hz, hne⟩)).congr_of_eventuallyEq
        (eventually_of_mem ((isOpen_offMarked hpc).mem_nhds ⟨hz, hne⟩) fun w hw =>
          indicator_of_mem hw _)
    · have h1 : I + s ∈ offMarked (mirrorHom (h t₀)) :=
        ⟨hrU (by simpa using hs), moebius_ne_of_mem_ball hrU
          (hr'.self_of_nhdsWithin (mem_univ _)) (by simpa using hs) (by simpa using h0)⟩
      rw [indicator_of_mem h1, hf.eq_smul s hs h0, map_smul]
  obtain ⟨F, G, hFG, hFf⟩ := exists_isPolarFamily hF hI hr hrU hr'
    (e := fun k : Fin n₀ × (Fin N × Fin N) × (Fin N × Fin N) => k.1)
    (b := fun k => Matrix.single k.2.1 k.2.2 1) (fun k => k.1.2.trans_le hn) hn₀ hfs
  have hev := hFG.eventually
  rw [nhdsWithin_univ] at hev
  refine ⟨fun x z => fold (F x z), fun x s => fold (G x s), ⟨fun z hz => ?_, fun s hs => ?_,
    hev.mono fun x hx => ⟨fun z hz => ?_, fun y z hz => ?_, ?_, fun s hs h0 => ?_⟩⟩,
    fun z hz => ?_⟩
  · exact (fold.contDiff.restrict_scalars ℝ).contDiffAt.comp _
      ((hFG.isSmoothNear z hz.1 hz.2).isSmoothWithin.contDiffAt (by simp))
  · exact (fold.contDiff.restrict_scalars ℝ).contDiffAt.comp _
      ((hFG.isSmoothNear_disc s hs).isSmoothWithin.contDiffAt (by simp))
  · exact fold.differentiableAt.comp z (hx.differentiableAt z hz.1 hz.2)
  · have h1 := congrArg ((chartHom ha c x.2 (PresentedGroup.of y)).1 * ·)
      (hx.isAutomorphic (PresentedGroup.of y) z hz.1)
    beta_reduce at h1
    rw [← mul_assoc, Matrix.mem_unitaryGroup_iff.1 (chartHom ha c _ _).2, one_mul] at h1
    rw [h1, chartHom_of, fold_kronecker_mul, mul_assoc]
    exact (congrArg _ (Matrix.mem_specialUnitaryGroup_iff.1 (a y).2).1.1).trans (mul_one _)
  · exact fold.differentiable.comp_differentiableOn hx.differentiableOn
  · rw [hx.eq_smul s hs h0, map_smul]
  · beta_reduce
    rw [hFf z hz.1, indicator_of_mem hz, fold_spread]

end LaszloRoute

end
