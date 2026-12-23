/-
Projective flatness of Hitchin's connection in coordinates of Teichmüller space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Assembly.Interface
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Derivative
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Reduction
import Canon.Lemmas.QuantisationTheory.HitchinCurvature

/-!
# The curvature of Hitchin's connection in coordinates

For operators `U y i` over the coordinate space of Teichmüller space the curvature in two coordinate
directions is the operator `[U_i, U_j] - ∂_i U_j + ∂_j U_i`.  If it acts as a scalar on the
holomorphic sections, the connection is projectively flat along all smooth families of markings.

## Main definitions and results

* `FurtherTheory.Faithful.coordCurvature`: the curvature in two coordinate directions.
* `FurtherTheory.Faithful.isProjectivelyFlat_of_coordCurvature`: projective flatness from it.
-/

open FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {g n N : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}
  {k : ℕ+}

/-- The curvature at `y` in the directions of the coordinates `i` and `j` of the connection
`d - U`, applied to a section. -/
def coordCurvature (U : EuclideanSpace ℝ (Fin N) → Fin N → (IrrTotal Q → ℂ) → IrrTotal Q → ℂ)
    (y : EuclideanSpace ℝ (Fin N)) (i j : Fin N) (s : IrrTotal Q → ℂ) (p : IrrTotal Q) : ℂ :=
  U y i (U y j s) p - U y j (U y i s) p -
    deriv (fun t : ℝ => U (y + t • EuclideanSpace.single i 1) j s p) 0 +
    deriv (fun t : ℝ => U (y + t • EuclideanSpace.single j 1) i s p) 0

/-- The derivative of a smooth family of sections is a smooth section. -/
theorem deriv_mem_smoothSections {s : ℝ → IrrTotal Q → ℂ} (hs : ∀ x, s x ∈ Q.smoothSections k)
    (hss : ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
      fun q : ℝ × IrrTotal Q => s q.1 q.2) (b : ℝ) :
    (fun p => deriv (fun x => s x p) b) ∈ Q.smoothSections k := by
  refine ⟨(contMDiff_deriv_family hss).comp ((contMDiff_const (c := b)).prodMk contMDiff_id),
    fun c p q h => ?_⟩
  rw [← deriv_mul_const ((contDiff_family hss q).differentiable (by simp) b)]
  simp only [(hs _).2 c p q h]

/-- The mean of the derivative of a smooth family of sections over a segment is a smooth
section. -/
theorem mean_deriv_mem_smoothSections {s : ℝ → IrrTotal Q → ℂ}
    (hs : ∀ x, s x ∈ Q.smoothSections k)
    (hss : ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
      fun q : ℝ × IrrTotal Q => s q.1 q.2) (b h : ℝ) :
    (fun p => ∫ t in (0 : ℝ)..1, deriv (fun x => s x p) (b + t * h)) ∈ Q.smoothSections k := by
  refine ⟨(contMDiff_mean_family (s := fun x p => deriv (fun x => s x p) x)
    (contMDiff_deriv_family hss) b).comp ((contMDiff_const (c := h)).prodMk contMDiff_id),
    fun c p q hpq => ?_⟩
  rw [← intervalIntegral.integral_mul_const]
  simp only [(deriv_mem_smoothSections hs hss _).2 c p q hpq]

namespace IsCoordinateFamily

variable {U : EuclideanSpace ℝ (Fin N) → Fin N → (IrrTotal Q → ℂ) → IrrTotal Q → ℂ}
  (hU : IsCoordinateFamily Q C k U)

include hU

/-- The operators commute with the derivative of a smooth family of sections. -/
theorem hasDerivAt_apply (y : EuclideanSpace ℝ (Fin N)) (i : Fin N) {s : ℝ → IrrTotal Q → ℂ}
    (hs : ∀ x, s x ∈ Q.smoothSections k)
    (hss : ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
      fun q : ℝ × IrrTotal Q => s q.1 q.2) (b : ℝ) (p : IrrTotal Q) :
    HasDerivAt (fun x => U y i (s x) p) (U y i (fun q => deriv (fun x => s x q) b) p) b :=
  hasDerivAt_apply_family (hU.map_add y i) (hU.map_smul y i)
    (fun f hf hfs _ => (hU.smooth f hf hfs i).continuous.comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const)) hs hss
    (mean_deriv_mem_smoothSections hs hss b) p

/-- The chain rule for the operators along a curve of the coordinate space and a smooth family of
sections. -/
theorem hasDerivAt_comp {y : ℝ → EuclideanSpace ℝ (Fin N)} {y' : EuclideanSpace ℝ (Fin N)} {b : ℝ}
    (hy : HasDerivAt y y' b) (j : Fin N) {s : ℝ → IrrTotal Q → ℂ}
    (hs : ∀ x, s x ∈ Q.smoothSections k)
    (hss : ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
      fun q : ℝ × IrrTotal Q => s q.1 q.2) (p : IrrTotal Q) :
    HasDerivAt (fun x => U (y x) j (s x) p)
      (∑ i, (y' i : ℂ) * deriv (fun t : ℝ => U (y b + t • EuclideanSpace.single i 1) j (s b) p) 0 +
        U (y b) j (fun q => deriv (fun x => s x q) b) p) b := by
  have hG : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin N) × ℝ => U z.1 j (s z.2) p :=
    contMDiff_iff_contDiff.1 ((hU.smooth s hs hss j).comp
      (contMDiff_id.prodMk (contMDiff_const (c := p))))
  have hF := (hG.differentiable (by simp) (y b, b)).hasFDerivAt
  set F := fderiv ℝ (fun z : EuclideanSpace ℝ (Fin N) × ℝ => U z.1 j (s z.2) p) (y b, b)
  have h1 : HasDerivAt (fun x => U (y x) j (s x) p) (F (y', 1)) b :=
    HasFDerivAt.comp_hasDerivAt (f := fun x => (y x, x)) b hF (hy.prodMk (hasDerivAt_id b))
  have h2 : ∀ i, deriv (fun t : ℝ => U (y b + t • EuclideanSpace.single i 1) j (s b) p) 0 =
      F (EuclideanSpace.single i 1, 0) := fun i => by
    have hl : HasDerivAt (fun t : ℝ => (y b + t • EuclideanSpace.single i (1 : ℝ), b))
        (EuclideanSpace.single i 1, 0) 0 := by
      refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add
        (y b)
    have h0 : (y b + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ), b) = (y b, b) := by simp
    exact (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by rwa [h0]) hl).deriv
  have h3 : U (y b) j (fun q => deriv (fun x => s x q) b) p = F (0, 1) :=
    (hU.hasDerivAt_apply (y b) j hs hss b p).unique
      (HasFDerivAt.comp_hasDerivAt (f := fun x => (y b, x)) b hF
        ((hasDerivAt_const b (y b)).prodMk (hasDerivAt_id b)))
  refine h1.congr_deriv ?_
  have h4 : (y', (1 : ℝ)) = ∑ i, y' i • (EuclideanSpace.single i (1 : ℝ), (0 : ℝ)) + (0, 1) := by
    refine Prod.ext ?_ ?_
    · ext a
      simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum]
  rw [h4, _root_.map_add, map_sum, h3]
  simp only [_root_.map_smul, h2, Complex.real_smul]

end IsCoordinateFamily

variable {U : EuclideanSpace ℝ (Fin N) → Fin N → (IrrTotal Q → ℂ) → IrrTotal Q → ℂ}
  {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}

/-- The covariant derivative along a path in coordinates. -/
theorem covDerivAlong_eq_sub_sum
    (hu : ∀ h v, ∀ s ∈ Q.smoothSections k,
      u h v s = ∑ i, (C.dcoord h v i : ℂ) • U (C.coord h) i s)
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c)
    {s : ℝ → IrrTotal Q → ℂ} {t : ℝ} (hs : s t ∈ Q.smoothSections k) :
    covDerivAlong markingVelocity u c s t = (fun p => deriv (fun τ => s τ p) t) -
      ∑ i, deriv (fun τ => (C.coord (c τ) i : ℂ)) t • U (C.coord (c t)) i (s t) := by
  have h1 : ∀ i, deriv (fun τ => (C.coord (c τ) i : ℂ)) t =
      C.dcoord (c t) (markingVelocity c t) i := fun i =>
    (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
      (C.hasDerivAt_coord hc t)).ofReal_comp).deriv
  funext p
  rw [covDerivAlong, hu _ _ _ hs]
  simp only [h1, Pi.sub_apply]

/-- The coordinates of a smooth family of markings are smooth functions of the parameters. -/
theorem contDiff_coord_family {Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hΓ : IsSmoothMarkingFamily Γ) (i : Fin N) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ => (C.coord (Γ z.1 z.2) i : ℂ) :=
  Complex.ofRealCLM.contDiff.comp ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
    (C.contDiff_coord (fun z : ℝ × ℝ => (hΓ.1 z.1).1 z.2) hΓ.2.2))

/-- The second covariant derivative of a smooth family of sections in coordinates. -/
theorem covDerivAlong_covDerivAlong (hU : IsCoordinateFamily Q C k U)
    (hu : ∀ h v, ∀ s ∈ Q.smoothSections k,
      u h v s = ∑ i, (C.dcoord h v i : ℂ) • U (C.coord h) i s)
    {Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hΓ : IsSmoothMarkingFamily Γ)
    {S : ℝ → ℝ → IrrTotal Q → ℂ}
    (hS : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
      fun q : (ℝ × ℝ) × IrrTotal Q => S q.1.1 q.1.2 q.2)
    (hSk : ∀ σ τ, S σ τ ∈ Q.smoothSections k) (σ τ : ℝ) (p : IrrTotal Q) :
    covDerivAlong markingVelocity u (fun σ' => Γ σ' τ)
        (fun σ' => covDerivAlong markingVelocity u (Γ σ') (S σ') τ) σ p =
      deriv (fun x => deriv (fun t => S x t p) τ) σ -
        ∑ j, deriv (fun x => deriv (fun t => (C.coord (Γ x t) j : ℂ)) τ) σ *
          U (C.coord (Γ σ τ)) j (S σ τ) p -
        ∑ j, deriv (fun t => (C.coord (Γ σ t) j : ℂ)) τ *
          U (C.coord (Γ σ τ)) j (fun q => deriv (fun x => S x τ q) σ) p -
        ∑ i, deriv (fun x => (C.coord (Γ x τ) i : ℂ)) σ *
          U (C.coord (Γ σ τ)) i (fun q => deriv (fun t => S σ t q) τ) p +
        ∑ i, ∑ j, deriv (fun x => (C.coord (Γ x τ) i : ℂ)) σ *
          deriv (fun t => (C.coord (Γ σ t) j : ℂ)) τ *
            (U (C.coord (Γ σ τ)) i (U (C.coord (Γ σ τ)) j (S σ τ)) p -
              deriv (fun t : ℝ => U (C.coord (Γ σ τ) + t • EuclideanSpace.single i 1) j (S σ τ) p)
                0) := by
  have hS₁ : ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
      fun q : ℝ × IrrTotal Q => S q.1 τ q.2 :=
    hS.comp (((contDiff_id.prodMk contDiff_const).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd)
  have hS₂ : ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
      fun q : ℝ × IrrTotal Q => S σ q.1 q.2 :=
    hS.comp (((contDiff_const.prodMk contDiff_id).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd)
  have hSp : ContDiff ℝ ∞ fun z : ℝ × ℝ => S z.1 z.2 p :=
    contMDiff_iff_contDiff.1 (hS.comp (contMDiff_id.prodMk (contMDiff_const (c := p))))
  have hin : ∀ x, covDerivAlong markingVelocity u (Γ x) (S x) τ =
      (fun q => deriv (fun t => S x t q) τ) -
        ∑ j, deriv (fun t => (C.coord (Γ x t) j : ℂ)) τ • U (C.coord (Γ x τ)) j (S x τ) := fun x =>
    covDerivAlong_eq_sub_sum hu (hΓ.1 x) (hSk x τ)
  have hd := deriv_mem_smoothSections (hSk σ) hS₂ τ
  have hUm : ∀ j, U (C.coord (Γ σ τ)) j (S σ τ) ∈ Q.smoothSections k := fun j =>
    hU.mem_smoothSections _ j _ (hSk σ τ)
  have hsum : ∑ j, deriv (fun t => (C.coord (Γ σ t) j : ℂ)) τ •
      U (C.coord (Γ σ τ)) j (S σ τ) ∈ Q.smoothSections k :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hUm j)
  rw [covDerivAlong_eq_sub_sum hu (hΓ.2.1 τ) (s := fun σ' =>
    covDerivAlong markingVelocity u (Γ σ') (S σ') τ) (by rw [hin]; exact sub_mem hd hsum)]
  have hlin : ∀ i, U (C.coord (Γ σ τ)) i (covDerivAlong markingVelocity u (Γ σ) (S σ) τ) p =
      U (C.coord (Γ σ τ)) i (fun q => deriv (fun t => S σ t q) τ) p -
        ∑ j, deriv (fun t => (C.coord (Γ σ t) j : ℂ)) τ *
          U (C.coord (Γ σ τ)) i (U (C.coord (Γ σ τ)) j (S σ τ)) p := fun i => by
    obtain ⟨L, hL⟩ := hU.exists_linearMap (C.coord (Γ σ τ)) i
    rw [hin, ← hL _ (sub_mem hd hsum), map_sub, map_sum, ← hL _ hd]
    simp only [map_smul, hL _ (hUm _), Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hy : HasDerivAt (fun x => C.coord (Γ x τ))
      (C.dcoord (Γ σ τ) (markingVelocity (fun x => Γ x τ) σ)) σ := C.hasDerivAt_coord (hΓ.2.1 τ) σ
  have hy' : ∀ i, ((C.dcoord (Γ σ τ) (markingVelocity (fun x => Γ x τ) σ) i : ℝ) : ℂ) =
      deriv (fun x => (C.coord (Γ x τ) i : ℂ)) σ := fun i =>
    (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt σ hy).ofReal_comp).deriv.symm
  have hder := ((QuantisationTheory.differentiableAt_deriv_slice hSp σ τ).1.hasDerivAt.sub
    (HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      ((QuantisationTheory.differentiableAt_deriv_slice
        (contDiff_coord_family (C := C) hΓ j) σ τ).1.hasDerivAt.mul
          (hU.hasDerivAt_comp hy j (fun x => hSk x τ) hS₁ p)))).deriv
  have hfun : (fun x => covDerivAlong markingVelocity u (Γ x) (S x) τ p) =
      fun x => deriv (fun t => S x t p) τ - ∑ j, deriv (fun t => (C.coord (Γ x t) j : ℂ)) τ *
        U (C.coord (Γ x τ)) j (S x τ) p := funext fun x => by
    rw [hin]
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hlin, hfun]
  refine (congrArg (· - _) hder).trans ?_
  simp only [hy', mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j => _ * (_ * deriv _ _))]
  simp only [mul_left_comm (deriv _ τ) (deriv _ σ), mul_assoc]
  ring

/-- The commutator of the two covariant derivatives of a smooth family of sections in
coordinates. -/
theorem covDerivAlong_commutator (hU : IsCoordinateFamily Q C k U)
    (hu : ∀ h v, ∀ s ∈ Q.smoothSections k,
      u h v s = ∑ i, (C.dcoord h v i : ℂ) • U (C.coord h) i s)
    {Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hΓ : IsSmoothMarkingFamily Γ)
    {S : ℝ → ℝ → IrrTotal Q → ℂ}
    (hS : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
      fun q : (ℝ × ℝ) × IrrTotal Q => S q.1.1 q.1.2 q.2)
    (hSk : ∀ σ τ, S σ τ ∈ Q.smoothSections k) (σ τ : ℝ) (p : IrrTotal Q) :
    covDerivAlong markingVelocity u (fun σ' => Γ σ' τ)
          (fun σ' => covDerivAlong markingVelocity u (Γ σ') (S σ') τ) σ p -
        covDerivAlong markingVelocity u (Γ σ)
          (fun τ' => covDerivAlong markingVelocity u (fun σ' => Γ σ' τ') (fun σ' => S σ' τ') σ)
          τ p =
      ∑ i, ∑ j, deriv (fun x => (C.coord (Γ x τ) i : ℂ)) σ *
        deriv (fun t => (C.coord (Γ σ t) j : ℂ)) τ *
          coordCurvature U (C.coord (Γ σ τ)) i j (S σ τ) p := by
  have h1 := covDerivAlong_covDerivAlong hU hu hΓ hS hSk σ τ p
  have h2 := covDerivAlong_covDerivAlong hU hu (QuantisationTheory.isSmoothMarkingFamily_swap hΓ)
    (S := fun τ σ => S σ τ) (hS.comp (((contDiff_snd.prodMk contDiff_fst).contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd)) (fun τ σ => hSk σ τ) τ σ p
  have hSp : ContDiff ℝ ∞ fun z : ℝ × ℝ => S z.1 z.2 p :=
    contMDiff_iff_contDiff.1 (hS.comp (contMDiff_id.prodMk (contMDiff_const (c := p))))
  have h3 := (QuantisationTheory.differentiableAt_deriv_slice hSp σ τ).2.2
  have h4 := fun j => (QuantisationTheory.differentiableAt_deriv_slice
    (contDiff_coord_family (C := C) hΓ j) σ τ).2.2
  refine (congrArg₂ (· - ·) h1 h2).trans ?_
  have h5 : ∀ (a b : Fin N → ℂ) (M D : Fin N → Fin N → ℂ),
      ∑ i, ∑ j, a i * b j * (M i j - D i j) - ∑ j, ∑ i, b j * a i * (M j i - D j i) =
        ∑ i, ∑ j, a i * b j * (M i j - M j i - D i j + D j i) := fun a b M D => by
    rw [Finset.sum_comm (f := fun j i => b j * a i * (M j i - D j i)), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [coordCurvature, ← h5]
  dsimp only at h3 h4 ⊢
  simp only [h3, h4]
  ring

/-- **Projective flatness in coordinates.**  If the curvature in every two coordinate directions
acts as a scalar on the holomorphic sections, the connection is projectively flat. -/
theorem isProjectivelyFlat_of_coordCurvature
    (hC : ∀ h h' (e : SameMarkedStructure h h') (m : irreducibleModuli g n d),
      Q.complexStructure h e.1 m = Q.complexStructure h' e.2.1 m)
    (hU : IsCoordinateFamily Q C k U)
    (hu : ∀ h v, ∀ s ∈ Q.smoothSections k,
      u h v s = ∑ i, (C.dcoord h v i : ℂ) • U (C.coord h) i s)
    (hflat : ∀ y i j, ∃ r : ℂ, ∀ s ∈ Q.verlindeFibre k (C.lift y) (C.isTeichmullerPoint_lift y),
      ∀ p, coordCurvature U y i j s p = r * s p) :
    IsProjectivelyFlat Q k u := by
  intro Γ hΓ S hS hSV σ τ
  choose r hr using hflat (C.coord (Γ σ τ))
  refine ⟨∑ i, ∑ j, deriv (fun x => (C.coord (Γ x τ) i : ℂ)) σ *
    deriv (fun t => (C.coord (Γ σ t) j : ℂ)) τ * r i j, fun p => ?_⟩
  rw [covDerivAlong_commutator hU hu hΓ hS (fun σ τ => (hSV σ τ).1) σ τ p]
  have hV : S σ τ ∈ Q.verlindeFibre k (C.lift (C.coord (Γ σ τ))) (C.isTeichmullerPoint_lift _) := by
    rw [verlindeFibre_lift hC ((hΓ.1 σ).1 τ)]
    exact hSV σ τ
  simp only [hr _ _ _ hV, Finset.sum_mul, mul_assoc]

namespace IsCoordinateFamily

variable (hU : IsCoordinateFamily Q C k U)

include hU

/-- The operators along a line of the coordinate space, applied to one section, form a smooth
family. -/
theorem contMDiff_line (y v : EuclideanSpace ℝ (Fin N)) (j : Fin N) {s : IrrTotal Q → ℂ}
    (hs : s ∈ Q.smoothSections k) :
    ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
      fun q : ℝ × IrrTotal Q => U (y + q.1 • v) j s q.2 :=
  (hU.smooth (fun _ => s) (fun _ => hs) (hs.1.comp contMDiff_snd) j).comp
    ((ContDiff.contMDiff (f := fun t : ℝ => (y + t • v, (0 : ℝ))) (by fun_prop)).comp
      contMDiff_fst |>.prodMk contMDiff_snd)

/-- The derivative of the operators along a line, applied to a smooth section, is a smooth
section. -/
theorem deriv_line_mem_smoothSections (y v : EuclideanSpace ℝ (Fin N)) (j : Fin N)
    {s : IrrTotal Q → ℂ} (hs : s ∈ Q.smoothSections k) :
    (fun p => deriv (fun t : ℝ => U (y + t • v) j s p) 0) ∈ Q.smoothSections k :=
  deriv_mem_smoothSections (s := fun t => U (y + t • v) j s)
    (fun _ => hU.mem_smoothSections _ j s hs) (hU.contMDiff_line y v j hs) 0

/-- The operators along a line, applied to a smooth section, are differentiable. -/
theorem differentiableAt_line (y v : EuclideanSpace ℝ (Fin N)) (j : Fin N) {s : IrrTotal Q → ℂ}
    (hs : s ∈ Q.smoothSections k) (p : IrrTotal Q) (t : ℝ) :
    DifferentiableAt ℝ (fun t : ℝ => U (y + t • v) j s p) t :=
  (contDiff_family (s := fun t => U (y + t • v) j s) (hU.contMDiff_line y v j hs) p).differentiable
    (by simp) t

/-- The curvature maps smooth sections to smooth sections. -/
theorem coordCurvature_mem_smoothSections (y : EuclideanSpace ℝ (Fin N)) (i j : Fin N)
    {s : IrrTotal Q → ℂ} (hs : s ∈ Q.smoothSections k) :
    coordCurvature U y i j s ∈ Q.smoothSections k :=
  add_mem (sub_mem (sub_mem (hU.mem_smoothSections y i _ (hU.mem_smoothSections y j s hs))
    (hU.mem_smoothSections y j _ (hU.mem_smoothSections y i s hs)))
      (hU.deriv_line_mem_smoothSections y _ j hs)) (hU.deriv_line_mem_smoothSections y _ i hs)

/-- The curvature is additive. -/
theorem coordCurvature_add (y : EuclideanSpace ℝ (Fin N)) (i j : Fin N) {s s' : IrrTotal Q → ℂ}
    (hs : s ∈ Q.smoothSections k) (hs' : s' ∈ Q.smoothSections k) :
    coordCurvature U y i j (s + s') = coordCurvature U y i j s + coordCurvature U y i j s' := by
  funext p
  have h1 : ∀ v j, deriv (fun t : ℝ => U (y + t • v) j (s + s') p) 0 =
      deriv (fun t : ℝ => U (y + t • v) j s p) 0 + deriv (fun t : ℝ => U (y + t • v) j s' p) 0 :=
    fun v j => by
      rw [← deriv_fun_add (hU.differentiableAt_line y v j hs p 0)
        (hU.differentiableAt_line y v j hs' p 0)]
      simp only [hU.map_add _ _ s hs s' hs', Pi.add_apply]
  have h2 : ∀ i j, U y i (U y j (s + s')) p = U y i (U y j s) p + U y i (U y j s') p := by
    intro i j
    rw [hU.map_add _ _ s hs s' hs', hU.map_add _ _ _ (hU.mem_smoothSections y j s hs) _
      (hU.mem_smoothSections y j s' hs'), Pi.add_apply]
  simp only [coordCurvature, h1, h2, Pi.add_apply]
  ring

/-- The curvature is homogeneous. -/
theorem coordCurvature_smul (y : EuclideanSpace ℝ (Fin N)) (i j : Fin N) (a : ℂ)
    {s : IrrTotal Q → ℂ} (hs : s ∈ Q.smoothSections k) :
    coordCurvature U y i j (a • s) = a • coordCurvature U y i j s := by
  funext p
  have h1 : ∀ v j, deriv (fun t : ℝ => U (y + t • v) j (a • s) p) 0 =
      a * deriv (fun t : ℝ => U (y + t • v) j s p) 0 := fun v j => by
    rw [← deriv_const_mul a (hU.differentiableAt_line y v j hs p 0)]
    simp only [hU.map_smul _ _ a s hs, Pi.smul_apply, smul_eq_mul]
  have h2 : ∀ i j, U y i (U y j (a • s)) p = a * U y i (U y j s) p := fun i j => by
    rw [hU.map_smul _ _ a s hs, hU.map_smul _ _ a _ (hU.mem_smoothSections y j s hs),
      Pi.smul_apply, smul_eq_mul]
  simp only [coordCurvature, h1, h2, Pi.smul_apply, smul_eq_mul]
  ring

/-- The curvature commutes with the twists. -/
theorem coordCurvature_comp_restrict (y : EuclideanSpace ℝ (Fin N)) (i j : Fin N)
    {χ : Fin g × Fin 2 → ZMod n} (Ψ : Q.BundleLift (QuantumModuli.IsTwist χ))
    {s : IrrTotal Q → ℂ} (hs : s ∈ Q.smoothSections k) :
    coordCurvature U y i j (s ∘ Ψ.restrict) = coordCurvature U y i j s ∘ Ψ.restrict := by
  have h1 : ∀ y i, ∀ s ∈ Q.smoothSections k, U y i (s ∘ Ψ.restrict) = U y i s ∘ Ψ.restrict :=
    fun y i => hU.commutesWithTwists y i χ Ψ
  funext p
  have h2 : ∀ i j, U y i (U y j s ∘ Ψ.restrict) p = U y i (U y j s) (Ψ.restrict p) := fun i j =>
    congrFun (h1 y i _ (hU.mem_smoothSections y j s hs)) p
  simp only [coordCurvature, h2, h1 _ _ s hs, Function.comp_apply]

end IsCoordinateFamily

end FurtherTheory.Faithful

end
