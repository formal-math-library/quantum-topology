/-
Operators of order two in local homogeneous coordinates of the moduli space.
-/
import Canon.Lemmas.FurtherProofs.LaszloHitchin.ConeFrame
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.FrameSymbol
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Chart
import Canon.Lemmas.FurtherTheory.Faithful.Operator.FamilyEquation

/-!
# Operators in local homogeneous coordinates

In homogeneous coordinates `Z y` of an open set of the moduli space, smooth in the point `y` of a
space of markings, a section of the `k`-th power is a homogeneous function on a cone.  The operators
differentiate it along the velocity of the coordinates in a direction `e`, and correct this by a
differential operator of order two with holomorphic coefficients, divided by `k + l`.

## Main definitions and results

* `LaszloHitchin.coneOperator`: the operators.
-/

noncomputable section

open Filter Topology Module FurtherTheory.Faithful FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups

namespace LaszloHitchin

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {T V : Type*} [NormedAddCommGroup T]
  [NormedSpace ℝ T] [NormedAddCommGroup V] [NormedSpace ℂ V] {ι : Type*} [Fintype ι]

/-- The derivative in the parameter of a family of maps to a vector space is smooth in the parameter
and the point together. -/
theorem contMDiffAt_fderiv_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin N)) P]
    [IsManifold (𝓡 N) ∞ P] {F : T × P → E} {q₀ : T × P}
    (hF : ContMDiffAt (𝓘(ℝ, T).prod (𝓡 N)) 𝓘(ℝ, E) ∞ F q₀) (v : T) :
    ContMDiffAt (𝓘(ℝ, T).prod (𝓡 N)) 𝓘(ℝ, E) ∞
      (fun q : T × P => fderiv ℝ (fun z => F (z, q.2)) q.1 v) q₀ := by
  have h := ContMDiffAt.mfderiv (I := 𝓘(ℝ, T)) (I' := 𝓘(ℝ, E)) (x₀ := q₀)
    (fun (q : T × P) (z : T) => F (z, q.2)) (fun q => q.1)
    (ContMDiffAt.comp (q₀, q₀.1) (g := F) (f := fun x : (T × P) × T => (x.2, x.1.2)) hF
      (contMDiffAt_snd.prodMk (contMDiff_snd.comp contMDiff_fst).contMDiffAt))
    (contMDiff_fst.contMDiffAt (n := ∞)) (m := ∞) (n := ∞) (by simp)
  have h' : ContMDiffAt (𝓘(ℝ, T).prod (𝓡 N)) 𝓘(ℝ, T →L[ℝ] E) ∞
      (fun q : T × P => fderiv ℝ (fun z => F (z, q.2)) q.1) q₀ := by
    refine h.congr_of_eventuallyEq (.of_forall fun q => ?_)
    have e := congrFun (inTangentCoordinates_model_space (I := 𝓘(ℝ, T)) (I' := 𝓘(ℝ, E))
      (fun q : T × P => q.1) (fun q : T × P => F (q.1, q.2))
      (fun q => fderiv ℝ (fun z => F (z, q.2)) q.1) q₀) q
    exact e.symm.trans (congrArg (fun ϕ : T × P → T →L[ℝ] E => inTangentCoordinates 𝓘(ℝ, T)
      𝓘(ℝ, E) (fun q : T × P => q.1) (fun q : T × P => F (q.1, q.2)) ϕ q₀ q)
      (funext fun q => (mfderiv_eq_fderiv (f := fun z => F (z, q.2)) (x := q.1)).symm))
  exact ContMDiffAt.clm_apply h' contMDiffAt_const

/-- The derivative of the complex structure of the moduli space in the direction `e` of the space of
markings. -/
def variation (Q : QuantumModuli g n d) (h : T → SurfaceGroupExtension g →* SL(2, ℝ))
    (hh : ∀ y, IsTeichmullerPoint (h y)) (e y : T) (m : irreducibleModuli g n d)
    (X : EuclideanSpace ℝ (Fin (moduliDim g n))) : EuclideanSpace ℝ (Fin (moduliDim g n)) :=
  deriv (fun τ : ℝ => Q.complexStructure (h (y + τ • e)) (hh _) m X) 0

/-- The vectors along which the operator differentiates at a point. -/
def coneCoefficient (Z : T → IrrTotal Q → V) (c : T → IrrTotal Q → (ι → V × V) × V) (e : T)
    (k l : ℕ) (y : T) (p : IrrTotal Q) : (ι → V × V) × V :=
  (fun j => (((k : ℂ) + l)⁻¹ • ((c y p).1 j).1, ((c y p).1 j).2),
    fderiv ℝ (fun y => Z y p) y e + ((k : ℂ) + l)⁻¹ • (c y p).2)

/-- **The operator in the homogeneous coordinates `Z`** on the sections of the `k`-th power of the
line bundle: the derivative along the velocity of the coordinates in the direction `e`, and the
operator of order two with the coefficients `c`, divided by `k + l`. -/
def coneOperator (O : Set (IrrTotal Q)) (Z : T → IrrTotal Q → V)
    (c : T → IrrTotal Q → (ι → V × V) × V) (e : T) (k l : ℕ) (y : T) (s : IrrTotal Q → ℂ)
    (p : IrrTotal Q) : ℂ :=
  secondOrder (coneCoefficient Z c e k l y p) (coneExtension O (Z y) k s) (Z y p)

/-- The two parts of the operator. -/
theorem coneOperator_eq {O : Set (IrrTotal Q)} {Z : T → IrrTotal Q → V}
    {c : T → IrrTotal Q → (ι → V × V) × V} {e : T} {k l : ℕ} {y : T} {s : IrrTotal Q → ℂ}
    {p : IrrTotal Q} : coneOperator O Z c e k l y s p =
      dHol (fderiv ℝ (fun y => Z y p) y e) (coneExtension O (Z y) k s) (Z y p) +
        ((k : ℂ) + l)⁻¹ * secondOrder (c y p) (coneExtension O (Z y) k s) (Z y p) := by
  rw [coneOperator, coneCoefficient, secondOrder, secondOrder, dHol_add, dHol_smul, mul_add,
    Finset.mul_sum, smul_eq_mul]
  simp only [dHol_smul, smul_eq_mul]
  ring

/-- The linear form `β` gives the derivatives of type `(1, 0)`, in the homogeneous coordinates `ζ`,
of the functions on the moduli space with the differential `ω(X, ·)` below `p`, for the complex
structure `J`. -/
structure IsFormCovector (Q : QuantumModuli g n d) (ζ : IrrTotal Q → V) (p : IrrTotal Q)
    (J : EuclideanSpace ℝ (Fin (moduliDim g n)) → EuclideanSpace ℝ (Fin (moduliDim g n)))
    (X : EuclideanSpace ℝ (Fin (moduliDim g n))) (β : V →ₗ[ℂ] ℂ) : Prop where
  apply_self : β (ζ p) = 0
  apply_vcov : ∀ v : EuclideanSpace ℝ (Fin (moduliDim g n + 1)), β (vcov 1 ζ p v) =
    ((Q.curvatureForm (Q.projIrr p) X (Q.dproj p v) : ℂ) -
      Complex.I * Q.curvatureForm (Q.projIrr p) X (J (Q.dproj p v))) / 2

/-- The derivatives of type `(1, 0)` as a linear form. -/
def dHolForm (φ : V → ℂ) (z : V) : V →ₗ[ℂ] ℂ where
  toFun e := dHol e φ z
  map_add' e e' := dHol_add e e' φ z
  map_smul' a e := dHol_smul a e φ z

variable {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} {hh : ∀ y, IsTeichmullerPoint (h y)}
  {W : Set T} {O : Set (IrrTotal Q)} {Z : T → IrrTotal Q → V}
  {c : T → IrrTotal Q → (ι → V × V) × V} {e : T} {k : ℕ+} {l : ℕ} {y : T} {p : IrrTotal Q}
  {s s' : IrrTotal Q → ℂ}

theorem isEquivariant_comp_projIrr (f : irreducibleModuli g n d → ℂ) :
    IsEquivariant Q O 0 fun p => f (Q.projIrr p) := fun p _ c p' h => by
  rw [pow_zero, one_smul]
  exact congrArg f (Subtype.ext ((Q.proj_eq_iff p.1 p'.1).2 ⟨c, h⟩))

/-- The function on the cone of a product of a function on the moduli space with a section. -/
theorem coneExtension_ofReal_mul (ζ : IrrTotal Q → V) (f : irreducibleModuli g n d → ℝ)
    (s : IrrTotal Q → ℂ) (k : ℕ) : coneExtension O ζ k (fun p => (f (Q.projIrr p) : ℂ) * s p) =
      fun w => coneExtension O ζ 0 (fun p => (f (Q.projIrr p) : ℂ)) w * coneExtension O ζ k s w :=
  funext fun w => by
    rw [← coneExtension_mul, zero_add]
    rfl

namespace IsConeFrame

variable (hF : IsConeFrame h hh W O Z) (hc : IsSectionFamily h hh W O c) (hy : y ∈ W) (hp : p ∈ O)
  [FiniteDimensional ℂ V] (hV : 2 * finrank ℂ V = moduliDim g n + 2)

include hF hy hp hV

/-- The function on the cone of a smooth section is smooth. -/
theorem contDiffAt_of_mem (hs : s ∈ Q.smoothSections k) :
    ContDiffAt ℝ ∞ (coneExtension O (Z y) k s) (Z y p) :=
  hF.contDiffAt_coneExtension_right hy hp hV (isEquivariant_of_mem hs) (hs.1 p)

theorem coneOperator_add (hs : s ∈ Q.smoothSections k) (hs' : s' ∈ Q.smoothSections k) :
    coneOperator O Z c e k l y (s + s') p =
      coneOperator O Z c e k l y s p + coneOperator O Z c e k l y s' p := by
  rw [coneOperator, funext (coneExtension_add O (Z y) k s s'),
    secondOrder_add (hF.contDiffAt_of_mem hy hp hV hs) (hF.contDiffAt_of_mem hy hp hV hs')]
  rfl

theorem coneOperator_smul (hs : s ∈ Q.smoothSections k) (a : ℂ) :
    coneOperator O Z c e k l y (a • s) p = a * coneOperator O Z c e k l y s p := by
  rw [coneOperator, funext (coneExtension_smul O (Z y) k a s)]
  exact secondOrder_smul (hF.contDiffAt_of_mem hy hp hV hs) a

include hc

omit [FiniteDimensional ℂ V] hV in
/-- The coefficients are smooth in the parameter and the point together. -/
theorem contMDiffAt_coneCoefficient :
    ContMDiffAt (𝓘(ℝ, T).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, (ι → V × V) × V) ∞
      (fun x : T × IrrTotal Q => coneCoefficient Z c e k l x.1 x.2) (y, p) := by
  have h1 := hc.contMDiffOn.contMDiffAt (hF.prod_mem_nhds hy hp)
  have h2 := contMDiffAt_fderiv_left (F := fun x : T × IrrTotal Q => Z x.1 x.2)
    (hF.contMDiffAt hy hp) e
  refine ContMDiffAt.prodMk_space (contMDiffAt_pi_space.2 fun j => ?_) (h2.add ?_)
  · exact (ContDiff.contMDiff (E := (ι → V × V) × V) (f := fun x : (ι → V × V) × V =>
      ((((k : ℕ) : ℂ) + l)⁻¹ • (x.1 j).1, (x.1 j).2)) (by fun_prop)).contMDiffAt.comp (y, p) h1
  · exact (ContDiff.contMDiff (E := (ι → V × V) × V) (f := fun x : (ι → V × V) × V =>
      (((k : ℕ) : ℂ) + l)⁻¹ • x.2) (by fun_prop)).contMDiffAt.comp (y, p) h1

/-- **The operators depend smoothly on all parameters.** -/
theorem contMDiffAt_coneOperator {s : ℝ → IrrTotal Q → ℂ} (hs : ∀ x, s x ∈ Q.smoothSections k)
    (hss : ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
      fun q : ℝ × IrrTotal Q => s q.1 q.2) [CompleteSpace T] (x : ℝ) :
    ContMDiffAt (𝓘(ℝ, T × ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
      (fun x : (T × ℝ) × IrrTotal Q => coneOperator O Z c e k l x.1.1 (s x.1.2) x.2)
        ((y, x), p) := by
  have h1 := hF.contDiffAt_coneExtension hy hp hV (S := T × ℝ) (c := Prod.fst) (x := (y, x))
    contDiffAt_fst rfl (s := fun x => s x.2) (fun x => isEquivariant_of_mem (hs x.2))
    ((hss.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).contMDiffAt)
  have hpr : ContMDiffAt (𝓘(ℝ, T × ℝ).prod (𝓡 (moduliDim g n + 1)))
      (𝓘(ℝ, T).prod (𝓡 (moduliDim g n + 1))) ∞
      (fun x : (T × ℝ) × IrrTotal Q => (x.1.1, x.2)) ((y, x), p) :=
    ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffAt
  have h2 : ContMDiffAt (𝓘(ℝ, T × ℝ).prod (𝓡 (moduliDim g n + 1)))
      𝓘(ℝ, ((T × ℝ) × V) × ((ι → V × V) × V)) ∞ (fun x : (T × ℝ) × IrrTotal Q =>
        ((x.1, Z x.1.1 x.2), coneCoefficient Z c e k l x.1.1 x.2)) ((y, x), p) :=
    (contMDiffAt_fst.prodMk_space (ContMDiffAt.comp ((y, x), p) (hF.contMDiffAt hy hp)
      hpr)).prodMk_space (ContMDiffAt.comp ((y, x), p) (hF.contMDiffAt_coneCoefficient hc hy hp)
        hpr)
  have h3 := (contDiffAt_secondOrder_family
    (φ := fun x : T × ℝ => coneExtension O (Z x.1) k (s x.2))
    (c := coneCoefficient Z c e k l y p) h1).contMDiffAt
  have h4 := ContMDiffAt.comp ((y, x), p) h3 h2
  exact h4

/-- The operators turn the values as the sections do. -/
theorem coneOperator_of_smul (hs : s ∈ Q.smoothSections k) {b : Circle} {p' : IrrTotal Q}
    (hb : b • p.1 = p'.1) :
    coneOperator O Z c e k l y s p = (b : ℂ) ^ (k : ℕ) * coneOperator O Z c e k l y s p' := by
  have hp' : p' ∈ O := hF.mem_of_projIrr_eq p hp p'
    (Subtype.ext ((Q.proj_eq_iff p.1 p'.1).2 ⟨b, hb⟩).symm)
  have h1 : fderiv ℝ (fun y => Z y p) y e = (b : ℂ) • fderiv ℝ (fun y => Z y p') y e := by
    have h2 : ContMDiffAt 𝓘(ℝ, T) 𝓘(ℝ, V) ∞ (fun y => Z y p') y :=
      ContMDiffAt.comp (f := fun y => (y, p')) y (hF.contMDiffAt hy hp')
        (contMDiffAt_id.prodMk contMDiffAt_const)
    have h3 : (fun y => Z y p) =ᶠ[𝓝 y] fun y => (b : ℂ) • Z y p' := by
      filter_upwards [hF.isOpen_left.mem_nhds hy] with y hy using hF.smul_eq y hy p hp b p' hb
    rw [h3.fderiv_eq, fderiv_fun_const_smul (h2.contDiffAt.differentiableAt (by simp))]
    rfl
  have h2 : coneCoefficient Z c e k l y p = (b : ℂ) • coneCoefficient Z c e k l y p' := by
    rw [coneCoefficient, coneCoefficient, h1, hc.smul_eq y hy p hp b p' hb]
    refine Prod.ext (funext fun j => Prod.ext (smul_comm _ _ _) rfl) ?_
    simp only [Prod.smul_snd, smul_add, smul_comm (b : ℂ)]
  have h3 := hF.contDiffAt_of_mem hy hp hV hs
  rw [hF.smul_eq y hy p hp b p' hb] at h3
  rw [coneOperator, h2, hF.smul_eq y hy p hp b p' hb]
  exact secondOrder_smul_smul (fun w => (hF.isHomogeneousOn hy
    (isEquivariant_of_mem hs)).coneExtension_smul_apply (Circle.coe_ne_zero b) w) h3
      (hF.contDiffAt_of_mem hy hp' hV hs)

omit hc hV [FiniteDimensional ℂ V] in
/-- The coordinates of a point move with the velocity that the operator uses. -/
theorem hasDerivAt_frame :
    HasDerivAt (fun τ : ℝ => Z (y + τ • e) p) (fderiv ℝ (fun y => Z y p) y e) 0 := by
  have h1 : ContMDiffAt 𝓘(ℝ, T) 𝓘(ℝ, V) ∞ (fun y => Z y p) y :=
    ContMDiffAt.comp (f := fun y => (y, p)) y (hF.contMDiffAt hy hp)
      (contMDiffAt_id.prodMk contMDiffAt_const)
  have h2 : HasDerivAt (fun τ : ℝ => y + τ • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add y
  have h3 : y + (0 : ℝ) • e = y := by simp
  exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := fun y => Z y p)
    (by rw [h3]; exact (h1.contDiffAt.differentiableAt (by simp)).hasFDerivAt) h2

/-- **The operators solve the deformation equation** on the sections that are holomorphic. -/
theorem satisfiesDeformationEquation_coneOperator (hs : s ∈ Q.smoothSections k)
    (hol : ∀ᶠ p in 𝓝 p, Q.IsHolomorphicAt (h y) (hh y) k s p)
    (hJ : ∀ X, DifferentiableAt ℝ
      (fun τ : ℝ => Q.complexStructure (h (y + τ • e)) (hh _) (Q.projIrr p) X) 0) :
    SatisfiesDeformationEquation (Q.dproj p) (Q.complexStructure (h y) (hh y) (Q.projIrr p))
      (variation Q h hh e y (Q.projIrr p)) (Q.cov k s p)
      (Q.cov k (coneOperator O Z c e k l y s) p) := by
  have hev := hF.eventually_coneExtension hy hp hV (isEquivariant_of_mem hs) (.of_forall hs.1) hol
  have h0 := hF.isHomogeneousOn hy (isEquivariant_of_mem hs)
  have hφ := hF.contDiffAt_of_mem hy hp hV hs
  have hop : coneOperator O Z c e k l y s = fun p =>
      dHol (fderiv ℝ (fun y => Z y p) y e) (coneExtension O (Z y) k s) (Z y p) +
        (((k : ℕ) : ℂ) + l)⁻¹ * secondOrder (c y p) (coneExtension O (Z y) k s) (Z y p) :=
    funext fun p => coneOperator_eq
  set φ := coneExtension O (Z y) k s with hφdef
  let b : ℝ → T := fun τ => y + τ • e
  have hb : Continuous b := by fun_prop
  have hb0 : b 0 = y := by simp [b]
  -- the path of sections
  let F : ℝ × IrrTotal Q → ℂ := fun x => φ (Z (b x.1) x.2)
  have hFs : ContMDiffAt (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞ F (0, p) := by
    have h1 : ContMDiffAt (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1)))
        (𝓘(ℝ, T).prod (𝓡 (moduliDim g n + 1))) ∞ (fun x : ℝ × IrrTotal Q => (b x.1, x.2)) (0, p) :=
      ContMDiffAt.prodMk (ContMDiffAt.comp (0, p) (g := b) (f := Prod.fst)
        (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.contMDiffAt
        contMDiffAt_fst) contMDiffAt_snd
    refine ContMDiffAt.comp (0, p) (g := φ) (f := fun x : ℝ × IrrTotal Q => Z (b x.1) x.2) ?_
      (ContMDiffAt.comp (0, p) (g := fun x : T × IrrTotal Q => Z x.1 x.2)
        (by simp only [hb0]; exact hF.contMDiffAt hy hp) h1)
    simp only [hb0]
    exact hφ.contMDiffAt
  have hA : (fun p => deriv (fun τ => F (τ, p)) 0) =ᶠ[𝓝 p]
      fun p => dHol (fderiv ℝ (fun y => Z y p) y e) φ (Z y p) := by
    have h1 := (hF.contMDiffAt_right hy hp).continuousAt.eventually hev
    filter_upwards [h1, hF.isOpen_right.mem_nhds hp] with p' hp' hpO
    have h2 : HasDerivAt (fun τ => F (τ, p')) _ 0 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := φ)
      (f := fun τ => Z (b τ) p') (by rw [hb0]; exact (hp'.2.restrictScalars ℝ).hasFDerivAt)
        (hF.hasDerivAt_frame hy hpO)
    rw [h2.deriv, dHol_eq_fderiv hp'.2, hp'.2.fderiv_restrictScalars ℝ]
    rfl
  -- their covariant derivatives
  obtain ⟨π, hπ, hπp⟩ := exists_dprojL Q p
  have hπp' : Q.dproj p = π := funext hπp
  let D : ℝ → EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →ₗ[ℝ] ℂ := fun τ =>
    (covDerivL (𝓡 (moduliDim g n + 1)) Q.θ k (fun p => F (τ, p)) p).toLinearMap
  have hDcov : ∀ τ, D τ = Q.cov k (fun p => F (τ, p)) p := fun τ =>
    funext fun v => covDerivL_apply Q.θ k (fun p => F (τ, p)) p v
  have hD' : ∀ v, HasDerivAt (fun τ => D τ v) (Q.cov k (fun p => deriv (fun τ => F (τ, p)) 0) p v)
      0 := fun v => by
    simp only [hDcov, QuantumModuli.cov, covDeriv]
    refine (hasDerivAt_mfderiv_param hFs v).add (HasDerivAt.const_mul _ ?_)
    have h1 : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (fun τ => F (τ, p)) 0 :=
      ContMDiffAt.comp (0 : ℝ) (f := fun τ => (τ, p)) hFs
        (contMDiffAt_id.prodMk contMDiffAt_const)
    exact (h1.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have hlin : ∀ᶠ τ in 𝓝 (0 : ℝ), IsComplexLinearOver π
      (Q.complexStructure (h (b τ)) (hh _) (Q.projIrr p)) (D τ) := by
    have h1 : Tendsto (fun τ => Z (b τ) p) (𝓝 0) (𝓝 (Z y p)) := by
      simpa [b] using (hF.hasDerivAt_frame (e := e) hy hp).continuousAt.tendsto
    filter_upwards [h1.eventually hev, hb.continuousAt.eventually
      (by rw [hb0]; exact hF.isOpen_left.mem_nhds hy)] with τ hτ hτW
    rw [← hπp', hDcov]
    refine (hF.isHolomorphicSection _ hτW p hp).comp
      ((hF.contMDiffAt_right hτW hp).mdifferentiableAt (by simp)) hτ.2 (fderiv_ray_self hτ.2 ?_)
    filter_upwards [isOpen_ne.mem_nhds (one_ne_zero (α := ℂ))] with a ha
    exact h0.coneExtension_smul_apply ha _
  have hdef := satisfiesDeformationEquation_of_family hπ (D := D)
    (map_zero (Q.J (h (b 0)) (hh (b 0)) (Q.projIrr p))) hD' (fun X => (hJ X).hasDerivAt) hlin
  have hF0 : (fun p => F (0, p)) =ᶠ[𝓝 p] s := by
    filter_upwards [hF.isOpen_right.mem_nhds hp] with p' hp'
    simp only [F, hb0]
    exact h0.coneExtension_apply_self hp'
  have hJ0 : Q.complexStructure (h (b 0)) (hh (b 0)) = Q.complexStructure (h y) (hh y) := by
    rw [hb0]
  have hdef' : SatisfiesDeformationEquation (Q.dproj p)
      (Q.complexStructure (h y) (hh y) (Q.projIrr p)) (variation Q h hh e y (Q.projIrr p))
      (Q.cov k s p) (Q.cov k (fun p => dHol (fderiv ℝ (fun y => Z y p) y e) φ (Z y p)) p) := by
    have h1 : Q.cov k s p = D 0 := funext fun v => by
      rw [hDcov]
      exact vcov_congr hF0.symm v
    have h2 : Q.cov k (fun p => dHol (fderiv ℝ (fun y => Z y p) y e) φ (Z y p)) p =
        Q.cov k (fun p => deriv (fun τ => F (τ, p)) 0) p := funext fun v => vcov_congr hA.symm v
    rw [← hJ0, hπp', h1, h2]
    exact hdef
  -- the second order part is a holomorphic section
  have hZc := (hF.contMDiffAt_right hy hp).mdifferentiableAt (by simp)
  have hcc : MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, (ι → V × V) × V) (c y) p :=
    (ContMDiffAt.comp (g := fun x : T × IrrTotal Q => c x.1 x.2) (f := fun p => (y, p)) p
      (hc.contMDiffOn.contMDiffAt (hF.prod_mem_nhds hy hp))
        (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have hψ : DifferentiableAt ℂ (fun x : V × ((ι → V × V) × V) => secondOrder x.2 φ x.1)
      (Z y p, c y p) := differentiableAt_secondOrder hφ (hev.mono fun _ h => h.2)
  have hB : IsHolomorphicSection (h y) (hh y) k (fun p => secondOrder (c y p) φ (Z y p)) p := by
    refine ((hF.isHolomorphicSection y hy p hp).prodMk hZc
      (hc.isHolomorphicSection y hy p hp) hcc).comp (hZc.prodMk_space hcc) hψ
        (fderiv_ray_self hψ ?_)
    have h1 : Tendsto (fun a : ℂ => a • Z y p) (𝓝 1) (𝓝 (Z y p)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [isOpen_ne.mem_nhds (one_ne_zero (α := ℂ)), h1.eventually hev] with a ha ha'
    exact secondOrder_smul_smul (fun w => h0.coneExtension_smul_apply ha w) ha'.1 hφ
  -- the sum of both parts
  have hAd : MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ)
      (fun p => dHol (fderiv ℝ (fun y => Z y p) y e) φ (Z y p)) p := by
    refine MDifferentiableAt.congr_of_eventuallyEq ?_ hA.symm
    exact (ContMDiffAt.comp p (f := fun p => ((0 : ℝ), p)) (contMDiffAt_fderiv_left hFs 1)
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have hBd : MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ)
      (fun p => secondOrder (c y p) φ (Z y p)) p :=
    MDifferentiableAt.comp (f := fun p : IrrTotal Q => (Z y p, c y p)) p
      (hψ.restrictScalars ℝ).mdifferentiableAt (hZc.prodMk_space hcc)
  intro w w' w'' hw' hw''
  have h1 : vcov k (fun p => secondOrder (c y p) φ (Z y p)) p w' =
      Complex.I * vcov k (fun p => secondOrder (c y p) φ (Z y p)) p w := hB w w' hw'
  have h2 : ∀ v, Q.cov k (coneOperator O Z c e k l y s) p v =
      Q.cov k (fun p => dHol (fderiv ℝ (fun y => Z y p) y e) φ (Z y p)) p v +
        (((k : ℕ) : ℂ) + l)⁻¹ * vcov k (fun p => secondOrder (c y p) φ (Z y p)) p v := fun v => by
    rw [hop]
    exact vcov_add_const_smul (k := k) hAd hBd (((k : ℕ) : ℂ) + l)⁻¹ v
  rw [h2, h2, h1]
  linear_combination hdef' w w' w'' hw' hw''

omit hc in
/-- The functions on the cone of functions on the moduli space. -/
theorem contDiffAt_function {f : irreducibleModuli g n d → ℝ} (hf : Q.IsSmoothFunction f) :
    ContDiffAt ℝ ∞ (coneExtension O (Z y) 0 fun p => (f (Q.projIrr p) : ℂ)) (Z y p) := by
  let := Q.charted
  exact hF.contDiffAt_coneExtension_right hy hp hV (isEquivariant_comp_projIrr fun m => (f m : ℂ))
    ((Complex.ofRealCLM.contMDiff.comp (hf.comp Q.contMDiff_proj)) p)

omit hc in
/-- The derivatives of type `(1, 0)` of the functions with the differential `ω(X, ·)`. -/
theorem isFormCovector_dHolForm {f : irreducibleModuli g n d → ℝ} (hf : Q.IsSmoothFunction f)
    {X : EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hX : ∀ Y, Q.curvatureForm (Q.projIrr p) X Y = Q.dFunction f (Q.projIrr p) Y) :
    IsFormCovector Q (Z y) p (Q.complexStructure (h y) (hh y) (Q.projIrr p)) X
      (dHolForm (coneExtension O (Z y) 0 fun p => (f (Q.projIrr p) : ℂ)) (Z y p)) := by
  have hφ := (hF.contDiffAt_function hy hp hV hf).differentiableAt (by simp)
  have h0 := hF.isHomogeneousOn hy (isEquivariant_comp_projIrr (O := O) fun m => (f m : ℂ))
  set φ := coneExtension O (Z y) 0 fun p => (f (Q.projIrr p) : ℂ)
  have hE : ∀ᶠ a in 𝓝 (1 : ℂ), φ (a • Z y p) = a ^ 0 • φ (Z y p) := by
    filter_upwards [isOpen_ne.mem_nhds (one_ne_zero (α := ℂ))] with a ha
    exact h0.coneExtension_smul_apply ha _
  have h1 : ∀ v, fderiv ℝ φ (Z y p) (vcov 1 (Z y) p v) =
      Q.curvatureForm (Q.projIrr p) X (Q.dproj p v) := fun v => by
    have h2 : (fun p => φ (Z y p)) =ᶠ[𝓝 p] fun p => (f (Q.projIrr p) : ℂ) := by
      filter_upwards [hF.isOpen_right.mem_nhds hp] with p' hp' using h0.coneExtension_apply_self hp'
    rw [← vcov_comp_real ((hF.contMDiffAt_right hy hp).mdifferentiableAt (by simp)) hφ
      (fderiv_ray hφ hE), vcov_congr h2, hX, ← mfderiv_comp_projIrr hf]
    simp [vcov]
  refine ⟨(dHol_self hφ hE).trans (by simp), fun v => ?_⟩
  obtain ⟨D, hD, hDp⟩ := exists_dprojL Q p
  obtain ⟨w, hw⟩ := hD (Q.complexStructure (h y) (hh y) (Q.projIrr p) (Q.dproj p v))
  rw [← hDp] at hw
  change dHol _ φ _ = _
  rw [dHol, wirtinger, ← hF.isHolomorphicSection y hy p hp v w hw, h1, h1, hw, smul_eq_mul,
    smul_eq_mul]
  ring

omit hc in
/-- The value of the operator on the product with a function that vanishes below the point. -/
theorem coneOperator_mul (hs : s ∈ Q.smoothSections k) {f : irreducibleModuli g n d → ℝ}
    (hf : Q.IsSmoothFunction f) (hf0 : f (Q.projIrr p) = 0) (hs0 : s p = 0) :
    coneOperator O Z c e k l y (fun p => (f (Q.projIrr p) : ℂ) * s p) p = ((k : ℂ) + l)⁻¹ * ∑ j,
      (dHol ((c y p).1 j).1 (coneExtension O (Z y) 0 fun p => (f (Q.projIrr p) : ℂ)) (Z y p) *
          dHol ((c y p).1 j).2 (coneExtension O (Z y) k s) (Z y p) +
        dHol ((c y p).1 j).2 (coneExtension O (Z y) 0 fun p => (f (Q.projIrr p) : ℂ)) (Z y p) *
          dHol ((c y p).1 j).1 (coneExtension O (Z y) k s) (Z y p)) := by
  have h1 := (hF.isHomogeneousOn hy (isEquivariant_comp_projIrr (O := O)
    fun m => (f m : ℂ))).coneExtension_apply_self hp
  have h2 := (hF.isHomogeneousOn hy (isEquivariant_of_mem hs)).coneExtension_apply_self hp
  rw [coneOperator, coneExtension_ofReal_mul, secondOrder_mul (hF.contDiffAt_function hy hp hV hf)
    (hF.contDiffAt_of_mem hy hp hV hs), h1, h2, hf0, hs0, Complex.ofReal_zero, zero_mul, mul_zero,
    zero_add, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [coneCoefficient, dHol_smul, smul_eq_mul]
  ring

omit hc in
/-- The derivatives of the product of a section with a function that vanishes below the point. -/
theorem dHol_coneExtension_mul (hs : s ∈ Q.smoothSections k) {f : irreducibleModuli g n d → ℝ}
    (hf : Q.IsSmoothFunction f) (hf0 : f (Q.projIrr p) = 0) (v : V) :
    dHol v (coneExtension O (Z y) k fun p => (f (Q.projIrr p) : ℂ) * s p) (Z y p) =
      dHol v (coneExtension O (Z y) 0 fun p => (f (Q.projIrr p) : ℂ)) (Z y p) * s p := by
  have h1 := (hF.isHomogeneousOn hy (isEquivariant_comp_projIrr (O := O)
    fun m => (f m : ℂ))).coneExtension_apply_self hp
  have h2 := (hF.isHomogeneousOn hy (isEquivariant_of_mem hs)).coneExtension_apply_self hp
  rw [coneExtension_ofReal_mul, dHol,
    wirtinger_mul ((hF.contDiffAt_function hy hp hV hf).differentiableAt (by simp))
      ((hF.contDiffAt_of_mem hy hp hV hs).differentiableAt (by simp)), h1, h2, hf0,
    Complex.ofReal_zero, zero_mul, add_zero]

omit hc in
/-- The operators have order at most two. -/
theorem coneOperator_mul_mul_mul (hs : s ∈ Q.smoothSections k)
    {f f' f'' : irreducibleModuli g n d → ℝ} (hf : Q.IsSmoothFunction f)
    (hf' : Q.IsSmoothFunction f') (hf'' : Q.IsSmoothFunction f'') (h0 : f (Q.projIrr p) = 0)
    (h0' : f' (Q.projIrr p) = 0) (h0'' : f'' (Q.projIrr p) = 0) :
    coneOperator O Z c e k l y (fun q =>
      (f (Q.projIrr q) * f' (Q.projIrr q) * f'' (Q.projIrr q) : ℝ) * s q) p = 0 := by
  have h1 := ofReal_mul_mem_smoothSections hf'' hs
  have h2 := ofReal_mul_mem_smoothSections hf' h1
  have h3 : (fun q => ((f (Q.projIrr q) * f' (Q.projIrr q) * f'' (Q.projIrr q) : ℝ) : ℂ) * s q) =
      fun q => (f (Q.projIrr q) : ℂ) * ((f' (Q.projIrr q) : ℂ) * ((f'' (Q.projIrr q) : ℂ) * s q)) :=
    funext fun q => by push_cast; ring
  rw [h3, hF.coneOperator_mul hy hp hV h2 hf h0 (by simp [h0'])]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => ?_)
  rw [hF.dHol_coneExtension_mul hy hp hV h1 hf' h0', hF.dHol_coneExtension_mul hy hp hV h1 hf' h0',
    h0'']
  simp

omit hc in
/-- **The symbol of the operators.** -/
theorem coneOperator_sq_mul (hs : s ∈ Q.smoothSections k) {f : irreducibleModuli g n d → ℝ}
    (hf : Q.IsSmoothFunction f) (h0 : f (Q.projIrr p) = 0)
    {X : EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hX : ∀ Y, Q.curvatureForm (Q.projIrr p) X Y = Q.dFunction f (Q.projIrr p) Y) {a : ℂ}
    (ha : ∀ β, IsFormCovector Q (Z y) p (Q.complexStructure (h y) (hh y) (Q.projIrr p)) X β →
      ∑ j, β ((c y p).1 j).1 * β ((c y p).1 j).2 = -a / 4) :
    coneOperator O Z c e k l y (fun q => (f (Q.projIrr q) ^ 2 : ℝ) * s q) p =
      -a / (2 * ((k : ℂ) + l)) * s p := by
  have h1 := ofReal_mul_mem_smoothSections hf hs
  have h2 : (fun q => ((f (Q.projIrr q) ^ 2 : ℝ) : ℂ) * s q) =
      fun q => (f (Q.projIrr q) : ℂ) * ((f (Q.projIrr q) : ℂ) * s q) :=
    funext fun q => by push_cast; ring
  have h3 := ha _ (hF.isFormCovector_dHolForm hy hp hV hf hX)
  rw [h2, hF.coneOperator_mul hy hp hV h1 hf h0 (by simp [h0])]
  simp only [hF.dHol_coneExtension_mul hy hp hV hs hf h0]
  set β := dHolForm (coneExtension O (Z y) 0 fun p => (f (Q.projIrr p) : ℂ)) (Z y p)
  change ((k : ℂ) + l)⁻¹ * ∑ j, (β ((c y p).1 j).1 * (β ((c y p).1 j).2 * s p) +
    β ((c y p).1 j).2 * (β ((c y p).1 j).1 * s p)) = _
  have h4 : ∑ j, (β ((c y p).1 j).1 * (β ((c y p).1 j).2 * s p) +
      β ((c y p).1 j).2 * (β ((c y p).1 j).1 * s p)) = 2 * (-a / 4) * s p := by
    rw [← h3, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h4, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

end IsConeFrame

end LaszloHitchin
