/-
Gauge transformations fixing a connection, and the cohomology of degree zero.
-/
import Canon.Gauge.GaugeEquivalence
import Canon.Gauge.TwistedCohomology
import Canon.Lemmas.Gauge.CovariantZeroForm
import Canon.Lemmas.Gauge.SU2
import Canon.Lemmas.Manifold.DifferentialForm.Constant

/-!
# Gauge transformations fixing a connection

A gauge transformation `g` with invertible values fixes the connection `A` exactly when
`dg = g A - A g`.  If `h` carries `A` to `A'`, conjugation by `h` exchanges the solutions of this
equation for `A` and for `A'`, hence the gauge transformations fixing `A` and `A'`.  The
cohomology of degree zero of the covariant derivative complex of `A` is the space of smooth
functions `f` with values in the Lie algebra and `df = f A - A f`
(`Gauge.Connection.twistedCohomologyZeroEquiv`), and gauge equivalent connections have isomorphic
cohomology of degree zero.  For `SU(2)` over a connected manifold these facts give: every gauge
transformation fixing `A` has its values in the centre `{1, -1}` exactly when the cohomology of
degree zero vanishes; and a parallel section that vanishes at a point vanishes everywhere.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-! ### Gauge transformations fixing a connection -/

variable (I M) in
/-- The constant gauge transformation with value `a` in `G`, an invertible element whose inverse
lies in `G`. -/
def GaugeTransformation.const (a : 𝔸) (ha : a ∈ G) (hu : IsUnit a) (hinv : Ring.inverse a ∈ G) :
    GaugeTransformation I M G where
  toFun := fun _ => a
  smooth' := contMDiff_const
  mem' := fun _ => ha
  isUnit' := fun _ => hu
  inverse_mem' := fun _ => hinv

/-- The value of a constant gauge transformation. -/
theorem GaugeTransformation.const_apply (a : 𝔸) (ha : a ∈ G) (hu : IsUnit a)
    (hinv : Ring.inverse a ∈ G) (x : M) :
    GaugeTransformation.const I M a ha hu hinv x = a :=
  rfl

/-- A gauge transformation `g` with invertible values fixes the connection `A` exactly when
`dg = g A - A g`. -/
theorem GaugeTransformation.carries_self_iff (g : GaugeTransformation I M G)
    (A : Connection I M G) (hg : ∀ x, IsUnit (g x)) :
    g.Carries A A ↔ ∀ (x : M) (v : TangentSpace I x),
      NormedSpace.fromTangentSpace (g x) (mfderiv I 𝓘(ℝ, 𝔸) g x v) =
        g x * A x ![v] - A x ![v] * g x := by
  refine forall₂_congr fun x v => ?_
  have h1 : g x * Ring.inverse (g x) = 1 := Ring.mul_inverse_cancel _ (hg x)
  have h2 : Ring.inverse (g x) * g x = 1 := Ring.inverse_mul_cancel _ (hg x)
  constructor
  · intro h
    have h3 := congrArg (fun X => g x * X) h
    simp only [mul_add, ← mul_assoc, h1, one_mul] at h3
    rw [h3]
    abel
  · intro h
    rw [h, mul_sub, ← mul_assoc, ← mul_assoc, h2, one_mul]
    abel

/-- A constant gauge transformation with invertible value `a` fixes the connection `A` exactly
when `a` commutes with all values of the connection form. -/
theorem GaugeTransformation.const_carries_self_iff (a : 𝔸) (ha : a ∈ G) (hu : IsUnit a)
    (hinv : Ring.inverse a ∈ G) (A : Connection I M G) :
    (GaugeTransformation.const I M a ha hu hinv).Carries A A ↔
      ∀ (x : M) (v : TangentSpace I x), a * A x ![v] = A x ![v] * a := by
  rw [GaugeTransformation.carries_self_iff _ _ fun _ => hu]
  refine forall₂_congr fun x v => ?_
  have h0 : mfderiv I 𝓘(ℝ, 𝔸) (GaugeTransformation.const I M a ha hu hinv) x = 0 :=
    mfderiv_const
  rw [h0]
  change (0 : 𝔸) = a * A x ![v] - A x ![v] * a ↔ _
  rw [eq_comm, sub_eq_zero]

/-- The derivative of a gauge transformation that is a constant map vanishes. -/
theorem GaugeTransformation.mfderiv_eq_zero_of_forall_eq (g : GaugeTransformation I M G) {c : 𝔸}
    (hg : ∀ x, g x = c) (x : M) : mfderiv I 𝓘(ℝ, 𝔸) g x = 0 := by
  have h : g.toFun = fun _ => c := funext hg
  change mfderiv I 𝓘(ℝ, 𝔸) g.toFun x = 0
  rw [h]
  exact mfderiv_const

/-- On a connected manifold, a gauge transformation that fixes the connection `A` and whose values
commute with the values of the connection form is constant. -/
theorem GaugeTransformation.eq_of_carries_self_of_commute [PreconnectedSpace M]
    (g : GaugeTransformation I M G) (A : Connection I M G) (hg : g.Carries A A)
    (hc : ∀ (x : M) (v : TangentSpace I x), g x * A x ![v] = A x ![v] * g x) (x y : M) :
    g x = g y := by
  have hd := (GaugeTransformation.carries_self_iff g A g.isUnit').mp hg
  have hsmooth : Manifold.IsSmoothForm I (fun z : M => ContinuousAlternatingMap.constOfIsEmpty ℝ
      (TangentSpace I z) (Fin 0) (g z)) :=
    (Manifold.isSmoothForm_constOfIsEmpty_iff _).mpr g.smooth'
  refine Manifold.eq_of_extDeriv_eq_zero hsmooth ?_ x y
  funext z
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hv : v = ![v 0] := by
    funext i
    fin_cases i
    rfl
  rw [hv, Manifold.extDeriv_constOfIsEmpty_apply (fun z => g z) z
    ((g.smooth' z).mdifferentiableAt (by simp)) (v 0)]
  change NormedSpace.fromTangentSpace (g z) (mfderiv I 𝓘(ℝ, 𝔸) g z (v 0)) = 0
  rw [hd z (v 0), hc z (v 0), sub_self]

/-- In a complete algebra, an element that commutes with `exp (t X)` for every real number `t`
commutes with `X`. -/
theorem mul_comm_of_forall_mul_exp_comm [CompleteSpace 𝔸] {c X : 𝔸}
    (h : ∀ t : ℝ, c * NormedSpace.exp (t • X) = NormedSpace.exp (t • X) * c) : c * X = X * c := by
  have h0 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
  have h1 : HasDerivAt (fun t : ℝ => c * NormedSpace.exp (t • X)) (c * X) 0 := h0.const_mul c
  have h2 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X) * c) (X * c) 0 := h0.mul_const c
  have h3 : (fun t : ℝ => c * NormedSpace.exp (t • X)) = fun t => NormedSpace.exp (t • X) * c :=
    funext h
  rw [h3] at h1
  exact h1.unique h2

/-- In a complete algebra, a gauge transformation that is a constant map with a value commuting
with every element of `G` fixes every connection: the centre of `G` acts trivially on the
connections. -/
theorem GaugeTransformation.carries_self_of_forall_eq [CompleteSpace 𝔸]
    (g : GaugeTransformation I M G) (A : Connection I M G) {c : 𝔸}
    (hc : ∀ h ∈ G, c * h = h * c) (hg : ∀ x, g x = c) : g.Carries A A := by
  rw [GaugeTransformation.carries_self_iff g A g.isUnit']
  intro x v
  rw [g.mfderiv_eq_zero_of_forall_eq hg x]
  change (0 : 𝔸) = g x * A x ![v] - A x ![v] * g x
  rw [hg x, mul_comm_of_forall_mul_exp_comm fun t => hc _ (A.mem_lieAlgebra' x ![v] t), sub_self]

/-! ### Conjugation by a gauge transformation -/

/-- A gauge transformation `h` with invertible values carries `A` to `A'` exactly when
`dh = h A' - A h`. -/
theorem GaugeTransformation.carries_iff (h : GaugeTransformation I M G)
    (A A' : Connection I M G) (hh : ∀ x, IsUnit (h x)) :
    h.Carries A A' ↔ ∀ (x : M) (v : TangentSpace I x),
      NormedSpace.fromTangentSpace (h x) (mfderiv I 𝓘(ℝ, 𝔸) h x v) =
        h x * A' x ![v] - A x ![v] * h x := by
  refine forall₂_congr fun x v => ?_
  have h1 : h x * Ring.inverse (h x) = 1 := Ring.mul_inverse_cancel _ (hh x)
  have h2 : Ring.inverse (h x) * h x = 1 := Ring.inverse_mul_cancel _ (hh x)
  constructor
  · intro e
    have h3 := congrArg (fun X => h x * X) e
    simp only [mul_add, ← mul_assoc, h1, one_mul] at h3
    rw [h3]
    abel
  · intro e
    rw [e, mul_sub, ← mul_assoc, ← mul_assoc, h2, one_mul]
    abel

/-- A ring identity behind conjugation by a gauge transformation. -/
theorem conj_identity {R : Type*} [Ring R] (u w a a' φ : R) (hwu : w * u = 1) :
    u * (φ * a' - a' * φ) + (u * a' - a * u) * φ - u * φ * w * (u * a' - a * u) =
      (u * φ * w * a - a * (u * φ * w)) * u := by
  have e2 : u * φ * w * (u * a') = u * φ * a' := by
    rw [mul_assoc (u * φ), ← mul_assoc w, hwu, one_mul]
  have e3 : a * (u * φ * w) * u = a * (u * φ) := by
    rw [mul_assoc a, mul_assoc (u * φ), hwu, mul_one]
  rw [mul_sub (u * φ * w), e2, sub_mul (u * φ * w * a), e3]
  noncomm_ring

/-- Conjugation by a gauge transformation: if `h` carries `A` to `A'`, all values of `h` being
invertible, and `f` is a smooth function with `df = f A' - A' f`, then the function
`h f h⁻¹` satisfies the same equation for `A`. -/
theorem GaugeTransformation.deriv_conj_eq [CompleteSpace 𝔸] (h : GaugeTransformation I M G)
    {A A' : Connection I M G} (hh : ∀ x, IsUnit (h x)) (hc : h.Carries A A')
    (f : M → 𝔸) (hf : ContMDiff I 𝓘(ℝ, 𝔸) ∞ f)
    (hd : ∀ (x : M) (v : TangentSpace I x),
      NormedSpace.fromTangentSpace (f x) (mfderiv I 𝓘(ℝ, 𝔸) f x v) =
        f x * A' x ![v] - A' x ![v] * f x) :
    ContMDiff I 𝓘(ℝ, 𝔸) ∞ (fun x => h x * f x * Ring.inverse (h x)) ∧
      ∀ (x : M) (v : TangentSpace I x),
        NormedSpace.fromTangentSpace (h x * f x * Ring.inverse (h x))
            (mfderiv I 𝓘(ℝ, 𝔸) (fun x => h x * f x * Ring.inverse (h x)) x v) =
          h x * f x * Ring.inverse (h x) * A x ![v] -
            A x ![v] * (h x * f x * Ring.inverse (h x)) := by
  have hinv : ContMDiff I 𝓘(ℝ, 𝔸) ∞ (fun x => Ring.inverse (h x)) := by
    intro x
    obtain ⟨u, hu⟩ := hh x
    have h1 : ContDiffAt ℝ ∞ Ring.inverse (h.toFun x) := by
      rw [← hu]
      exact contDiffAt_ringInverse ℝ u
    exact h1.comp_contMDiffAt (h.smooth' x)
  have hhf : ContMDiff I 𝓘(ℝ, 𝔸) ∞ (fun x => h x * f x) :=
    contDiff_mul.comp_contMDiff (h.smooth'.prodMk_space hf)
  have hk : ContMDiff I 𝓘(ℝ, 𝔸) ∞ (fun x => h x * f x * Ring.inverse (h x)) :=
    contDiff_mul.comp_contMDiff (hhf.prodMk_space hinv)
  refine ⟨hk, fun x v => ?_⟩
  have hdh := (GaugeTransformation.carries_iff h A A' hh).mp hc x v
  have h1 : h x * Ring.inverse (h x) = 1 := Ring.mul_inverse_cancel _ (hh x)
  have h2 : Ring.inverse (h x) * h x = 1 := Ring.inverse_mul_cancel _ (hh x)
  -- the identity `k h = h f` and its derivative
  have hid : (fun y => h y * f y * Ring.inverse (h y)) * h.toFun = h.toFun * f := by
    funext y
    change h y * f y * Ring.inverse (h y) * h y = h y * f y
    rw [mul_assoc, Ring.inverse_mul_cancel _ (hh y), mul_one]
  have d1 := ((hk x).mdifferentiableAt (by simp)).hasMFDerivAt.mul'
    ((h.smooth' x).mdifferentiableAt (by simp)).hasMFDerivAt
  have d2 := ((h.smooth' x).mdifferentiableAt (by simp)).hasMFDerivAt.mul'
    ((hf x).mdifferentiableAt (by simp)).hasMFDerivAt
  rw [hid] at d1
  have hder := congrArg (fun L : TangentSpace I x →L[ℝ] 𝔸 => L v) (d1.mfderiv.symm.trans d2.mfderiv)
  set dk : 𝔸 := NormedSpace.fromTangentSpace (h x * f x * Ring.inverse (h x))
    (mfderiv I 𝓘(ℝ, 𝔸) (fun x => h x * f x * Ring.inverse (h x)) x v) with hdk
  have hder' : h x * f x * Ring.inverse (h x) *
        NormedSpace.fromTangentSpace (h x) (mfderiv I 𝓘(ℝ, 𝔸) h x v) + dk * h x =
      h x * NormedSpace.fromTangentSpace (f x) (mfderiv I 𝓘(ℝ, 𝔸) f x v) +
        NormedSpace.fromTangentSpace (h x) (mfderiv I 𝓘(ℝ, 𝔸) h x v) * f x := hder
  rw [hdh, hd x v] at hder'
  -- solve for `dk`
  have hsolve : dk * h x = (h x * f x * Ring.inverse (h x) * A x ![v] -
      A x ![v] * (h x * f x * Ring.inverse (h x))) * h x := by
    have e1 : dk * h x = h x * (f x * A' x ![v] - A' x ![v] * f x) +
        (h x * A' x ![v] - A x ![v] * h x) * f x -
        h x * f x * Ring.inverse (h x) * (h x * A' x ![v] - A x ![v] * h x) :=
      eq_sub_of_add_eq' hder'
    rw [e1]
    exact conj_identity (h x) (Ring.inverse (h x)) (A x ![v]) (A' x ![v]) (f x) h2
  have := congrArg (fun X => X * Ring.inverse (h x)) hsolve
  simpa only [mul_assoc, h1, mul_one] using this

/-- A ring identity behind conjugation by the inverse of a gauge transformation. -/
theorem conj_inv_identity {R : Type*} [Ring R] (u w a a' φ : R) (huw : u * w = 1) :
    (φ * a - a * φ) * u + φ * (u * a' - a * u) - (u * a' - a * u) * (w * φ * u) =
      u * (w * φ * u * a' - a' * (w * φ * u)) := by
  have e2 : a * u * (w * φ * u) = a * (φ * u) := by
    rw [mul_assoc w, ← mul_assoc (a * u), mul_assoc a, huw, mul_one]
  have e3 : u * (w * φ * u * a') = φ * u * a' := by
    rw [mul_assoc w, mul_assoc w, ← mul_assoc u, huw, one_mul, mul_assoc]
  rw [sub_mul (u * a'), e2, mul_sub u, e3]
  noncomm_ring

/-- Conjugation by the inverse of a gauge transformation: if `h` carries `A` to `A'`, all values
of `h` being invertible, and `f` is a smooth function with `df = f A - A f`, then the function
`h⁻¹ f h` satisfies the same equation for `A'`. -/
theorem GaugeTransformation.deriv_conj_inv_eq [CompleteSpace 𝔸] (h : GaugeTransformation I M G)
    {A A' : Connection I M G} (hh : ∀ x, IsUnit (h x)) (hc : h.Carries A A')
    (f : M → 𝔸) (hf : ContMDiff I 𝓘(ℝ, 𝔸) ∞ f)
    (hd : ∀ (x : M) (v : TangentSpace I x),
      NormedSpace.fromTangentSpace (f x) (mfderiv I 𝓘(ℝ, 𝔸) f x v) =
        f x * A x ![v] - A x ![v] * f x) :
    ContMDiff I 𝓘(ℝ, 𝔸) ∞ (fun x => Ring.inverse (h x) * f x * h x) ∧
      ∀ (x : M) (v : TangentSpace I x),
        NormedSpace.fromTangentSpace (Ring.inverse (h x) * f x * h x)
            (mfderiv I 𝓘(ℝ, 𝔸) (fun x => Ring.inverse (h x) * f x * h x) x v) =
          Ring.inverse (h x) * f x * h x * A' x ![v] -
            A' x ![v] * (Ring.inverse (h x) * f x * h x) := by
  have hinv : ContMDiff I 𝓘(ℝ, 𝔸) ∞ (fun x => Ring.inverse (h x)) := by
    intro x
    obtain ⟨u, hu⟩ := hh x
    have h1 : ContDiffAt ℝ ∞ Ring.inverse (h.toFun x) := by
      rw [← hu]
      exact contDiffAt_ringInverse ℝ u
    exact h1.comp_contMDiffAt (h.smooth' x)
  have hwf : ContMDiff I 𝓘(ℝ, 𝔸) ∞ (fun x => Ring.inverse (h x) * f x) :=
    contDiff_mul.comp_contMDiff (hinv.prodMk_space hf)
  have hk : ContMDiff I 𝓘(ℝ, 𝔸) ∞ (fun x => Ring.inverse (h x) * f x * h x) :=
    contDiff_mul.comp_contMDiff (hwf.prodMk_space h.smooth')
  refine ⟨hk, fun x v => ?_⟩
  have hdh := (GaugeTransformation.carries_iff h A A' hh).mp hc x v
  have h1 : h x * Ring.inverse (h x) = 1 := Ring.mul_inverse_cancel _ (hh x)
  have h2 : Ring.inverse (h x) * h x = 1 := Ring.inverse_mul_cancel _ (hh x)
  -- the identity `h k = f h` and its derivative
  have hid : h.toFun * (fun y => Ring.inverse (h y) * f y * h y) = f * h.toFun := by
    funext y
    change h y * (Ring.inverse (h y) * f y * h y) = f y * h y
    rw [mul_assoc (Ring.inverse (h y)), ← mul_assoc (h y), Ring.mul_inverse_cancel _ (hh y),
      one_mul]
  have d1 := ((h.smooth' x).mdifferentiableAt (by simp)).hasMFDerivAt.mul'
    ((hk x).mdifferentiableAt (by simp)).hasMFDerivAt
  have d2 := ((hf x).mdifferentiableAt (by simp)).hasMFDerivAt.mul'
    ((h.smooth' x).mdifferentiableAt (by simp)).hasMFDerivAt
  rw [hid] at d1
  have hder := congrArg (fun L : TangentSpace I x →L[ℝ] 𝔸 => L v) (d1.mfderiv.symm.trans d2.mfderiv)
  set dk : 𝔸 := NormedSpace.fromTangentSpace (Ring.inverse (h x) * f x * h x)
    (mfderiv I 𝓘(ℝ, 𝔸) (fun x => Ring.inverse (h x) * f x * h x) x v) with hdk
  have hder' : h x * dk + NormedSpace.fromTangentSpace (h x) (mfderiv I 𝓘(ℝ, 𝔸) h x v) *
        (Ring.inverse (h x) * f x * h x) =
      f x * NormedSpace.fromTangentSpace (h x) (mfderiv I 𝓘(ℝ, 𝔸) h x v) +
        NormedSpace.fromTangentSpace (f x) (mfderiv I 𝓘(ℝ, 𝔸) f x v) * h x := hder
  rw [hdh, hd x v] at hder'
  have hsolve : h x * dk = h x * (Ring.inverse (h x) * f x * h x * A' x ![v] -
      A' x ![v] * (Ring.inverse (h x) * f x * h x)) := by
    have e1 : h x * dk = f x * (h x * A' x ![v] - A x ![v] * h x) +
        (f x * A x ![v] - A x ![v] * f x) * h x -
        (h x * A' x ![v] - A x ![v] * h x) * (Ring.inverse (h x) * f x * h x) :=
      eq_sub_of_add_eq hder'
    rw [e1, ← conj_inv_identity (h x) (Ring.inverse (h x)) (A x ![v]) (A' x ![v]) (f x) h1]
    abel
  have := congrArg (fun X => Ring.inverse (h x) * X) hsolve
  simpa only [← mul_assoc, h2, one_mul] using this

/-- If `h` carries `A` to `A'` and `k` fixes `A'`, where `G` is a group, then `h k h⁻¹` is a gauge
transformation fixing `A`. -/
theorem GaugeTransformation.exists_carries_self_of_carries [CompleteSpace 𝔸]
    (hG : ∀ a ∈ G, IsUnit a ∧ Ring.inverse a ∈ G) {A A' : Connection I M G}
    (h : GaugeTransformation I M G) (hc : h.Carries A A') (k : GaugeTransformation I M G)
    (hk : k.Carries A' A') :
    ∃ g : GaugeTransformation I M G, g.Carries A A ∧
      ∀ x, g x = h x * k x * Ring.inverse (h x) := by
  have hh : ∀ x, IsUnit (h x) := fun x => (hG _ (h.mem' x)).1
  have hku : ∀ x, IsUnit (k x) := fun x => (hG _ (k.mem' x)).1
  obtain ⟨hsm, hd⟩ := GaugeTransformation.deriv_conj_eq h hh hc k k.smooth'
    ((GaugeTransformation.carries_self_iff k A' hku).mp hk)
  let g : GaugeTransformation I M G :=
    { toFun := fun x => h x * k x * Ring.inverse (h x)
      smooth' := hsm
      mem' := fun x => G.mul_mem (G.mul_mem (h.mem' x) (k.mem' x)) (hG _ (h.mem' x)).2
      isUnit' := fun x =>
        (hG _ (G.mul_mem (G.mul_mem (h.mem' x) (k.mem' x)) (hG _ (h.mem' x)).2)).1
      inverse_mem' := fun x =>
        (hG _ (G.mul_mem (G.mul_mem (h.mem' x) (k.mem' x)) (hG _ (h.mem' x)).2)).2 }
  exact ⟨g, (GaugeTransformation.carries_self_iff g A fun x => (hG _ (g.mem' x)).1).mpr hd,
    fun _ => rfl⟩

/-- If `h` carries `A` to `A'` and `k` fixes `A`, where `G` is a group, then `h⁻¹ k h` is a gauge
transformation fixing `A'`. -/
theorem GaugeTransformation.exists_carries_self_of_carries' [CompleteSpace 𝔸]
    (hG : ∀ a ∈ G, IsUnit a ∧ Ring.inverse a ∈ G) {A A' : Connection I M G}
    (h : GaugeTransformation I M G) (hc : h.Carries A A') (k : GaugeTransformation I M G)
    (hk : k.Carries A A) :
    ∃ g : GaugeTransformation I M G, g.Carries A' A' ∧
      ∀ x, g x = Ring.inverse (h x) * k x * h x := by
  have hh : ∀ x, IsUnit (h x) := fun x => (hG _ (h.mem' x)).1
  have hku : ∀ x, IsUnit (k x) := fun x => (hG _ (k.mem' x)).1
  obtain ⟨hsm, hd⟩ := GaugeTransformation.deriv_conj_inv_eq h hh hc k k.smooth'
    ((GaugeTransformation.carries_self_iff k A hku).mp hk)
  let g : GaugeTransformation I M G :=
    { toFun := fun x => Ring.inverse (h x) * k x * h x
      smooth' := hsm
      mem' := fun x => G.mul_mem (G.mul_mem (hG _ (h.mem' x)).2 (k.mem' x)) (h.mem' x)
      isUnit' := fun x =>
        (hG _ (G.mul_mem (G.mul_mem (hG _ (h.mem' x)).2 (k.mem' x)) (h.mem' x))).1
      inverse_mem' := fun x =>
        (hG _ (G.mul_mem (G.mul_mem (hG _ (h.mem' x)).2 (k.mem' x)) (h.mem' x))).2 }
  exact ⟨g, (GaugeTransformation.carries_self_iff g A' fun x => (hG _ (g.mem' x)).1).mpr hd,
    fun _ => rfl⟩

/-! ### Vanishing of the cohomology -/

/-- The cohomology of degree zero of the covariant derivative complex vanishes exactly when the
only smooth function `f` with values in the Lie algebra and `d_A f = 0` is zero. -/
theorem Connection.subsingleton_twistedCohomology_zero_iff (A : Connection I M G) :
    Subsingleton (A.twistedCohomology 0) ↔
      ∀ η ∈ lieAlgebraForms I M G 0, A.covariantExtDeriv η = 0 → η = 0 := by
  have hbot : (A.coboundaries 0).comap ((lieAlgebraForms I M G 0).subtype ∘ₗ
      (LinearMap.ker (A.covariantExtDerivLinear 0)).subtype) = ⊥ := by
    rw [eq_bot_iff]
    intro η hη
    have h0 : (η : lieAlgebraForms I M G 0).1 = 0 := (Submodule.mem_bot ℝ).mp hη
    exact (Submodule.mem_bot ℝ).mpr (Subtype.ext (Subtype.ext h0))
  constructor
  · intro hs η hη hd
    have hker : (⟨η, hη⟩ : lieAlgebraForms I M G 0) ∈ LinearMap.ker (A.covariantExtDerivLinear 0) :=
      LinearMap.mem_ker.mpr hd
    have h0 := hs.elim (Submodule.Quotient.mk ⟨⟨η, hη⟩, hker⟩ : A.twistedCohomology 0)
      (Submodule.Quotient.mk 0)
    have h1 := (Submodule.Quotient.eq _).mp h0
    rw [hbot, Submodule.mem_bot, sub_zero] at h1
    exact congrArg (fun z : LinearMap.ker (A.covariantExtDerivLinear 0) => z.1.1) h1
  · intro h
    have hs : Subsingleton (LinearMap.ker (A.covariantExtDerivLinear 0)) :=
      ⟨fun a b => Subtype.ext (Subtype.ext ((h _ a.1.2 (LinearMap.mem_ker.mp a.2)).trans
        (h _ b.1.2 (LinearMap.mem_ker.mp b.2)).symm))⟩
    exact (Submodule.Quotient.mk_surjective _).subsingleton

/-- The cohomology of degree zero of the covariant derivative complex vanishes exactly when every
smooth function `f` with values in the Lie algebra and `df = f A - A f` is zero. -/
theorem Connection.subsingleton_twistedCohomology_zero_iff_function (A : Connection I M G) :
    Subsingleton (A.twistedCohomology 0) ↔
      ∀ f : M → 𝔸, ContMDiff I 𝓘(ℝ, 𝔸) ∞ f →
        (∀ x, f x ∈ Submodule.span ℝ (lieAlgebra G)) →
        (∀ (x : M) (v : TangentSpace I x),
          NormedSpace.fromTangentSpace (f x) (mfderiv I 𝓘(ℝ, 𝔸) f x v) =
            f x * A x ![v] - A x ![v] * f x) → ∀ x, f x = 0 := by
  rw [Connection.subsingleton_twistedCohomology_zero_iff]
  constructor
  · intro h f hf hG hd x
    have hmem : (fun y : M => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y)
        (Fin 0) (f y)) ∈ lieAlgebraForms I M G 0 :=
      ⟨(Manifold.isSmoothForm_constOfIsEmpty_iff f).mpr hf, fun y _ => hG y⟩
    have hzero := h _ hmem (by
      funext y
      ext v
      have hv : v = ![v 0] := by
        funext i
        fin_cases i
        rfl
      rw [hv, Connection.covariantExtDeriv_constOfIsEmpty_apply A f y
        ((hf y).mdifferentiableAt (by simp)) (v 0), hd y (v 0)]
      simp)
    have := congrArg (fun η : (y : M) → TangentSpace I y [⋀^Fin 0]→L[ℝ] 𝔸 => η x ![]) hzero
    exact this
  · intro h η hη hd
    rw [Manifold.eq_constOfIsEmpty η] at hη hd ⊢
    have hf : ContMDiff I 𝓘(ℝ, 𝔸) ∞ fun x => η x ![] :=
      (Manifold.isSmoothForm_constOfIsEmpty_iff _).mp hη.1
    have hzero := h (fun x => η x ![]) hf (fun x => hη.2 x ![]) (by
      intro x v
      have h1 := Connection.covariantExtDeriv_constOfIsEmpty_apply A (fun x => η x ![]) x
        ((hf x).mdifferentiableAt (by simp)) v
      rw [hd] at h1
      have h2 : NormedSpace.fromTangentSpace (η x ![])
          (mfderiv I 𝓘(ℝ, 𝔸) (fun x => η x ![]) x v) +
            (A x ![v] * η x ![] - η x ![] * A x ![v]) = 0 := h1.symm
      rw [add_eq_zero_iff_eq_neg] at h2
      rw [h2]
      abel)
    funext x
    rw [hzero x]
    ext v
    rfl

/-- The cohomology of positive degree of the covariant derivative complex vanishes exactly when
every closed form with values in the Lie algebra is `d_A` of a form with values in the Lie
algebra. -/
theorem Connection.subsingleton_twistedCohomology_succ_iff (A : Connection I M G) (k : ℕ) :
    Subsingleton (A.twistedCohomology (k + 1)) ↔
      ∀ η ∈ lieAlgebraForms I M G (k + 1), A.covariantExtDeriv η = 0 →
        ∃ ζ ∈ lieAlgebraForms I M G k, A.covariantExtDeriv ζ = η := by
  constructor
  · intro hs η hη hd
    have hker : (⟨η, hη⟩ : lieAlgebraForms I M G (k + 1)) ∈
        LinearMap.ker (A.covariantExtDerivLinear (k + 1)) := LinearMap.mem_ker.mpr hd
    have h0 := hs.elim (Submodule.Quotient.mk ⟨⟨η, hη⟩, hker⟩ : A.twistedCohomology (k + 1))
      (Submodule.Quotient.mk 0)
    have h1 := (Submodule.Quotient.eq _).mp h0
    rw [sub_zero] at h1
    obtain ⟨ζ, hζ⟩ := h1
    exact ⟨ζ.1, ζ.2, hζ⟩
  · intro h
    refine ⟨fun a b => ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    obtain ⟨ζ, hζ, hd⟩ := h (x - y).1.1 (x - y).1.2 (LinearMap.mem_ker.mp (x - y).2)
    exact (Submodule.Quotient.eq _).mpr ⟨⟨ζ, hζ⟩, hd⟩

/-! ### The cohomology of degree zero as a space of functions -/

/-- The values of the closed forms of degree zero of the covariant derivative complex, as a
linear map into the functions on the manifold. -/
def Connection.closedFunctionsMap (A : Connection I M G) :
    LinearMap.ker (A.covariantExtDerivLinear 0) →ₗ[ℝ] (M → 𝔸) where
  toFun η := fun x => η.1.1 x ![]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The space of the smooth functions `f` with values in the Lie algebra and `d_A f = 0`, that is
`df = f A - A f`: the parallel sections of the adjoint bundle. -/
def Connection.parallelFunctions (A : Connection I M G) : Submodule ℝ (M → 𝔸) :=
  LinearMap.range A.closedFunctionsMap

/-- A function lies in `Gauge.Connection.parallelFunctions` exactly when it is smooth, takes its
values in the Lie algebra and satisfies `df = f A - A f`. -/
theorem Connection.mem_parallelFunctions_iff (A : Connection I M G) (f : M → 𝔸) :
    f ∈ A.parallelFunctions ↔ ContMDiff I 𝓘(ℝ, 𝔸) ∞ f ∧
      (∀ x, f x ∈ Submodule.span ℝ (lieAlgebra G)) ∧
      ∀ (x : M) (v : TangentSpace I x),
        NormedSpace.fromTangentSpace (f x) (mfderiv I 𝓘(ℝ, 𝔸) f x v) =
          f x * A x ![v] - A x ![v] * f x := by
  have key : ∀ f : M → 𝔸, ContMDiff I 𝓘(ℝ, 𝔸) ∞ f →
      (A.covariantExtDeriv (fun y : M => ContinuousAlternatingMap.constOfIsEmpty ℝ
        (TangentSpace I y) (Fin 0) (f y)) = 0 ↔
      ∀ (x : M) (v : TangentSpace I x),
        NormedSpace.fromTangentSpace (f x) (mfderiv I 𝓘(ℝ, 𝔸) f x v) =
          f x * A x ![v] - A x ![v] * f x) := by
    intro f hf
    constructor
    · intro hd x v
      have h1 := Connection.covariantExtDeriv_constOfIsEmpty_apply A f x
        ((hf x).mdifferentiableAt (by simp)) v
      rw [hd] at h1
      have h2 : NormedSpace.fromTangentSpace (f x) (mfderiv I 𝓘(ℝ, 𝔸) f x v) +
          (A x ![v] * f x - f x * A x ![v]) = 0 := h1.symm
      rw [add_eq_zero_iff_eq_neg] at h2
      rw [h2]
      abel
    · intro hd
      funext y
      refine ContinuousAlternatingMap.ext fun v => ?_
      have hv : v = ![v 0] := by
        funext i
        fin_cases i
        rfl
      rw [hv, Connection.covariantExtDeriv_constOfIsEmpty_apply A f y
        ((hf y).mdifferentiableAt (by simp)) (v 0), hd y (v 0)]
      simp
  constructor
  · rintro ⟨η, rfl⟩
    have hη := η.1.2
    have hd : A.covariantExtDeriv η.1.1 = 0 := LinearMap.mem_ker.mp η.2
    rw [Manifold.eq_constOfIsEmpty η.1.1] at hη hd
    have hf : ContMDiff I 𝓘(ℝ, 𝔸) ∞ fun x => η.1.1 x ![] :=
      (Manifold.isSmoothForm_constOfIsEmpty_iff _).mp hη.1
    exact ⟨hf, fun x => hη.2 x ![], (key _ hf).mp hd⟩
  · rintro ⟨hf, hG, hd⟩
    have hmem : (fun y : M => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y)
        (Fin 0) (f y)) ∈ lieAlgebraForms I M G 0 :=
      ⟨(Manifold.isSmoothForm_constOfIsEmpty_iff f).mpr hf, fun y _ => hG y⟩
    exact ⟨⟨⟨_, hmem⟩, LinearMap.mem_ker.mpr ((key f hf).mpr hd)⟩, rfl⟩

/-- The cohomology of degree zero of the covariant derivative complex is the space of parallel
sections: the smooth functions `f` with values in the Lie algebra and `df = f A - A f`. -/
def Connection.twistedCohomologyZeroEquiv (A : Connection I M G) :
    A.twistedCohomology 0 ≃ₗ[ℝ] A.parallelFunctions :=
  (Submodule.quotEquivOfEqBot _ (by
    rw [eq_bot_iff]
    intro η hη
    have h0 : (η : lieAlgebraForms I M G 0).1 = 0 := (Submodule.mem_bot ℝ).mp hη
    exact (Submodule.mem_bot ℝ).mpr (Subtype.ext (Subtype.ext h0)))).trans
    (LinearEquiv.ofInjective A.closedFunctionsMap (by
      intro η η' h
      refine Subtype.ext (Subtype.ext ?_)
      rw [Manifold.eq_constOfIsEmpty η.1.1, Manifold.eq_constOfIsEmpty η'.1.1]
      funext x
      exact congrArg _ (congrFun h x)))

/-- A constant function whose value lies in the Lie algebra and commutes with all the values of
the connection form is a parallel section. -/
theorem Connection.const_mem_parallelFunctions (A : Connection I M G) {X : 𝔸}
    (hX : X ∈ Submodule.span ℝ (lieAlgebra G))
    (hA : ∀ (x : M) (v : TangentSpace I x), X * A x ![v] = A x ![v] * X) :
    (fun _ : M => X) ∈ A.parallelFunctions := by
  rw [A.mem_parallelFunctions_iff]
  refine ⟨contMDiff_const, fun _ => hX, fun x v => ?_⟩
  have h0 : mfderiv I 𝓘(ℝ, 𝔸) (fun _ : M => X) x = 0 := mfderiv_const
  rw [h0]
  change (0 : 𝔸) = X * A x ![v] - A x ![v] * X
  rw [hA, sub_self]

/-- The real span of the Lie algebra of `G` is stable under conjugation by an invertible element
of `G` whose inverse lies in `G`. -/
theorem units_conj_mem_span_lieAlgebra [CompleteSpace 𝔸] (u : 𝔸ˣ) (hu : (u : 𝔸) ∈ G)
    (hu' : ((u⁻¹ : 𝔸ˣ) : 𝔸) ∈ G) {X : 𝔸} (hX : X ∈ Submodule.span ℝ (lieAlgebra G)) :
    (u : 𝔸) * X * ((u⁻¹ : 𝔸ˣ) : 𝔸) ∈ Submodule.span ℝ (lieAlgebra G) := by
  have hlin : ∀ X : 𝔸, (u : 𝔸) * X * ((u⁻¹ : 𝔸ˣ) : 𝔸) =
      (ContinuousLinearMap.mulLeftRight ℝ 𝔸 (u : 𝔸) ((u⁻¹ : 𝔸ˣ) : 𝔸)) X := fun X => by simp
  rw [hlin]
  refine Submodule.span_induction (p := fun X _ =>
    (ContinuousLinearMap.mulLeftRight ℝ 𝔸 (u : 𝔸) ((u⁻¹ : 𝔸ˣ) : 𝔸)) X ∈
      Submodule.span ℝ (lieAlgebra G)) ?_ ?_ ?_ ?_ hX
  · intro Y hY
    refine Submodule.subset_span fun t => ?_
    let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
    rw [← hlin, ← smul_mul_assoc, ← mul_smul_comm, NormedSpace.exp_units_conj]
    exact G.mul_mem (G.mul_mem hu (hY t)) hu'
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro Y Z _ _ hY hZ
    rw [map_add]
    exact Submodule.add_mem _ hY hZ
  · intro c Y _ hY
    rw [map_smul]
    exact Submodule.smul_mem _ c hY

/-- If the gauge transformation `h` carries `A` to `A'`, where `G` is a group, conjugation by `h`
is a linear isomorphism from the parallel sections for `A` onto the parallel sections for `A'`:
it sends `f` to `h⁻¹ f h`. -/
def GaugeTransformation.parallelFunctionsEquiv [CompleteSpace 𝔸]
    (hG : ∀ a ∈ G, IsUnit a ∧ Ring.inverse a ∈ G) (h : GaugeTransformation I M G)
    {A A' : Connection I M G} (hc : h.Carries A A') :
    A.parallelFunctions ≃ₗ[ℝ] A'.parallelFunctions where
  toFun f := ⟨fun x => Ring.inverse (h x) * f.1 x * h x, by
    obtain ⟨hf, hmem, hd⟩ := (A.mem_parallelFunctions_iff f.1).mp f.2
    obtain ⟨hsm, hd'⟩ := GaugeTransformation.deriv_conj_inv_eq h (fun x => (hG _ (h.mem' x)).1) hc
      f.1 hf hd
    refine (A'.mem_parallelFunctions_iff _).mpr ⟨hsm, fun x => ?_, hd'⟩
    obtain ⟨u, hu⟩ := (hG _ (h.mem' x)).1
    have hinv : Ring.inverse (h x) = ((u⁻¹ : 𝔸ˣ) : 𝔸) := by
      rw [← hu, Ring.inverse_unit]
    have hmemu : (u : 𝔸) ∈ G := hu ▸ h.mem' x
    have hmemu' : ((u⁻¹ : 𝔸ˣ) : 𝔸) ∈ G := hinv ▸ (hG _ (h.mem' x)).2
    have := units_conj_mem_span_lieAlgebra u⁻¹ hmemu' (by rwa [inv_inv]) (hmem x)
    rw [inv_inv] at this
    rw [hinv]
    change ((u⁻¹ : 𝔸ˣ) : 𝔸) * f.1 x * h.toFun x ∈ _
    rw [← hu]
    exact this⟩
  invFun f := ⟨fun x => h x * f.1 x * Ring.inverse (h x), by
    obtain ⟨hf, hmem, hd⟩ := (A'.mem_parallelFunctions_iff f.1).mp f.2
    obtain ⟨hsm, hd'⟩ := GaugeTransformation.deriv_conj_eq h (fun x => (hG _ (h.mem' x)).1) hc
      f.1 hf hd
    refine (A.mem_parallelFunctions_iff _).mpr ⟨hsm, fun x => ?_, hd'⟩
    obtain ⟨u, hu⟩ := (hG _ (h.mem' x)).1
    have hinv : Ring.inverse (h x) = ((u⁻¹ : 𝔸ˣ) : 𝔸) := by
      rw [← hu, Ring.inverse_unit]
    have hmemu : (u : 𝔸) ∈ G := hu ▸ h.mem' x
    have hmemu' : ((u⁻¹ : 𝔸ˣ) : 𝔸) ∈ G := hinv ▸ (hG _ (h.mem' x)).2
    have := units_conj_mem_span_lieAlgebra u hmemu hmemu' (hmem x)
    rw [hinv]
    change h.toFun x * f.1 x * ((u⁻¹ : 𝔸ˣ) : 𝔸) ∈ _
    rw [← hu]
    exact this⟩
  map_add' f g := by
    refine Subtype.ext (funext fun x => ?_)
    change Ring.inverse (h x) * (f.1 x + g.1 x) * h x =
      Ring.inverse (h x) * f.1 x * h x + Ring.inverse (h x) * g.1 x * h x
    rw [mul_add, add_mul]
  map_smul' c f := by
    refine Subtype.ext (funext fun x => ?_)
    change Ring.inverse (h x) * (c • f.1 x) * h x = c • (Ring.inverse (h x) * f.1 x * h x)
    rw [mul_smul_comm, smul_mul_assoc]
  left_inv f := by
    refine Subtype.ext (funext fun x => ?_)
    have h1 : h x * Ring.inverse (h x) = 1 := Ring.mul_inverse_cancel _ (hG _ (h.mem' x)).1
    change h x * (Ring.inverse (h x) * f.1 x * h x) * Ring.inverse (h x) = f.1 x
    rw [mul_assoc (Ring.inverse (h x)), ← mul_assoc (h x), h1, one_mul, mul_assoc, h1, mul_one]
  right_inv f := by
    refine Subtype.ext (funext fun x => ?_)
    have h2 : Ring.inverse (h x) * h x = 1 := Ring.inverse_mul_cancel _ (hG _ (h.mem' x)).1
    change Ring.inverse (h x) * (h x * f.1 x * Ring.inverse (h x)) * h x = f.1 x
    rw [mul_assoc (h x), ← mul_assoc (Ring.inverse (h x)), h2, one_mul, mul_assoc, h2, mul_one]

open SU2Rep

/-! ### Gauge transformations fixing an `SU(2)`-connection -/

/-- If the cohomology of degree zero of an `SU(2)`-connection `A` vanishes, every gauge
transformation fixing `A` takes only the values `1` and `-1`. -/
theorem GaugeTransformation.eq_one_or_neg_one_of_subsingleton
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hs : Subsingleton (A.twistedCohomology 0))
    (g : GaugeTransformation I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) (hg : g.Carries A A)
    (x : M) : g x = 1 ∨ g x = -1 := by
  have hunit : ∀ y, IsUnit (g y) := fun y => isUnit_of_mem_specialUnitaryGroup (g.mem' y)
  have hd := (GaugeTransformation.carries_self_iff g A hunit).mp hg
  have hzero := (Connection.subsingleton_twistedCohomology_zero_iff_function A).mp hs
    (fun y => vecPart (g y)) (vecPartCLM.contMDiff.comp g.smooth')
    (fun y => by
      rw [span_lieAlgebra_specialUnitaryGroup_two]
      exact vecPart_mem _)
    (fun y v => by
      have hm : mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (fun y => vecPart (g y)) y =
          vecPartCLM.comp (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) g y) :=
        (vecPartCLM.hasMFDerivAt.comp y
          ((g.smooth' y).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
      rw [hm]
      change vecPart (NormedSpace.fromTangentSpace (g y)
        (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) g y v)) = _
      rw [hd y v]
      have hA : A y ![v] ∈ su2 := by
        have := A.mem_lieAlgebra' y ![v]
        rwa [lieAlgebra_specialUnitaryGroup_two] at this
      have hdecomp := eq_smul_one_add_vecPart ⟨g y, g.mem' y⟩
      have hcomm : g y * A y ![v] - A y ![v] * g y =
          vecPart (g y) * A y ![v] - A y ![v] * vecPart (g y) := by
        change (⟨g y, g.mem' y⟩ : Matrix.specialUnitaryGroup (Fin 2) ℂ).1 * A y ![v] -
          A y ![v] * (⟨g y, g.mem' y⟩ : Matrix.specialUnitaryGroup (Fin 2) ℂ).1 = _
        rw [hdecomp]
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
        abel
      rw [hcomm]
      exact vecPart_of_mem_su2 (mul_sub_mul_mem_su2 (vecPart_mem _) hA))
    x
  exact (vecPart_eq_zero_iff ⟨g x, g.mem' x⟩).mp hzero

/-- On a connected manifold, a function `f` with values in `su(2)` and `df = f A - A f` has
constant square. -/
theorem mul_self_eq_of_deriv_eq [PreconnectedSpace M]
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (f : M → Matrix (Fin 2) (Fin 2) ℂ) (hf : ContMDiff I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ f)
    (hmem : ∀ x, f x ∈ su2)
    (hd : ∀ (x : M) (v : TangentSpace I x),
      NormedSpace.fromTangentSpace (f x) (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) f x v) =
        f x * A x ![v] - A x ![v] * f x) (x y : M) :
    f x * f x = f y * f y := by
  have hmul : ContMDiff I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ (fun z => f z * f z) :=
    (contDiff_mul (𝕜 := ℝ) (𝔸 := Matrix (Fin 2) (Fin 2) ℂ)).comp_contMDiff (hf.prodMk_space hf)
  have hsmooth : Manifold.IsSmoothForm I (fun z : M => ContinuousAlternatingMap.constOfIsEmpty ℝ
      (TangentSpace I z) (Fin 0) (f z * f z)) :=
    (Manifold.isSmoothForm_constOfIsEmpty_iff _).mpr hmul
  refine Manifold.eq_of_extDeriv_eq_zero hsmooth ?_ x y
  funext z
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hv : v = ![v 0] := by
    funext i
    fin_cases i
    rfl
  have hfz : HasMFDerivAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) f z
      (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) f z) :=
    ((hf z).mdifferentiableAt (by simp)).hasMFDerivAt
  have hm : mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (fun z => f z * f z) z = _ :=
    (hfz.mul' hfz).mfderiv
  rw [hv, Manifold.extDeriv_constOfIsEmpty_apply (fun z => f z * f z) z
    ((hmul z).mdifferentiableAt (by simp)) (v 0), hm]
  change f z * NormedSpace.fromTangentSpace (f z)
      (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) f z (v 0)) +
    NormedSpace.fromTangentSpace (f z)
      (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) f z (v 0)) * f z = 0
  rw [hd z (v 0)]
  obtain ⟨a, b, c, habc⟩ := mem_su2_iff_exists.mp (hmem z)
  have hsq := su2Mat_mul_self a b c
  rw [← habc] at hsq
  calc f z * (f z * A z ![v 0] - A z ![v 0] * f z) + (f z * A z ![v 0] - A z ![v 0] * f z) * f z
      = f z * f z * A z ![v 0] - A z ![v 0] * (f z * f z) := by
        simp only [mul_sub, sub_mul, mul_assoc]
        abel
    _ = 0 := by
        rw [hsq]
        simp

/-- On a connected manifold, a non-zero function `f` with values in `su(2)` and `df = f A - A f`
gives a gauge transformation that fixes the `SU(2)`-connection `A` and is neither `1` nor `-1`. -/
theorem GaugeTransformation.exists_carries_self_of_deriv_eq [PreconnectedSpace M]
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (f : M → Matrix (Fin 2) (Fin 2) ℂ) (hf : ContMDiff I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ f)
    (hmem : ∀ x, f x ∈ su2)
    (hd : ∀ (x : M) (v : TangentSpace I x),
      NormedSpace.fromTangentSpace (f x) (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) f x v) =
        f x * A x ![v] - A x ![v] * f x) (x₀ : M) (h0 : f x₀ ≠ 0) :
    ∃ g : GaugeTransformation I M (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      g.Carries A A ∧ g x₀ ≠ 1 ∧ g x₀ ≠ -1 := by
  obtain ⟨a₀, b₀, c₀, h₀⟩ := mem_su2_iff_exists.mp (hmem x₀)
  set N : ℝ := a₀ * a₀ + b₀ * b₀ + c₀ * c₀ with hN
  have hNpos : 0 < N := by
    have hne : ¬ (a₀ = 0 ∧ b₀ = 0 ∧ c₀ = 0) := fun h => h0 (h₀.trans (su2Mat_eq_zero_iff.mpr h))
    by_contra hle
    apply hne
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [mul_self_nonneg a₀, mul_self_nonneg b₀, mul_self_nonneg c₀]
  set s : ℝ := (Real.sqrt N)⁻¹ with hs
  have hss : s * s * N = 1 := by
    have h1 : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNpos.le
    have h2 : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
    calc s * s * N = (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ * (Real.sqrt N * Real.sqrt N) := by
          rw [h1]
      _ = 1 := by
          field_simp
  have hnorm : ∀ x (a b c : ℝ), f x = su2Mat a b c → a * a + b * b + c * c = N := by
    intro x a b c hx
    have hsq := mul_self_eq_of_deriv_eq A f hf hmem hd x x₀
    rw [hx, h₀, su2Mat_mul_self, su2Mat_mul_self] at hsq
    have h00 := congrFun (congrFun hsq 0) 0
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, Complex.real_smul, mul_one] at h00
    have h01 := Complex.ofReal_injective h00
    rw [hN]
    linarith
  have hmemG : ∀ x, s • f x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    intro x
    obtain ⟨a, b, c, hx⟩ := mem_su2_iff_exists.mp (hmem x)
    rw [hx, smul_su2Mat]
    apply su2Mat_mem_specialUnitaryGroup
    have := hnorm x a b c hx
    calc s * a * (s * a) + s * b * (s * b) + s * c * (s * c)
        = s * s * (a * a + b * b + c * c) := by ring
      _ = 1 := by rw [this, hss]
  let g : GaugeTransformation I M (Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
    { toFun := fun x => s • f x
      smooth' := ((s • ContinuousLinearMap.id ℝ (Matrix (Fin 2) (Fin 2) ℂ)).contMDiff).comp hf
      mem' := hmemG
      isUnit' := fun x => (isUnit_and_inverse_mem_specialUnitaryGroup (hmemG x)).1
      inverse_mem' := fun x => (isUnit_and_inverse_mem_specialUnitaryGroup (hmemG x)).2 }
  refine ⟨g, ?_, ?_, ?_⟩
  · rw [GaugeTransformation.carries_self_iff g A fun y =>
      isUnit_of_mem_specialUnitaryGroup (hmemG y)]
    intro x v
    have hm : mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (s • f) x =
        s • mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) f x :=
      const_smul_mfderiv ((hf x).mdifferentiableAt (by simp)) s
    change NormedSpace.fromTangentSpace (s • f x)
      (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (s • f) x v) = s • f x * A x ![v] -
        A x ![v] * s • f x
    rw [hm]
    change s • NormedSpace.fromTangentSpace (f x)
      (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) f x v) = _
    rw [hd x v, smul_sub, smul_mul_assoc, mul_smul_comm]
  · intro h1
    have hmem1 : s • f x₀ ∈ su2 := su2.smul_mem s (hmem x₀)
    exact one_not_mem_su2 (h1 ▸ hmem1)
  · intro h1
    have hmem1 : s • f x₀ ∈ su2 := su2.smul_mem s (hmem x₀)
    have hneg : -(s • f x₀) ∈ su2 := su2.neg_mem hmem1
    have h2 : -(s • f x₀) = 1 := by
      change s • f x₀ = -1 at h1
      rw [h1, neg_neg]
    exact one_not_mem_su2 (h2 ▸ hneg)

/-- On a connected manifold, every gauge transformation fixing the `SU(2)`-connection `A` has its
values in the centre of `SU(2)` exactly when the cohomology of degree zero of `A` vanishes. -/
theorem GaugeTransformation.forall_carries_self_central_iff [PreconnectedSpace M]
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :
    (∀ g : GaugeTransformation I M (Matrix.specialUnitaryGroup (Fin 2) ℂ), g.Carries A A →
      ∀ x : M, ∀ h ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, g x * h = h * g x) ↔
      Subsingleton (A.twistedCohomology 0) := by
  constructor
  · intro hirr
    rw [Connection.subsingleton_twistedCohomology_zero_iff_function]
    intro f hf hmem hd x₀
    by_contra h0
    have hmem' : ∀ x, f x ∈ su2 := fun x => by
      have := hmem x
      rwa [span_lieAlgebra_specialUnitaryGroup_two] at this
    obtain ⟨g, hg, h1, h2⟩ :=
      GaugeTransformation.exists_carries_self_of_deriv_eq A f hf hmem' hd x₀ h0
    rcases (forall_commute_specialUnitaryGroup_iff (g.mem' x₀)).mp (hirr g hg x₀) with h | h
    · exact h1 h
    · exact h2 h
  · intro hs g hg x
    exact (forall_commute_specialUnitaryGroup_iff (g.mem' x)).mpr
      (GaugeTransformation.eq_one_or_neg_one_of_subsingleton A hs g hg x)

/-- On a connected manifold, a parallel section for an `SU(2)`-connection that vanishes at a point
vanishes everywhere: the evaluation at a point embeds the parallel sections into the Lie
algebra. -/
theorem Connection.eq_zero_of_mem_parallelFunctions [PreconnectedSpace M]
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    {f : M → Matrix (Fin 2) (Fin 2) ℂ} (hf : f ∈ A.parallelFunctions) {x₀ : M} (h0 : f x₀ = 0)
    (x : M) : f x = 0 := by
  obtain ⟨hsm, hmem, hd⟩ := (A.mem_parallelFunctions_iff f).mp hf
  have hmem' : ∀ x, f x ∈ su2 := fun x => by
    have := hmem x
    rwa [span_lieAlgebra_specialUnitaryGroup_two] at this
  have hsq := mul_self_eq_of_deriv_eq A f hsm hmem' hd x x₀
  rw [h0, mul_zero] at hsq
  obtain ⟨a, b, c, habc⟩ := mem_su2_iff_exists.mp (hmem' x)
  rw [habc, su2Mat_mul_self] at hsq
  have h00 := congrFun (congrFun hsq 0) 0
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, Complex.real_smul, mul_one,
    Matrix.zero_apply] at h00
  have h01 : -(a * a + b * b + c * c) = 0 := by exact_mod_cast h00
  rw [habc, su2Mat_eq_zero_iff]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c]

/-- On a connected manifold, the dimension of the cohomology of degree zero of an
`SU(2)`-connection is the dimension of the space of the values at a point `x₀` of its parallel
sections. -/
theorem Connection.finrank_twistedCohomology_zero_eq_finrank_map [PreconnectedSpace M]
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) (x₀ : M) :
    Module.finrank ℝ (A.twistedCohomology 0) = Module.finrank ℝ (A.parallelFunctions.map
      (LinearMap.proj x₀ : (M → Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)) := by
  have hinj : Function.Injective ((LinearMap.proj x₀ :
      (M → Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ).domRestrict
        A.parallelFunctions) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro f hf
    have h0 : f.1 x₀ = 0 := LinearMap.mem_ker.mp hf
    exact (Submodule.mem_bot ℝ).mpr (Subtype.ext (funext fun x =>
      A.eq_zero_of_mem_parallelFunctions f.2 h0 x))
  rw [A.twistedCohomologyZeroEquiv.finrank_eq, ← LinearMap.finrank_range_of_inj hinj,
    LinearMap.range_domRestrict]

end Gauge
