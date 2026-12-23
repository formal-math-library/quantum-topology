/-
Homogeneous coordinates on the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Cone
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Homogeneous
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Topology
import Canon.Lemmas.FurtherTheory.Faithful.Sections.Basic
import Canon.Lemmas.Supplements.PrequantumIntegrality.Irreducible

/-!
# Homogeneous coordinates on the moduli space

For one complex structure let `m` holomorphic sections of the prequantum line bundle have no common
zero and, off the zeros of one of them, separate the points of the moduli space, be immersive over
the irreducible locus, and satisfy a polynomial equation over the reducible points.  If `2 (m - 1)`
is the dimension of the moduli space, every point of the projective space of dimension `m - 1` is
one of the moduli space, and the holomorphic sections of the powers of the line bundle are the
homogeneous polynomials in the coordinates.

## Main definitions and results

* `FurtherTheory.Faithful.ProjectiveFrame`
* `FurtherTheory.Faithful.ProjectiveFrame.exists_eq_smul`
* `FurtherTheory.Faithful.ProjectiveFrame.exists_isHomogeneous`
-/

open FlatConnection QuantumRep.SUn Filter Topology Module
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

/-- Homogeneous coordinates of the moduli space for the complex structure of `h`: `m` holomorphic
sections of the prequantum line bundle without common zero.  Off the zeros of the coordinate `base`,
which are nowhere dense, they separate the points of the moduli space, are immersive over the
irreducible locus, and satisfy a homogeneous equation over the reducible points. -/
structure ProjectiveFrame (Q : QuantumModuli g n d) (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (hh : IsTeichmullerPoint h) (m : ℕ) where
  /-- The sections, as functions on the circle bundle. -/
  toFun : Q.Total → Fin m → ℂ
  /-- The coordinate off whose zeros the others are coordinates of the moduli space. -/
  base : Fin m
  continuous_toFun : Continuous toFun
  mem_verlindeFibre : ∀ i, (fun p : IrrTotal Q => toFun p.1 i) ∈ Q.verlindeFibre 1 h hh
  ne_zero : ∀ p, toFun p ≠ 0
  dense_base : Dense {p | toFun p base ≠ 0}
  proj_eq : ∀ p q (a : ℂ), toFun p base ≠ 0 → toFun q = a • toFun p → Q.proj q = Q.proj p
  dproj_eq_zero : ∀ (p : IrrTotal Q) (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) (a : ℂ),
    toFun p.1 base ≠ 0 →
    (∀ i, (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) (fun q : IrrTotal Q => toFun q.1 i) p v) : ℂ)
      = a * toFun p.1 i) → Q.dproj p v = 0
  exists_polynomial : ∃ (l : ℕ) (F : MvPolynomial (Fin m) ℂ), F ≠ 0 ∧ F.IsHomogeneous l ∧
    ∀ p, Q.proj p ∉ irreducibleModuli g n d → toFun p base ≠ 0 → MvPolynomial.eval (toFun p) F = 0

variable (Q : QuantumModuli g n d)

/-- The vertical vector of the circle bundle on which the connection takes the value one. -/
theorem exists_vertical (p : IrrTotal Q) : ∃ e, Q.dproj p e = 0 ∧ Q.θ p e = 1 := by
  let := Q.charted
  let := Q.isManifold
  let rot : ℝ → IrrTotal Q := fun t =>
    ⟨Circle.exp t • p.1, ((Q.proj_eq_iff _ _).2 ⟨_, rfl⟩) ▸ p.2⟩
  have hrot : ContMDiff 𝓘(ℝ) (𝓡 (moduliDim g n + 1)) ∞ rot :=
    Q.contMDiff_rotation.comp (contMDiff_id.prodMk contMDiff_const (f := fun t : ℝ => t))
  refine ⟨mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n + 1)) rot 0 (1 : ℝ), ?_, Q.θ_vertical p⟩
  have hp : MDifferentiable (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) Q.projIrr :=
    Q.contMDiff_proj.mdifferentiable (by simp)
  have h1 := mfderiv_comp (0 : ℝ) (hp (rot 0)) (hrot.mdifferentiable (by simp) 0)
  have h2 : Q.projIrr ∘ rot = fun _ => Q.projIrr p := funext fun t =>
    Subtype.ext ((Q.proj_eq_iff _ _).2 ⟨Circle.exp t, rfl⟩).symm
  rw [h2, mfderiv_const] at h1
  have key : ∀ q, q = rot 0 →
      Q.dproj q (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n + 1)) rot 0 (1 : ℝ)) = 0 := by
    rintro q rfl
    exact (congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) => A 1) h1).symm
  exact key p (Subtype.ext (by simp [rot]))

/-- The differential of the projection as a linear map. -/
theorem exists_dprojL (p : IrrTotal Q) : ∃ D : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ]
    EuclideanSpace ℝ (Fin (moduliDim g n)), Function.Surjective D ∧ ∀ v, Q.dproj p v = D v :=
  letI := Q.charted
  ⟨mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) Q.projIrr p, Q.surjective_mfderiv_proj p,
    fun _ => rfl⟩

/-- The projection and the connection form together are an isomorphism. -/
theorem bijective_dproj_θ (p : IrrTotal Q) :
    Function.Bijective fun v : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) =>
      (Q.dproj p v, (Q.θ p v : ℝ)) := by
  obtain ⟨D, hD, hDp⟩ := exists_dprojL Q p
  obtain ⟨e, he, hθe⟩ := exists_vertical Q p
  let θ : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] ℝ := Q.θ p
  let A : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin (moduliDim g n)) × ℝ := D.toLinearMap.prod θ.toLinearMap
  have hA : Function.Surjective A := by
    rintro ⟨x, t⟩
    obtain ⟨w, hw⟩ := hD x
    refine ⟨w + (t - θ w) • e, Prod.ext ?_ ?_⟩
    · change D (w + (t - θ w) • e) = x
      rw [map_add, map_smul, ← hDp e, he, smul_zero, add_zero, hw]
    · change θ (w + (t - θ w) • e) = t
      rw [map_add, map_smul, show θ e = 1 from hθe]
      simp
  have e : (fun v : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) =>
      (Q.dproj p v, (Q.θ p v : ℝ))) = A := funext fun v => Prod.ext (hDp v) rfl
  rw [e]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).2 hA, hA⟩

/-- A vector that is vertical and horizontal is zero. -/
theorem eq_zero_of_dproj_of_θ {p : IrrTotal Q} {v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))}
    (h1 : Q.dproj p v = 0) (h2 : Q.θ p v = 0) : v = 0 := by
  obtain ⟨D, -, hDp⟩ := exists_dprojL Q p
  exact (bijective_dproj_θ Q p).1 (Prod.ext (h1.trans ((hDp 0).trans (map_zero D)).symm)
    (h2.trans (map_zero (Q.θ p)).symm))

variable {Q} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h}

/-- The derivative of a holomorphic section along a vertical vector. -/
theorem mfderiv_of_dproj_eq_zero {k : ℕ+} {s : IrrTotal Q → ℂ} {p : IrrTotal Q}
    (hs : Q.IsHolomorphicAt h hh k s p) {v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))}
    (hv : Q.dproj p v = 0) : (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) s p v) : ℂ) =
      -((k : ℕ) * Q.θ p v : ℝ) * Complex.I * s p := by
  have h0 : Q.complexStructure h hh (Q.projIrr p) 0 = 0 := map_zero (Q.J h hh (Q.projIrr p))
  have h1 : Q.cov k s p v = Complex.I * Q.cov k s p v := hs v v (by rw [hv, h0])
  have h2 : Q.cov k s p v = 0 := by
    have h3 : (1 - Complex.I) * Q.cov k s p v = 0 := by linear_combination h1
    refine (mul_eq_zero.1 h3).resolve_left fun h4 => ?_
    simpa using congrArg Complex.im h4
  simp only [QuantumModuli.cov, covDeriv] at h2
  linear_combination h2

/-- For every vector there is one along which, up to the rotations and the scaling, the derivatives
of all sections that are holomorphic at the point are multiplied by `√-1`. -/
theorem exists_rotated (p : IrrTotal Q) (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) (r : ℝ) :
    ∃ v' : EuclideanSpace ℝ (Fin (moduliDim g n + 1)), ∀ (k : ℕ+) (s : IrrTotal Q → ℂ),
      Q.IsHolomorphicAt h hh k s p →
      (k : ℂ) * (Q.θ p v : ℝ) * s p +
          (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) s p v') : ℂ) =
        Complex.I * ((k : ℂ) * r * s p +
          (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) s p v) : ℂ)) := by
  obtain ⟨v', hv'⟩ := (bijective_dproj_θ Q p).2
    (Q.complexStructure h hh (Q.projIrr p) (Q.dproj p v), -r)
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hv'
  refine ⟨v', fun k s hs => ?_⟩
  have h3 : Q.cov k s p v' = Complex.I * Q.cov k s p v := hs v v' h1
  simp only [QuantumModuli.cov, covDeriv] at h3
  have h4 : Q.θ p v' = -r := h2
  rw [h4] at h3
  push_cast at h3
  linear_combination h3 + ((k : ℂ) * (Q.θ p v : ℝ) * s p) * Complex.I_sq

namespace ProjectiveFrame

variable {m : ℕ} (F : ProjectiveFrame Q h hh m)

/-- The coordinates over the irreducible locus. -/
def restrict (p : IrrTotal Q) : Fin m → ℂ :=
  F.toFun p.1

theorem contMDiff_restrict :
    ContMDiff (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) ∞ F.restrict :=
  contMDiff_pi_space.2 fun i => (F.mem_verlindeFibre i).1.1

theorem mfderiv_restrict_apply (p : IrrTotal Q) (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1)))
    (i : Fin m) :
    (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) F.restrict p v : Fin m → ℂ) i =
      (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) (fun q : IrrTotal Q => F.toFun q.1 i) p v) :
        ℂ) := by
  have h1 := (F.contMDiff_restrict.mdifferentiable (by simp) p).hasMFDerivAt
  have h2 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℂ) i).hasMFDerivAt
    (x := F.restrict p)).comp p h1
  exact (congrArg (fun A : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] ℂ => A v)
    h2.mfderiv).symm

/-- The positive multiples of the coordinates near `p`, in a chart of the bundle. -/
def coneMap (p : IrrTotal Q) (x : ℝ × EuclideanSpace ℝ (Fin (moduliDim g n + 1))) : Fin m → ℂ :=
  x.1 • (F.restrict ∘ (extChartAt (𝓡 (moduliDim g n + 1)) p).symm) x.2

/-- The differential of the coordinates. -/
def differential (p : IrrTotal Q) :
    EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] Fin m → ℂ :=
  mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) F.restrict p

/-- The differential of `coneMap` at the point `p`. -/
def coneDeriv (p : IrrTotal Q) :
    ℝ × EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] Fin m → ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ _).smulRight (F.restrict p) +
    (F.differential p).comp (ContinuousLinearMap.snd ℝ ℝ _)

theorem coneDeriv_apply (p : IrrTotal Q)
    (x : ℝ × EuclideanSpace ℝ (Fin (moduliDim g n + 1))) (i : Fin m) :
    F.coneDeriv p x i = x.1 * F.toFun p.1 i +
      (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) (fun q : IrrTotal Q => F.toFun q.1 i) p x.2) :
        ℂ) := by
  rw [← F.mfderiv_restrict_apply]
  rfl

theorem hasStrictFDerivAt_coneMap (p : IrrTotal Q) : HasStrictFDerivAt (F.coneMap p)
    (F.coneDeriv p) (1, extChartAt (𝓡 (moduliDim g n + 1)) p p) := by
  have e : (F.restrict ∘ (extChartAt (𝓡 (moduliDim g n + 1)) p).symm)
      (extChartAt (𝓡 (moduliDim g n + 1)) p p) = F.restrict p := by
    rw [Function.comp_apply, extChartAt_to_inv]
  have h := hasStrictFDerivAt_smul_snd (hasStrictFDerivAt_extChartAt_symm (F.contMDiff_restrict p))
  rw [e] at h
  exact h

theorem injective_coneDeriv {p : IrrTotal Q} (hp : F.toFun p.1 F.base ≠ 0) :
    Function.Injective (F.coneDeriv p) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have hx' := fun i => congrFun hx i
  simp only [coneDeriv_apply, Pi.zero_apply] at hx'
  have h1 : Q.dproj p x.2 = 0 := F.dproj_eq_zero p x.2 (-x.1) hp fun i => by
    linear_combination hx' i
  have h2 := mfderiv_of_dproj_eq_zero ((F.mem_verlindeFibre F.base).2.1 p) h1
  have h3 : ((x.1 : ℂ) - (Q.θ p x.2 : ℝ) * Complex.I) * F.toFun p.1 F.base = 0 := by
    rw [← hx' F.base, h2]
    push_cast
    ring
  have h4 := (mul_eq_zero.1 h3).resolve_right hp
  have h5 : x.1 = 0 := by simpa using congrArg Complex.re h4
  have h6 : Q.θ p x.2 = 0 := by simpa using congrArg Complex.im h4
  exact Prod.ext h5 (eq_zero_of_dproj_of_θ Q h1 h6)

/-- Near the coordinates of a point over the irreducible locus all vectors are multiples of those of
points near it. -/
theorem map_coneMap (hm : moduliDim g n + 2 = 2 * m) {p : IrrTotal Q}
    (hp : F.toFun p.1 F.base ≠ 0) :
    map (F.coneMap p) (𝓝 (1, extChartAt (𝓡 (moduliDim g n + 1)) p p)) = 𝓝 (F.restrict p) := by
  have h := map_nhds_of_injective (F.hasStrictFDerivAt_coneMap p) (F.injective_coneDeriv hp) (by
    rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin, finrank_fin_fun]
    omega)
  have e : F.coneMap p (1, extChartAt (𝓡 (moduliDim g n + 1)) p p) = F.restrict p := by
    rw [coneMap, Function.comp_apply, extChartAt_to_inv, one_smul]
  rwa [e] at h

/-- An equation satisfied by the reducible points and by the zeros of the coordinate `base`. -/
theorem exists_equation : ∃ (l : ℕ) (P : MvPolynomial (Fin m) ℂ), P ≠ 0 ∧ P.IsHomogeneous l ∧
    ∀ (a : ℂ) (p : Q.Total), MvPolynomial.eval (a • F.toFun p) P ≠ 0 →
      a ≠ 0 ∧ Q.proj p ∈ irreducibleModuli g n d ∧ F.toFun p F.base ≠ 0 := by
  obtain ⟨l, P, hP, hPl, hP0⟩ := F.exists_polynomial
  have hl := hPl.mul (MvPolynomial.isHomogeneous_X ℂ F.base)
  refine ⟨_, P * MvPolynomial.X F.base, mul_ne_zero hP (MvPolynomial.X_ne_zero _), hl,
    fun a p hap => ?_⟩
  rw [eval_smul_of_isHomogeneous hl, map_mul, MvPolynomial.eval_X] at hap
  have h1 := right_ne_zero_of_mul (right_ne_zero_of_mul hap)
  exact ⟨fun h => hap (by simp [h]), by_contra fun hp =>
    left_ne_zero_of_mul (right_ne_zero_of_mul hap) (hP0 p hp h1), h1⟩

/-- The coordinate `base` has no zeros at some points over the irreducible locus. -/
theorem exists_base_ne_zero [Nonempty (IrrTotal Q)] : ∃ p : IrrTotal Q, F.toFun p.1 F.base ≠ 0 := by
  have p₀ : IrrTotal Q := Classical.arbitrary _
  obtain ⟨p, hp, hp'⟩ := F.dense_base.inter_open_nonempty _
    (isOpen_irreducibleModuli.preimage Q.isQuotientMap_proj.continuous) ⟨p₀.1, p₀.2⟩
  exact ⟨⟨p, hp⟩, hp'⟩

/-- **Every point of the projective space is one of the moduli space.** -/
theorem exists_eq_smul (hm : moduliDim g n + 2 = 2 * m) [Nonempty (IrrTotal Q)] (z : Fin m → ℂ) :
    ∃ (a : ℂ) (p : Q.Total), z = a • F.toFun p := by
  obtain ⟨l, P, hP, hPl, hP0⟩ := F.exists_equation
  obtain ⟨p₀, hp₀⟩ := F.exists_base_ne_zero
  let A : Set (Fin m → ℂ) := Set.range fun q : ℂ × Q.Total => q.1 • F.toFun q.2
  have hA : IsClosed A := (isClosedMap_smul F.continuous_toFun F.ne_zero).isClosed_range
  have hirr : ∀ (p : IrrTotal Q) (a : ℂ), F.toFun p.1 F.base ≠ 0 → a ≠ 0 →
      a • F.restrict p ∈ interior A := by
    intro p a hp ha
    rw [mem_interior_iff_mem_nhds]
    have h1 : A ∈ 𝓝 (F.restrict p) := by
      rw [← F.map_coneMap hm hp]
      exact mem_map.2 (univ_mem' fun x => ⟨((x.1 : ℂ),
        ((extChartAt (𝓡 (moduliDim g n + 1)) p).symm x.2).1), Complex.coe_smul _ _⟩)
    have h2 : Tendsto (fun z : Fin m → ℂ => a⁻¹ • z) (𝓝 (a • F.restrict p)) (𝓝 (F.restrict p)) := by
      have : ContinuousAt (fun z : Fin m → ℂ => a⁻¹ • z) (a • F.restrict p) := by fun_prop
      simpa [smul_smul, ha] using this.tendsto
    refine mem_of_superset (h2 h1) ?_
    rintro z ⟨q, hq⟩
    refine ⟨(a * q.1, q.2), ?_⟩
    change (a * q.1) • F.toFun q.2 = z
    rw [mul_smul, show q.1 • F.toFun q.2 = a⁻¹ • z from hq, smul_smul, mul_inv_cancel₀ ha, one_smul]
  have hsub : {z : Fin m → ℂ | MvPolynomial.eval z P ≠ 0} ⊆ A := by
    refine ((isPreconnected_eval_ne_zero P).subset_of_closure_inter_subset isOpen_interior ?_
      ?_).trans interior_subset
    · obtain ⟨z, hz, hz'⟩ := (dense_eval_ne_zero hP).inter_open_nonempty _ isOpen_interior
        ⟨_, hirr p₀ 1 hp₀ one_ne_zero⟩
      exact ⟨z, hz', hz⟩
    · rintro z ⟨hz, hz'⟩
      obtain ⟨q, rfl⟩ := closure_minimal interior_subset hA hz
      obtain ⟨h1, h2, h3⟩ := hP0 q.1 q.2 hz'
      exact hirr ⟨q.2, h2⟩ q.1 h3 h1
  have huniv : A = Set.univ := by
    rw [← hA.closure_eq]
    exact (Dense.mono hsub (dense_eval_ne_zero hP)).closure_eq
  obtain ⟨q, hq⟩ := huniv.symm ▸ Set.mem_univ z
  exact ⟨q.1, q.2, hq.symm⟩

include F in
/-- The irreducible part of the circle bundle is dense. -/
theorem dense_irreducible (hm : moduliDim g n + 2 = 2 * m) [Nonempty (IrrTotal Q)] :
    Dense {p : Q.Total | Q.proj p ∈ irreducibleModuli g n d} := by
  obtain ⟨l, P, hP, hPl, hP0⟩ := F.exists_equation
  set S := closure {p : Q.Total | Q.proj p ∈ irreducibleModuli g n d} with hS
  have hclosed : IsClosed ((fun q : ℂ × Q.Total => q.1 • F.toFun q.2) '' (Set.univ ×ˢ S)) :=
    isClosedMap_smul F.continuous_toFun F.ne_zero _ (isClosed_univ.prod isClosed_closure)
  have hall : (fun q : ℂ × Q.Total => q.1 • F.toFun q.2) '' (Set.univ ×ˢ S) = Set.univ := by
    rw [← hclosed.closure_eq]
    refine (Dense.mono ?_ (dense_eval_ne_zero hP)).closure_eq
    intro z hz
    obtain ⟨a, p, rfl⟩ := F.exists_eq_smul hm z
    exact ⟨(a, p), ⟨trivial, subset_closure (hP0 a p hz).2.1⟩, rfl⟩
  refine dense_closure.1 (F.dense_base.mono fun p hp => ?_)
  obtain ⟨⟨a, q⟩, ⟨-, hq⟩, hqp⟩ := hall.symm ▸ Set.mem_univ (F.toFun p)
  have hqp' : F.toFun p = a • F.toFun q := hqp.symm
  obtain ⟨c, rfl⟩ := (Q.proj_eq_iff q p).1 (F.proj_eq q p a (fun h0 => hp (by
    rw [hqp', Pi.smul_apply, h0, smul_zero])) hqp').symm
  have hmaps : Set.MapsTo (fun x : Q.Total => c • x) {p | Q.proj p ∈ irreducibleModuli g n d}
      {p | Q.proj p ∈ irreducibleModuli g n d} := fun x hx => by
    rwa [Set.mem_ofPred_eq, ← (Q.proj_eq_iff x (c • x)).2 ⟨c, rfl⟩]
  exact hmaps.closure (continuous_const_smul c) hq

include F in
/-- The continuous extension of a section turns as the section does. -/
theorem smul_extension (hm : moduliDim g n + 2 = 2 * m) [Nonempty (IrrTotal Q)] {k : ℕ+}
    {s : IrrTotal Q → ℂ} (hs : s ∈ Q.smoothSections k) {S : Q.Total → ℂ} (hS : Continuous S)
    (hSs : ∀ p : IrrTotal Q, S p.1 = s p) (c : Circle) (p : Q.Total) :
    S (c • p) * (c : ℂ) ^ (k : ℕ) = S p := by
  refine congrFun (Continuous.ext_on (F.dense_irreducible hm)
    ((hS.comp (continuous_const_smul c)).mul continuous_const) hS fun q hq => ?_) p
  have hq' : Q.proj (c • q) ∈ irreducibleModuli g n d := by
    rwa [← (Q.proj_eq_iff q (c • q)).2 ⟨c, rfl⟩]
  have := hs.2 c ⟨q, hq⟩ ⟨c • q, hq'⟩ rfl
  rw [← hSs, ← hSs] at this
  exact this

/-- The coordinates turn as sections of the line bundle do. -/
theorem toFun_smul (hm : moduliDim g n + 2 = 2 * m) [Nonempty (IrrTotal Q)] (c : Circle)
    (p : Q.Total) : F.toFun p = (c : ℂ) • F.toFun (c • p) := funext fun i => by
  have := F.smul_extension hm (F.mem_verlindeFibre i).1
    ((continuous_apply i).comp F.continuous_toFun) (fun _ => rfl) c p
  simp only [Function.comp_apply, PNat.one_coe, pow_one] at this
  rw [Pi.smul_apply, smul_eq_mul, ← this, mul_comm]

/-- A holomorphic section that vanishes with the coordinate `base`, as a function on the affine cone
over the moduli space. -/
theorem exists_coneFunction (hm : moduliDim g n + 2 = 2 * m) [Nonempty (IrrTotal Q)] {k : ℕ+}
    {s : IrrTotal Q → ℂ} (hs : s ∈ Q.smoothSections k) {S : Q.Total → ℂ} (hS : Continuous S)
    (hSs : ∀ p : IrrTotal Q, S p.1 = s p) (hS0 : ∀ p, F.toFun p F.base = 0 → S p = 0) :
    ∃ (f : (Fin m → ℂ) → ℂ) (C : ℝ), Continuous f ∧ (∀ z, ‖f z‖ ≤ C * (1 + ‖z‖) ^ (k : ℕ)) ∧
      (∀ (a : ℂ) z, f (a • z) = a ^ (k : ℕ) * f z) ∧ ∀ p, f (F.toFun p) = S p := by
  choose a p hap using F.exists_eq_smul hm
  have hk : (k : ℕ) ≠ 0 := k.pos.ne'
  let f : (Fin m → ℂ) → ℂ := fun z => a z ^ (k : ℕ) * S (p z)
  have hf : ∀ (b : ℂ) (q : Q.Total), f (b • F.toFun q) = b ^ (k : ℕ) * S q := by
    intro b q
    have h1 := hap (b • F.toFun q)
    set a' := a (b • F.toFun q) with ha'
    set q' := p (b • F.toFun q) with hq'
    change a' ^ (k : ℕ) * S q' = b ^ (k : ℕ) * S q
    by_cases hb : b = 0
    · subst hb
      rw [zero_smul, eq_comm, smul_eq_zero] at h1
      rw [h1.resolve_right (F.ne_zero _), zero_pow hk, zero_mul, zero_mul]
    have ha0 : a' ≠ 0 := fun h0 => by
      rw [h0, zero_smul, smul_eq_zero] at h1
      exact h1.elim hb (F.ne_zero q)
    have h2 := congrFun h1 F.base
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    by_cases hq : F.toFun q' F.base = 0
    · rw [hq, mul_zero] at h2
      rw [hS0 _ hq, hS0 _ ((mul_eq_zero.1 h2).resolve_left hb), mul_zero, mul_zero]
    · obtain ⟨c, hc⟩ := (Q.proj_eq_iff q' q).1 (F.proj_eq q' q (b⁻¹ * a') hq (by
        rw [mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hb, one_smul])).symm
      have h3 : a' * c = b := by
        rw [F.toFun_smul hm c q', hc, smul_smul] at h1
        obtain ⟨i, hi⟩ := Function.ne_iff.1 (F.ne_zero q)
        exact (mul_right_cancel₀ hi (congrFun h1 i)).symm
      rw [← h3, ← F.smul_extension hm hs hS hSs c q', hc]
      ring
  have hquot := (isClosedMap_smul F.continuous_toFun F.ne_zero).isQuotientMap
    ((continuous_fst.smul (F.continuous_toFun.comp continuous_snd))) fun z => by
      obtain ⟨b, q, h⟩ := F.exists_eq_smul hm z
      exact ⟨(b, q), h.symm⟩
  obtain ⟨δ, hδ, hδZ⟩ := exists_le_norm F.continuous_toFun F.ne_zero
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hS.continuousOn
  refine ⟨f, M / δ ^ (k : ℕ), ?_, fun z => ?_, fun b z => ?_, fun q => ?_⟩
  · rw [hquot.continuous_iff]
    have e : (f ∘ fun q : ℂ × Q.Total => q.1 • F.toFun q.2) =
        fun q => q.1 ^ (k : ℕ) * S q.2 := funext fun q => hf q.1 q.2
    rw [e]
    fun_prop
  · obtain ⟨b, q, rfl⟩ := F.exists_eq_smul hm z
    rw [hf, norm_mul, norm_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h1 := hM q trivial
    have h2 : ‖b‖ * δ ≤ 1 + ‖b • F.toFun q‖ := by
      rw [norm_smul]
      have := mul_le_mul_of_nonneg_left (hδZ q) (norm_nonneg b)
      linarith
    calc ‖b‖ ^ (k : ℕ) * ‖S q‖ * δ ^ (k : ℕ) = ‖S q‖ * (‖b‖ * δ) ^ (k : ℕ) := by ring
      _ ≤ M * (1 + ‖b • F.toFun q‖) ^ (k : ℕ) := by
          refine mul_le_mul h1 (pow_le_pow_left₀ (by positivity) h2 _) (by positivity)
            ((norm_nonneg _).trans h1)
  · obtain ⟨b', q, rfl⟩ := F.exists_eq_smul hm z
    rw [smul_smul, hf, hf, mul_pow, mul_assoc]
  · have := hf 1 q
    rwa [one_smul, one_pow, one_mul] at this

/-- The function on the cone of a holomorphic section is holomorphic at the coordinates of the
points over the irreducible locus. -/
theorem differentiableAt_coneFunction (hm : moduliDim g n + 2 = 2 * m) {k : ℕ+}
    {s : IrrTotal Q → ℂ} (hs : s ∈ Q.smoothSections k) {f : (Fin m → ℂ) → ℂ}
    (hf : ∀ (a : ℂ) z, f (a • z) = a ^ (k : ℕ) * f z) (hfs : ∀ p, f (F.restrict p) = s p)
    {p : IrrTotal Q} (hsp : Q.IsHolomorphicAt h hh k s p) (hp : F.toFun p.1 F.base ≠ 0) :
    DifferentiableAt ℂ f (F.restrict p) := by
  have hs' := (hasStrictFDerivAt_extChartAt_symm (hs.1 p)).hasFDerivAt
  obtain ⟨F', hF', hF'a⟩ := hasFDerivAt_pow_mul_snd hs' k
  have e : F.coneMap p (1, extChartAt (𝓡 (moduliDim g n + 1)) p p) = F.restrict p := by
    rw [coneMap, Function.comp_apply, extChartAt_to_inv, one_smul]
  have e' : (s ∘ (extChartAt (𝓡 (moduliDim g n + 1)) p).symm)
      (extChartAt (𝓡 (moduliDim g n + 1)) p p) = s p := by
    rw [Function.comp_apply, extChartAt_to_inv]
  rw [e'] at hF'a
  rw [← e]
  refine differentiableAt_of_comp (F.hasStrictFDerivAt_coneMap p) (F.injective_coneDeriv hp) (by
    rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin, finrank_fin_fun]
    omega) hF' (Eventually.of_forall fun x => ?_) fun x => ?_
  · rw [coneMap, Function.comp_apply, ← Complex.coe_smul, hf, hfs]
    rfl
  · obtain ⟨v', hv'⟩ := exists_rotated (h := h) (hh := hh) p x.2 x.1
    refine ⟨(Q.θ p x.2, v'), funext fun i => ?_, ?_⟩
    · have := hv' 1 _ ((F.mem_verlindeFibre i).2.1 p)
      simp only [PNat.val_ofNat, Nat.cast_one, one_mul] at this
      rw [Pi.smul_apply, coneDeriv_apply, coneDeriv_apply, smul_eq_mul]
      exact this
    · rw [hF'a, hF'a]
      exact hv' k s hsp

/-- **The holomorphic sections are the homogeneous polynomials** in the coordinates. -/
theorem exists_isHomogeneous (hm : moduliDim g n + 2 = 2 * m) [Nonempty (IrrTotal Q)] {k : ℕ+}
    {s : IrrTotal Q → ℂ} (hs : s ∈ Q.verlindeFibre k h hh) :
    ∃ P : MvPolynomial (Fin m) ℂ, P.IsHomogeneous k ∧
      ∀ p, s p = MvPolynomial.eval (F.restrict p) P := by
  obtain ⟨-, -, S, hS, hSs⟩ := id hs
  -- the product with the coordinate `base` is a function on the cone
  have hs' := mul_mem_verlindeFibre hs (F.mem_verlindeFibre F.base)
  obtain ⟨f, C, hfc, hfC, hfh, hfs⟩ := F.exists_coneFunction hm hs'.1
    (S := fun p => S p * F.toFun p F.base)
    (hS.mul ((continuous_apply F.base).comp F.continuous_toFun)) (fun p => by
      rw [hSs]; rfl) fun p hp => by rw [hp, mul_zero]
  obtain ⟨l, P, hP, -, hP0⟩ := F.exists_equation
  have hdiff : ∀ z, MvPolynomial.eval z P ≠ 0 → DifferentiableAt ℂ f z := by
    intro z hz
    obtain ⟨a, p, rfl⟩ := F.exists_eq_smul hm z
    obtain ⟨ha, hp, hp'⟩ := hP0 a p hz
    have h1 := F.differentiableAt_coneFunction hm hs'.1 hfh (fun q => by
      change f (F.toFun q.1) = _
      rw [hfs, hSs]; rfl) (hs'.2.1 ⟨p, hp⟩) hp'
    have h2 : f = fun w => a ^ ((k + 1 : ℕ+) : ℕ) * f (a⁻¹ • w) := funext fun w => by
      rw [← hfh, smul_smul, mul_inv_cancel₀ ha, one_smul]
    rw [h2]
    refine DifferentiableAt.const_mul (DifferentiableAt.comp _ ?_ (by fun_prop)) _
    rwa [smul_smul, inv_mul_cancel₀ ha, one_smul]
  obtain ⟨R, hR⟩ := exists_mvPolynomial_of_growth hfc hP hdiff hfC
  obtain ⟨R', hR', hR'f⟩ := exists_isHomogeneous_of_eval hfh hR
  obtain ⟨T, rfl⟩ := X_dvd_of_eval_eq_zero (i := F.base) (P := R') fun z hz => by
    obtain ⟨a, p, rfl⟩ := F.exists_eq_smul hm z
    rw [← hR'f, hfh, hfs]
    rcases mul_eq_zero.1 hz with h0 | h0
    · rw [h0, zero_pow (PNat.ne_zero _), zero_mul]
    · rw [h0, mul_zero, mul_zero]
  refine ⟨T, isHomogeneous_of_X_mul hR', fun p => ?_⟩
  refine congrFun (Continuous.ext_on (F.dense_base.preimage
    (isOpen_irreducibleModuli.preimage Q.isQuotientMap_proj.continuous).isOpenMap_subtype_val)
    hs.1.1.continuous ((MvPolynomial.continuous_eval T).comp F.contMDiff_restrict.continuous)
    fun q hq => mul_right_cancel₀ hq ?_) p
  have := hR'f (F.toFun q.1)
  rw [hfs, hSs, map_mul, MvPolynomial.eval_X] at this
  exact this.trans (mul_comm _ _)

end ProjectiveFrame

end FurtherTheory.Faithful

end
