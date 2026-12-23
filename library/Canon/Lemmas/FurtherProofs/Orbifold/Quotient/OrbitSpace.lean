/-
Orbit spaces of involutions of manifolds.
-/
import Canon.Lemmas.Manifold.FixedInvolution
import Canon.Lemmas.Manifold.NullZeros
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.RegularLift
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Involution

/-!
# Orbit spaces of involutions

A smooth involution of a manifold, which moves the points of a dense set, has a null set of fixed
points.  So its orbit space is an orbifold.

## Main definitions

* `FurtherProofs.Orbifold.SmoothInvolution I N`: such involutions of the manifold `N`.
* `FurtherProofs.Orbifold.SmoothInvolution.OrbitSpace`: the orbit space, as an orbifold.

## Main results

* `FurtherProofs.Orbifold.SmoothInvolution.exists_isInvolution`: the orbit space is a quotient by
  the involution.
* `FurtherProofs.Orbifold.SmoothInvolution.isFiniteQuotient_of_eq_iff`: other spaces whose points
  are the orbits.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module Manifold

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- A smooth involution of a manifold which moves the points of a dense set. -/
structure SmoothInvolution (I : ModelWithCorners ℝ E H) (N : Type) [TopologicalSpace N]
    [ChartedSpace H N] where
  /-- The involution. -/
  toFun : N → N
  contMDiff : ContMDiff I I ∞ toFun
  involutive : toFun.Involutive
  dense : Dense {y | toFun y ≠ y}

namespace SmoothInvolution

variable {I : ModelWithCorners ℝ E H} {N : Type} [TopologicalSpace N] [ChartedSpace H N]
  (ι : SmoothInvolution I N)

/-- The group of order two acts by the involution. -/
@[implicit_reducible]
def mulAction : MulAction ℤˣ N where
  smul u y := if u = 1 then y else ι.toFun y
  one_smul y := if_pos rfl
  mul_smul u v y := by
    show (if u * v = 1 then y else ι.toFun y) = if u = 1 then (if v = 1 then y else ι.toFun y) else
      ι.toFun (if v = 1 then y else ι.toFun y)
    obtain rfl | rfl := Int.units_eq_one_or u <;> obtain rfl | rfl := Int.units_eq_one_or v <;>
      simp [ι.involutive y]

/-- The orbit space. -/
def OrbitSpace : Type := Quotient (@MulAction.orbitRel ℤˣ N _ ι.mulAction)

instance : TopologicalSpace ι.OrbitSpace :=
  inferInstanceAs (TopologicalSpace (Quotient (@MulAction.orbitRel ℤˣ N _ ι.mulAction)))

/-- The orbit of a point. -/
def orbit (y : N) : ι.OrbitSpace := Quotient.mk (@MulAction.orbitRel ℤˣ N _ ι.mulAction) y

variable {ι}

/-- The orbits have at most two points. -/
theorem orbit_eq_iff {y z : N} : ι.orbit y = ι.orbit z ↔ z = y ∨ z = ι.toFun y := by
  let _ := ι.mulAction
  refine (Quotient.eq.trans MulAction.mem_orbit_symm).trans ?_
  constructor
  · rintro ⟨u, rfl⟩
    obtain rfl | rfl := Int.units_eq_one_or u
    exacts [.inl (one_smul ℤˣ y), .inr (if_neg (by decide))]
  · rintro (rfl | rfl)
    exacts [⟨1, one_smul ℤˣ z⟩, ⟨-1, if_neg (by decide)⟩]

/-- Near a fixed point the fixed points are zeros of a function which is not critical. -/
private theorem exists_zeros [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] {y : N}
    (hy : ι.toFun y = y) : ∃ f : N → E, MDifferentiableAt I 𝓘(ℝ, E) f y ∧
      (∀ z, ι.toFun z = z → f z = 0) ∧ mvfderiv I f y ≠ 0 := by
  set φ : N → E := fun z => extChartAt I y z
  have h1 (z : N) (hz : z = y) : MDifferentiableAt I 𝓘(ℝ, E) φ z :=
    hz ▸ (contMDiffAt_extChartAt (n := ∞)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt I 𝓘(ℝ, E) (φ ∘ ι.toFun) y :=
    (h1 _ hy).comp y ((ι.contMDiff y).mdifferentiableAt (by simp))
  refine ⟨φ - φ ∘ ι.toFun, (h1 y rfl).sub h2, fun z hz => ?_, fun h0 => ?_⟩
  · rw [Pi.sub_apply, comp_apply, hz, sub_self]
  -- otherwise the involution is the identity near the fixed point
  obtain ⟨e, he⟩ := isInvertible_mfderiv_extChartAt (I := I) (mem_extChartAt_source (I := I) y)
  have h3 (v : E) : (mfderiv I I ι.toFun y : E → E) v = v := by
    have h4 : mvfderiv I φ y = mvfderiv I (φ ∘ ι.toFun) y := by
      rw [mvfderiv_sub (h1 y rfl) h2] at h0
      exact sub_eq_zero.1 h0
    have h5 (w : E) : e w = (mfderiv I 𝓘(ℝ, E) φ y : E → E) w := DFunLike.congr_fun he w
    refine e.injective ((h5 _).trans (Eq.trans ?_ (h5 v).symm))
    refine (congrArg (fun z => (mfderiv I 𝓘(ℝ, E) φ z : E → E)
      ((mfderiv I I ι.toFun y : E → E) v)) hy).symm.trans ?_
    exact ((congrArg (fun L : E →L[ℝ] E => L v) h4).trans (congrArg (fun L : E →L[ℝ] E => L v)
      (mfderiv_comp y (h1 _ hy) ((ι.contMDiff y).mdifferentiableAt (by simp))))).symm
  obtain ⟨z, hz, hz'⟩ := ((mem_closure_iff_frequently.1 (ι.dense y)).and_eventually
    (eventually_eq_of_mfderiv_eq_id ι.contMDiff ι.involutive hy h3)).exists
  exact hz hz'

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N]

variable (ι) in
/-- The orbit space is a quotient by a group of order two. -/
theorem isFiniteQuotient : letI := ι.mulAction; IsFiniteQuotient I ℤˣ ι.orbit := by
  let _ := ι.mulAction
  have hs (u : ℤˣ) : ContMDiff I I ∞ (u • · : N → N) := by
    obtain rfl | rfl := Int.units_eq_one_or u
    · exact contMDiff_id.congr (one_smul ℤˣ)
    · exact ι.contMDiff.congr fun y => if_neg (by decide)
  have : ContinuousConstSMul ℤˣ N := ⟨fun u => (hs u).continuous⟩
  refine ⟨hs, continuous_quot_mk, isOpenMap_quotient_mk'_mul, Quotient.mk_surjective,
    Quotient.eq.trans MulAction.mem_orbit_symm, fun {_ _ u} c hu => ?_⟩
  obtain rfl := (Int.units_eq_one_or u).resolve_left hu
  refine addHaar_eq_zero_of_zeros (I := I) (V := E) _ (S := {y | (-1 : ℤˣ) • y = y})
    (fun y hy => ?_) c
  have h1 (z : N) : (-1 : ℤˣ) • z = ι.toFun z := if_neg (by decide)
  obtain ⟨f, hf, h0, hf'⟩ := exists_zeros (ι := ι) ((h1 y).symm.trans hy)
  exact ⟨f, hf, eventually_mem_nhdsWithin.mono fun z hz => h0 z ((h1 z).symm.trans hz), hf'⟩

instance [T2Space N] : T2Space ι.OrbitSpace := by
  let _ := ι.mulAction
  have := ι.isFiniteQuotient.continuousConstSMul
  have := Manifold.locallyCompact_of_finiteDimensional (M := N) I
  exact inferInstanceAs (T2Space (Quotient (MulAction.orbitRel ℤˣ N)))

variable [T2Space N] [SigmaCompactSpace N] [MeasurableSpace N] [BorelSpace N]

instance : OrbifoldSpace I ι.OrbitSpace :=
  letI := ι.mulAction
  ι.isFiniteQuotient.orbifoldSpace

omit [MeasurableSpace N] [BorelSpace N] [SigmaCompactSpace N] [T2Space N] in
variable (ι) in
/-- A space is the quotient if the fibres of a map to it are the orbits. -/
theorem isFiniteQuotient_of_eq_iff [CompactSpace N] {X : Type*} [TopologicalSpace X] [T2Space X]
    {p : N → X} (hp : Continuous p) (hs : Surjective p)
    (h : ∀ {y z}, p y = p z ↔ z = y ∨ z = ι.toFun y) :
    letI := ι.mulAction; IsFiniteQuotient I ℤˣ p := by
  let _ := ι.mulAction
  have h1 := ι.isFiniteQuotient
  refine ⟨h1.contMDiff_smul, hp, fun U hU => ?_, hs, h.trans (orbit_eq_iff.symm.trans h1.eq_iff),
    h1.null_fixed⟩
  have h2 : p ⁻¹' (p '' U) = U ∪ ι.toFun ⁻¹' U := by
    ext y
    refine ⟨fun ⟨z, hz, hzy⟩ => ?_, fun hy => ?_⟩
    · obtain rfl | rfl := h.1 hzy
      exacts [.inl hz, .inr (by rwa [mem_preimage, ι.involutive])]
    · exact hy.elim (fun hy => ⟨y, hy, rfl⟩) fun hy => ⟨_, hy, (h.2 (.inr rfl)).symm⟩
  rw [← (hp.isClosedMap.isQuotientMap hp hs).isOpen_preimage, h2]
  exact hU.union (hU.preimage ι.contMDiff.continuous)

omit [I.Boundaryless] in
open OrbifoldSpace in
/-- A quotient by a group of order two is the quotient by an involution. -/
theorem _root_.FurtherProofs.Orbifold.IsFiniteQuotient.exists_isInvolution [MulAction ℤˣ N]
    {X : Type*} [TopologicalSpace X] {p : N → X} (h : IsFiniteQuotient I ℤˣ p) :
    letI := h.orbifoldSpace; ∃ (s : Finset (Move I X)) (m : Move I X),
      IsInvolution s m ∧ ∀ y : N, (move m : N → N) y = (-1 : ℤˣ) • y := by
  let _ := h.orbifoldSpace
  let s : Finset ℤˣ := Finset.univ
  have hs (u : ℤˣ) : u ∈ s := Finset.mem_univ u
  have hi {u : N} (hu : ∀ g : ℤˣ, g • u = u → g = 1) {g k : ℤˣ} (h : g • u = k • u) : g = k :=
    (inv_mul_eq_one.1 (hu (k⁻¹ * g) (by rw [mul_smul, h, inv_smul_smul]))).symm
  have hn {u : N} (hu : ∀ g : ℤˣ, g • u = u → g = 1) : (-1 : ℤˣ) • u ≠ u := fun h =>
    absurd (hu (-1) h) (by decide)
  refine ⟨s, (-1 : ℤˣ), ⟨⟨isOpen_univ, fun _ => subset_univ _, fun _ => mapsTo_univ _ _,
    fun {u} _ z hz => ?_, fun {u} _ hu g _ k _ hgk => hi (u := u) hu hgk⟩, hs (-1),
      fun {a} _ ha => ?_, fun {y} hy => hn (u := y) hy⟩, fun _ => rfl⟩
  · obtain ⟨g, hg⟩ := h.eq_iff.1 hz.2.symm
    exact ⟨g, hs g, hg⟩
  · obtain rfl := (Int.units_eq_one_or a).resolve_right ha
    exact one_smul ℤˣ (α := N)

variable (ι)

theorem isSharp : OrbifoldSpace.IsSharp I ι.OrbitSpace :=
  letI := ι.mulAction
  ι.isFiniteQuotient.isSharp

open OrbifoldSpace in
/-- The orbit space is the quotient by the involution. -/
theorem exists_isInvolution : ∃ (s : Finset (Move I ι.OrbitSpace)) (m : Move I ι.OrbitSpace),
    IsInvolution s m ∧ ∀ y : N, (move m : N → N) y = ι.toFun y := by
  let _ := ι.mulAction
  obtain ⟨s, m, h, h1⟩ := ι.isFiniteQuotient.exists_isInvolution
  exact ⟨s, m, h, fun y => (h1 y).trans (if_neg (by decide))⟩

end SmoothInvolution

end FurtherProofs.Orbifold
