import Canon.Lemmas.FiniteGauge.InvariantLink
import Canon.Lemmas.FiniteGauge.SimplyConnectedTransport
import Canon.Lemmas.FiniteGauge.StateSpaceSections
import Canon.Lemmas.FiniteGauge.StateSum
import Canon.Lemmas.FiniteGauge.SurfaceAmplitude
import Canon.Lemmas.FiniteGauge.HolonomyCountComponents
import Canon.Lemmas.Manifold.FundamentalClassGenerator
import Canon.Lemmas.Manifold3.LensLinking
import Canon.Lemmas.Manifold3.LensSpace.LiftExponentPath
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The Dijkgraaf–Witten invariant of the lens space `L(4, 1)`

The lens space `L(4, 1)` is the quotient of the unit quaternions by the powers of `i`.  For the
cyclic group of order four and the 3-cocycle `i ^ (a * ⌊(b + c) / 4⌋)` its Dijkgraaf–Witten
invariant is `(1 + i) / 2`: the flat bundle whose transport along a quarter of the fibre is `g` has
the action `i ^ (g ^ 2)`.  With the opposite orientation it is `(1 - i) / 2`, so the invariant
distinguishes the two.

## Main definitions

* `FurtherTheory.LensFourOne.Lens`: the lens space.
* `FurtherTheory.LensFourOne.cocycle`: the cocycle.

## Main statements

* `FurtherTheory.LensFourOne.chainPhase_lensChain`: the action of a flat bundle.
* `FurtherTheory.LensFourOne.isDijkgraafWittenInvariant₃_iff`: the invariant.
-/

open AlgebraicTopology FiniteGauge Manifold3 Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LensFourOne

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four

/-- The lens space `L(4, 1)`, the quotient of the unit quaternions by the powers of `i`. -/
abbrev Lens : Type :=
  SphereQuotient Quaternion.quarterSubgroup

/-- The exponent `a * ⌊(b + c) / 4⌋` of the cocycle. -/
def exponent (a b c : ZMod 4) : ZMod 4 :=
  a * ((b.val + c.val) / 4 : ℕ)

/-- The exponent is a cocycle. -/
theorem exponent_add : ∀ a b c e : ZMod 4,
    exponent (a + b) c e + exponent a b (c + e) =
      exponent a b c + exponent a (b + c) e + exponent b c e := by
  decide +kernel

/-- The 3-cocycle `i ^ (a * ⌊(b + c) / 4⌋)` of the cyclic group of order four. -/
def cocycle (a b c : Multiplicative (ZMod 4)) : Circle :=
  ZMod.toCircle (exponent a.toAdd b.toAdd c.toAdd)

/-- The cocycle condition. -/
theorem isMulCocycle₃_cocycle : groupCohomology.IsMulCocycle₃B cocycle := by
  intro a b c e
  simp only [cocycle, toAdd_mul, ← AddChar.map_add_eq_mul]
  rw [exponent_add]

/-- The exponents of the four simplices of the fundamental cycle. -/
theorem sum_exponent : ∀ c g : ZMod 4,
    ∑ n : Fin 4, exponent g ((n : ℕ) * g + c) g = g ^ 2 := by
  decide +kernel

/-- The three-sphere. -/
abbrev S3 : Type :=
  sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The three-sphere is simply connected. -/
theorem simplyConnectedSpace_sphere : SimplyConnectedSpace S3 := by
  refine Metric.simplyConnectedSpace_sphere ?_
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

/-- A path transport of the lens space is given by a function on the sphere that the quarter turn
multiplies by a constant. -/
theorem exists_potential {G : Type} [CommGroup G] (τ : PathTransport Lens G) :
    ∃ (h : S3 → G) (g : G), (∀ x, h (sphereMulLeftI x) = h x * g) ∧
      τ.comap (sphereCoverMap Quaternion.quarterSubgroup) =
        (PathTransport.trivial S3 G).gauge h := by
  have := simplyConnectedSpace_sphere
  obtain ⟨h, hh⟩ := (τ.comap (sphereCoverMap Quaternion.quarterSubgroup)).exists_eq_trivial_gauge
  obtain ⟨x₀⟩ : Nonempty S3 := inferInstance
  have hval {x y : S3} (p : Path x y) :
      τ.toFun (p.map (sphereCoverMap Quaternion.quarterSubgroup).continuous) = (h x)⁻¹ * h y := by
    rw [← PathTransport.trivial_gauge_toFun h p, ← hh]
    rfl
  refine ⟨h, (h x₀)⁻¹ * h (sphereMulLeftI x₀), fun x => ?_, hh⟩
  let p : Path x₀ x := PathConnectedSpace.somePath x₀ x
  have h1 := hval p
  have h2 := hval (p.map sphereMulLeftI.continuous)
  have h3 : (p.map sphereMulLeftI.continuous).map
      (sphereCoverMap Quaternion.quarterSubgroup).continuous =
      (p.map (sphereCoverMap Quaternion.quarterSubgroup).continuous).cast
        (sphereCover_sphereMulLeftI x₀) (sphereCover_sphereMulLeftI x) := by
    ext t
    exact sphereCover_sphereMulLeftI (p t)
  have h4 : (h x₀)⁻¹ * h x = (h (sphereMulLeftI x₀))⁻¹ * h (sphereMulLeftI x) :=
    h1.symm.trans ((τ.map_cast _ _ _).symm.trans ((congrArg τ.toFun h3).symm.trans h2))
  rw [eq_inv_mul_iff_mul_eq] at h4
  rw [← h4]
  ac_rfl

/-- The vertices of the simplices of the fundamental cycle. -/
theorem toMap_vertex {q : Fin 4 → EuclideanSpace ℝ (Fin 4)} (h) (k : Fin 4) (x : S3)
    (hx : (x : EuclideanSpace ℝ (Fin 4)) = q k) :
    SingularSimplex.toMap (radialSimplex (affSimplex q) h) (stdSimplex.vertex k) = x := by
  refine Subtype.ext ?_
  have hk : ∑ i, (stdSimplex.vertex (S := ℝ) k : Fin 4 → ℝ) i • q i = q k := by
    rw [Finset.sum_eq_single k (fun i _ hi => by simp [stdSimplex.vertex, hi]) (by simp)]
    simp [stdSimplex.vertex]
  rw [toMap_radialSimplex, toMap_affSimplex, hk, ← hx, norm_eq_of_mem_sphere, inv_one, one_smul]

/-- The vertices of the simplices of the fundamental cycle, on the sphere. -/
theorem lensVertex_eq (n : Fin 4) (x y : S3) (hx : (x : EuclideanSpace ℝ (Fin 4)) = stdVec 0)
    (hy : (y : EuclideanSpace ℝ (Fin 4)) = stdVec 2) :
    lensVertex stdVec n 0 = x ∧ lensVertex stdVec n 1 = sphereMulLeftI x ∧
      lensVertex stdVec n 2 = (sphereMulLeftI^[n] y : S3) ∧
      lensVertex stdVec n 3 = (sphereMulLeftI^[n + 1] y : S3) := by
  have h1 : (sphereMulLeftI x : EuclideanSpace ℝ (Fin 4)) = stdVec 1 := by
    rw [coe_sphereMulLeftI, hx, coordMulLeftI_stdVec_zero]
  have h3 : (sphereMulLeftI y : EuclideanSpace ℝ (Fin 4)) = stdVec 3 := by
    rw [coe_sphereMulLeftI, hy, coordMulLeftI_stdVec_two]
  have h4 : coordMulLeftI (stdVec 3) = -stdVec 2 := by
    rw [← coordMulLeftI_stdVec_two, coordMulLeftI_coordMulLeftI]
  fin_cases n <;>
    simp [lensVertex, lensSign, lensPerm, hx, hy, h1, h3, h4, coe_sphereMulLeftI,
      coordMulLeftI_stdVec_two]

/-- The action of a flat bundle on the fundamental cycle. -/
theorem chainPhase_lensChain (τ : PathTransport Lens (Multiplicative (ZMod 4)))
    {h : S3 → Multiplicative (ZMod 4)} {g : Multiplicative (ZMod 4)}
    (hg : ∀ x, h (sphereMulLeftI x) = h x * g)
    (hh : τ.comap (sphereCoverMap Quaternion.quarterSubgroup) =
        (PathTransport.trivial S3 (Multiplicative (ZMod 4))).gauge h) :
    chainPhase (τ.cochain₃ cocycle) (lensChain stdVec) = ZMod.toCircle (g.toAdd ^ 2) := by
  let x : S3 := ⟨stdVec 0, by simp [stdVec]⟩
  let y : S3 := ⟨stdVec 2, by simp [stdVec]⟩
  have hiter (n : ℕ) (z : S3) : h (sphereMulLeftI^[n] z) = h z * g ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', hg, ih, pow_succ, mul_assoc]
  have hedge (σ : (TopCat.toSSet.obj (TopCat.of S3)).obj (.op (.mk 3))) (i j : Fin 4) :
      τ.edgeValue (singularSimplexMap 3 (sphereCoverMap Quaternion.quarterSubgroup) σ) i j =
        (h (SingularSimplex.toMap σ (stdSimplex.vertex i)))⁻¹ *
          h (SingularSimplex.toMap σ (stdSimplex.vertex j)) := by
    refine (congrArg (fun ρ => PathTransport.edgeValue ρ σ i j) hh).trans ?_
    rw [PathTransport.edgeValue_gauge]
    exact congrArg (· * _) (mul_one _)
  rw [lensChain_eq_sum linearIndependent_stdVec, chainPhase_sum_right]
  simp only [chainPhase, Finsupp.linearCombination_single, one_smul]
  have key (n : Fin 4) (hn) : (τ.cochain₃ cocycle (singularSimplexMap 3
      (sphereCoverMap Quaternion.quarterSubgroup)
        (radialSimplex (affSimplex (lensVertex stdVec n)) hn))).toMul =
      ZMod.toCircle (exponent g.toAdd ((n : ℕ) * g.toAdd +
        (- (h x).toAdd + (h y).toAdd - g.toAdd)) g.toAdd) := by
    obtain ⟨e0, e1, e2, e3⟩ := lensVertex_eq n x y rfl rfl
    rw [PathTransport.cochain₃_apply, hedge, hedge, hedge, toMap_vertex hn 0 _ e0.symm,
      toMap_vertex hn 1 _ e1.symm, toMap_vertex hn 2 _ e2.symm, toMap_vertex hn 3 _ e3.symm,
      hiter, hiter, hg, toMul_ofMul, cocycle]
    congr 2
    · simp
    · simp
      ring
    · simp [pow_succ]
  rw [Finset.prod_congr rfl fun n _ => key n _, Fin.prod_univ_four, ← AddChar.map_add_eq_mul,
    ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  refine congrArg _ (Eq.trans ?_
    (sum_exponent (-(h x).toAdd + (h y).toAdd - g.toAdd) g.toAdd))
  rw [Fin.sum_univ_four]

/-- The image in the lens space of a path along a quarter turn. -/
def quarterLoop (x : S3) (p : Path x (sphereMulLeftI x)) :
    Path (sphereCoverMap Quaternion.quarterSubgroup x)
      (sphereCoverMap Quaternion.quarterSubgroup x) :=
  (p.map (sphereCoverMap Quaternion.quarterSubgroup).continuous).cast rfl
    (sphereCover_sphereMulLeftI x).symm

/-- The loop of a quarter turn has order four. -/
theorem orderOf_quarterLoop (x : S3) (p : Path x (sphereMulLeftI x)) :
    orderOf (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (quarterLoop x p))) = 4 := by
  refine (orderOf_eq_prime_pow (p := 2) (n := 1) (fun h => ?_) ?_).trans (by norm_num)
  · rw [pow_one, pow_two] at h
    have h1 : ((quarterLoop x p).trans (quarterLoop x p)).Homotopic (Path.refl _) :=
      Path.Homotopic.Quotient.eq.1 h
    have h2 := isCoveringMap_sphereCover_quarterSubgroup.eq_of_homotopic
      (p.trans (p.map sphereMulLeftI.continuous)) (Path.refl x) (fun t => ?_) (fun t => rfl) h1
    · have h3 := congrArg (fun z : S3 => (z : EuclideanSpace ℝ (Fin 4))) h2
      simp only [coe_sphereMulLeftI, coordMulLeftI_coordMulLeftI] at h3
      exact (ne_neg_of_mem_unit_sphere ℝ x) (Subtype.ext h3.symm)
    · simp only [Path.trans_apply]
      split_ifs
      · rfl
      · exact sphereCover_sphereMulLeftI _
  · have h4 : Nat.card (FundamentalGroup Lens (sphereCoverMap Quaternion.quarterSubgroup x)) =
        2 ^ (1 + 1) :=
      (SphereQuotient.card_fundamentalGroup _ _).trans Quaternion.card_quarterSubgroup
    rw [← h4]
    exact pow_card_eq_one'

/-- The flat bundles on the lens space are given by their values on the quarter loop. -/
theorem bijective_apply_quarterLoop (x : S3) (p : Path x (sphereMulLeftI x)) :
    Function.Bijective fun γ : FundamentalGroup Lens (sphereCoverMap Quaternion.quarterSubgroup x)
      →* Multiplicative (ZMod 4) =>
        γ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (quarterLoop x p))) := by
  have hmem : ∀ a, a ∈ Subgroup.zpowers
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (quarterLoop x p))) := by
    have h4 : Nat.card (FundamentalGroup Lens (sphereCoverMap Quaternion.quarterSubgroup x)) =
        4 := (SphereQuotient.card_fundamentalGroup _ _).trans Quaternion.card_quarterSubgroup
    have : Finite (FundamentalGroup Lens (sphereCoverMap Quaternion.quarterSubgroup x)) :=
      Nat.finite_of_card_ne_zero (by rw [h4]; norm_num)
    refine Subgroup.eq_top_iff' _ |>.1 (Subgroup.eq_top_of_card_eq _ ?_)
    rw [Nat.card_zpowers, orderOf_quarterLoop, h4]
  refine ⟨fun γ γ' h => MonoidHom.ext fun a => ?_, fun b => ?_⟩
  · obtain ⟨n, rfl⟩ := hmem a
    simp only [map_zpow]
    exact congrArg (· ^ n) h
  · refine ⟨monoidHomOfForallMemZpowers hmem (g' := b) ?_, monoidHomOfForallMemZpowers_apply_gen ..⟩
    rw [orderOf_quarterLoop]
    refine (orderOf_dvd_natCard b).trans (dvd_of_eq ?_)
    simp

/-- **The Dijkgraaf–Witten invariant of `L(4, 1)`** for the cocycle `i ^ (a * ⌊(b + c) / 4⌋)`. -/
theorem isDijkgraafWittenInvariant₃_iff (z : ℂ) :
    IsDijkgraafWittenInvariant₃ cocycle isMulCocycle₃_cocycle
      (SphereQuotient.orientation Quaternion.quarterSubgroup) z ↔ z = (1 + Complex.I) / 2 := by
  have := SphereQuotient.boundarylessManifold Quaternion.quarterSubgroup
  have key : ∀ (x : Lens) (w : singularChain Lens 3),
      Manifold.IsFundamentalCycle (SphereQuotient.orientation Quaternion.quarterSubgroup) w →
      (Nat.card (Multiplicative (ZMod 4)) : ℂ)⁻¹ *
        ∑ᶠ γ : FundamentalGroup Lens x →* Multiplicative (ZMod 4),
          (holonomyAction₃ cocycle x γ w : ℂ) = (1 + Complex.I) / 2 := by
    intro x' w hw
    obtain ⟨x, rfl⟩ : ∃ x, sphereCoverMap Quaternion.quarterSubgroup x = x' :=
      sphereCover_quarterSubgroup_surjective x'
    have := simplyConnectedSpace_sphere
    let p : Path x (sphereMulLeftI x) := PathConnectedSpace.somePath _ _
    have hγ (γ : FundamentalGroup Lens (sphereCoverMap Quaternion.quarterSubgroup x) →*
        Multiplicative (ZMod 4)) : holonomyAction₃ cocycle _ γ w = ZMod.toCircle
          ((γ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (quarterLoop x p)))).toAdd
            ^ 2) := by
      have hτ := (exists_pathTransport_holonomy _ γ).choose_spec
      rw [holonomyAction₃]
      set τ := (exists_pathTransport_holonomy _ γ).choose
      obtain ⟨h, g, hg, hh⟩ := exists_potential τ
      obtain ⟨-, c, hc⟩ := (Manifold.isFundamentalCycle_iff_homologous
        isFundamentalCycle_lensChain).1 hw
      have h1 : chainPhase (τ.cochain₃ cocycle) w =
          chainPhase (τ.cochain₃ cocycle) (lensChain stdVec) := by
        rw [← sub_add_cancel w (lensChain stdVec), ← hc, chainPhase_add_right,
          chainPhase_cochain₃_boundary isMulCocycle₃_cocycle, one_mul]
      have h2 : τ.toFun (quarterLoop x p) = g := by
        have h3 : τ.toFun (quarterLoop x p) =
            (τ.comap (sphereCoverMap Quaternion.quarterSubgroup)).toFun p :=
          τ.map_cast _ _ _
        rw [h3, hh, PathTransport.trivial_gauge_toFun, hg, inv_mul_cancel_left]
      rw [h1, chainPhase_lensChain τ hg hh, hτ, h2]
      simp
    have hi : (ZMod.toCircle (1 : ZMod 4) : ℂ) = Complex.I := by
      rw [← Int.cast_one, ZMod.toCircle_intCast]
      refine (congrArg Complex.exp ?_).trans Complex.exp_pi_div_two_mul_I
      push_cast
      ring
    rw [finsum_eq_of_bijective _ (bijective_apply_quarterLoop x p)
      (g := fun b => (ZMod.toCircle (b.toAdd ^ 2) : ℂ)) fun γ => by rw [hγ],
      finsum_eq_sum_of_fintype, ← Multiplicative.ofAdd.sum_comp]
    have hs : ∑ a : ZMod 4, (ZMod.toCircle (a ^ 2) : ℂ) = 2 * (1 + Complex.I) := by
      refine (Fin.sum_univ_four _).trans ?_
      change (ZMod.toCircle ((0 : ZMod 4) ^ 2) : ℂ) + ZMod.toCircle ((1 : ZMod 4) ^ 2) +
        ZMod.toCircle ((2 : ZMod 4) ^ 2) + ZMod.toCircle ((3 : ZMod 4) ^ 2) = _
      rw [show (2 : ZMod 4) ^ 2 = 0 from rfl, show (3 : ZMod 4) ^ 2 = 1 from rfl,
        zero_pow two_ne_zero, one_pow, AddChar.map_zero_eq_one, hi, Circle.coe_one]
      ring
    simp only [toAdd_ofAdd, hs, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    push_cast
    ring
  rw [isDijkgraafWittenInvariant₃_iff_of_connectedSpace]
  obtain ⟨x⟩ : Nonempty Lens := inferInstance
  exact ⟨fun ⟨x, w, _, hw, h⟩ => h.trans (key x w hw), fun h => ⟨x, lensChain stdVec,
    isFundamentalCycle_lensChain.boundary_eq_zero, isFundamentalCycle_lensChain,
    h.trans (key x _ isFundamentalCycle_lensChain).symm⟩⟩

end FurtherTheory.LensFourOne
