/-
The linking equations of the meridian values of a surgery.
-/
import Canon.Kirby.SurgeryMeridian
import Canon.Lemmas.CGP.SurgeryClass
import Canon.Lemmas.DehnSurgery.ConjugateTube
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.FundamentalGroup.KillsLoop
import Canon.Lemmas.Kirby.UnknotSurgeryGroup
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.OrientedLongitude
import Canon.Lemmas.Knot.TubePreserves

/-!
# The linking equations of the meridian values

Let `g` exhibit `M` as the result of surgery on the framed link `L` along the tube `T`, and let a
class `h` of `M` have the value `a i` on the positive meridian of every component.  Then
`∏ i, a i ^ B j i = 1` for every component `j`, with `B` the linking matrix: the parallel of `j`
has the class `∑ i, B j i • μ i` in the homology of the exterior and bounds a disc of the handle.

## Main results

* `Knot.Tube.exists_conjOn_positiveMeridian`: a tube that preserves orientation, with the same
  parallels, whose meridian at radius `2` is the positive meridian.
* `Kirby.IsSurgeryExterior.exists_exteriorMap`: the map of the exterior extends to the complement
  of the link, and sends every parallel to a null-homotopic loop.
* `Kirby.IsSurgeryExterior.prod_zpow_meridianClassValue`: the linking equations.
-/

open scoped Manifold ContDiff
open Metric FundamentalGroup Topology

noncomputable section

namespace Knot.Tube

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- A reflected tube preserves orientation and reads the positive meridian without reflection. -/
theorem exists_conjOn_positiveMeridian (T : Tube L) :
    ∃ c : Fin n → Bool, (T.conjOn c).PreservesOrientation (Manifold.sphereOrientation 3) ∧
      ∀ (i : Fin n) (z : Circle), T.positiveMeridian i z = T.conjOn c i (0, 2 * (z : ℂ)) := by
  obtain ⟨c, hc⟩ := T.exists_conjOn_preserves (Manifold.sphereOrientation 3)
  refine ⟨c, hc, fun i z => ?_⟩
  have hn : - -Manifold.sphereOrientation 3 = Manifold.sphereOrientation 3 :=
    (fun o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =>
      show - -o = o by
        obtain ⟨f, hf⟩ := o
        show Manifold.Orientation.mk _ _ = _
        congr 1
        exact funext fun x => neg_neg (f x)) _
  have hp : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      (Manifold.sphereOrientation 3) (T i) ↔ c i = false := by
    constructor
    · intro hT
      by_contra hb
      have h1 := T.preserves_comp_discConj i (o := -Manifold.sphereOrientation 3)
        (by rw [hn]; exact hT)
      have h2 := hc i
      rw [Bool.not_eq_false] at hb
      have h3 : (fun p => T i (discConj p)) = T.conjOn c i := by
        funext p
        rw [conjOn_apply, hb]
        rfl
      rw [h3] at h1
      exact not_preserves_neg (T.conjOn c) i h2 h1
    · intro hb
      have h2 := hc i
      have h3 : (T.conjOn c i : ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T i := by
        funext p
        rw [conjOn_apply, hb]
        rfl
      rwa [h3] at h2
  rw [conjOn_apply]
  by_cases hb : c i = false
  · simp only [positiveMeridian, ContinuousMap.coe_mk, if_pos (hp.2 hb), hb]
    rfl
  · simp only [positiveMeridian, ContinuousMap.coe_mk, if_neg (fun h => hb (hp.1 h))]
    rw [Bool.not_eq_false] at hb
    simp [hb, discConjIf, map_ofNat]

end Knot.Tube

namespace Kirby.IsSurgeryExterior

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {T : Knot.Tube L.toLink} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}
  {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- The map of the exterior extends to the complement of the link, and sends every parallel to a
loop that bounds a disc of a handle. -/
theorem exists_exteriorMap (hx : IsSurgeryExterior L T M o g) :
    ∃ F : C(L.toLink.complement, M),
      (∀ y : L.toLink.complement,
        (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉ T.openTube → F y = g y) ∧
      ∀ (j : Fin n) (γ : C(Circle, L.toLink.complement)),
        (∀ z : Circle, (γ z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
          T j (Complex.arg (z : ℂ), 1)) → (F.comp γ).Nullhomotopic := by
  obtain ⟨-, ⟨e, he⟩, -, -⟩ := hx
  have hmem : ∀ x : T.exterior,
      Trace.ball (attachingMap T) ⟨x.1, sphere_subset_closedBall x.1.2⟩ ∈
        Trace.surgeredSphere (attachingMap T) := fun x =>
    Or.inl ⟨x.1, fun i a b hb hab => x.2 (hab ▸ (T.apply_mem_openTube_iff).2 hb), rfl⟩
  let B : C(T.exterior, M) := ⟨fun x => e.symm ⟨_, hmem x⟩,
    e.symm.continuous.comp (((continuous_quot_mk.comp continuous_inl).comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)).subtype_mk _)⟩
  have hB : ∀ (y : L.toLink.complement)
      (hy : (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ T.exterior),
      B (T.exteriorRetraction y) = e.symm ⟨_, hmem ⟨y.1, hy⟩⟩ := fun y hy =>
    congrArg B (T.exteriorRetraction_exteriorInclusion ⟨y.1, hy⟩)
  refine ⟨B.comp T.exteriorRetraction, fun y hy => ?_, fun j γ hγ => ?_⟩
  · refine (hB y hy).trans ?_
    apply e.injective
    rw [e.apply_symm_apply]
    exact Subtype.ext (he y.1 hy).symm
  · let w : C(unitInterval × Circle, closedBall (0 : ℂ) 1) :=
      ⟨fun p => ⟨((1 - (p.1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ), mem_closedBall_zero_iff.2 (by
          rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
          constructor <;> linarith [p.1.2.1, p.1.2.2])⟩,
        Continuous.subtype_mk (by fun_prop) _⟩
    have hh : Continuous fun p => Trace.handle (attachingMap T) j
        (w p, ⟨(1 : ℂ), mem_closedBall_zero_iff.2 (by simp)⟩) :=
      (continuous_quot_mk.comp (continuous_inr.comp (continuous_const.prodMk continuous_id))).comp
        (w.continuous.prodMk continuous_const)
    have hs : ∀ p, Trace.handle (attachingMap T) j
        (w p, ⟨(1 : ℂ), mem_closedBall_zero_iff.2 (by simp)⟩) ∈
          Trace.surgeredSphere (attachingMap T) := fun p =>
      Or.inr (Set.mem_iUnion.2 ⟨j, _, by simp, rfl⟩)
    let d : C(unitInterval × Circle, M) :=
      ⟨fun p => e.symm ⟨_, hs p⟩, e.symm.continuous.comp (hh.subtype_mk hs)⟩
    refine ⟨d (1, 1), ⟨⟨d, fun z => ?_, fun z => ?_⟩⟩⟩
    · have hy : (γ z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ T.exterior := fun hm => by
        rw [hγ z] at hm
        simpa using (T.apply_mem_openTube_iff).1 hm
      refine Eq.trans ?_ (hB (γ z) hy).symm
      refine congrArg e.symm (Subtype.ext ?_)
      refine Eq.trans ?_ (congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        Trace.ball (attachingMap T) ⟨x.1, sphere_subset_closedBall x.2⟩) (hγ z)).symm
      symm
      refine Quot.sound ⟨j, z, ⟨1, mem_closedBall_zero_iff.2 (by simp)⟩, rfl, ?_⟩
      simp [w]
    · refine congrArg e.symm (Subtype.ext ?_)
      simp [w]

/-- **The linking equations.**  The values of a class on the positive meridians of a surgery are
killed by the linking matrix. -/
theorem prod_zpow_meridianClassValue (hx : IsSurgeryExterior L T M o g) {x₀ : M} {G : Type*}
    [CommGroup G] {h : FundamentalGroup M x₀ →* G} {a : Fin n → G}
    (ha : ∀ i, IsMeridianClassValue h g T i (a i)) (j : Fin n) :
    ∏ i, a i ^ L.toLink.linkingMatrix L.framing j i = 1 := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := (isPathConnected_iff_pathConnectedSpace.1
    (Manifold3.isPathConnected_complement_of_tube T) :
    PathConnectedSpace L.toLink.complement)
  obtain ⟨F, hF, hnull⟩ := hx.exists_exteriorMap
  obtain ⟨c, hT, hpos⟩ := T.exists_conjOn_positiveMeridian
  let T' := T.conjOn c
  let y₀ := T'.basePoint j
  let P : ∀ i, Path (T'.basePoint i) y₀ := fun i => PathConnectedSpace.somePath _ _
  choose ℓ hℓ hℓ' using fun i => T'.exists_meridianCurve i
  have hfar : ∀ (i : Fin n) (z : Circle) (s : ℝ), 1 ≤ s →
      T' i (0, (s : ℂ) * (z : ℂ)) ∉ T.openTube := fun i z s hs => by
    rw [← T.openTube_conjOn c, Knot.Tube.apply_mem_openTube_iff]
    simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, not_lt]
    exact hs.trans (le_abs_self s)
  have hcurve : ∀ i, ∃ (γ : C(Circle, M)) (u : FundamentalGroup M x₀),
      (∀ z, γ z = g (T.positiveMeridian i z)) ∧ RepresentsLoop u γ ∧ h u = a i := ha
  choose γ u hγ hu hua using hcurve
  have hfree : ∀ i, (γ i).Homotopic (F.comp (ℓ i)) := fun i => by
    let d : C(unitInterval × Circle, L.toLink.complement) :=
      ⟨fun p => ⟨T' i (0, ((2 - (p.1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ)), T'.mem_complement i 0
          (mul_ne_zero (Complex.ofReal_ne_zero.2 (by linarith [p.1.2.2])) p.2.coe_ne_zero)⟩,
        Continuous.subtype_mk ((T'.contMDiff i).continuous.comp (by fun_prop)) _⟩
    refine ⟨⟨F.comp d, fun z => ?_, fun z => ?_⟩⟩
    · show F (d (0, z)) = γ i z
      rw [hγ, hpos, hF _ (hfar i z _ (by norm_num))]
      simp [d, T']
    · refine congrArg F (Subtype.ext ?_)
      rw [hℓ]
      simp [d]
      norm_num
  obtain ⟨q⟩ : Joined x₀ (F y₀) :=
    ((hu j).of_homotopic (hfree j)).joined.trans
      ⟨(PathConnectedSpace.somePath (ℓ j 1) y₀).map F.continuous⟩
  let ζ : FundamentalGroup L.toLink.complement y₀ →* G :=
    (h.comp (fundamentalGroupMulEquivOfPath q).symm.toMonoidHom).comp (FundamentalGroup.map F y₀)
  obtain ⟨ξ, hξm, hξp⟩ := T'.exists_monoidHom_linkingMatrix hT P fun i => Additive.ofMul (a i)
  let ξ' : FundamentalGroup L.toLink.complement y₀ →* G :=
    (MulEquiv.multiplicativeAdditive G).toMonoidHom.comp ξ
  have heq : ζ = ξ' := by
    refine MonoidHom.ext fun y => div_eq_one.1 ?_
    refine (MonoidHom.div_apply ζ ξ' y).symm.trans
      (T'.eq_one_of_forall_torusLoop (ζ / ξ') P (fun i => ?_) y)
    rw [MonoidHom.div_apply, div_eq_one]
    have hr := ((representsLoop_mulEquivOfPath_iff (P i)).2
      (representsLoop_fromPath _ (ℓ i) (hℓ' i))).map F
    have h1 := ((representsLoop_mulEquivOfPath_iff q).2 ((hu i).of_homotopic (hfree i))).map_eq
      (h.comp (fundamentalGroupMulEquivOfPath q).symm.toMonoidHom) hr
    refine h1.symm.trans ?_
    show h ((fundamentalGroupMulEquivOfPath q).symm _) = MulEquiv.multiplicativeAdditive G (ξ _)
    rw [MulEquiv.symm_apply_apply, hua, hξm]
    rfl
  obtain ⟨μ, hμ⟩ := exists_circleMap (T'.torusLoop j 0 1)
  have hk := killsLoop_of_nullhomotopic
    (h.comp (fundamentalGroupMulEquivOfPath q).symm.toMonoidHom) (hnull j μ fun z => by
      obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (2 * Real.pi * (t : ℝ))))
      rw [← T.conjOn_apply_one c, hμ t, hm, T'.periodic_int, T'.coe_torusLoop]
      simp)
  have hg := (representsLoop_mulEquivOfPath_iff (P j)).2 (representsLoop_fromPath _ μ hμ)
  have h2 : ξ' (fundamentalGroupMulEquivOfPath (P j)
      (fromPath (Path.Homotopic.Quotient.mk (T'.torusLoop j 0 1)))) = 1 := by
    rw [← heq]
    exact hk _ (hg.map F)
  have h3 : MulEquiv.multiplicativeAdditive G (Multiplicative.ofAdd (∑ i,
      L.toLink.linkingMatrix (fun i => (T'.corePair i).sphereLinkingNumber 0 1) j i •
        Additive.ofMul (a i))) = 1 := by
    rw [← hξp j]
    exact h2
  have hfr : (fun i => (T'.corePair i).sphereLinkingNumber 0 1) = L.framing := funext fun i => by
    rw [T.corePair_conjOn]
    exact hx.1 i
  rw [hfr] at h3
  refine Eq.trans ?_ h3
  show _ = Additive.toMul (∑ i, _ • Additive.ofMul (a i))
  rw [toMul_sum]
  rfl

end Kirby.IsSurgeryExterior

end
