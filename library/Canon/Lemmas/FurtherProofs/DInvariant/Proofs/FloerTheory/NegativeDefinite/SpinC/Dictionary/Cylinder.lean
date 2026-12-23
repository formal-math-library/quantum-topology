import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Dictionary.Difference
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Dictionary.Transfer

/-!
# The chain of the cylinder

The cylinder over a rational homology sphere has no rational cohomology of degree two, so the
value of a closed cochain on a chain of the cylinder depends on the boundary of the chain alone.
On a trace with a model of its orbits along the longitude the number on any such chain is
therefore the number on the band.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.linearCombination_eq_of_cylinder`:
  chains with one boundary.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel.hasTraceValue_band_iff`:
  the band and the cylinder. -/

open Set Metric AlgebraicTopology FloerAnalysis SingularSimplex

open CategoryTheory Simplicial

open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

open _root_.FloerTheory.NegativeDefinite _root_.FloerTheory.NegativeDefinite.SpinC

open FurtherProofs.DInvariant

open TraceSquare

variable {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N}
  {Fs : Manifold.FramedSphere.Embedding M.orientation 1 2}
  {c : M.carrier × unitInterval → W.carrier} {h : Plane × Plane → W.carrier}

/-- The cylinder over a rational homology sphere has no cohomology of degree two. -/
theorem subsingleton_cohomology_cylinder
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) :
    Subsingleton (singularCohomologyB ℚ (M.carrier × unitInterval) ℚ 2) := by
  let p : C(M.carrier × unitInterval, M.carrier) := ⟨Prod.fst, continuous_fst⟩
  let i : C(M.carrier, M.carrier × unitInterval) := ⟨fun x => (x, 0), by fun_prop⟩
  have hH : (i.comp p).Homotopic (ContinuousMap.id (M.carrier × unitInterval)) :=
    ⟨{ toFun := fun q => (q.2.1, q.1 * q.2.2)
       continuous_toFun := (continuous_fst.comp continuous_snd).prodMk
         (continuous_fst.mul (continuous_snd.comp continuous_snd))
       map_zero_left := fun q => by simp [i, p]
       map_one_left := fun q => by simp }⟩
  have := hM.subsingleton_singularCohomologyB_two M.orientation
  refine ⟨fun a b => ?_⟩
  have e : ∀ u : singularCohomologyB ℚ (M.carrier × unitInterval) ℚ 2,
      singularCohomologyB.map ℚ ℚ 2 p (singularCohomologyB.map ℚ ℚ 2 i u) = u := fun u => by
    rw [singularCohomologyB.map_map, singularCohomologyB.map_eq_of_homotopic ℚ ℚ 2 hH,
      singularCohomologyB.map_id, LinearMap.id_apply]
  rw [← e a, ← e b, Subsingleton.elim (singularCohomologyB.map ℚ ℚ 2 i a)
    (singularCohomologyB.map ℚ ℚ 2 i b)]

/-- **Chains of the cylinder with one boundary have one value.** -/
theorem linearCombination_eq_of_cylinder
    (hS : Fs.IsTraceWith N.orientation W.orientation (Sum.elim W.inEnd W.outEnd) c h)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) {ψ : singularCochain W.carrier ℚ 2}
    (hψ : singularCoboundary ℚ W.carrier ℚ 2 ψ = 0) {A A' : singularChain W.carrier 2}
    (hA : A ∈ singularChainsIn W.carrier (range c) 2)
    (hA' : A' ∈ singularChainsIn W.carrier (range c) 2)
    (hb : singularChainBoundary W.carrier 2 A = singularChainBoundary W.carrier 2 A') :
    Finsupp.linearCombination ℤ ψ A = Finsupp.linearCombination ℤ ψ A' := by
  rw [← sub_eq_zero, ← map_sub]
  obtain ⟨D', hD'⟩ := Submodule.sub_mem _ hA hA'
  let em := hS.1.isEmbedding.toHomeomorph
  let E : singularChain (M.carrier × unitInterval) 2 :=
    singularChainPush 2 ⟨em.symm, em.symm.continuous⟩ D'
  have hE : singularChainPush 2 (cylinderMap hS) E = A - A' := by
    rw [← singularChainPush_comp, ← hD']
    exact congrArg (fun f => singularChainPush 2 f D')
      (ContinuousMap.ext fun x => congrArg Subtype.val (em.apply_symm_apply x))
  have hEb : singularChainBoundary _ 2 E = 0 := by
    refine singularChainPush_injective 1 (f := cylinderMap hS) hS.1.injective ?_
    rw [map_zero, ← singularChainBoundary_singularChainPush 2, hE, map_sub, hb, sub_self]
  have hc : singularCoboundary ℚ (M.carrier × unitInterval) ℚ 2
      (singularCochainMap ℚ ℚ 2 (cylinderMap hS) ψ) = 0 := by
    rw [← singularCochainMap_singularCoboundary ℚ ℚ 2 (cylinderMap hS), hψ, map_zero]
  obtain ⟨K, hK⟩ : ∃ K, singularCoboundary ℚ (M.carrier × unitInterval) ℚ 1 K =
      singularCochainMap ℚ ℚ 2 (cylinderMap hS) ψ := by
    have h0 : (Submodule.Quotient.mk ⟨_, mem_singularCocycles_iff.2 hc⟩ :
        singularCohomologyB ℚ (M.carrier × unitInterval) ℚ 2) = 0 :=
      @Subsingleton.elim _ (subsingleton_cohomology_cylinder hM) _ _
    have h1 := (Submodule.Quotient.mk_eq_zero _).1 h0
    exact mem_singularCoboundaries_succ_iff.1 (Submodule.mem_comap.1 h1)
  rw [← hE, linearCombination_push, ← hK]
  refine (linearCombination_singularCoboundaryTo (R := ℚ) 2 K E).trans ?_
  rw [hEb, map_zero]

namespace TraceModel

variable {D : TraceModel W.carrier M.carrier N.carrier} {Y : Type} [TopologicalSpace Y]
  [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {K : Knot.Link (𝓡 3) Y 1} {oY : Manifold.Orientation (𝓡 3) Y} {T : Knot.Tube K}
  {p q r s : ℤ} {oN : Manifold.Orientation (𝓡 3) N.carrier}
  {Fi : Surgery.Filling oY T p q r s N.carrier oN} {a₀ : ℝ}
  {C : singularChain (unitInterval × Circle) 2}

/-- The loop `t ↦ exp 2πt` runs over the whole circle. -/
theorem exists_exp_two_pi_mul (z : Circle) : ∃ u : ℝ, Circle.exp (2 * π * u) = z := by
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective z
  exact ⟨θ / (2 * π), by rw [mul_div_cancel₀ _ (by positivity), hθ]⟩

/-- **The number on the band and on the cylinder.** -/
theorem hasTraceValue_band_iff
    (hS : Fs.IsTraceWith N.orientation W.orientation (Sum.elim W.inEnd W.outEnd) c h)
    (hfootM : ∀ y, W.inEnd y ∈ D.lower.domain ∧ D.lower.base (W.inEnd y) = y ∧
      D.lower.time (W.inEnd y) = 0)
    (hfootN : ∀ y, W.outEnd y ∈ D.upper.domain ∧ D.upper.base (W.outEnd y) = y ∧
      D.upper.time (W.outEnd y) = 0)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (hrange : D.across '' D.coreᶜ = Fi.coreCircleᶜ)
    (hlong : ∀ t : ℝ, meridianBack hrange a₀ one_pos (Circle.exp (2 * π * t)) =
      (longitudeLoop Fs t : M.carrier))
    (hcyl : ∀ (t : ℝ) (σ : unitInterval),
      c ((longitudeLoop Fs t : M.carrier), σ) ∈ D.lower.domain ∧
      D.lower.base (c ((longitudeLoop Fs t : M.carrier), σ)) = (longitudeLoop Fs t : M.carrier))
    {γ : C(ℝ, N.carrier)}
    (hγ : ∀ u ∈ Icc (0 : ℝ) 1, W.outEnd (γ u) = c ((longitudeLoop Fs u : M.carrier), 1))
    {A : singularChain W.carrier 2} (hA : A ∈ singularChainsIn W.carrier (range c) 2)
    (hAb : singularChainBoundary W.carrier 2 A = Finsupp.single (seg (W.outEnd.comp γ) 0 1) 1 -
      Finsupp.single (seg (W.inEnd.comp ((exteriorIncl Fs).comp (longitudeLoop Fs))) 0 1) 1)
    (hC : singularChainBoundary _ 2 C = Finsupp.single (ofPath (loopPath (annulusRim 1))) 1 -
      Finsupp.single (ofPath (loopPath (annulusRim 0))) 1)
    (σ : SpinCStructure W.orientation) (Λ : ℚ) :
    HasTraceValue γ ((exteriorIncl Fs).comp (longitudeLoop Fs)) A σ Λ ↔
      HasTraceValue (circleLoop (meridianCircle Fi a₀ 1))
        (circleLoop (meridianBack hrange a₀ one_pos))
        (singularChainPush 2 (D.band _ (meridianBack_notMem hrange a₀ one_pos)) C) σ Λ := by
  set l := meridianBack hrange a₀ one_pos
  set f := meridianCircle Fi a₀ 1
  have hl := meridianBack_notMem hrange a₀ one_pos
  have hll : (exteriorIncl Fs).comp (longitudeLoop Fs) = circleLoop l :=
    ContinuousMap.ext fun u => (hlong u).symm
  let B : C(unitInterval × Circle, W.carrier) :=
    (cylinderMap hS).comp ⟨fun x => (l x.2, x.1),
      (l.continuous.comp continuous_snd).prodMk continuous_fst⟩
  have hB : ∀ x, B x ∈ D.lower.domain ∧ D.lower.base (B x) = l x.2 := fun x => by
    obtain ⟨u, hu⟩ := exists_exp_two_pi_mul x.2
    show c (l x.2, x.1) ∈ _ ∧ D.lower.base (c (l x.2, x.1)) = l x.2
    rw [← hu, hlong]
    exact hcyl u x.1
  have hB₀ : ∀ z, B (0, z) = W.inEnd (l z) := fun z => (inEnd_eq hS _).symm
  obtain ⟨γ₀, hγ₀⟩ := exists_outLoop hS
  have hγ₀f : ∀ u : ℝ, γ₀ u = f (Circle.exp (2 * π * u)) := fun u => by
    obtain ⟨hd, hb⟩ := hcyl u 1
    rw [← hγ₀] at hd hb
    have e := D.base_eq _ ⟨hd, (hfootN (γ₀ u)).1⟩
    rw [hb, (hfootN (γ₀ u)).2.1, ← hlong] at e
    exact e.trans (backPoint_spec hrange
      (meridianCircle_notMem Fi a₀ one_pos (Circle.exp (2 * π * u)))).2
  have hB₁ : ∀ z, B (1, z) = W.outEnd (f z) := fun z => by
    obtain ⟨u, rfl⟩ := exists_exp_two_pi_mul z
    show c (l (Circle.exp (2 * π * u)), 1) = _
    rw [hlong, ← hγ₀, hγ₀f]
  have hband : ∀ z, D.band l hl (1, z) = W.outEnd (f z) := fun z => by
    show D.lower.point (((1 : unitInterval) : ℝ) * _) _ = _
    rw [Set.Icc.coe_one, one_mul]
    exact (band_ends hrange hfootM hfootN (meridianCircle_notMem Fi a₀ one_pos z)).2
  have hγf : seg γ 0 1 = seg (circleLoop f) 0 1 := seg_congr fun u hu => by
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add]
    refine W.isClosedEmbedding_outCollar_zero.injective ?_
    show W.outEnd (γ u) = W.outEnd (f (Circle.exp (2 * π * u)))
    rw [hγ u hu, ← hγ₀f, hγ₀]
  have hγo : seg (W.outEnd.comp γ) 0 1 = seg (W.outEnd.comp (circleLoop f)) 0 1 := by
    rw [← map_seg_apply, ← map_seg_apply, hγf]
  have hends : ∀ (P : C(unitInterval × Circle, W.carrier)),
      (∀ z, P (0, z) = W.inEnd (l z)) → (∀ z, P (1, z) = W.outEnd (f z)) →
      singularChainBoundary W.carrier 2 (singularChainPush 2 P C) =
        Finsupp.single (seg (W.outEnd.comp (circleLoop f)) 0 1) 1 -
          Finsupp.single (seg (W.inEnd.comp (circleLoop l)) 0 1) 1 := fun P h₀ h₁ => by
    rw [boundary_push_annulus hC,
      show P.comp (annulusRim 1) = W.outEnd.comp f from ContinuousMap.ext h₁,
      show P.comp (annulusRim 0) = W.inEnd.comp l from ContinuousMap.ext h₀,
      show W.outEnd.comp (circleLoop f) = circleLoop (W.outEnd.comp f) from rfl,
      show W.inEnd.comp (circleLoop l) = circleLoop (W.inEnd.comp l) from rfl,
      seg_circleLoop, seg_circleLoop]
  -- the value on `A` is the value on the annulus along the cylinder
  have hAB : ∀ Λ, HasTraceValue γ ((exteriorIncl Fs).comp (longitudeLoop Fs)) A σ Λ ↔
      HasTraceValue (circleLoop f) (circleLoop l) (singularChainPush 2 B C) σ Λ := fun Λ => by
    have key : ∀ ψ : relativeCocycles ℤ W.carrier ℤ (∅ : Set W.carrier) 2,
        Finsupp.linearCombination ℤ (fun x => (ψ.1 x : ℚ)) A =
          Finsupp.linearCombination ℤ (fun x => (ψ.1 x : ℚ)) (singularChainPush 2 B C) :=
      fun ψ => linearCombination_eq_of_cylinder hS hM
        (mem_singularCocycles_iff.1 (rat_mem_relativeCocycles ψ).2) hA
        (singularChainPush_mem_singularChainsIn_of_forall 2 B
          (fun x => mem_range_self (l x.2, x.1)) C)
        (by rw [hAb, hends B hB₀ hB₁, hγo, hll])
    constructor
    · rintro ⟨S, ψ, ζM, ζN, hs, hc, hζM, hζN, rfl⟩
      exact ⟨S, ψ, ζM, ζN, hs, hc, hζM, hζN, by rw [hγf, hll, key]⟩
    · rintro ⟨S, ψ, ζM, ζN, hs, hc, hζM, hζN, rfl⟩
      exact ⟨S, ψ, ζM, ζN, hs, hc, hζM, hζN, by rw [hγf, hll, key]⟩
  rw [hAB]
  refine ⟨fun h => ?_, hasTraceValue_of_orbits hfootM hband B hB hB₀ hB₁ hC⟩
  obtain ⟨Λb, hb⟩ := exists_hasTraceValue hM hN (circleLoop f) (circleLoop l)
    (singularChainPush 2 (D.band l hl) C) σ
  have hcl : ∀ {Z : Type} [TopologicalSpace Z] (g : C(Circle, Z)),
      circleLoop g 0 = circleLoop g 1 := fun g => by
    show g (Circle.exp _) = g (Circle.exp _)
    rw [mul_zero, mul_one, Circle.exp_zero, Circle.exp_two_pi]
  rwa [← (hasTraceValue_of_orbits hfootM hband B hB hB₀ hB₁ hC hb).unique hM hN (hcl f) (hcl l)
    (hends B hB₀ hB₁) h]

end TraceModel

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

end
