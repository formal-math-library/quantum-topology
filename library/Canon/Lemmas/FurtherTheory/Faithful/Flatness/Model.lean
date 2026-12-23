/-
The germs of families of sections of a line bundle over the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Flatness.Family
import Canon.Lemmas.FurtherTheory.Faithful.Flatness.Holomorphic
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Order

/-!
# The germs of families of sections

Near a point of the circle bundle the families of sections over the coordinate space of Teichmüller
space are, in a local section of the bundle, functions on a vector space, and the covariant
derivatives of a connection are operators on their germs.

## Main definitions and results

* `FurtherTheory.Faithful.SectionGerms`: the germs and the operators;
* `FurtherTheory.Faithful.isFirstOrder_of_sectionGerms`: the curvature has order at most one.
-/

open Filter FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherTheory.Faithful

open smoothGerm

variable {g n N : ℕ} {d : ZMod n}

/-- The germs at `p₀` of the families of sections of the `k`-th power of the line bundle over the
coordinate space, near its point `y₀`, with the covariant derivatives of the connection `U`. -/
structure SectionGerms (Q : QuantumModuli g n d) (C : TeichmullerCoordinates g N) (k : ℕ+)
    (U : EuclideanSpace ℝ (Fin N) → Fin N → (IrrTotal Q → ℂ) → IrrTotal Q → ℂ)
    (y₀ : EuclideanSpace ℝ (Fin N)) (p₀ : IrrTotal Q) where
  /-- The number of complex coordinates. -/
  dim : ℕ
  /-- The coordinates. -/
  coord : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))
  /-- The local section. -/
  lift : EuclideanSpace ℝ (Fin (moduliDim g n)) → IrrTotal Q
  lift_coord : lift (coord (Q.projIrr p₀)) = p₀
  continuousAt_coord : ContinuousAt coord (Q.projIrr p₀)
  proj_lift : ∀ᶠ m in 𝓝 (Q.projIrr p₀), Q.projIrr (lift (coord m)) = m
  /-- The germs. -/
  frame : HitchinFrame (smoothGerm (y₀, coord (Q.projIrr p₀))) (Fin dim ⊕ Fin dim) (Fin dim)
  z_mem : ∀ a, frame.z a ∈ smoothNear (y₀, coord (Q.projIrr p₀))
  /-- The covariant derivatives. -/
  cov : Fin N → Module.End ℂ (smoothGerm (y₀, coord (Q.projIrr p₀)))
  /-- The factor of the second order part. -/
  factor : ℂ
  factor_ne_zero : factor ≠ 0
  /-- The part of order zero. -/
  potential : Fin N → smoothGerm (y₀, coord (Q.projIrr p₀))
  isConnection : ∀ i, frame.IsConnection (smoothNear _) factor
    (smoothGerm.deriv (EuclideanSpace.single i 1, 0)) (potential i) (cov i)
  isGermOf_cov : ∀ i S F, IsSectionFamily Q k S → IsGermOf F (fun z => S z.1 (lift z.2)) →
    IsGermOf (cov i F) fun z => familyCov U i S z.1 (lift z.2)
  exists_family : ∀ F ∈ smoothNear (y₀, coord (Q.projIrr p₀)),
    ∃ S, IsSectionFamily Q k S ∧ IsGermOf F fun z => S z.1 (lift z.2)
  mem_smoothNear : ∀ S F, IsSectionFamily Q k S → IsGermOf F (fun z => S z.1 (lift z.2)) →
    F ∈ smoothNear (y₀, coord (Q.projIrr p₀))
  isHolomorphic_iff : ∀ S F, IsSectionFamily Q k S → IsGermOf F (fun z => S z.1 (lift z.2)) →
    (frame.IsHolomorphic F ↔ ∀ᶠ z in 𝓝 (y₀, coord (Q.projIrr p₀)),
      Q.IsHolomorphicAt (C.lift z.1) (C.isTeichmullerPoint_lift z.1) k (S z.1) (lift z.2))
  exists_isUnit : ∃ F ∈ smoothNear (y₀, coord (Q.projIrr p₀)), IsUnit F ∧ frame.IsHolomorphic F
  exists_function : ∀ f, (∀ᶠ m in 𝓝 (Q.projIrr p₀),
    IsHolomorphicModuliFunctionAt Q (C.lift y₀) (C.isTeichmullerPoint_lift y₀) f m) →
      ∃ F ∈ smoothNear (y₀, coord (Q.projIrr p₀)), (∀ a, frame.del (Sum.inr a) F = 0) ∧
        ∃ φ, IsGermOf F φ ∧ ∀ᶠ x in 𝓝 (coord (Q.projIrr p₀)), φ (y₀, x) = f (Q.projIrr (lift x))
  exists_section : ∀ s ∈ Q.smoothSections k, (∀ᶠ p in 𝓝 p₀,
    Q.IsHolomorphicAt (C.lift y₀) (C.isTeichmullerPoint_lift y₀) k s p) →
      ∃ F ∈ smoothNear (y₀, coord (Q.projIrr p₀)), frame.IsHolomorphic F ∧
        ∃ f, IsGermOf F f ∧ ∀ᶠ x in 𝓝 (coord (Q.projIrr p₀)), f (y₀, x) = s (lift x)

variable {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N} {k : ℕ+}
  {U : EuclideanSpace ℝ (Fin N) → Fin N → (IrrTotal Q → ℂ) → IrrTotal Q → ℂ}
  (hU : IsCoordinateFamily Q C k U)

include hU in
/-- The curvature of a connection is local. -/
theorem coordCurvature_congr (y : EuclideanSpace ℝ (Fin N)) (i j : Fin N) {s s' : IrrTotal Q → ℂ}
    (hs : s ∈ Q.smoothSections k) (hs' : s' ∈ Q.smoothSections k) {p : IrrTotal Q}
    (h : s =ᶠ[𝓝 p] s') : coordCurvature U y i j s p = coordCurvature U y i j s' p := by
  have h0 : s - s' =ᶠ[𝓝 p] 0 := h.mono fun q hq => by rw [Pi.sub_apply, hq, sub_self]; rfl
  have hss := (Q.smoothSections k).sub_mem hs hs'
  have hloc := fun y i => isLocalOperator_of_hasOrderAtMostTwo (hU.symbol y i).1
  have h1 : ∀ y i, U y i (s - s') =ᶠ[𝓝 p] 0 := fun y i =>
    h0.eventuallyEq_nhds.mono fun q hq => hloc y i _ hss q hq
  have h2 : coordCurvature U y i j (s - s') p = 0 := by
    have h3 : ∀ v i, deriv (fun t : ℝ => U (y + t • v) i (s - s') p) 0 = 0 := fun v i => by
      simp [fun t : ℝ => (h1 (y + t • v) i).self_of_nhds]
    rw [coordCurvature, h3, h3, hloc y i _ (hU.mem_smoothSections y j _ hss) p (h1 y j),
      hloc y j _ (hU.mem_smoothSections y i _ hss) p (h1 y i)]
    simp
  have h4 := congrFun (hU.coordCurvature_add y i j hs' hss) p
  rw [add_sub_cancel, Pi.add_apply, h2, add_zero] at h4
  exact h4

variable (hUs : ∀ i S, IsSectionFamily Q k S → ContMDiff
    (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
      fun q : EuclideanSpace ℝ (Fin N) × IrrTotal Q => U q.1 i (S q.1) q.2)

include hU hUs in
/-- The curvature of a connection on a smooth family of sections. -/
theorem IsSectionFamily.coordCurvature {S : EuclideanSpace ℝ (Fin N) → IrrTotal Q → ℂ}
    (hS : IsSectionFamily Q k S) (i j : Fin N) :
    IsSectionFamily Q k fun y => coordCurvature U y i j (S y) where
  contMDiff := (((hS.familyCov hU hUs j).familyCov hU hUs i).contMDiff.sub
    ((hS.familyCov hU hUs i).familyCov hU hUs j).contMDiff).congr fun q =>
      (familyCov_familyCov_sub hU hS i j q.1 q.2).symm
  mem y := hU.coordCurvature_mem_smoothSections y i j (hS.mem y)

namespace SectionGerms

variable {y₀ : EuclideanSpace ℝ (Fin N)} {p₀ : IrrTotal Q} (G : SectionGerms Q C k U y₀ p₀)

/-- Smooth sections that agree on the local section agree near the point. -/
theorem eventuallyEq {s s' : IrrTotal Q → ℂ} (hs : s ∈ Q.smoothSections k)
    (hs' : s' ∈ Q.smoothSections k)
    (h : ∀ᶠ x in 𝓝 (G.coord (Q.projIrr p₀)), s (G.lift x) = s' (G.lift x)) : s =ᶠ[𝓝 p₀] s' := by
  let := Q.charted
  have hπ : ContinuousAt Q.projIrr p₀ := Q.contMDiff_proj.continuous.continuousAt
  filter_upwards [hπ.eventually (G.continuousAt_coord.eventually h), hπ.eventually G.proj_lift]
    with q hq hq'
  obtain ⟨c, hc⟩ := (Q.proj_eq_iff _ _).1 (congrArg Subtype.val hq')
  exact mul_right_cancel₀ (pow_ne_zero k (Circle.coe_ne_zero c))
    ((hs.2 c _ q hc).trans (hq.trans (hs'.2 c _ q hc).symm))

variable {S : EuclideanSpace ℝ (Fin N) → IrrTotal Q → ℂ} (hS : IsSectionFamily Q k S)
  {F : smoothGerm (y₀, G.coord (Q.projIrr p₀))}

section Family

include hU hUs hS

/-- The curvature is the commutator of the covariant derivatives of germs. -/
theorem isGermOf_lie (hF : IsGermOf F fun z => S z.1 (G.lift z.2)) (i j : Fin N) :
    IsGermOf (⁅G.cov i, G.cov j⁆ F) fun z => coordCurvature U z.1 i j (S z.1) (G.lift z.2) := by
  have h1 := fun i j => G.isGermOf_cov i _ _ (hS.familyCov hU hUs j) (G.isGermOf_cov j _ _ hS hF)
  exact ((h1 i j).sub (h1 j i)).congr
    (.of_forall fun z => familyCov_familyCov_sub hU hS i j z.1 (G.lift z.2))

/-- The curvature keeps holomorphic germs holomorphic. -/
theorem isHolomorphic_lie (hF : IsGermOf F fun z => S z.1 (G.lift z.2))
    (hFh : G.frame.IsHolomorphic F) (i j : Fin N) :
    G.frame.IsHolomorphic (⁅G.cov i, G.cov j⁆ F) := by
  have h1 := fun i j => (G.isConnection i).holomorphic _ (G.mem_smoothNear _ _
    (hS.familyCov hU hUs j) (G.isGermOf_cov j _ _ hS hF))
      ((G.isConnection j).holomorphic _ (G.mem_smoothNear _ _ hS hF) hFh)
  exact (h1 i j).sub (h1 j i)

end Family

include G hU hUs

/-- The curvature keeps sections that are holomorphic near the point holomorphic at the point. -/
theorem isHolomorphicAt_coordCurvature {s : IrrTotal Q → ℂ} (hs : s ∈ Q.smoothSections k)
    (h : ∀ᶠ p in 𝓝 p₀, Q.IsHolomorphicAt (C.lift y₀) (C.isTeichmullerPoint_lift y₀) k s p)
    (i j : Fin N) : Q.IsHolomorphicAt (C.lift y₀) (C.isTeichmullerPoint_lift y₀) k
      (coordCurvature U y₀ i j s) p₀ := by
  obtain ⟨F, hF, hFh, f, hFf, hfs⟩ := G.exists_section s hs h
  obtain ⟨S, hS, hFS⟩ := G.exists_family F hF
  have h1 : S y₀ =ᶠ[𝓝 p₀] s := G.eventuallyEq (hS.mem y₀) hs <| by
    have h2 : ContinuousAt (fun x => (y₀, x)) (G.coord (Q.projIrr p₀)) := by fun_prop
    filter_upwards [h2.eventually (hFS.eventuallyEq hFf), hfs] with x hx hx'
    exact hx.trans hx'
  have h2 := ((G.isHolomorphic_iff _ _ (hS.coordCurvature hU hUs i j)
    (G.isGermOf_lie hU hUs hS hFS i j)).1
      (G.isHolomorphic_lie hU hUs hS hFS hFh i j)).self_of_nhds
  rw [G.lift_coord] at h2
  refine (isHolomorphicSectionAt_congr ?_).1 h2
  exact h1.eventuallyEq_nhds.mono fun q hq => coordCurvature_congr hU y₀ i j (hS.mem y₀) hs hq

/-- The curvature kills the products of a section that is holomorphic near the point with two
holomorphic functions that vanish there. -/
theorem coordCurvature_mul_mul {s : IrrTotal Q → ℂ} (hs : s ∈ Q.smoothSections k)
    (h : ∀ᶠ p in 𝓝 p₀, Q.IsHolomorphicAt (C.lift y₀) (C.isTeichmullerPoint_lift y₀) k s p)
    {f f' : irreducibleModuli g n d → ℂ}
    (hf : letI := Q.charted; f ∈ vanishingFunctions (𝓡 (moduliDim g n))
      (Q.complexStructure (C.lift y₀) (C.isTeichmullerPoint_lift y₀)) (Q.projIrr p₀))
    (hf' : letI := Q.charted; f' ∈ vanishingFunctions (𝓡 (moduliDim g n))
      (Q.complexStructure (C.lift y₀) (C.isTeichmullerPoint_lift y₀)) (Q.projIrr p₀))
    (i j : Fin N) : coordCurvature U y₀ i j
      (fun q => f (Q.projIrr q) * (f' (Q.projIrr q) * s q)) p₀ = 0 := by
  let := Q.charted
  obtain ⟨F, hF, hFh, u, hFu, hus⟩ := G.exists_section s hs h
  obtain ⟨A, hA, hA0, a, hAa, haf⟩ := G.exists_function f hf.2.1
  obtain ⟨B, hB, hB0, b, hBb, hbf⟩ := G.exists_function f' hf'.2.1
  obtain ⟨F₀, hF₀, hu₀, hh₀⟩ := G.exists_isUnit
  obtain ⟨S, hS, hFS⟩ := G.exists_family _
    ((smoothNear (y₀, G.coord (Q.projIrr p₀))).mul_mem hA (mul_mem hB hF))
  have hm := complex_mul_mem_smoothSections Q hf.1 (complex_mul_mem_smoothSections Q hf'.1 hs)
  have h1 : S y₀ =ᶠ[𝓝 p₀] fun q => f (Q.projIrr q) * (f' (Q.projIrr q) * s q) :=
    G.eventuallyEq (hS.mem y₀) hm <| by
      have h2 : ContinuousAt (fun x => (y₀, x)) (G.coord (Q.projIrr p₀)) := by fun_prop
      filter_upwards [h2.eventually (hFS.eventuallyEq (hAa.mul (hBb.mul hFu))), hus, haf, hbf]
        with x hx h3 h4 h5
      rw [hx, h3, h4, h5]
  rw [← coordCurvature_congr hU y₀ i j (hS.mem y₀) hm h1]
  have h2 := (G.isConnection i).order_le_one (G.isConnection j) G.factor_ne_zero
    (fun F => smoothGerm.deriv_comm _ _ F) G.z_mem hF₀ hu₀ hh₀ hA0 hB0 F
  let v := value (y₀, G.coord (Q.projIrr p₀))
  have hv : ∀ {f : irreducibleModuli g n d → ℂ} {a A}, f (Q.projIrr p₀) = 0 → IsGermOf A a →
      (∀ᶠ x in 𝓝 (G.coord (Q.projIrr p₀)), a (y₀, x) = f (Q.projIrr (G.lift x))) → v A = 0 :=
    fun h0 hA ha => by rw [hA.value_eq, ha.self_of_nhds, G.lift_coord, h0]
  have h3 := congrArg v h2
  rw [map_sub, map_sub, map_mul v A, map_mul v B, hv hf.2.2 hAa haf, hv hf'.2.2 hBb hbf, zero_mul,
    zero_mul, sub_zero, sub_zero, map_zero, (G.isGermOf_lie hU hUs hS hFS i j).value_eq,
    G.lift_coord] at h3
  exact h3

end SectionGerms

/-- **The curvature of a connection has order at most one on holomorphic sections**, if near every
point the families of sections are germs with the properties of Hitchin's connection. -/
theorem isFirstOrder_of_sectionGerms (hU : IsCoordinateFamily Q C k U)
    (hUs : ∀ i S, IsSectionFamily Q k S → ContMDiff
      (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
        fun q : EuclideanSpace ℝ (Fin N) × IrrTotal Q => U q.1 i (S q.1) q.2)
    (hG : ∀ y p, Nonempty (SectionGerms Q C k U y p)) (y : EuclideanSpace ℝ (Fin N)) (i j : Fin N) :
    letI := Q.charted
    (moduliLine Q (C.lift y) (C.isTeichmullerPoint_lift y) k).IsFirstOrder
      (coordCurvature U y i j) := by
  let := Q.charted
  have hev : ∀ s m,
      (moduliLine Q (C.lift y) (C.isTeichmullerPoint_lift y) k).IsHolomorphicNear s m →
        ∀ p, Q.projIrr p = m → ∀ᶠ q in 𝓝 p,
          Q.IsHolomorphicAt (C.lift y) (C.isTeichmullerPoint_lift y) k s q := by
    rintro s _ h p rfl
    have hπ : ContinuousAt Q.projIrr p := Q.contMDiff_proj.continuous.continuousAt
    exact (hπ.eventually h).mono fun q hq => hq q rfl
  refine ⟨fun s hs s' hs' => hU.coordCurvature_add y i j hs hs',
    fun a s hs => hU.coordCurvature_smul y i j a hs,
    fun s hs => hU.coordCurvature_mem_smoothSections y i j hs, fun s hs m h => ?_,
    fun s hs m h f hf f' hf' p hp => ?_⟩
  · filter_upwards [h.eventually_nhds] with x hx p hp
    obtain ⟨G⟩ := hG y p
    exact G.isHolomorphicAt_coordCurvature hU hUs hs (hev s x hx p hp) i j
  · obtain rfl : Q.projIrr p = m := hp
    obtain ⟨G⟩ := hG y p
    exact G.coordCurvature_mul_mul hU hUs hs (hev s _ h p rfl) hf hf' i j

end FurtherTheory.Faithful

end
