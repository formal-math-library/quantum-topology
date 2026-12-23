/-
The suspension compares Floer cohomologies with signs.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.CornerSections
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.CrossedCount
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.CrossedOrientation
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.Velocity

/-!
# The suspension with signs

A coherent system of orientations for the suspension restricts to the fibres over the corners, and
the signed differential of the suspension has the signed differentials of the restrictions among
its blocks.  A single rigid strip counts `1` or `-1`.  So the cohomology with signs at the time zero
embeds in that at the time one.

## Main results

* `SeidelSmith.signedCount_eq_zero`, `SeidelSmith.signedCount_eq_one_or`: the signed number of no
  rigid strip and of one.
* `SeidelSmith.IsSuspension.signedCount_corners`: the signed numbers over a corner.
* `SeidelSmith.exists_injective_of_signed_suspension`: the injection on cohomology.
-/

open Set Metric HeegaardFloer FloerAnalysis Function
open EmbeddedKahler (rigidStrips)
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

section Count

variable {d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} (o : CoherentOrientation 𝒥 Tα Tβ)
  {x y : ↥(Tα ∩ Tβ)}

/-- Without rigid strips the signed number is zero. -/
theorem signedCount_eq_zero (h : rigidStrips J Tα Tβ (x : X) y = ∅) :
    o.signedCount J x y (fun _ => True) = 0 := by
  rw [signedCount_eq_finsum_diskSign (finite_support_diskSign (h ▸ finite_empty))]
  refine finsum_eq_zero_of_forall_eq_zero fun t => by_contra fun ht => ?_
  exact notMem_empty _ (h ▸ mem_rigidStrips_of_diskSign_ne_zero ht)

/-- A single rigid strip between different points counts `1` or `-1`. -/
theorem signedCount_eq_one_or (hJ : J ∈ 𝒥) (hxy : (x : X) ≠ y)
    (h : (rigidStrips J Tα Tβ (x : X) y).ncard = 1) :
    o.signedCount J x y (fun _ => True) = 1 ∨ o.signedCount J x y (fun _ => True) = -1 := by
  obtain ⟨O, hO⟩ := ncard_eq_one.1 h
  obtain ⟨φ, hφ, u, hu, hcut⟩ : O ∈ rigidStrips J Tα Tβ (x : X) y := hO ▸ mem_singleton O
  obtain ⟨rfl, hmem⟩ := GLUB.eq_setOf_isTranslate hφ hu
  rw [signedCount_eq_finsum_diskSign (finite_support_diskSign (hO ▸ finite_singleton _)),
    finsum_eq_single _ (φ, {v | IsTranslate u v}) fun t ht => by_contra fun h0 => ht ?_]
  · exact diskSign_eq_one_or o hJ hmem hcut hxy
  · have h1 : t.2 = {v | IsTranslate u v} :=
      mem_singleton_iff.1 (hO ▸ mem_rigidStrips_of_diskSign_ne_zero h0)
    exact Prod.ext (Stab.eq_of_mem_unparametrizedModuli
      (h1 ▸ mem_unparametrizedModuli_of_diskSign_ne_zero h0) hφ) h1

end Count

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {F : ℝ → M → M} {L₀ L₁ : Set M}
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {O : Set (M × PlanePair)}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (M × PlanePair)} {deg : ℝ → M → ℤ}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (M × PlanePair))}

/-- A single rigid strip of the suspension counts as a unit. -/
theorem IsSuspension.isUnit_signedCount (hA : IsSuspension J O A)
    (hi : HasIndices A (restingSet L₀) (movingSet F L₁) (suspendedDegree deg)) (hA𝒥 : A ∈ 𝒥)
    (o : CoherentOrientation 𝒥 (restingSet L₀) (movingSet F L₁)) (R : Type*) [CommRing R]
    {p q : ↥(restingSet L₀ ∩ movingSet F L₁)}
    (h : (rigidStrips A (restingSet L₀) (movingSet F L₁) p.1 q.1).ncard = 1) :
    IsUnit (o.signedCount A p q (fun _ => True) : R) := by
  have hdeg := suspendedDegree_eq_add_one hA hi p.2 q.2 (by rw [h]; exact one_ne_zero)
  obtain h1 | h1 := signedCount_eq_one_or o hA𝒥 (fun hpq => by rw [hpq] at hdeg; omega) h <;>
    simp [h1]

/-- **The signed numbers over a corner** are those of the fibre. -/
theorem IsSuspension.signedCount_corners (hA : IsSuspension J O A)
    (hO : ∀ p ∈ O, p.2 ∉ restRegion)
    (hi : HasIndices A (restingSet L₀) (movingSet F L₁) (suspendedDegree deg))
    (hstrips : ∀ p ∈ restingSet L₀ ∩ movingSet F L₁, ∀ q ∈ restingSet L₀ ∩ movingSet F L₁,
      (rigidStrips A (restingSet L₀) (movingSet F L₁) p q).Finite) (hA𝒥 : A ∈ 𝒥)
    {o : CoherentOrientation 𝒥 (restingSet L₀) (movingSet F L₁)} {b : Bool × Bool}
    (hr : HasIndices (J (bend (corners b))) L₀ (F (bend (corners b)) '' L₁)
      (deg (bend (corners b))))
    {o' : CoherentOrientation {J (bend (corners b))} L₀ (F (bend (corners b)) '' L₁)}
    (ho : (hA.isCrossedSection hO b).IsRestriction o o')
    (x y : ↥(L₀ ∩ F (bend (corners b)) '' L₁)) (hx hy) :
    o.signedCount A ⟨(x.1, corners b), hx⟩ ⟨(y.1, corners b), hy⟩ (fun _ => True) =
      o'.signedCount (J (bend (corners b))) x y (fun _ => True) := by
  have hJ := hA.isAlmostComplexPath_fibre (corners b)
  have hv : ∀ z, (ContinuousMap.const (closedBall (0 : ℂ) 1) (corners b)) z ∈ restRegion ∧
      bend ((ContinuousMap.const (closedBall (0 : ℂ) 1) (corners b)) z) = bend (corners b) :=
    fun _ => ⟨corners_mem_restRegion b, rfl⟩
  refine (ho.signedCount_eq hA𝒥 hA.isAlmostComplexPath hJ
    (fun _ _ h => congrArg Prod.fst h) (hstrips _ hx _ hy) (fun u hu => ?_) (fun w hw h => ?_)
    fun φ r hr hl => hA.isLinearization_crossedRep hO b hr hl).symm
  · obtain ⟨w, v₀, v₁, rfl, h₀, h₁⟩ := hA.exists_prodMk hu
    obtain rfl := disc_corner_self h₀
    obtain rfl := disc_corner_self h₁
    exact ⟨w, ((hA.isDiscBetween_iff hO hv).1 hu).1, rfl⟩
  · refine (mem_rigidStrips_iff hJ hr x.2 y.2).2 ⟨?_, w, hw, rfl⟩
    have h1 := ((mem_rigidStrips_iff hA.isAlmostComplexPath hi hx hy).1 h).1
    rw [suspendedDegree_corners, suspendedDegree_corners] at h1
    linarith

/-- The signed numbers over a corner are those of the fibre for a system of orientations of the
fibre. -/
theorem IsSuspension.exists_signedCount_corners (hA : IsSuspension J O A)
    (hO : ∀ p ∈ O, p.2 ∉ restRegion)
    (hi : HasIndices A (restingSet L₀) (movingSet F L₁) (suspendedDegree deg))
    (hstrips : ∀ p ∈ restingSet L₀ ∩ movingSet F L₁, ∀ q ∈ restingSet L₀ ∩ movingSet F L₁,
      (rigidStrips A (restingSet L₀) (movingSet F L₁) p q).Finite) (hA𝒥 : A ∈ 𝒥)
    (o : CoherentOrientation 𝒥 (restingSet L₀) (movingSet F L₁)) {b : Bool × Bool} {r : ℝ}
    (hb : bend (corners b) = r) (hr : HasIndices (J r) L₀ (F r '' L₁) (deg r)) :
    ∃ o' : CoherentOrientation {J r} L₀ (F r '' L₁), ∀ (x y : ↥(L₀ ∩ F r '' L₁)) hx hy,
      o.signedCount A ⟨(x.1, corners b), hx⟩ ⟨(y.1, corners b), hy⟩ (fun _ => True) =
        o'.signedCount (J r) x y (fun _ => True) := by
  subst hb
  obtain ⟨o', ho⟩ := (hA.isCrossedSection (F := F) (L₀ := L₀) (L₁ := L₁) hO b).exists_isRestriction
    hA𝒥 hA.isAlmostComplexPath o
  exact ⟨o', hA.signedCount_corners hO hi hstrips hA𝒥 hr ho⟩

/-- **The cohomology with signs at the time zero embeds in that at the time one**, for systems of
orientations that come from one of the suspension. -/
theorem exists_injective_of_signed_suspension (hA : IsSuspension J O A)
    (hO : ∀ p ∈ O, p.2 ∉ restRegion)
    (hi : HasIndices A (restingSet L₀) (movingSet F L₁) (suspendedDegree deg))
    (hlt : ∀ x y u, IsDiscBetween L₀ (F 0 '' L₁) (J 0) x y u → (∃ z z', u z ≠ u z') →
      deg 0 y < deg 0 x)
    (h₀ : HasIndices (J 0) L₀ (F 0 '' L₁) (deg 0)) (h₁ : HasIndices (J 1) L₀ (F 1 '' L₁) (deg 1))
    (hfin : (restingSet L₀ ∩ movingSet F L₁).Finite)
    (hstrips : ∀ p ∈ restingSet L₀ ∩ movingSet F L₁, ∀ q ∈ restingSet L₀ ∩ movingSet F L₁,
      (rigidStrips A (restingSet L₀) (movingSet F L₁) p q).Finite) (hA𝒥 : A ∈ 𝒥)
    (o : CoherentOrientation 𝒥 (restingSet L₀) (movingSet F L₁)) (R : Type*) [CommRing R]
    (hd : signedDifferential R o A ∘ₗ signedDifferential R o A = 0) (k : ℤ) :
    ∃ (o₀ : CoherentOrientation {J 0} L₀ (F 0 '' L₁))
      (o₁ : CoherentOrientation {J 1} L₀ (F 1 '' L₁)),
      signedDifferential R o₀ (J 0) ∘ₗ signedDifferential R o₀ (J 0) = 0 ∧
        ∃ f : SignedCohomology R o₀ (J 0) (deg 0) k →ₗ[R] SignedCohomology R o₁ (J 1) (deg 1) k,
          Injective f := by
  obtain ⟨o₀, ho₀⟩ := hA.exists_signedCount_corners hO hi hstrips hA𝒥 o (b := (true, true))
    (by simp [bend_corners]) h₀
  obtain ⟨o₁, ho₁⟩ := hA.exists_signedCount_corners hO hi hstrips hA𝒥 o (b := (true, false))
    (by simp [bend_corners]) h₁
  refine ⟨o₀, o₁, (exists_injective_of_countMap hA hO hi hlt hfin
    (c := fun p q => (o.signedCount A p q (fun _ => True) : R))
    (c₀ := fun x y => (o₀.signedCount (J 0) x y (fun _ => True) : R))
    (c₁ := fun x y => (o₁.signedCount (J 1) x y (fun _ => True) : R)) (fun p q h => ?_)
    (fun p q h => hA.isUnit_signedCount hi hA𝒥 o R h) hd
    (fun x y hx hy => congrArg Int.cast (ho₀ x y hx hy))
    fun x y hx hy => congrArg Int.cast (ho₁ x y hx hy)).imp_right fun h => h k⟩
  rw [signedCount_eq_zero o ((ncard_eq_zero (hstrips _ p.2 _ q.2)).1 h), Int.cast_zero]

end SeidelSmith
