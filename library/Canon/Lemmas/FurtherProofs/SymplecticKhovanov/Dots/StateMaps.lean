/-
The map of complexes along a motion, over the states of a diagram.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Comparison
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.VertexComplex

/-!
# The parts of the map along a motion

Let the common points of two Lagrangians that move be sorted by states, and let the discs of the
suspension go from larger states to smaller ones.  Then the map from the Floer complex at the start
of the motion to that at the end has parts over the states.  They are injective on the cohomology of
the parts and respect the parts of dots.

## Main definitions

* `SeidelSmith.IsEdgeMap o A φ`: the map `φ` along a motion.

## Main results

* `SymplecticKhovanov.IsCocycleBasis.map`: a map that is injective on cohomology carries a basis to
  a basis, if there is one with as many elements.
* `SeidelSmith.IsEdgeMap.exists_stateMaps`: the parts of the map along a motion.
-/

open Set Metric HeegaardFloer FloerAnalysis EmbeddedKahler Function SeidelSmith SymplecticKhovanov
open scoped Manifold ContDiff Topology

noncomputable section

namespace SymplecticKhovanov

variable {K S : Type*} [Field K] [PartialOrder S] {I I' : S → Type*} {G G' : Type*}

section Basis

variable {ι V W : Type*} [Fintype ι] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {d : Module.End K V} {d' : Module.End K W} {z : ι → V} {z' : ι → W}

theorem IsCocycleBasis.neg (h : IsCocycleBasis d z) : IsCocycleBasis (-d) z where
  map_eq_zero i := by rw [LinearMap.neg_apply, h.map_eq_zero, neg_zero]
  exists_eq v hv := by
    obtain ⟨c, u, hu⟩ := h.exists_eq v (neg_eq_zero.1 hv)
    exact ⟨c, -u, by rw [LinearMap.neg_apply, map_neg, neg_neg, hu]⟩
  eq_zero c u hu := h.eq_zero c (-u) (hu.trans (map_neg d u).symm)

/-- **A map that is injective on cohomology carries a basis to a basis**, if there is one with as
many elements. -/
theorem IsCocycleBasis.map {C : ℤ → Submodule K V} {C' : ℤ → Submodule K W} {f : V →ₗ[K] W}
    (hf : EmbedsCohomology d C d' C' f) (hz : IsCocycleBasis d z) (hz' : IsCocycleBasis d' z') :
    IsCocycleBasis d' fun i => f (z i) := by
  classical
  have h0 : ∀ i, d' (f (z i)) = 0 := fun i => hf.map_cycle _ (hz.map_eq_zero i)
  choose a u hu using fun i => hz'.exists_eq _ (h0 i)
  have hsum : ∀ c : ι → K, ∑ i, c i • f (z i) =
      ∑ j, Matrix.vecMul c (Matrix.of a) j • z' j + d' (∑ i, c i • u i) := fun c => by
    simp_rw [hu, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul, map_sum, map_smul,
      Matrix.vecMul, dotProduct, Finset.sum_smul, Matrix.of_apply]
    rw [Finset.sum_comm]
  have hzero : ∀ (c : ι → K) (w : W), ∑ i, c i • f (z i) = d' w → c = 0 := fun c w hw => by
    obtain ⟨v, hv⟩ := hf.mem_range (∑ i, c i • z i)
      (by simp [hz.map_eq_zero]) ⟨w, by simp [← hw]⟩
    exact hz.eq_zero c v hv.symm
  have hinj : Injective (Matrix.vecMulLinear (Matrix.of a)) :=
    (injective_iff_map_eq_zero _).2 fun c hc => hzero c (∑ i, c i • u i) (by
      rw [hsum, show Matrix.vecMul c (Matrix.of a) = 0 from hc]
      simp)
  refine ⟨h0, fun v hv => ?_, hzero⟩
  obtain ⟨c, w, rfl⟩ := hz'.exists_eq v hv
  obtain ⟨c, rfl⟩ := (LinearMap.injective_iff_surjective.1 hinj) c
  exact ⟨c, w - ∑ i, c i • u i, by rw [hsum, map_sub]; simp⟩

end Basis

variable {e : (Σ s, I s) ≃ G} {e' : (Σ s, I' s) ≃ G'} {deg : G → ℤ} {deg' : G' → ℤ} {r : ℤ}
  {c : G' → G → K}

/-- The parts of the linear map of a family of numbers. -/
theorem isTriangular_countMap [Finite G'] [∀ s, Finite (I' s)]
    (h : ∀ x y, c (e' y) (e x) ≠ 0 → x.1 ≤ y.1 ∧ deg' (e' y) = deg (e x) + r) :
    IsTriangular e e' deg deg' r (countMap c) fun s => countMap fun y x => c (e' ⟨s, y⟩) (e ⟨s, x⟩)
    where
  entries x y hxy := h x y (by rwa [countMap_single_apply] at hxy)
  part_eq s x y := by rw [countMap_single_apply, countMap_single_apply]

theorem IsTriangular.eq_countMap [Finite G'] [∀ s, Finite (I' s)]
    {f₀ : ∀ s, (I s →₀ K) →ₗ[K] (I' s →₀ K)} (h : IsTriangular e e' deg deg' r (countMap c) f₀)
    (s : S) : f₀ s = countMap fun y x => c (e' ⟨s, y⟩) (e ⟨s, x⟩) :=
  Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, ← h.part_eq,
      countMap_single_apply, countMap_single_apply])

end SymplecticKhovanov

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {F : ℝ → M → M} {L₀ L₁ : Set M}
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {O : Set (M × PlanePair)}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (M × PlanePair)} {deg : ℝ → M → ℤ}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (M × PlanePair))}

/-- The linear map `φ` from the common points at the start of the motion to those at its end counts
the strips of the suspension between them with signs. -/
def IsEdgeMap {K : Type*} [CommRing K]
    (o : CoherentOrientation 𝒥 (restingSet L₀) (movingSet F L₁))
    (A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (M × PlanePair)) {T₀ T₁ : Set M}
    (φ : (↥(L₀ ∩ T₀) →₀ K) →ₗ[K] (↥(L₀ ∩ T₁) →₀ K)) : Prop :=
  ∀ (x : ↥(L₀ ∩ T₁)) (y : ↥(L₀ ∩ T₀)) (hx hy), φ (Finsupp.single y 1) x =
    o.signedCount A ⟨(x.1, corners (true, false)), hx⟩ ⟨(y.1, corners (true, true)), hy⟩
      fun _ => True

/-- **The parts of the map along a motion.**  Let the discs of the suspension go from larger states
to smaller ones.  Then the map from the Floer complex at the start to that at the end, which
anticommutes with the differentials, has parts over the states; they are injective on the cohomology
of the parts and respect the parts of dots. -/
theorem IsEdgeMap.exists_stateMaps {K : Type*} [Field K]
    {o : CoherentOrientation 𝒥 (restingSet L₀) (movingSet F L₁)} {T₀ T₁ : Set M}
    {φ : (↥(L₀ ∩ T₀) →₀ K) →ₗ[K] (↥(L₀ ∩ T₁) →₀ K)} (hφ : IsEdgeMap o A φ)
    (hA : IsSuspension J O A) (hO : ∀ p ∈ O, p.2 ∉ restRegion)
    (hi : HasIndices A (restingSet L₀) (movingSet F L₁) (suspendedDegree deg))
    (hlt : ∀ x y u, IsDiscBetween L₀ (F 0 '' L₁) (J 0) x y u → (∃ z z', u z ≠ u z') →
      deg 0 y < deg 0 x)
    (hfin : (restingSet L₀ ∩ movingSet F L₁).Finite)
    (hstrips : ∀ p ∈ restingSet L₀ ∩ movingSet F L₁, ∀ q ∈ restingSet L₀ ∩ movingSet F L₁,
      (rigidStrips A (restingSet L₀) (movingSet F L₁) p q).Finite) (hA𝒥 : A ∈ 𝒥)
    (hd : signedDifferential K o A ∘ₗ signedDifferential K o A = 0) (hT₀ : F 0 '' L₁ = T₀)
    (hT₁ : F 1 '' L₁ = T₁) {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
    {o₀ : CoherentOrientation {J₀} L₀ T₀} (ho₀ : IsCornerSystem o A (true, true) o₀)
    {o₁ : CoherentOrientation {J₁} L₀ T₁} (ho₁ : IsCornerSystem o A (true, false) o₁) {S : Type*}
    [PartialOrder S] {st : M → S} (hst : ∀ p q u, IsDiscBetween (restingSet L₀) (movingSet F L₁) A
      p q u → st q.1 ≤ st p.1) {I I' : S → Type*} {e : (Σ s, I s) ≃ ↥(L₀ ∩ T₀)}
    {e' : (Σ s, I' s) ≃ ↥(L₀ ∩ T₁)} (he : ∀ x, st (e x).1 = x.1) (he' : ∀ x, st (e' x).1 = x.1) :
    ∃ φ₀ : ∀ s, (I s →₀ K) →ₗ[K] (I' s →₀ K),
      IsTriangular e e' (fun x => deg 0 x) (fun x => deg 1 x) 0 φ φ₀ ∧
      signedDifferential K o₁ J₁ ∘ₗ φ + φ ∘ₗ signedDifferential K o₀ J₀ = 0 ∧
      ∀ δ₀ δ₁, IsTriangular e e (fun x => deg 0 x) (fun x => deg 0 x) 1
          (signedDifferential K o₀ J₀) δ₀ →
        IsTriangular e' e' (fun x => deg 1 x) (fun x => deg 1 x) 1
          (signedDifferential K o₁ J₁) δ₁ → ∀ s,
        EmbedsCohomology (δ₀ s) (fun k => Finsupp.supported K K {x | deg 0 (e ⟨s, x⟩) = k}) (δ₁ s)
          (fun k => Finsupp.supported K K {x | deg 1 (e' ⟨s, x⟩) = k}) (φ₀ s) ∧
        ∀ (H : PointCondition (d + (1 + 1)) (M × PlanePair)) (c : ℂ),
          (∀ p ∈ restingSet L₀ ∩ movingSet F L₁, ∀ q ∈ restingSet L₀ ∩ movingSet F L₁,
            (H.rigidMembers A (restingSet L₀) (movingSet F L₁) c p q).Finite) →
          H.dot K o A c ∘ₗ signedDifferential K o A = signedDifferential K o A ∘ₗ H.dot K o A c →
          ∀ X₀ X₁, IsTriangular e e (fun x => deg 0 x) (fun x => deg 0 x) 2
              ((H.onFibre (corners (true, true))).dot K o₀ J₀ c) X₀ →
            IsTriangular e' e' (fun x => deg 1 x) (fun x => deg 1 x) 2
              ((H.onFibre (corners (true, false))).dot K o₁ J₁ c) X₁ →
            ∀ v, δ₀ s v = 0 → φ₀ s (X₀ s v) - X₁ s (φ₀ s v) ∈ LinearMap.range (δ₁ s) := by
  subst hT₀ hT₁
  obtain ⟨_, _⟩ := finite_fibres hfin
  have hI : ∀ s, Finite (I s) := fun s =>
    .of_injective (fun x => e ⟨s, x⟩) (e.injective.comp sigma_mk_injective)
  have hI' : ∀ s, Finite (I' s) := fun s =>
    .of_injective (fun x => e' ⟨s, x⟩) (e'.injective.comp sigma_mk_injective)
  obtain rfl : φ = countMap fun x y => (o.signedCount A (cornersEquiv F L₀ L₁ (.inr (.inl x)))
      (cornersEquiv F L₀ L₁ (.inr (.inr y))) (fun _ => True) : K) :=
    Finsupp.lhom_ext' fun y => LinearMap.ext_ring (Finsupp.ext fun x => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, countMap_single_apply]
      exact hφ x y _ _)
  have hzero : ∀ p q, (rigidStrips A (restingSet L₀) (movingSet F L₁) p.1 q.1).ncard = 0 →
      (o.signedCount A p q (fun _ => True) : K) = 0 := fun p q h => by
    rw [signedCount_eq_zero o ((ncard_eq_zero (hstrips _ p.2 _ q.2)).1 h), Int.cast_zero]
  have hsorted : ∀ p q : ↥(restingSet L₀ ∩ movingSet F L₁),
      (o.signedCount A p q (fun _ => True) : K) ≠ 0 → st q.1.1 ≤ st p.1.1 := fun p q h => by
    obtain ⟨O, hO⟩ := nonempty_of_ncard_ne_zero (mt (hzero p q) h)
    obtain ⟨-, u, hu, -⟩ := (mem_rigidStrips_iff hA.isAlmostComplexPath hi p.2 q.2).1 hO
    exact hst _ _ u hu
  have key := fun s => embedsCohomology_of_countMap hA hO hi hlt hfin hzero
    (fun _ _ h => hA.isUnit_signedCount hi hA𝒥 o K h) hd (s := s) hsorted
    (e.injective.comp sigma_mk_injective) (e'.injective.comp sigma_mk_injective)
    (fun x => by rw [range_comp, range_sigmaMk, e.image_eq_preimage_symm]; simp [← he])
    (fun x => by rw [range_comp, range_sigmaMk, e'.image_eq_preimage_symm]; simp [← he'])
    (c₀ := fun x y => (o₀.signedCount J₀ (e ⟨s, x⟩) (e ⟨s, y⟩) (fun _ => True) : K))
    (c₁ := fun x y => (o₁.signedCount J₁ (e' ⟨s, x⟩) (e' ⟨s, y⟩) (fun _ => True) : K))
    (fun x y hx hy => congrArg Int.cast (ho₀.signedCount_eq _ _ hx hy))
    (fun x y hx hy => congrArg Int.cast (ho₁.signedCount_eq _ _ hx hy))
    (q := fun x y => (o.signedCount A (cornersEquiv F L₀ L₁ (.inr (.inl (e' ⟨s, x⟩))))
      (cornersEquiv F L₀ L₁ (.inr (.inr (e ⟨s, y⟩)))) (fun _ => True) : K)) fun _ _ _ _ => rfl
  refine ⟨_, isTriangular_countMap fun x y hxy => ⟨?_, ?_⟩, ?_, fun δ₀ δ₁ h₀' h₁' s => ?_⟩
  · exact (he x).symm.trans_le ((hsorted _ _ hxy).trans_eq (he' y))
  · have h := suspendedDegree_eq_add_one hA hi (Subtype.mem _) (Subtype.mem _)
      fun h => hxy (hzero _ _ h)
    rw [suspendedDegree_cornersEquiv, suspendedDegree_cornersEquiv] at h
    exact (add_right_cancel h).trans (add_zero _).symm
  · exact (embedsCohomology_of_countMap hA hO hi hlt hfin hzero
      (fun _ _ h => hA.isUnit_signedCount hi hA𝒥 o K h) hd (st := fun _ => ()) (s := ())
      (fun _ _ _ => le_rfl) injective_id injective_id (by simp) (by simp)
      (fun x y hx hy => congrArg Int.cast (ho₀.signedCount_eq x y hx hy))
      (fun x y hx hy => congrArg Int.cast (ho₁.signedCount_eq x y hx hy)) fun _ _ _ _ => rfl).1
  · rw [h₀'.eq_countMap s, h₁'.eq_countMap s]
    refine ⟨(key s).2.1, fun H c hH hcomm X₀ X₁ hX₀ hX₁ => ?_⟩
    rw [hX₀.eq_countMap s, hX₁.eq_countMap s]
    have hdisc : ∀ p q : ↥(restingSet L₀ ∩ movingSet F L₁), (H.dotCount o A c p q : K) ≠ 0 →
        ∃ u, IsDiscBetween (restingSet L₀) (movingSet F L₁) A p.1 q.1 u := fun p q h => by
      obtain ⟨u, φ, hu, -⟩ := PointCondition.nonempty_rigidMembers fun h' => h (by
        rw [h', Int.cast_zero])
      exact ⟨u, ((mem_moduliSpace_iff hA.isAlmostComplexPath p.2 q.2).1 hu.1).1⟩
    refine ((key s).2.2 (fun p q => (H.dotCount o A c p q : K)) (fun i j hij => ?_)
      (fun p q h => ?_) hcomm.symm _ _
      (fun x y hx hy => congrArg Int.cast (ho₀.dotCount_eq H c _ _ hx hy (hH _ hx _ hy)))
      fun x y hx hy => congrArg Int.cast (ho₁.dotCount_eq H c _ _ hx hy (hH _ hx _ hy))).2.2
    · by_contra h
      obtain ⟨u, hu⟩ := hdisc _ _ h
      exact hij (hA.le_of_isDiscBetween hu)
    · obtain ⟨u, hu⟩ := hdisc _ _ h
      exact hst _ _ u hu

end SeidelSmith
