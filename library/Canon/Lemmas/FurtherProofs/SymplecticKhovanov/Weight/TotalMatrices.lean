/-
The matrices of the signed numbers of discs in the suspension of a larger manifold.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Density.Regular
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.StateMaps
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Matrices
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ExtendedSigns
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ExtendedSuspension
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.RegularSections

/-!
# Matrices of the total space

The discs with poles lie in a suspension of a larger manifold.  If its rigid discs that lower the
degree by one have no pole, then they are finitely many, and their signed numbers over a corner are
those of the manifold itself.

## Main definitions

* `SeidelSmith.cornerPoint`: the common points of the suspension.
* `SeidelSmith.cornerMap`: the linear map of the numbers of discs between two corners.

## Main results

* `SeidelSmith.cornerMap_sum_mul`: products of matrices are composites.
* `SeidelSmith.IsComparison.finite_signedOrbits`: finitely many rigid discs.
* `SeidelSmith.IsComparison.cornerMap_signedCount`: their matrix is the Floer differential.
-/

open Set Metric HeegaardFloer Function
open EmbeddedKahler (rigidStrips)
open Manifold (IsChartExtension)
open Manifold.IsChartExtension (restrictPath)
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

section Extension

variable {d : ℕ} {Z X : Type} [TopologicalSpace Z] [ChartedSpace (Fin d → ℂ) Z]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {j : C(Z, X)} {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {Aα Aβ : Set Z} {Tα Tβ : Set X}
  (hj : IsChartExtension (Fin d → ℂ) j) (hKJ : IntertwinesPaths j K J) (hα : j '' Aα = Tα)
  (hβ : j '' Aβ = Tβ) {deg : Z → ℤ} {x y : Z}

include hj hKJ hα hβ in
/-- A disc of the extension in the manifold is a disc of the manifold. -/
theorem exists_isDiscBetween_of_range {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsDiscBetween Tα Tβ J (j x) (j y) u) (hr : ∀ z, u z ∈ range j) :
    ∃ w, IsDiscBetween Aα Aβ K x y w ∧ j.comp w = u := by
  subst hα hβ
  have hi := hj.isOpenEmbedding.injective
  obtain ⟨w, rfl⟩ := exists_comp_eq hj.isOpenEmbedding.isEmbedding hr
  refine ⟨w, ?_, rfl⟩
  have h1 := (isWhitneyDisk_comp_iff hi).1 hu.isWhitneyDisk
  rw [preimage_image_eq _ hi, preimage_image_eq _ hi] at h1
  exact isDiscBetween_of_isWhitneyDisk h1
    ((isHolomorphicDisk_comp_iff hj.isSmoothEmbedding hKJ).1 hu.isHolomorphicDisk)

variable (hK : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) K) (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
  (hi : HasIndices K Aα Aβ deg) (hx : x ∈ Aα ∩ Aβ) (hy : y ∈ Aα ∩ Aβ)
  (hxy : deg x - deg y = 1) (hrange : ∀ u, IsDiscBetween Tα Tβ J (j x) (j y) u →
    {v | IsTranslate u v} ∈ rigidStrips J Tα Tβ (j x) (j y) → ∀ z, u z ∈ range j)

include hj hKJ hα hβ hK hJ hi hx hy hxy hrange in
/-- **The rigid discs of the extension** between two points of degrees that differ by one are those
of the manifold, if they lie in it. -/
theorem rigidStrips_subset_image : rigidStrips J Tα Tβ (j x) (j y) ⊆
    (fun O => (fun w => j.comp w) '' O) '' rigidStrips K Aα Aβ x y := by
  rintro O hO
  obtain ⟨φ, ⟨u, hu, rfl⟩, -⟩ := id hO
  have hx' : j x ∈ Tα ∩ Tβ := hα ▸ hβ ▸ ⟨mem_image_of_mem j hx.1, mem_image_of_mem j hx.2⟩
  have hy' : j y ∈ Tα ∩ Tβ := hα ▸ hβ ▸ ⟨mem_image_of_mem j hy.1, mem_image_of_mem j hy.2⟩
  have hu' := ((mem_moduliSpace_iff hJ hx' hy').1 hu).1
  obtain ⟨w, hw, rfl⟩ := exists_isDiscBetween_of_range hj hKJ hα hβ hu' (hrange u hu' hO)
  exact ⟨_, (mem_rigidStrips_iff hK hi hx hy).2 ⟨hxy, w, hw, rfl⟩, (setOf_isTranslate_comp j).symm⟩

end Extension

section Corners

variable {M X : Type*} {j : M → X} {L V : Set M}

theorem image_restingSet : Prod.map j id '' restingSet L = restingSet (j '' L) :=
  (prodMap_image_prod _ _ _ _).trans (by rw [image_id]; rfl)

theorem image_movingSet :
    Prod.map j id '' movingSet (fun _ => id) V = movingSet (fun _ => id) (j '' V) := by
  rw [SymplecticKhovanov.movingSet_id, SymplecticKhovanov.movingSet_id]
  exact (prodMap_image_prod _ _ _ _).trans (by rw [image_id])

variable (j L V) in
/-- The common point `x` over the corner `b` of the suspension of a larger manifold. -/
def cornerPoint (b : Bool × Bool) (x : ↥(L ∩ V)) :
    ↥(restingSet (j '' L) ∩ movingSet (fun _ => id) (j '' V)) :=
  ⟨(j x, corners b), by
    rw [restingSet_inter_movingSet]
    exact ⟨b, rfl, mem_image_of_mem j x.2.1, (image_id _).symm ▸ mem_image_of_mem j x.2.2⟩⟩

theorem cornerPoint_mem (b : Bool × Bool) (x : ↥(L ∩ V)) :
    (x.1, corners b) ∈ restingSet L ∩ movingSet (fun _ => id) V := by
  rw [restingSet_inter_movingSet]
  exact ⟨b, rfl, x.2.1, (image_id _).symm ▸ x.2.2⟩

/-- These are all common points. -/
theorem exists_cornerPoint (hj : Injective j)
    (p : ↥(restingSet (j '' L) ∩ movingSet (fun _ => id) (j '' V))) :
    ∃ b x, p = cornerPoint j L V b x := by
  obtain ⟨⟨p, ζ⟩, hp⟩ := p
  obtain ⟨b, hb, ⟨x, hx, hxp⟩, hp2⟩ := restingSet_inter_movingSet (M := X) ▸ hp
  rw [image_id] at hp2
  obtain ⟨x', hx', hxp'⟩ := hp2
  obtain rfl : x' = x := hj (hxp'.trans hxp.symm)
  exact ⟨b, ⟨x', hx, hx'⟩, Subtype.ext (Prod.ext hxp.symm hb)⟩

theorem cornerPoint_injective (hj : Injective j) (b : Bool × Bool) :
    Injective (cornerPoint j L V b) := fun _ _ h =>
  Subtype.ext (hj (congrArg (fun p => p.1.1) h))

variable [Finite ↥(L ∩ V)] {R : Type*} [CommRing R]

variable (j L V R) in
/-- The linear map of the numbers of discs from the corner `b` to the corner `b'`. -/
def cornerMap (b b' : Bool × Bool) :
    (↥(restingSet (j '' L) ∩ movingSet (fun _ => id) (j '' V)) →
      ↥(restingSet (j '' L) ∩ movingSet (fun _ => id) (j '' V)) → ℤ) →+
        Module.End R (↥(L ∩ V) →₀ R) where
  toFun c := countMap fun x y => (c (cornerPoint j L V b x) (cornerPoint j L V b' y) : R)
  map_zero' := Finsupp.lhom_ext' fun y => LinearMap.ext_ring (Finsupp.ext fun x => by simp)
  map_add' c c' := by
    classical
    have := Fintype.ofFinite ↥(L ∩ V)
    simp only [countMap_eq_matrixMap, ← map_add]
    exact congrArg _ (Matrix.ext fun x y => Int.cast_add _ _)

/-- The linear map only depends on the numbers of the discs between the two corners. -/
theorem cornerMap_congr {b b' : Bool × Bool}
    {c c' : ↥(restingSet (j '' L) ∩ movingSet (fun _ => id) (j '' V)) →
      ↥(restingSet (j '' L) ∩ movingSet (fun _ => id) (j '' V)) → ℤ}
    (h : ∀ x y, x.1.2 = corners b → y.1.2 = corners b' → c x y = c' x y) :
    cornerMap j L V R b b' c = cornerMap j L V R b b' c' :=
  congrArg countMap (funext₂ fun _ _ => congrArg Int.cast (h _ _ rfl rfl))

/-- **The product of matrices** over one corner. -/
theorem cornerMap_sum_mul (hj : Injective j)
    [Fintype ↥(restingSet (j '' L) ∩ movingSet (fun _ => id) (j '' V))] {b b' b'' : Bool × Bool}
    {c c' : ↥(restingSet (j '' L) ∩ movingSet (fun _ => id) (j '' V)) →
      ↥(restingSet (j '' L) ∩ movingSet (fun _ => id) (j '' V)) → ℤ}
    (h : ∀ x y z, c x y ≠ 0 → c' y z ≠ 0 → y.1.2 = corners b'') :
    cornerMap j L V R b b' (fun x z => ∑ y, c x y * c' y z) =
      cornerMap j L V R b b'' c * cornerMap j L V R b'' b' c' := by
  classical
  have := Fintype.ofFinite ↥(L ∩ V)
  simp only [cornerMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, countMap_eq_matrixMap]
  refine Eq.trans ?_ (matrixMap_mul _ _)
  congr 1
  ext x z
  refine (congrArg Int.cast (Fintype.sum_of_injective _ (cornerPoint_injective hj b'') (fun y =>
    c (cornerPoint j L V b x) (cornerPoint j L V b'' y) * c' (cornerPoint j L V b'' y)
      (cornerPoint j L V b' z)) _ (fun p hp => ?_) fun y => rfl).symm).trans
        (by simp [Matrix.mul_apply])
  by_contra h0
  obtain ⟨b₀, y, rfl⟩ := exists_cornerPoint hj p
  have h1 := h _ _ _ (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)
  obtain rfl : b₀ = b'' := Prod.ext (corner_injective (congrArg Prod.fst h1))
    (corner_injective (congrArg Prod.snd h1))
  exact hp (mem_range_self y)

end Corners

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] [TopologicalSpace X]
  [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {j : M → X} {L V : Set M}
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {deg : M → ℤ} {D : X × PlanePair → ℤ}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair))}
  (hA : IsComparison J (fun _ => id) L V (fun _ => deg) (restrictPath (Prod.map j id) A))
  (hAc : IsAlmostComplexPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A) (hj : IsChartExtension (Fin d → ℂ) j)
  (hD : ∀ x ζ, D (j x, ζ) = suspendedDegree (fun _ => deg) (x, ζ))
  (hrange : ∀ x y u, D x - D y = 1 →
    IsDiscBetween (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V)) A x y u →
      {v | IsTranslate u v} ∈ rigidStrips A (restingSet (j '' L))
        (movingSet (fun _ => id) (j '' V)) x y → ∀ z, (u z).1 ∈ range j)

include hA hAc hj hD hrange in
/-- **The rigid discs** that lower the degree by one are finitely many. -/
theorem IsComparison.finite_rigidStrips {x y}
    (hx : x ∈ restingSet (j '' L) ∩ movingSet (fun _ => id) (j '' V))
    (hy : y ∈ restingSet (j '' L) ∩ movingSet (fun _ => id) (j '' V)) (hxy : D x - D y = 1) :
    (rigidStrips A (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V)) x y).Finite := by
  have hj' := isChartExtension_prodMap (n := 1 + 1) (B := PlanePair) hj
  have hmem {x} (hx : x ∈ restingSet (j '' L) ∩ movingSet (fun _ => id) (j '' V)) :
      ∃ x' ∈ restingSet L ∩ movingSet (fun _ => id) V, Prod.map j id x' = x := by
    rwa [← image_restingSet, ← image_movingSet, ← image_inter hj'.isOpenEmbedding.injective] at hx
  obtain ⟨x, hx', rfl⟩ := hmem hx
  obtain ⟨y, hy', rfl⟩ := hmem hy
  obtain ⟨W, _, _, _, ι, θ, kα, kβ, K', hconf⟩ := hA.exists_isConfinedPair
  have hemb := hconf.isClosedEmbedding.isEmbedding
  have : T2Space (M × PlanePair) := hemb.t2Space
  refine ((hconf.finite_rigidStrips_of_hasIndices hA.hasIndices hconf.tamedPath.complex.1 hx'
    hy').image _).subset (rigidStrips_subset_image
      (j := ⟨Prod.map j id, hj'.isOpenEmbedding.continuous⟩) hj' hj'.intertwinesPaths_restrictPath
      image_restingSet image_movingSet hA.isTamedPath.1 hAc hA.hasIndices hx' hy' ?_
      fun u hu hO z => ?_)
  · rw [← hD, ← hD]
    exact hxy
  · obtain ⟨m, hm⟩ := hrange _ _ u hxy hu hO z
    exact ⟨(m, (u z).2), Prod.ext hm rfl⟩

include hA hAc hj hD hrange in
/-- The rigid discs that lower the degree by one are finitely many up to translation. -/
theorem IsComparison.finite_signedOrbits
    (o : CoherentOrientation 𝒥 (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V))) (x y) :
    Finite (SignedOrbits o A (fun x y _ => D x - D y = 1) x y) := by
  by_cases hxy : D x - D y = 1
  · exact ((finite_support_diskSign (o := o) (hA.finite_rigidStrips hAc hj hD hrange x.2 y.2
      hxy)).subset fun t ht => ht.2).to_subtype
  · have : IsEmpty (SignedOrbits o A (fun x y _ => D x - D y = 1) x y) := ⟨fun t => hxy t.2.1⟩
    infer_instance

variable (hA𝒥 : A ∈ 𝒥)
  {o : CoherentOrientation 𝒥 (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V))}
  {o' : CoherentOrientation {restrictPath (Prod.map j id) A} (restingSet L)
    (movingSet (fun _ => id) V)} {i : C(M × PlanePair, X × PlanePair)} (hij : ⇑i = Prod.map j id)
  {h : IsCrossedSection (trivialSplitting _) 0 i (fun _ => 0) (restrictPath (Prod.map j id) A) A
    (restingSet L) (movingSet (fun _ => id) V) (restingSet (j '' L))
    (movingSet (fun _ => id) (j '' V))} (ho : h.IsRestriction o o')

include hA hAc hj hD hrange hA𝒥 hij ho in
/-- **The signed numbers of discs between two corners** are those of the suspension of the
manifold. -/
theorem IsComparison.signedCount_cornerPoint (b b' : Bool × Bool) (x y : ↥(L ∩ V)) (hx hy) :
    o.signedCount A (cornerPoint j L V b x) (cornerPoint j L V b' y)
      (fun _ => D (cornerPoint j L V b x) - D (cornerPoint j L V b' y) = 1) =
        o'.signedCount (restrictPath (Prod.map j id) A) ⟨(x.1, corners b), hx⟩
          ⟨(y.1, corners b'), hy⟩ fun _ => True := by
  have hj' := isChartExtension_prodMap (n := 1 + 1) (B := PlanePair) hj
  obtain ⟨W, _, _, _, ι, θ, kα, kβ, K', hconf⟩ := hA.exists_isConfinedPair
  have hemb := hconf.isClosedEmbedding.isEmbedding
  have : T2Space (M × PlanePair) := hemb.t2Space
  have hp (b) (x : ↥(L ∩ V)) (hx) : cornerPoint j L V b x = h.point ⟨(x.1, corners b), hx⟩ :=
    Subtype.ext (congrFun hij (x.1, corners b)).symm
  have hfin := hconf.finite_rigidStrips_of_hasIndices hA.hasIndices hconf.tamedPath.complex.1 hx hy
  by_cases hxy : D (cornerPoint j L V b x) - D (cornerPoint j L V b' y) = 1
  · simp only [hxy]
    rw [hp b x hx, hp b' y hy]
    refine (signedCount_comp (hij ▸ hj') ho hA𝒥 hAc (hij ▸ image_restingSet)
      (hij ▸ image_movingSet) hA.isTamedPath.1 (fun x hx y hy φ u hu =>
        (hA.hasIndices x hx y hy φ u hu).1) hfin fun u hu hO z => ?_).symm
    rw [hij] at hu hO ⊢
    obtain ⟨m, hm⟩ := hrange _ _ u hxy hu hO z
    exact ⟨(m, (u z).2), Prod.ext hm rfl⟩
  · refine (finsum_eq_zero_of_forall_eq_zero fun φ => if_neg hxy).trans
      (signedCount_eq_zero o' (eq_empty_of_forall_notMem fun O hO => hxy ?_)).symm
    have h1 := ((mem_rigidStrips_iff hA.isTamedPath.1 hA.hasIndices hx hy).1 hO).1
    rwa [← hD, ← hD] at h1

variable [Finite ↥(L ∩ V)] (R : Type*) [CommRing R]

include hA hAc hj hD hrange hA𝒥 hij ho in
/-- The matrix of rigid discs over a corner is the Floer differential of the manifold. -/
theorem IsComparison.cornerMap_signedCount {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
    {o₁ : CoherentOrientation {J'} L V} {b : Bool × Bool}
    (h₁ : IsCornerSystem o' (restrictPath (Prod.map j id) A) b o₁) :
    cornerMap j L V R b b (fun x y => o.signedCount A x y fun _ => D x - D y = 1) =
      signedDifferential R o₁ J' :=
  congrArg countMap (funext₂ fun x y => congrArg Int.cast
    ((hA.signedCount_cornerPoint hAc hj hD hrange hA𝒥 hij ho b b x y (cornerPoint_mem b x)
      (cornerPoint_mem b y)).trans (h₁.signedCount_eq x y _ _)))

end SeidelSmith
