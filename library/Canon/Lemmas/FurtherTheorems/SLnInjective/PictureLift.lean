/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.GermMove
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionRays
import Canon.Lemmas.SLnSkein.WebCurve

/-!
# Lifts of pictures, and pictures on the half-plane

A picture of a web in coordinates of a thickened surface lifts along local diffeomorphisms.  The
strands at a port of the half-plane are the part of the strands of the space on the side `x₀ ≥ 0`.

## Main definitions

* `FurtherTheorems.SLnInjective.toSpace`: the thickened half-plane in the space.

## Main results

* `FurtherTheorems.SLnInjective.preimage_inter_pairsOver`: lifts of pictures.
* `FurtherTheorems.SLnInjective.inter_pairsOver_comp`: restrictions of pictures.
* `FurtherTheorems.SLnInjective.image_halfPortPicture`: the strands at a port.
-/

open scoped Manifold ContDiff Topology
open Set Function Skein Skein.WebPicture

noncomputable section

namespace FurtherTheorems.SLnInjective

section Pictures

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {J₁ : ModelWithCorners ℝ E₁ H₁} {P : Type*} [TopologicalSpace P] [ChartedSpace H₁ P]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {J₂ : ModelWithCorners ℝ E₂ H₂} {M : Type*} [TopologicalSpace M] [ChartedSpace H₂ M]
  {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] {H₃ : Type*} [TopologicalSpace H₃]
  {J₃ : ModelWithCorners ℝ E₃ H₃} {N : Type*} [TopologicalSpace N] [ChartedSpace H₃ N]
  {X : Set (TangentPair J₃ N)}

/-- **A picture lifts along an immersion.** -/
theorem preimage_inter_pairsOver {Φ : M → N} {φ : P → N} {φ' : P → M} {B : Set P}
    {A : Set (TangentPair J₁ P)} (hΦ : ∀ m, MDifferentiableAt J₂ J₃ Φ m)
    (hd : ∀ m, Injective (mfderiv J₂ J₃ Φ m)) (hφ' : ∀ b ∈ B, MDifferentiableAt J₁ J₂ φ' b)
    (hcomp : ∀ b ∈ B, φ =ᶠ[𝓝 b] Φ ∘ φ') (hinj : InjOn φ B)
    (hX : X ∩ pairsOver (φ '' B) = tangentPairMap φ '' (A ∩ pairsOver B)) :
    tangentPairMap (J := J₂) Φ ⁻¹' X ∩ pairsOver (φ' '' B) =
      tangentPairMap φ' '' (A ∩ pairsOver B) := by
  have hmap : ∀ a : TangentPair J₁ P, a.1 ∈ B →
      tangentPairMap (J' := J₃) φ a = tangentPairMap Φ (tangentPairMap (J' := J₂) φ' a) :=
    fun a ha => (tangentPairMap_congr (hcomp _ ha)).trans
      (tangentPairMap_comp_apply (hΦ _) (hφ' _ ha))
  refine Subset.antisymm ?_ ?_
  · rintro ⟨_, u⟩ ⟨hy, b, hb, rfl⟩
    have hb' : φ b = Φ (φ' b) := (hcomp b hb).eq_of_nhds
    obtain ⟨a, ha, he⟩ := hX.subset ⟨hy, b, hb, hb'⟩
    obtain rfl : a.1 = b := hinj ha.2 hb ((congrArg Sigma.fst he).trans hb'.symm)
    exact ⟨a, ha, tangentPairMap_injective (hd _) ((hmap a ha.2).symm.trans he)⟩
  · rintro _ ⟨a, ha, rfl⟩
    refine ⟨?_, a.1, ha.2, rfl⟩
    rw [mem_preimage, ← hmap a ha.2]
    exact (hX.superset ⟨a, ha, rfl⟩).1

/-- A picture on a part of the coordinates, read in other coordinates of this part. -/
theorem inter_pairsOver_comp {φ : P → N} {ι : M → P} {B : Set P} {B' : Set M}
    {A : Set (TangentPair J₁ P)} {A' : Set (TangentPair J₂ M)} (hB : MapsTo ι B' B)
    (hφ : ∀ b ∈ B', MDifferentiableAt J₁ J₃ φ (ι b)) (hι : ∀ b ∈ B', MDifferentiableAt J₂ J₁ ι b)
    (hinj : InjOn φ B)
    (hA : tangentPairMap ι '' (A' ∩ pairsOver B') = A ∩ pairsOver (ι '' B'))
    (hX : X ∩ pairsOver (φ '' B) = tangentPairMap φ '' (A ∩ pairsOver B)) :
    X ∩ pairsOver ((φ ∘ ι) '' B') = tangentPairMap (φ ∘ ι) '' (A' ∩ pairsOver B') := by
  have hmap : ∀ a : TangentPair J₂ M, a.1 ∈ B' →
      tangentPairMap (J' := J₃) (φ ∘ ι) a = tangentPairMap φ (tangentPairMap (J' := J₁) ι a) :=
    fun a ha => tangentPairMap_comp_apply (hφ _ ha) (hι _ ha)
  refine Subset.antisymm ?_ ?_
  · rintro y ⟨hy, b, hb, hyb⟩
    obtain ⟨a, ha, rfl⟩ := hX.subset ⟨hy, ι b, hB hb, hyb⟩
    have hab : a.1 = ι b := hinj ha.2 (hB hb) hyb.symm
    obtain ⟨a', ha', rfl⟩ := hA.superset ⟨ha.1, b, hb, hab.symm⟩
    exact ⟨a', ha', hmap a' ha'.2⟩
  · rintro _ ⟨a, ha, rfl⟩
    have h := hA.subset ⟨a, ha, rfl⟩
    refine ⟨?_, a.1, ha.2, rfl⟩
    rw [hmap a ha.2]
    exact (hX.superset ⟨_, ⟨h.1, hB ha.2⟩, rfl⟩).1

/-- Maps of tangent pairs commute with the choice of a direction. -/
theorem image_oriented (φ : M → N) (b : Bool) (A : Set (TangentPair J₂ M)) :
    tangentPairMap (J' := J₃) φ '' oriented b A = oriented b (tangentPairMap φ '' A) := by
  cases b
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨p, u, v⟩, hx, rfl⟩
      exact ⟨_, hx, tangentPair_ext rfl (map_neg _ u) rfl⟩
    · rintro ⟨p, u, v⟩ ⟨⟨q, u', v'⟩, hx, h⟩
      obtain ⟨rfl, h'⟩ := Sigma.mk.inj h
      obtain ⟨hu, hv⟩ := Prod.ext_iff.1 (eq_of_heq h')
      refine ⟨⟨q, -u', v'⟩, show (⟨q, - -u', v'⟩ : TangentPair J₂ M) ∈ A by rwa [neg_neg],
        tangentPair_ext rfl ?_ hv⟩
      exact (map_neg _ u').trans (neg_eq_iff_eq_neg.2 hu)
  · rfl

end Pictures

/-- The thickened half-plane in the space. -/
def toSpace (p : EuclideanHalfSpace 2 × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.1.1 0, p.1.1 1, p.2]

/-- The map to the space is injective. -/
theorem injective_toSpace : Injective toSpace := fun p q h => by
  have h0 : p.1.1 0 = q.1.1 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 : p.1.1 1 = q.1.1 1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 : p.2 = q.2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  refine Prod.ext (Subtype.ext (PiLp.ext fun i => ?_)) h2
  fin_cases i
  exacts [h0, h1]

/-- The differential of the map to the space. -/
def toSpaceL : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[v.1 0, v.1 1, v.2]
      map_add' := fun v w => by
        ext i
        fin_cases i <;> rfl
      map_smul' := fun r v => by
        ext i
        fin_cases i <;> rfl }

/-- The map to the space has this differential. -/
theorem hasMFDerivAt_toSpace (p : EuclideanHalfSpace 2 × ℝ) :
    HasMFDerivAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) toSpace p toSpaceL := by
  have h1 : HasMFDerivAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun p : EuclideanHalfSpace 2 × ℝ => (𝓡∂ 2) p.1) p
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) :=
    (𝓡∂ 2).hasMFDerivAt.comp p (hasMFDerivAt_fst p)
  have h2 : HasMFDerivAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
      (Prod.snd : EuclideanHalfSpace 2 × ℝ → ℝ) p
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) := hasMFDerivAt_snd p
  have h3 : HasMFDerivAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ)
      (fun p : EuclideanHalfSpace 2 × ℝ => ((𝓡∂ 2) p.1, p.2)) p
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)) :=
    ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩
  exact toSpaceL.hasFDerivAt.hasMFDerivAt.comp p h3

/-- The oriented framed points of a strand away from the boundary of the half-plane. -/
theorem image_halfLine (a : ℝ) :
    tangentPairMap (J' := 𝓡 3) toSpace '' framedPoints
      (halfCurve (fun t => t) (fun _ => a) fun _ => 0) (Ici 0) =
        ⋃ t : Ici (0 : ℝ), upRay !₂[t, a, 0] !₂[1, 0, 0] := by
  have hv : ∀ t ∈ Ici (0 : ℝ), @Eq (EuclideanSpace ℝ (Fin 2) × ℝ)
      (curveVelocity (halfCurve (fun t => t) (fun _ => a) fun _ => 0) (Ici 0) t)
      (!₂[1, 0], 0) := fun t ht =>
    curveVelocity_halfCurve (uniqueDiffOn_Ici 0 t ht) ht (hasDerivWithinAt_id t _)
      (hasDerivWithinAt_const t _ a) (hasDerivWithinAt_const t _ 0) fun u hu => hu
  have hd : ∀ p v, @Eq (EuclideanSpace ℝ (Fin 3))
      (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) toSpace p v) (toSpaceL v) := fun p v =>
    congrArg (fun L => L v) (hasMFDerivAt_toSpace p).mfderiv
  have hL1 : toSpaceL (!₂[1, 0], 0) = !₂[1, 0, 0] := rfl
  have hL2 : toSpaceL (0, 1) = EuclideanSpace.single 2 1 := by
    ext i
    fin_cases i <;> simp [toSpaceL]
  have key : ∀ t ∈ Ici (0 : ℝ), ∀ α β c : ℝ, tangentPairMap (J' := 𝓡 3) toSpace
      ⟨(halfCurve (fun t => t) (fun _ => a) (fun _ => 0) t).proj,
        α • curveVelocity (halfCurve (fun t => t) (fun _ => a) fun _ => 0) (Ici 0) t,
        β • (halfCurve (fun t => t) (fun _ => a) (fun _ => 0) t).2 +
          c • curveVelocity (halfCurve (fun t => t) (fun _ => a) fun _ => 0) (Ici 0) t⟩ =
      ⟨!₂[t, a, 0], α • !₂[1, 0, 0], β • EuclideanSpace.single 2 1 + c • !₂[1, 0, 0]⟩ :=
      fun t ht α β c => by
    have hv' := (congrArg toSpaceL (hv t ht)).trans hL1
    refine tangentPair_ext ?_ ((hd _ _).trans ?_) ((hd _ _).trans ?_)
    · show !₂[(halfPoint t a).1 0, (halfPoint t a).1 1, 0] = _
      rw [coe_halfPoint ht a]
      rfl
    · exact (toSpaceL.map_smul α _).trans (congrArg (α • ·) hv')
    · exact (toSpaceL.map_add _ _).trans (congrArg₂ (· + ·)
        ((toSpaceL.map_smul β _).trans (congrArg (β • ·) hL2))
        ((toSpaceL.map_smul c _).trans (congrArg (c • ·) hv')))
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨_, ⟨t, ht, α, β, c, hα, hβ, rfl⟩, rfl⟩
    exact ⟨⟨t, ht⟩, α, β, c, hα, hβ, key t ht α β c⟩
  · rintro ⟨⟨t, ht⟩, α, β, c, hα, hβ, rfl⟩
    exact ⟨_, ⟨t, ht, α, β, c, hα, hβ, rfl⟩, key t ht α β c⟩

/-- **The strands at a port of the half-plane** are the part of the strands of the space on one side
of the port. -/
theorem image_halfPortPicture (k : Fin 3) (w : List Bool) (B : Set (EuclideanHalfSpace 2 × ℝ)) :
    tangentPairMap (J' := 𝓡 3) toSpace '' (halfPortPicture k w ∩ pairsOver B) =
      portPicture k w ∩ pairsOver (toSpace '' B) := by
  have key : ∀ j, tangentPairMap (J' := 𝓡 3) toSpace '' oriented (w.get j) (framedPoints
      (halfCurve (fun t => t) (fun _ => strandPlace k w.length j) fun _ => 0) (Ici 0)) =
      ⋃ t : Ici (0 : ℝ), upRay !₂[t, strandPlace k w.length j, 0]
        (dirSign (w.get j) • !₂[1, 0, 0]) := fun j => by
    rw [image_oriented, image_halfLine, oriented_iUnion]
    simp_rw [oriented_upRay]
  ext x
  constructor
  · rintro ⟨x, ⟨hx, hB⟩, rfl⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    obtain ⟨t, ht⟩ := mem_iUnion.1 ((key j).subset ⟨x, hj, rfl⟩)
    refine ⟨mem_iUnion.2 ⟨j, ?_⟩, x.1, hB, rfl⟩
    rw [oriented_upLine]
    exact mem_iUnion.2 ⟨t, ht⟩
  · rintro ⟨hx, p, hp, hpx⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    rw [oriented_upLine] at hj
    obtain ⟨t, ht⟩ := mem_iUnion.1 hj
    have h0 : t = p.1.1 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0)
      ((fst_of_mem_upRay ht).symm.trans hpx.symm)
    obtain ⟨y, hy, rfl⟩ := (key j).superset (mem_iUnion.2 ⟨⟨t, h0 ▸ p.1.2⟩, ht⟩)
    obtain rfl := injective_toSpace hpx
    exact ⟨y, ⟨mem_iUnion.2 ⟨j, hy⟩, hp⟩, rfl⟩

end FurtherTheorems.SLnInjective
