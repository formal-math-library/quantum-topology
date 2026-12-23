/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lasagna.Theory
import Canon.Lemmas.Lasagna.Transport.TangentCone
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.FurtherNotions.BoundaryTangent
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Lasagna fillings carried by a diffeomorphism

An orientation-preserving diffeomorphism of oriented manifolds carries balls, surfaces and
fillings to balls, surfaces and fillings, and insertions to insertions.

## Main results

* `Lasagna.Ball.push`, `Lasagna.Surface.push`, `Lasagna.Filling.push`: the images.
* `Lasagna.IsInsertion.push`: the image of an insertion is an insertion.
-/

open scoped Manifold ContDiff Topology
open Set Metric Module Bundle

noncomputable section

namespace Lasagna

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type u} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {W' : Type u} [TopologicalSpace W'] [ChartedSpace H' W']
  [IsManifold I' ∞ W'] [T2Space W']
  {o : Manifold.Orientation I W} {o' : Manifold.Orientation I' W'}

omit [IsManifold I ∞ W] [T2Space W] [IsManifold I' ∞ W'] [T2Space W'] in
/-- The differential of the inverse of a diffeomorphism undoes the differential. -/
theorem tangentMap_symm_tangentMap (f : W ≃ₘ^∞⟮I, I'⟯ W') (v : TangentBundle I W) :
    tangentMap I' I f.symm (tangentMap I I' f v) = v := by
  rw [← tangentMap_comp_at v (f.symm.mdifferentiable (by simp) _) (f.mdifferentiable (by simp) _)]
  have h : (f.symm ∘ f : W → W) = _root_.id := funext f.symm_apply_apply
  rw [h, tangentMap_id]
  rfl

namespace Surface

/-- A positive basis of a surface is based at a point of the surface. -/
theorem proj_mem_carrier_of_mem_frames (S : Surface I W)
    {p : TangentBundle I W × TangentBundle I W} (hp : p ∈ S.frames) :
    p.1.proj ∈ S.carrier ∧ p.2.proj ∈ S.carrier := by
  obtain ⟨T, _, _, _, _, _, oT, ι, ν, -, -, -, -, -, -, hc, -, hf, -⟩ := S.exists_parametrization'
  rw [hf] at hp
  obtain ⟨s, b, -, rfl⟩ := hp
  exact hc ▸ ⟨mem_range_self s, mem_range_self s⟩

/-- A framing vector of a surface is based at a point of the surface. -/
theorem proj_mem_carrier_of_mem_normal (S : Surface I W) {v : TangentBundle I W}
    (hv : v ∈ S.normal) : v.proj ∈ S.carrier := by
  obtain ⟨T, _, _, _, _, _, oT, ι, ν, -, -, -, -, hν, -, hc, -, -, hn⟩ := S.exists_parametrization'
  rw [hn] at hv
  obtain ⟨s, rfl⟩ := hv
  rw [hc, hν]
  exact mem_range_self s

/-- The image of a surface under a diffeomorphism. -/
def push (f : W ≃ₘ^∞⟮I, I'⟯ W') (S : Surface I W) : Surface I' W' where
  carrier := f '' S.carrier
  boundary := f '' S.boundary
  frames := Prod.map (tangentMap I I' f) (tangentMap I I' f) '' S.frames
  normal := tangentMap I I' f '' S.normal
  exists_parametrization' := by
    obtain ⟨T, i1, i2, i3, i4, i5, oT, ι, ν, hι, hinj, hιd, hν, hνp, hνn, hc, hb, hf, hn⟩ :=
      S.exists_parametrization'
    have hd : ∀ x, MDifferentiableAt I I' f x := f.mdifferentiable (by simp)
    have hιd' : ∀ s, MDifferentiableAt (𝓡∂ 2) I ι s := hι.mdifferentiable (by simp)
    have hcomp : ∀ s (w : TangentSpace (𝓡∂ 2) s),
        (⟨f (ι s), mfderiv (𝓡∂ 2) I' (f ∘ ι) s w⟩ : TangentBundle I' W') =
          tangentMap I I' f ⟨ι s, mfderiv (𝓡∂ 2) I ι s w⟩ := fun s w =>
      tangentMap_comp_at (⟨s, w⟩ : TangentBundle (𝓡∂ 2) T) (hd _) (hιd' s)
    have hinjt : Function.Injective (tangentMap I I' f) :=
      Function.LeftInverse.injective (tangentMap_symm_tangentMap f)
    have hinjd : ∀ x, Function.Injective (mfderiv I I' f x) := fun x a b h =>
      TotalSpace.mk_inj.1 (hinjt (show tangentMap I I' f ⟨x, a⟩ = tangentMap I I' f ⟨x, b⟩ from
        congrArg (TotalSpace.mk (f x)) h))
    refine ⟨T, i1, i2, i3, i4, i5, oT, f ∘ ι, tangentMap I I' f ∘ ν, f.contMDiff.comp hι,
      f.injective.comp hinj, fun s => ?_, (f.contMDiff.contMDiff_tangentMap (by simp)).comp hν,
      fun s => congrArg f (hνp s), fun s w h => hνn s w ?_, by rw [hc, ← range_comp],
      by rw [hb, ← image_comp], ?_, by rw [hn, ← range_comp]⟩
    · rw [mfderiv_comp s (hd _) (hιd' s)]
      exact (hinjd (ι s)).comp (hιd s)
    · have h' : tangentMap I I' f (ν s) = tangentMap I I' f ⟨ι s, mfderiv (𝓡∂ 2) I ι s w⟩ :=
        h.trans (hcomp s w)
      exact hinjt h'
    · rw [hf]
      ext p
      constructor
      · rintro ⟨_, ⟨s, b, hbs, rfl⟩, rfl⟩
        exact ⟨s, b, hbs, (Prod.ext (hcomp s (b 0)) (hcomp s (b 1))).symm⟩
      · rintro ⟨s, b, hbs, rfl⟩
        exact ⟨_, ⟨s, b, hbs, rfl⟩, (Prod.ext (hcomp s (b 0)) (hcomp s (b 1))).symm⟩

end Surface

namespace Ball

/-- The image of a ball under an orientation-preserving diffeomorphism. -/
def push (f : W ≃ₘ^∞⟮I, I'⟯ W') (hf : o.Preserves o' f) (φ : Ball o) : Ball o' where
  toFun := f ∘ φ.toFun
  exists_open' := by
    obtain ⟨U, hUo, hUb, hUs, hUi, hUp, hUI⟩ := φ.exists_open'
    refine ⟨U, hUo, hUb, f.contMDiff.comp_contMDiffOn hUs, f.injective.comp_injOn hUi,
      fun p hp => Manifold.Orientation.PreservesAt.comp (hf _) (hUp p hp)
        (f.mdifferentiable (by simp) _)
        ((hUs.contMDiffAt (hUo.mem_nhds hp)).mdifferentiableAt (by simp)), fun p hp => ?_⟩
    have h := Set.ext_iff.1 (f.preimage_interior (by simp : (∞ : WithTop ℕ∞) ≠ 0)) (φ.toFun p)
    exact h.2 (hUI p hp)

omit [T2Space W] in
/-- A ball is differentiable at the points of the closed unit ball. -/
theorem mdifferentiableAt_toFun (φ : Ball o) {p : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∈ closedBall 0 1) : MDifferentiableAt (𝓡 4) I φ.toFun p := by
  obtain ⟨U, hUo, hUb, hUs, -⟩ := φ.exists_open'
  exact (hUs.contMDiffAt (hUo.mem_nhds (hUb hp))).mdifferentiableAt (by simp)

omit [T2Space W] in
/-- The parametrisation of the boundary sphere of a ball is differentiable. -/
theorem mdifferentiableAt_sphereMap (φ : Ball o)
    (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    MDifferentiableAt (𝓡 3) I φ.sphereMap p :=
  haveI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  MDifferentiableAt.comp p (φ.mdifferentiableAt_toFun (sphere_subset_closedBall p.2))
    ((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 4)) (n := 3)
      (m := ∞)).mdifferentiableAt (by simp))

omit [T2Space W] [T2Space W'] in
/-- The points of the image of a ball. -/
theorem image_push (f : W ≃ₘ^∞⟮I, I'⟯ W') (hf : o.Preserves o' f) (φ : Ball o) :
    (φ.push f hf).image = f '' φ.image :=
  image_comp f φ.toFun _

end Ball

namespace Surface

variable (f : W ≃ₘ^∞⟮I, I'⟯ W') (hf : o.Preserves o' f)

/-- The image of a crossing is a crossing. -/
theorem Crosses.push {S : Surface I W} {φ : Ball o} {K : SphereLink} (h : S.Crosses φ K) :
    (S.push f).Crosses (φ.push f hf) K := by
  obtain ⟨h1, h2, h3⟩ := h
  have hs : ∀ v : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      tangentMap (𝓡 3) I' (φ.push f hf).sphereMap v =
        tangentMap I I' f (tangentMap (𝓡 3) I φ.sphereMap v) := fun v =>
    tangentMap_comp_at v (f.mdifferentiable (by simp) _) (φ.mdifferentiableAt_sphereMap v.proj)
  refine ⟨?_, fun v hv => ?_, ?_⟩
  · change f '' S.carrier ∩ range (f ∘ φ.sphereMap) = (f ∘ φ.sphereMap) '' K.carrier
    rw [range_comp, ← image_inter (f := ⇑f) f.injective, h1, image_comp]
  · obtain ⟨a, ha, hfr⟩ := h2 v hv
    refine ⟨a, ha, ⟨_, hfr, Prod.ext ?_ (hs v).symm⟩⟩
    exact (tangentMap_comp_at (⟨v.proj, a⟩ : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
      (f.mdifferentiable (by simp) _)
      (φ.mdifferentiableAt_toFun (sphere_subset_closedBall v.proj.2))).symm
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, h3 (mem_image_of_mem _ hv), (hs v).symm⟩

/-- The image of a union along a ball is the union along the image ball. -/
theorem IsUnionAlong.push {φ : Ball o} {S₂ S : Surface I W}
    {S₁ : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))} (hS₁ : S₁.carrier ⊆ closedBall 0 1)
    (h : IsUnionAlong φ S₂ S₁ S) :
    IsUnionAlong (φ.push f hf) (S₂.push f) S₁ (S.push f) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hc : ∀ v : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)), v.proj ∈ S₁.carrier →
      tangentMap (𝓡 4) I' (f ∘ φ.toFun) v = tangentMap I I' f (tangentMap (𝓡 4) I φ.toFun v) :=
    fun v hv => tangentMap_comp_at v (f.mdifferentiable (by simp) _)
      (φ.mdifferentiableAt_toFun (hS₁ hv))
  refine ⟨?_, ?_, ?_⟩
  · change f '' S.carrier = f '' S₂.carrier ∪ (f ∘ φ.toFun) '' S₁.carrier
    rw [h1, image_union, image_comp]
  · change Prod.map (tangentMap I I' f) (tangentMap I I' f) '' S.frames = _ ∪
      Prod.map (tangentMap (𝓡 4) I' (f ∘ φ.toFun)) (tangentMap (𝓡 4) I' (f ∘ φ.toFun)) '' S₁.frames
    rw [h2, image_union, ← image_comp]
    refine congrArg₂ (· ∪ ·) rfl (image_congr fun p hp => ?_)
    exact Prod.ext (hc p.1 (S₁.proj_mem_carrier_of_mem_frames hp).1).symm
      (hc p.2 (S₁.proj_mem_carrier_of_mem_frames hp).2).symm
  · change tangentMap I I' f '' S.normal =
      _ ∪ tangentMap (𝓡 4) I' (f ∘ φ.toFun) '' S₁.normal
    rw [h3, image_union, ← image_comp]
    exact congrArg₂ (· ∪ ·) rfl
      (image_congr fun p hp => (hc p (S₁.proj_mem_carrier_of_mem_normal hp)).symm)

end Surface

variable {ι ι₁ ι₂ : Type} (f : W ≃ₘ^∞⟮I, I'⟯ W') (hf : o.Preserves o' f)

omit [T2Space W] [T2Space W'] in
/-- The points of the image of a link. -/
theorem OrientedFramedLink.carrier_eq_image {g : W → W'} {K : OrientedFramedLink I W}
    {K' : OrientedFramedLink I' W'} (h : K.IsMappedTo g K') : K'.carrier = g '' K.carrier := by
  rw [OrientedFramedLink.carrier, OrientedFramedLink.carrier, ← h.1, image_image, image_image]
  rfl

/-- The image of a filling under an orientation-preserving diffeomorphism which carries the
boundary link to a boundary link. -/
def Filling.push {bd : OrientedFramedLink I W} {bd' : OrientedFramedLink I' W'}
    (hbd : bd.IsMappedTo f bd') [Finite ι] {L : ι → SphereLink} (F : Filling o bd L) :
    Filling o' bd' L where
  ball i := (F.ball i).push f hf
  surface := F.surface.push f
  disjoint' i j h := by
    simp only [Ball.image_push]
    exact disjoint_image_of_injective f.injective (F.disjoint' h)
  inter_image' i := by
    change f '' F.surface.carrier ∩ _ = (f ∘ (F.ball i).sphereMap) '' _
    rw [Ball.image_push, ← image_inter (f := ⇑f) f.injective, F.inter_image', image_comp]
  crosses' i := (F.crosses' i).push f hf
  inter_boundary' := by
    change f '' F.surface.carrier ∩ _ = _
    rw [← f.image_boundary (by simp : (∞ : WithTop ℕ∞) ≠ 0), ← image_inter (f := ⇑f) f.injective,
      F.inter_boundary', OrientedFramedLink.carrier_eq_image hbd]
  crosses_boundary' := by
    rw [← hbd.1]
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨a, ha, hfr⟩ := F.crosses_boundary' v hv
    refine ⟨mfderiv I I' f v.proj a, ?_, ⟨_, hfr, rfl⟩⟩
    exact (mfderiv I I' f v.proj).map_neg a ▸ f.mapsTo_interior_posTangentConeAt v.proj ha
  framing_boundary' := by
    rw [← hbd.2]
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨mem_image_of_mem _ (F.framing_boundary' hv).1,
      FurtherNotions.BoundaryTangent.mfderiv_mem f.contMDiff (fun x hx => ?_) (F.framing_boundary' hv).2⟩
    exact f.image_boundary (by simp : (∞ : WithTop ℕ∞) ≠ 0) ▸ mem_image_of_mem f hx
  boundary_eq' := by
    change f '' F.surface.boundary = bd'.carrier ∪ ⋃ i, (f ∘ (F.ball i).sphereMap) '' _
    simp only [F.boundary_eq', OrientedFramedLink.carrier_eq_image hbd, image_union, image_iUnion,
      image_comp]

/-- The image of an insertion is an insertion. -/
theorem IsInsertion.push [Finite ι₁] {L₁ : ι₁ → SphereLink} {K : SphereLink}
    {D : Diagram L₁ K} {b₂ : Option ι₂ → Ball o} {S₂ : Surface I W}
    {b : ι₁ ⊕ ι₂ → Ball o} {S : Surface I W} (h : IsInsertion D b₂ S₂ b S) :
    IsInsertion D (fun i => (b₂ i).push f hf) (S₂.push f) (fun i => (b i).push f hf)
      (S.push f) :=
  ⟨fun j p hp => congrArg f (h.1 j p hp), fun j p hp => congrArg f (h.2.1 j p hp),
    h.2.2.push f hf D.carrier_subset'⟩

/-- Composites: what a carried diagram is after both sides are moved by a diffeomorphism. -/
theorem IsCarriedTo.push {ι' : Type} {ψ : W ≃ₘ^∞⟮I, I⟯ W} {e : ι ≃ ι'}
    {g : ι → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {b : ι → Ball o} {L : ι → SphereLink} {S : Surface I W} {b' : ι' → Ball o}
    {L' : ι' → SphereLink} {S' : Surface I W} (h : IsCarriedTo ψ e g b L S b' L' S') :
    IsCarriedTo ((f.symm.trans ψ).trans f) e g (fun i => (b i).push f hf) L (S.push f)
      (fun i => (b' i).push f hf) L' (S'.push f) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hp : ∀ x, ((f.symm.trans ψ).trans f) (f x) = f (ψ x) := fun x => by simp
  have ht : ∀ v : TangentBundle I W,
      tangentMap I' I' ((f.symm.trans ψ).trans f) (tangentMap I I' f v) =
        tangentMap I I' f (tangentMap I I ψ v) := fun v => by
    rw [← tangentMap_comp_at v (((f.symm.trans ψ).trans f).mdifferentiable (by simp) _)
      (f.mdifferentiable (by simp) _),
      ← tangentMap_comp_at v (f.mdifferentiable (by simp) _) (ψ.mdifferentiable (by simp) _)]
    congr 1
    exact funext hp
  refine ⟨?_, ?_, ?_, fun i => ?_, fun i p => ?_, h6, h7⟩
  · change _ '' (f '' S.carrier) = f '' S'.carrier
    rw [← h1, image_image, image_image]
    exact image_congr fun x _ => hp x
  · change _ '' (Prod.map _ _ '' S.frames) = Prod.map _ _ '' S'.frames
    rw [← h2, image_image, image_image]
    exact image_congr fun x _ => Prod.ext (ht x.1) (ht x.2)
  · change _ '' (_ '' S.normal) = _ '' S'.normal
    rw [← h3, image_image, image_image]
    exact image_congr fun x _ => ht x
  · rw [Ball.image_push, Ball.image_push, ← h4, image_image, image_image]
    exact image_congr fun x _ => hp x
  · exact (hp _).trans (congrArg f (h5 i p))

end Lasagna

end
