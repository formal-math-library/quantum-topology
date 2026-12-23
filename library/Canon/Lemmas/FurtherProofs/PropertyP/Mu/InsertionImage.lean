/-
Images of insertions under identifications of parts of framed manifolds.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfForms
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Gauge

/-!
# Images of insertions

Let a part of a framed manifold be identified with a part of another one.  Conditions of insertions
whose paths run in this part are carried over, and so are their values and derivatives.

## Main definitions

* `FurtherProofs.PropertyP.PathSystem.IsImage i γ δ`: images of paths.
* `FurtherProofs.PropertyP.Insertions.IsImage i f C C'`: images of insertions.

## Main results

* `FurtherProofs.PropertyP.Insertions.IsImage.value_eq`,
  `FurtherProofs.PropertyP.Insertions.IsImage.derivForm_eq`,
  `FurtherProofs.PropertyP.Insertions.IsImage.derivPoints_eq`: values and derivatives.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {L : Type*} [TopologicalSpace L] [ChartedSpace H L]
  {e : Fin 4 → (x : M) → TangentSpace I x} {e' : Fin 4 → (x : L) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] [MulAction G L] {q : G → ℍ[ℝ]}

namespace PathSystem

variable {x₀ x : L} {y₀ : M} {i : L → M}

/-- The paths of `δ` are the images of the paths of `γ` under the map `i`. -/
structure IsImage (i : L → M) (γ : PathSystem e' G x₀) (δ : PathSystem e G y₀) : Prop where
  element_eq : δ.element = γ.element
  point_eq {x : L} : x ∈ γ.source → ∀ s, δ.point (s, i x) = i (γ.point (s, x))
  velocity_eq {x : L} : x ∈ γ.source → ∀ k s, δ.velocity k (s, i x) = γ.velocity k (s, x)

variable {γ : PathSystem e' G x₀} {δ : PathSystem e G y₀} {A : Fin 4 → M → ℍ[ℝ]}
  {B : Fin 4 → L → ℍ[ℝ]}

theorem IsImage.along_eq (h : γ.IsImage i δ) (hx : x ∈ γ.source)
    (hAB : ∀ s l, A l (i (γ.point (s, x))) = B l (γ.point (s, x))) :
    δ.along A (i x) = γ.along B x := by
  funext s
  simp only [along, h.point_eq hx, h.velocity_eq hx, hAB]

end PathSystem

namespace Insertions

variable {ι ι' κ Φ : Type*} {i : L → M} {f : ι → ι'}

/-- The insertions of `C'` with the indices `f a` are the images of the insertions of `C` under the
map `i`. -/
structure IsImage (i : L → M) (f : ι → ι') (C : Insertions e' G ι κ Φ)
    (C' : Insertions e G ι' κ Φ) : Prop where
  path (a : ι) (k : κ) : (C.path a k).IsImage i (C'.path (f a) k)
  weight_eq (a : ι) (k : κ) {x : L} : x ∈ C.region a → C'.weight (f a) k (i x) = C.weight a k x
  place_eq (a : ι) {x : L} : x ∈ C.region a → C'.place (f a) (i x) = C.place a x
  region_eq (a : ι) : C'.region (f a) = i '' C.region a
  domain_eq (a : ι) : C'.domain (f a) = i '' C.domain a

variable {C : Insertions e' G ι κ Φ} {C' : Insertions e G ι' κ Φ} [Fintype κ]
  (h : C.IsImage i f C') (hC : ∀ a, IsTransportWeight (I := I) (C.path a) (C.weight a))
  (hrun : ∀ a k, ∀ y ∈ (C.path a k).source, ∀ s, (C.path a k).point (s, y) ∈ C.region a)
  {A u : Fin 4 → M → ℍ[ℝ]} {B v : Fin 4 → L → ℍ[ℝ]} {a : ι}
  (hAB : ∀ z ∈ C.region a, ∀ l, A l (i z) = B l z)

include h hC hrun hAB

/-- The sums of the transports. -/
theorem IsImage.transportSum_eq {x : L} (hx : x ∈ C.region a) :
    transportSum q (C'.path (f a)) (C'.weight (f a)) A (i x) =
      transportSum q (C.path a) (C.weight a) B x := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h.weight_eq a k hx]
  by_cases hk : x ∈ (C.path a k).source
  · rw [PathSystem.holonomy, PathSystem.holonomy, (h.path a k).element_eq,
      (h.path a k).along_eq hk fun s l => hAB _ (hrun a k x hk s) l]
  · rw [image_eq_zero_of_notMem_tsupport fun h' => hk ((hC a).tsupport_subset k h'), zero_smul,
      zero_smul]

/-- **The values of the conditions.** -/
theorem IsImage.value_eq {x : ι → L} {y : ι' → M} (hx : x a ∈ C.region a) (hy : y (f a) = i (x a)) :
    C'.value q A y (f a) = C.value q B x a := by
  rw [value, value, hy, h.transportSum_eq hC hrun hAB hx, h.place_eq a hx]

/-- **The derivatives of the conditions in the connection.** -/
theorem IsImage.derivForm_eq [NormedAddCommGroup Φ]
    (huv : ∀ z ∈ C.region a, ∀ l, u l (i z) = v l z) {x : ι → L} {y : ι' → M}
    (hx : x a ∈ C.region a) (hy : y (f a) = i (x a)) :
    C'.derivForm q A u y (f a) = C.derivForm q B v x a := by
  refine Prod.ext (Finset.sum_congr rfl fun k _ => ?_) rfl
  rw [hy, h.weight_eq a k hx]
  by_cases hk : x a ∈ (C.path a k).source
  · rw [PathSystem.holonomyDeriv, PathSystem.holonomyDeriv, (h.path a k).element_eq,
      (h.path a k).along_eq hk fun s l => hAB _ (hrun a k _ hk s) l,
      (h.path a k).along_eq hk fun s l => huv _ (hrun a k _ hk s) l]
  · rw [image_eq_zero_of_notMem_tsupport fun h' => hk ((hC a).tsupport_subset k h'), zero_smul,
      zero_smul]

end Insertions

/-- Differentials in the frames of functions which are identified. -/
theorem frameDifferential_eq_of_identification {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {j : OpenPartialHomeomorph L M} (hj : IsFrameIdentification e' e j) {U : Set L} (hU : IsOpen U)
    (hUj : U ⊆ j.source) {f : M → V} {g : L → V} (hf : ContMDiff I 𝓘(ℝ, V) ∞ f)
    (hfg : ∀ z ∈ U, g z = f (j z)) {x : L} (hx : x ∈ U) :
    frameDifferential e f (j x) = frameDifferential e' g x := by
  simp only [frameDifferential, frameDeriv_eq_of_identification hj hU hUj hf hfg hx]

/-- **The derivatives of the conditions in the points.** -/
theorem Insertions.IsImage.derivPoints_eq [IsManifold I ∞ M]
    [BoundarylessManifold I M] {ι ι' κ Φ : Type*} [Fintype κ] [NormedAddCommGroup Φ]
    [NormedSpace ℝ Φ] {j : OpenPartialHomeomorph L M} (hj : IsFrameIdentification e' e j)
    {f : ι → ι'} {C : Insertions e' G ι κ Φ} {C' : Insertions e G ι' κ Φ} (h : C.IsImage j f C')
    (hC : ∀ a, IsTransportWeight (I := I) (C.path a) (C.weight a))
    (hC' : ∀ a, IsTransportWeight (I := I) (C'.path a) (C'.weight a))
    (hΦ : ∀ a, ContMDiff I 𝓘(ℝ, Φ) ∞ (C'.place a))
    (hrun : ∀ a k, ∀ y ∈ (C.path a k).source, ∀ s, (C.path a k).point (s, y) ∈ C.region a)
    {A : Fin 4 → M → ℍ[ℝ]} {B : Fin 4 → L → ℍ[ℝ]} (hA : IsConnection I q A) {a : ι}
    (hAB : ∀ z ∈ C.region a, ∀ l, A l (j z) = B l z) (hO : IsOpen (C.region a))
    (hOj : C.region a ⊆ j.source) {x : ι → L} {y : ι' → M} (hx : x a ∈ C.region a)
    (hy : y (f a) = j (x a)) (ξ : ι' → ℍ[ℝ]) :
    C'.derivPoints q A y ξ (f a) = C.derivPoints q B x (fun b => ξ (f b)) a := by
  refine Prod.ext ?_ ?_
  · show frameDifferential e (transportSum q (C'.path (f a)) (C'.weight (f a)) A) (y (f a))
      (ξ (f a)) = frameDifferential e' (transportSum q (C.path a) (C.weight a) B) (x a) (ξ (f a))
    rw [hy, frameDifferential_eq_of_identification hj hO hOj
      ((hC' (f a)).contMDiff_transportSum hA)
      (fun z hz => (h.transportSum_eq hC hrun hAB hz).symm) hx]
  · show frameDifferential e (C'.place (f a)) (y (f a)) (ξ (f a)) =
      frameDifferential e' (C.place a) (x a) (ξ (f a))
    rw [hy, frameDifferential_eq_of_identification hj hO hOj (hΦ (f a))
      (fun z hz => (h.place_eq a hz).symm) hx]

end FurtherProofs.PropertyP
