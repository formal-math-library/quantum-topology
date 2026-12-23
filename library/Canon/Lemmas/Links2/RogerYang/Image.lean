/-
Generalized framed links of punctured surfaces under embeddings of surfaces.
-/
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Skein.RogerYang
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Images of generalized framed links

Let `f : S → S'` be an injective local diffeomorphism of surfaces, and let the punctures of `S` be
the points that `f` sends to the punctures `V` of `S'`.  The map `(x, t) ↦ (f x, t)` of the
thickened surfaces carries generalized framed links to generalized framed links and isotopies to
isotopies.  If `f` preserves orientations, it also respects the four local configurations in the
relations of the skein algebra of arcs and links.

## Main results

* `Skein.RogerYang.IsLinkParam.comp_prodMap`: the image of a parametrised link.
* `Skein.RogerYang.Link.IsotopicB.of_image`: isotopic links have isotopic images.
* `Skein.RogerYang.IsCrossingTriple.of_image`, `Skein.RogerYang.IsPunctureTriple.of_image`,
  `Skein.RogerYang.IsTrivialLoopUnion.of_image`, `Skein.RogerYang.IsPunctureLoopUnion.of_image`:
  the four configurations.
-/

open scoped Manifold ContDiff
open Set Function

namespace Skein.RogerYang

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S']
  {V : Set S'} {f : S → S'}

/-- An injective local diffeomorphism of surfaces carries a parametrised generalized framed link to
one. -/
theorem IsLinkParam.comp_prodMap (hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f) (hinj : Injective f)
    {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (h : IsLinkParam (f ⁻¹' V) c a) :
    IsLinkParam V (fun i => Prod.map f id ∘ c i) (fun j => Prod.map f id ∘ a j) := by
  have hsm : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map f (id : ℝ → ℝ)) := hf.contMDiff.prodMap contMDiff_id
  have hinj' : Injective (Prod.map f (id : ℝ → ℝ)) := hinj.prodMap injective_id
  have hd : ∀ p, Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (Prod.map f (id : ℝ → ℝ)) p) := fun p => by
    rw [mfderiv_prodMap (hf.mdifferentiable (by simp) _) mdifferentiableAt_id, mfderiv_id]
    exact ((hf p.1).mfderivToContinuousLinearEquiv (by simp)).injective.prodMap injective_id
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨h1.comp_of_injOn hsm hinj'.injOn (fun p _ => hd p)
    (fun p _ => BoundarylessManifold.isInteriorPoint), ?_, fun j => hsm.comp_contMDiffOn (h3 j),
    fun j p hp => ?_, fun j j' p hp p' hp' heq => h5 j j' p hp p' hp' (hinj' heq), h6,
    fun j t ht s hs => congrArg f (h7 j t ht s hs), h8, ?_⟩
  · rw [TangleStack.bandSet_comp]
    rintro _ ⟨p, hp, rfl⟩
    exact h2 p hp
  · rw [mfderiv_comp_mfderivWithin p (hsm.mdifferentiableAt (by simp))
      (((h3 j).mdifferentiableOn (by simp)) p hp) (TangleStack.uniqueMDiffOn_bandRect p hp)]
    exact (hd _).comp (h4 j p hp)
  · rw [TangleStack.bandSet_comp, TangleStack.arcBandSet_comp]
    exact (disjoint_image_iff hinj').2 h9

variable [IsManifold (𝓡 2) ∞ S] [T2Space S] [IsManifold (𝓡 2) ∞ S'] [T2Space S']

/-- Isotopic generalized framed links have isotopic images. -/
theorem Link.IsotopicB.of_image (hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f) (hinj : Injective f)
    {L L' : Link (f ⁻¹' V)} (h : L.IsotopicB L') {K K' : Link V}
    (hK : K.1 = Prod.map f id '' L.1) (hK' : K'.1 = Prod.map f id '' L'.1) : K.IsotopicB K' := by
  have hsm : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map f (id : ℝ → ℝ)) := hf.contMDiff.prodMap contMDiff_id
  obtain ⟨n, m, c, a, hs, hp, h0, h1⟩ := h
  refine ⟨n, m, fun u i => Prod.map f id ∘ c u i, fun u j => Prod.map f id ∘ a u j,
    ⟨fun i => hsm.comp (hs.1 i), fun j => hsm.comp_contMDiffOn (hs.2 j)⟩,
    fun u hu => (hp u hu).comp_prodMap hf hinj, ?_, ?_⟩
  · rw [hK, h0, TangleStack.bandSystemSet_comp]
  · rw [hK', h1, TangleStack.bandSystemSet_comp]

variable {o : Manifold.Orientation (𝓡 2) S} {o' : Manifold.Orientation (𝓡 2) S'}

omit [T2Space S] [T2Space S'] in
/-- The image of a coordinate ball. -/
private theorem isOrientedBall_comp (hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f) (hinj : Injective f)
    (ho : o.Preserves o' f) {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
    (hφ : IsOrientedBall (thickenedOrientation o) φ) :
    IsOrientedBall (thickenedOrientation o') (Prod.map f id ∘ φ) :=
  hφ.comp (hf.contMDiff.prodMap contMDiff_id) (hinj.prodMap injective_id)
    (Manifold.Orientation.Preserves.prodMap ho
      (fun x => Manifold.Orientation.preservesAt_id _ x) (hf.mdifferentiable (by simp))
      mdifferentiable_id)

/-- The image of a crossing with its two smoothings. -/
theorem IsCrossingTriple.of_image (hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f) (hinj : Injective f)
    (ho : o.Preserves o' f) {Lp LA LB : Link (f ⁻¹' V)} (h : IsCrossingTriple o Lp LA LB)
    {Kp KA KB : Link V} (hp : Kp.1 = Prod.map f id '' Lp.1) (hA : KA.1 = Prod.map f id '' LA.1)
    (hB : KB.1 = Prod.map f id '' LB.1) : IsCrossingTriple o' Kp KA KB := by
  have hinj' : Injective (Prod.map f (id : ℝ → ℝ)) := hinj.prodMap injective_id
  obtain ⟨φ, hφ, hV, ⟨n, m, c, a, hc, hL, hover, hunder⟩, h1, h2, h3, h4, h5⟩ := h
  have himg : (Prod.map f (id : ℝ → ℝ) ∘ φ) '' standardBall =
      Prod.map f (id : ℝ → ℝ) '' (φ '' standardBall) := image_comp _ _ _
  refine ⟨Prod.map f id ∘ φ, isOrientedBall_comp hf hinj ho hφ, hV,
    ⟨n, m, fun i => Prod.map f id ∘ c i, fun j => Prod.map f id ∘ a j, hc.comp_prodMap hf hinj,
      by rw [hp, hL, TangleStack.bandSystemSet_comp], ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hover with ⟨i, t₀, r, e, hr, he, hs⟩ | ⟨k, t₀, r, e, hr, he, hs⟩
    · exact Or.inl ⟨i, t₀, r, e, hr, he, fun t ht s hs' => congrArg (Prod.map f id) (hs t ht s hs')⟩
    · exact Or.inr ⟨k, t₀, r, e, hr, he, fun t ht s hs' =>
        ⟨(hs t ht s hs').1, (hs t ht s hs').2.1, congrArg (Prod.map f id) (hs t ht s hs').2.2⟩⟩
  · rcases hunder with ⟨i, t₀, r, e, hr, he, hs⟩ | ⟨k, t₀, r, e, hr, he, hs⟩
    · exact Or.inl ⟨i, t₀, r, e, hr, he, fun t ht s hs' => congrArg (Prod.map f id) (hs t ht s hs')⟩
    · exact Or.inr ⟨k, t₀, r, e, hr, he, fun t ht s hs' =>
        ⟨(hs t ht s hs').1, (hs t ht s hs').2.1, congrArg (Prod.map f id) (hs t ht s hs').2.2⟩⟩
  · rw [hp, himg, ← image_inter hinj', h1, image_comp]
  · rw [hA, himg, ← image_inter hinj', h2, image_comp]
  · rw [hB, himg, ← image_inter hinj', h3, image_comp]
  · rw [hp, hA, himg, ← image_sdiff hinj', ← image_sdiff hinj', h4]
  · rw [hp, hB, himg, ← image_sdiff hinj', ← image_sdiff hinj', h5]

omit [T2Space S] [T2Space S'] in
/-- The image of a standard ball around a puncture. -/
private theorem isPunctureBall_comp (hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f) (hinj : Injective f)
    (ho : o.Preserves o' f) {v : S} {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
    (hφ : IsPunctureBall o (f ⁻¹' V) v φ) : IsPunctureBall o' V (f v) (Prod.map f id ∘ φ) := by
  obtain ⟨h, ψ, g, hg, h0, hψ, hV⟩ := hφ
  exact ⟨isOrientedBall_comp hf hinj ho h, f ∘ ψ, g, hg, congrArg f h0,
    fun p => congrArg (Prod.map f id) (hψ p), hV⟩

/-- The image of two strands that end at a puncture, with their two resolutions. -/
theorem IsPunctureTriple.of_image (hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f) (hinj : Injective f)
    (ho : o.Preserves o' f) {v : S} {Lp Ll Lr : Link (f ⁻¹' V)} (h : IsPunctureTriple o v Lp Ll Lr)
    {Kp Kl Kr : Link V} (hp : Kp.1 = Prod.map f id '' Lp.1) (hl : Kl.1 = Prod.map f id '' Ll.1)
    (hr : Kr.1 = Prod.map f id '' Lr.1) : IsPunctureTriple o' (f v) Kp Kl Kr := by
  have hinj' : Injective (Prod.map f (id : ℝ → ℝ)) := hinj.prodMap injective_id
  obtain ⟨φ, hφ, h1, h2, h3, h4, h5⟩ := h
  have himg : (Prod.map f (id : ℝ → ℝ) ∘ φ) '' standardBall =
      Prod.map f (id : ℝ → ℝ) '' (φ '' standardBall) := image_comp _ _ _
  refine ⟨Prod.map f id ∘ φ, isPunctureBall_comp hf hinj ho hφ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp, himg, ← image_inter hinj', h1, image_comp]
  · rw [hl, himg, ← image_inter hinj', h2, image_comp]
  · rw [hr, himg, ← image_inter hinj', h3, image_comp]
  · rw [hp, hl, himg, ← image_sdiff hinj', ← image_sdiff hinj', h4]
  · rw [hp, hr, himg, ← image_sdiff hinj', ← image_sdiff hinj', h5]

/-- The image of a link with a trivial framed knot added. -/
theorem IsTrivialLoopUnion.of_image (hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f) (hinj : Injective f)
    (ho : o.Preserves o' f) {L L' : Link (f ⁻¹' V)} (h : IsTrivialLoopUnion o L L')
    {K K' : Link V} (hK : K.1 = Prod.map f id '' L.1) (hK' : K'.1 = Prod.map f id '' L'.1) :
    IsTrivialLoopUnion o' K K' := by
  obtain ⟨φ, hφ, hV, hd, h1⟩ := h
  refine ⟨Prod.map f id ∘ φ, isOrientedBall_comp hf hinj ho hφ, hV, ?_, ?_⟩
  · rw [hK, image_comp]
    exact (disjoint_image_iff (hinj.prodMap injective_id)).2 hd
  · rw [hK', hK, h1, image_union, image_comp]

/-- The image of a link with a small loop around a puncture added. -/
theorem IsPunctureLoopUnion.of_image (hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f) (hinj : Injective f)
    (ho : o.Preserves o' f) {v : S} {L L' : Link (f ⁻¹' V)} (h : IsPunctureLoopUnion o v L L')
    {K K' : Link V} (hK : K.1 = Prod.map f id '' L.1) (hK' : K'.1 = Prod.map f id '' L'.1) :
    IsPunctureLoopUnion o' (f v) K K' := by
  obtain ⟨φ, hφ, hd, h1⟩ := h
  refine ⟨Prod.map f id ∘ φ, isPunctureBall_comp hf hinj ho hφ, ?_, ?_⟩
  · rw [hK, image_comp]
    exact (disjoint_image_iff (hinj.prodMap injective_id)).2 hd
  · rw [hK', hK, h1, image_union, image_comp]

end Skein.RogerYang
