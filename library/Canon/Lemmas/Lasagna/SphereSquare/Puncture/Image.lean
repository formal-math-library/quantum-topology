/-
Lasagna fillings without boundary link under maps which are injective on an open set.
-/
import Canon.Lasagna.Transport
import Canon.Lemmas.Lasagna.SphereSquare.Puncture.Support
import Canon.Lemmas.Lasagna.Transport.Pushforward
import Canon.Lemmas.Lasagna.UnitBall.Image

/-!
# Images of closed fillings

A map which is smooth, injective and orientation preserving on an open set, and maps it to
interior points, carries a filling without boundary link inside the set to such a
filling.  Carrying one filling to another and inserting a diagram pass to the images, as they
only see the map near the supports.

## Main results

* `Lasagna.Filling.exists_image_of_subset`: the image filling.
* `Lasagna.IsCarriedTo.map`: carrying passes to images.
* `Lasagna.IsInsertion.map`: insertions pass to images.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric Bundle

noncomputable section

namespace Lasagna

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {W' : Type*}
  [TopologicalSpace W'] [ChartedSpace H' W'] [IsManifold I' ∞ W'] [T2Space W']
  {o : Manifold.Orientation I W} {o' : Manifold.Orientation I' W'}

/-- **The image of a filling** without boundary link inside an open set on which the map is
smooth, injective and orientation preserving. -/
theorem Filling.exists_image_of_subset {f : W → W'} {V : Set W} (hV : IsOpen V)
    (hf : ContMDiffOn I I' ∞ f V) (hinj : InjOn f V)
    (hp : ∀ x ∈ V, o.PreservesAt o' f x) (hint : ∀ x ∈ V, I'.IsInteriorPoint (f x))
    {κ : Type} [Finite κ] {L : κ → SphereLink} (F : Filling o (OrientedFramedLink.empty I W) L)
    (hF : F.support ⊆ V) :
    ∃ G : Filling o' (OrientedFramedLink.empty I' W') L,
      IsImageUnder f F.ball F.surface G.ball G.surface ∧
      (∀ i, (G.ball i).toFun = f ∘ (F.ball i).toFun) ∧ G.support = f '' F.support := by
  have hSV : F.surface.carrier ⊆ V := F.carrier_subset_support.trans hF
  have hbV : ∀ i, (F.ball i).image ⊆ V := fun i => (F.image_subset_support i).trans hF
  have htan : ∀ {v : TangentBundle I W}, v.proj ∈ V →
      tangentMapWithin I I' f V v = tangentMap I I' f v := fun {v} hv => by
    simp only [tangentMapWithin, tangentMap, mfderivWithin_of_isOpen hV hv]
  have hdiff : ∀ x ∈ V, MDifferentiableAt I I' f x := fun x hx =>
    (hf.contMDiffAt (hV.mem_nhds hx)).mdifferentiableAt (by simp)
  obtain ⟨S, hc, hb, hfr, hn⟩ := F.surface.exists_image hV.uniqueMDiffOn hSV hf (hinj.mono hSV)
    fun x hx => by
      obtain ⟨A, hA, -⟩ := hp x (hSV hx)
      rw [mfderivWithin_of_isOpen hV (hSV hx)]
      exact fun a c h => A.injective (by rw [hA, hA]; exact h)
  have hfr' : Prod.map (tangentMap I I' f) (tangentMap I I' f) '' F.surface.frames = S.frames := by
    rw [hfr]
    exact image_congr fun w hw => Prod.ext
      (htan (hSV (F.surface.proj_mem_carrier_of_mem_frames hw).1)).symm
      (htan (hSV (F.surface.proj_mem_carrier_of_mem_frames hw).2)).symm
  have hn' : tangentMap I I' f '' F.surface.normal = S.normal := by
    rw [hn]
    exact image_congr fun w hw => (htan (hSV (F.surface.proj_mem_carrier_of_mem_normal hw))).symm
  choose b hball using fun i => (F.ball i).exists_image (o' := o') hV (hbV i) hf hinj
    (fun x hx _ => hp x hx) fun x hx _ => hint x hx
  have himg : ∀ i, (b i).image = f '' (F.ball i).image := fun i => by
    rw [Ball.image, Ball.image, hball, image_comp]
  have hsph : ∀ i, (b i).sphereMap = f ∘ (F.ball i).sphereMap := fun i => by
    funext p
    exact congrFun (hball i) p
  have hsV : ∀ i, range (F.ball i).sphereMap ⊆ V := fun i => by
    rintro _ ⟨p, rfl⟩
    exact hbV i (mem_image_of_mem _ (sphere_subset_closedBall p.2))
  have hts : ∀ i (v : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      tangentMap (𝓡 3) I' (b i).sphereMap v =
        tangentMap I I' f (tangentMap (𝓡 3) I (F.ball i).sphereMap v) := fun i v => by
    rw [hsph]
    exact tangentMap_comp_at v (hdiff _ (hsV i (mem_range_self _)))
      ((F.ball i).mdifferentiableAt_sphereMap v.proj)
  have hempty : (OrientedFramedLink.empty I' W').carrier = ∅ := image_empty _
  refine ⟨{
    ball := b
    surface := S
    disjoint' := fun i k h => by
      show Disjoint (b i).image (b k).image
      rw [himg, himg]
      exact disjoint_image_image fun x hx y hy he =>
        disjoint_left.1 (F.disjoint' h) hx ((hinj (hbV i hx) (hbV k hy) he) ▸ hy)
    inter_image' := fun i => by
      rw [hc, himg, ← hinj.image_inter hSV (hbV i), F.inter_image' i, hsph, image_comp]
    crosses' := fun i => ⟨?_, fun v hv => ?_, ?_⟩
    inter_boundary' := ?_
    crosses_boundary' := fun v hv => absurd hv (notMem_empty v)
    framing_boundary' := empty_subset _
    boundary_eq' := ?_ },
    ⟨fun i p _ => congrFun (hball i) p, hc.symm, hfr', hn'⟩, hball, ?_⟩
  · rw [hc, hsph, range_comp, ← hinj.image_inter hSV (hsV i), (F.crosses' i).1, image_comp]
  · obtain ⟨a, ha, hfra⟩ := (F.crosses' i).2.1 v hv
    refine ⟨a, ha, hfr' ▸ ⟨_, hfra, Prod.ext ?_ (hts i v).symm⟩⟩
    rw [hball]
    exact (tangentMap_comp_at (I := 𝓡 4)
      (⟨(v.proj : EuclideanSpace ℝ (Fin 4)), a⟩ :
        TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
      (hdiff _ (hsV i (mem_range_self _)))
      ((F.ball i).mdifferentiableAt_toFun (sphere_subset_closedBall v.proj.2))).symm
  · rintro _ ⟨v, hv, rfl⟩
    rw [hts]
    exact hn' ▸ mem_image_of_mem _ ((F.crosses' i).2.2 (mem_image_of_mem _ hv))
  · rw [hc, hempty, eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨x, hx, rfl⟩, hx'⟩
    exact ((I'.isBoundaryPoint_iff_not_isInteriorPoint _).1 hx') (hint x (hSV hx))
  · have hbd : (OrientedFramedLink.empty I W).carrier = ∅ := image_empty _
    rw [hb, F.boundary_eq', hempty, hbd, empty_union, empty_union, image_iUnion]
    exact iUnion_congr fun i => by rw [hsph, image_comp]
  · simp only [Filling.support, image_union, image_iUnion, hc, himg]

variable {κ κ' : Type}

/-- **Carrying passes to images**: if `ψ` carries the first filling to the second and `θ ∘ f`
agrees with `f' ∘ ψ` near the first, then `θ` carries the image under `f` of the first to the
image under `f'` of the second. -/
theorem IsCarriedTo.map {ψ : W → W} {θ : W' → W'} {f f' : W → W'} {K : Set W} {e : κ ≃ κ'}
    {g : κ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {b : κ → Ball o} {L : κ → SphereLink} {S : Surface I W} {b' : κ' → Ball o}
    {L' : κ' → SphereLink} {S' : Surface I W} {b₁ : κ → Ball o'} {S₁ : Surface I' W'}
    {b₂ : κ' → Ball o'} {S₂ : Surface I' W'} (h : IsCarriedTo ψ e g b L S b' L' S')
    (hSK : S.carrier ⊆ K) (hbK : ∀ i, (b i).image ⊆ K)
    (h₁ : IsImageUnder f b S b₁ S₁) (h₂ : IsImageUnder f' b' S' b₂ S₂)
    (hψ : ∀ x ∈ K, MDifferentiableAt I I ψ x) (hθ : ∀ x ∈ K, MDifferentiableAt I' I' θ (f x))
    (hf : ∀ x ∈ K, MDifferentiableAt I I' f x)
    (hf' : ∀ x ∈ K, MDifferentiableAt I I' f' (ψ x))
    (heq : ∀ x ∈ K, θ ∘ f =ᶠ[𝓝 x] f' ∘ ψ) :
    IsCarriedTo θ e g b₁ L S₁ b₂ L' S₂ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨c1, c2, c3, c4⟩ := h₁
  obtain ⟨d1, d2, d3, d4⟩ := h₂
  have hp : ∀ x ∈ K, θ (f x) = f' (ψ x) := fun x hx => (heq x hx).self_of_nhds
  have ht : ∀ v : TangentBundle I W, v.proj ∈ K →
      tangentMap I' I' θ (tangentMap I I' f v) = tangentMap I I' f' (tangentMap I I ψ v) :=
    fun v hv => by
      rw [← tangentMap_comp_at v (hθ _ hv) (hf _ hv), ← tangentMap_comp_at v (hf' _ hv) (hψ _ hv)]
      simp only [tangentMap]
      rw [(heq _ hv).mfderiv_eq, (heq _ hv).self_of_nhds]
  have himg : ∀ i, (b₁ i).image = f '' (b i).image := fun i => by
    rw [Ball.image, Ball.image, image_image]
    exact image_congr fun p hp => c1 i p hp
  have himg' : ∀ i, (b₂ i).image = f' '' (b' i).image := fun i => by
    rw [Ball.image, Ball.image, image_image]
    exact image_congr fun p hp => d1 i p hp
  refine ⟨?_, ?_, ?_, fun i => ?_, fun i p => ?_, h6, h7⟩
  · rw [← c2, ← d2, ← h1, image_image, image_image]
    exact image_congr fun x hx => hp x (hSK hx)
  · rw [← c3, ← d3, ← h2, image_image, image_image]
    exact image_congr fun x hx => Prod.ext (ht x.1 (hSK (S.proj_mem_carrier_of_mem_frames hx).1))
      (ht x.2 (hSK (S.proj_mem_carrier_of_mem_frames hx).2))
  · rw [← c4, ← d4, ← h3, image_image, image_image]
    exact image_congr fun x hx => ht x (hSK (S.proj_mem_carrier_of_mem_normal hx))
  · rw [himg, himg', ← h4, image_image, image_image]
    exact image_congr fun x hx => hp x (hbK i hx)
  · have hpm : (p : EuclideanSpace ℝ (Fin 4)) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
      sphere_subset_closedBall p.2
    show θ ((b₁ i).toFun p) = (b₂ (e i)).toFun (g i p)
    rw [c1 i _ hpm, d1 _ _ (sphere_subset_closedBall (g i p).2),
      hp _ (hbK i (mem_image_of_mem _ hpm))]
    exact congrArg f' (h5 i p)

/-- **Insertions pass to images** under a map differentiable along the enlarged ball, whose
parametrisation is composed with it. -/
theorem IsInsertion.map {ι₁ ι₂ : Type} [Finite ι₁] {L₁ : ι₁ → SphereLink} {K : SphereLink}
    {D : Diagram L₁ K} {b₂ : Option ι₂ → Ball o} {S₂ : Surface I W} {b : ι₁ ⊕ ι₂ → Ball o}
    {S : Surface I W} {f : W → W'} {b₂' : Option ι₂ → Ball o'} {S₂' : Surface I' W'}
    {b' : ι₁ ⊕ ι₂ → Ball o'} {S' : Surface I' W'} (h : IsInsertion D b₂ S₂ b S)
    (hnone : (b₂' none).toFun = f ∘ (b₂ none).toFun) (h₂ : IsImageUnder f b₂ S₂ b₂' S₂')
    (h₁ : IsImageUnder f b S b' S')
    (hf : ∀ x ∈ (b₂ none).image, MDifferentiableAt I I' f x) :
    IsInsertion D b₂' S₂' b' S' := by
  obtain ⟨c1, c2, c3, c4⟩ := h₂
  obtain ⟨d1, d2, d3, d4⟩ := h₁
  obtain ⟨e1, e2, u1, u2, u3⟩ := h
  have hD : D.surface.carrier ⊆ closedBall 0 1 := D.carrier_subset'
  have ht : ∀ v : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)), v.proj ∈ D.surface.carrier →
      tangentMap (𝓡 4) I' (b₂' none).toFun v =
        tangentMap I I' f (tangentMap (𝓡 4) I (b₂ none).toFun v) := fun v hv => by
    rw [hnone]
    exact tangentMap_comp_at v (hf _ (mem_image_of_mem _ (hD hv)))
      ((b₂ none).mdifferentiableAt_toFun (hD hv))
  refine ⟨fun j p hp => ?_, fun j p hp => ?_, ?_, ?_, ?_⟩
  · rw [d1 _ p hp, e1 j p hp, hnone]
    rfl
  · rw [d1 _ p hp, e2 j p hp, c1 _ p hp]
  · rw [← d2, ← c2, u1, image_union, hnone, image_comp]
  · rw [← d3, ← c3, u2, image_union, ← image_comp]
    exact congrArg₂ (· ∪ ·) rfl (image_congr fun p hp => Prod.ext
      (ht p.1 (D.surface.proj_mem_carrier_of_mem_frames hp).1).symm
      (ht p.2 (D.surface.proj_mem_carrier_of_mem_frames hp).2).symm)
  · rw [← d4, ← c4, u3, image_union, ← image_comp]
    exact congrArg₂ (· ∪ ·) rfl (image_congr fun p hp =>
      (ht p (D.surface.proj_mem_carrier_of_mem_normal hp)).symm)

end Lasagna

end
