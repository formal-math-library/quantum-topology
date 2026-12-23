/-
Framed band sums under embeddings of manifolds.
-/
import Canon.Published2.BandSum
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Framed band sums under embeddings

An injective immersion carries a framed band sum of two knots to a framed band sum.

## Main result

* `Published2.FramedLinks.isFramedBandSum_map`.
-/

open scoped Manifold ContDiff

namespace Published2.FramedLinks

open BandSum Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' ∞ M'] [T2Space M'] {f : M → M'}

omit [IsManifold I ∞ M] [IsManifold I' ∞ M'] [T2Space M'] in
/-- The tangent map of an injective immersion is injective. -/
theorem injective_tangentMap (hinj : Injective f) (hd : ∀ x, Injective (mfderiv I I' f x)) :
    Injective (tangentMap I I' f) := by
  rintro ⟨p, v⟩ ⟨q, w⟩ h
  obtain rfl : p = q := hinj (congrArg Bundle.TotalSpace.proj h)
  exact congrArg (Bundle.TotalSpace.mk p) (hd p (eq_of_heq (Bundle.TotalSpace.mk.inj h).2))

/-- An injective immersion carries framed knots to framed knots. -/
theorem isNormalFraming_map {K : Knot.Link I M 1} {ν : ℝ → TangentBundle I M}
    (hf : ContMDiff I I' ∞ f) (hinj : Injective f) (hd : ∀ x, Injective (mfderiv I I' f x))
    (h : IsNormalFraming K fun _ => ν) :
    IsNormalFraming (K.map f hf hinj hd) fun _ t => tangentMap I I' f (ν t) := fun i => by
  obtain ⟨hp, hs, h0, hi⟩ := h i
  refine ⟨fun t => congrArg _ (hp t), (hf.contMDiff_tangentMap (m := ∞) (by simp)).comp hs,
    fun t => congrArg f (h0 t), fun t => ?_⟩
  have hc := mfderiv_comp t (hf.mdifferentiable (by simp) (K i t))
    ((K.contMDiff i).mdifferentiable (by simp) t)
  have hν : ((tangentMap I I' f (ν t)).2 : E') =
      (mfderiv I I' f (K i t) : E →L[ℝ] E') ((ν t).2 : E) := by
    rw [← h0 t]
    rfl
  have hK : (mfderiv 𝓘(ℝ) I' ((K.map f hf hinj hd) i) t (1 : ℝ) : E') =
      (mfderiv I I' f (K i t) : E →L[ℝ] E') (mfderiv 𝓘(ℝ) I (K i) t (1 : ℝ) : E) :=
    congrArg (fun φ : ℝ →L[ℝ] E' => φ 1) hc
  have key : ∀ (A : E →L[ℝ] E') (x y : E), Injective A → LinearIndependent ℝ ![x, y] →
      LinearIndependent ℝ ![A x, A y] := fun A x y hA h => by
    have e : ![A x, A y] = A.toLinearMap ∘ ![x, y] := by
      funext k
      fin_cases k <;> rfl
    rw [e]
    exact h.map' A.toLinearMap (LinearMap.ker_eq_bot.2 hA)
  rw [hν, hK]
  exact key (mfderiv I I' f (K i t)) _ _ (hd _) (hi t)

/-- **An injective immersion carries framed band sums to framed band sums.** -/
theorem isFramedBandSum_map {b : ℝ × ℝ → M} {K₁ K₂ K : Knot.Link I M 1}
    {ν₁ ν₂ ν : ℝ → TangentBundle I M} (hf : ContMDiff I I' ∞ f) (hinj : Injective f)
    (hd : ∀ x, Injective (mfderiv I I' f x)) (h : IsFramedBandSum b K₁ ν₁ K₂ ν₂ K ν) :
    IsFramedBandSum (fun p => f (b p)) (K₁.map f hf hinj hd) (fun t => tangentMap I I' f (ν₁ t))
      (K₂.map f hf hinj hd) (fun t => tangentMap I I' f (ν₂ t)) (K.map f hf hinj hd)
      fun t => tangentMap I I' f (ν t) := by
  obtain ⟨⟨⟨hb, hbi, hbd, hb₁, hb₂⟩, hdisj, hsub, h₁, h₂, h₀⟩, hl, hr, hν, hne, hel, her⟩ := h
  have himg : ∀ s : Set (ℝ × ℝ), (fun p => f (b p)) '' s = f '' (b '' s) := fun s =>
    Set.image_comp f b s
  have htan := injective_tangentMap hinj hd
  have hcomp : ∀ x : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ),
      tangentMap 𝓘(ℝ, ℝ × ℝ) I' (fun p => f (b p)) x =
        tangentMap I I' f (tangentMap 𝓘(ℝ, ℝ × ℝ) I b x) := fun x =>
    tangentMap_comp_at x (hf.mdifferentiable (by simp) _) (hb.mdifferentiable (by simp) _)
  refine ⟨⟨⟨hf.comp hb, hinj.comp_injOn hbi, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩, isNormalFraming_map hf hinj hd hl, isNormalFraming_map hf hinj hd hr,
    isNormalFraming_map hf hinj hd hν, fun x hx t => ?_, fun s t e => ?_, fun s t e => ?_⟩
  · have hc := mfderiv_comp p (hf.mdifferentiable (by simp) (b p)) (hb.mdifferentiable (by simp) p)
    change Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I' (f ∘ b) p)
    rw [hc]
    exact (hd _).comp (hbd p hp)
  · rw [Knot.Link.carrier_map, hinj.mem_set_image]
    exact hb₁ p hp
  · rw [Knot.Link.carrier_map, hinj.mem_set_image]
    exact hb₂ p hp
  · simpa only [Knot.Link.carrier_map, Set.disjoint_image_iff hinj] using hdisj
  · simpa only [Knot.Link.carrier_map, himg, ← Set.image_union] using Set.image_mono hsub
  · simpa only [Knot.Link.carrier_map, himg, ← Set.image_sdiff hinj] using Set.image_mono h₁
  · simpa only [Knot.Link.carrier_map, himg, ← Set.image_sdiff hinj] using Set.image_mono h₂
  · simpa only [Knot.Link.carrier_map, himg, Set.disjoint_image_iff hinj] using h₀
  · rw [hcomp]
    exact ⟨htan.ne (hne x hx t).1, htan.ne (hne x hx t).2.1, htan.ne (hne x hx t).2.2⟩
  · exact congrArg _ (hel s t (hinj e))
  · exact congrArg _ (her s t (hinj e))

end Published2.FramedLinks
