/-
Images of surfaces and balls under maps smooth on a set.
-/
import Canon.Lasagna.Filling
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Images of surfaces and balls

A map which is smooth on a set with unique derivatives containing a surface, and which is there
injective with injective differential, carries the surface to a surface, orientations and
framing included.  A map which is smooth and orientation preserving near a ball carries the ball
to a ball.

## Main results

* `Lasagna.Surface.exists_image`: the image of a surface.
* `Lasagna.Ball.exists_image`: the image of a ball.
-/

open scoped Manifold ContDiff Topology
open Module Set Function Metric

noncomputable section

namespace Lasagna

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type u} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {W' : Type v}
  [TopologicalSpace W'] [ChartedSpace H' W'] [IsManifold I' ∞ W'] [T2Space W']

/-- **Images of surfaces.**  A map which is smooth on a set with unique derivatives containing
the surface, injective on the surface with injective differential there, carries it to a
surface. -/
theorem Surface.exists_image (S : Surface I W) {f : W → W'} {s : Set W}
    (hs : UniqueMDiffOn I s) (hS : S.carrier ⊆ s) (hf : ContMDiffOn I I' ∞ f s)
    (hinj : InjOn f S.carrier)
    (hd : ∀ x ∈ S.carrier, Injective (mfderivWithin I I' f s x)) :
    ∃ S' : Surface I' W', S'.carrier = f '' S.carrier ∧ S'.boundary = f '' S.boundary ∧
      S'.frames = Prod.map (tangentMapWithin I I' f s) (tangentMapWithin I I' f s) '' S.frames ∧
      S'.normal = tangentMapWithin I I' f s '' S.normal := by
  obtain ⟨X, _, _, _, _, _, oX, i, ν, hi, hii, hid, hν, hνp, hνn, hc, hb, hfr, hn⟩ :=
    S.exists_parametrization'
  have his : ∀ p, i p ∈ s := fun p => hS (hc.symm ▸ mem_range_self p)
  have hcomp : ContMDiff (𝓡∂ 2) I' ∞ (f ∘ i) := hf.comp_contMDiff hi his
  have hder : ∀ p w, mfderiv (𝓡∂ 2) I' (f ∘ i) p w =
      mfderivWithin I I' f s (i p) (mfderiv (𝓡∂ 2) I i p w) := fun p w => by
    have h := mfderivWithin_comp p ((hf (i p) (his p)).mdifferentiableWithinAt (by simp))
      ((hi p).mdifferentiableAt (by simp)).mdifferentiableWithinAt (s := univ)
      (fun q _ => his q) (uniqueMDiffWithinAt_univ _)
    simp only [mfderivWithin_univ] at h
    exact DFunLike.congr_fun h w
  have hνs : ∀ p, ν p ∈ Bundle.TotalSpace.proj ⁻¹' s := fun p => by
    show (ν p).proj ∈ s
    rw [hνp]
    exact his p
  refine ⟨{
    carrier := f '' S.carrier
    boundary := f '' S.boundary
    frames := Prod.map (tangentMapWithin I I' f s) (tangentMapWithin I I' f s) '' S.frames
    normal := tangentMapWithin I I' f s '' S.normal
    exists_parametrization' := ⟨X, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, oX, f ∘ i, tangentMapWithin I I' f s ∘ ν, hcomp, ?_, fun p => ?_, ?_,
      fun p => ?_, fun p w h => ?_, ?_, ?_, ?_, ?_⟩ }, rfl, rfl, rfl, rfl⟩
  · exact fun p q h => hii (hinj (hc.symm ▸ mem_range_self p) (hc.symm ▸ mem_range_self q) h)
  · intro a b h
    rw [hder, hder] at h
    exact hid p (hd (i p) (hc.symm ▸ mem_range_self p) h)
  · exact (hf.contMDiffOn_tangentMapWithin le_rfl hs).comp_contMDiff hν hνs
  · show f (ν p).proj = f (i p)
    rw [hνp]
  · apply hνn p w
    obtain ⟨y, a, hya⟩ : ∃ y a, ν p = ⟨y, a⟩ := ⟨_, _, rfl⟩
    have hy : y = i p := by
      rw [← hνp p, hya]
    subst hy
    rw [hya]
    have h2 : (tangentMapWithin I I' f s ⟨i p, a⟩ : TangentBundle I' W') =
        ⟨f (i p), mfderivWithin I I' f s (i p) (mfderiv (𝓡∂ 2) I i p w)⟩ := by
      rw [← hya, ← hder p w]
      exact h
    have h3 := hd (i p) (hc.symm ▸ mem_range_self p)
      (eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp h2).2)
    exact congrArg (fun c => (⟨i p, c⟩ : TangentBundle I W)) h3
  · rw [hc, ← range_comp]
  · rw [hb, ← image_comp]
  · rw [hfr]
    ext q
    constructor
    · rintro ⟨_, ⟨p, b, hbo, rfl⟩, rfl⟩
      refine ⟨p, b, hbo, ?_⟩
      simp only [Prod.map_apply, tangentMapWithin, hder, comp_apply]
    · rintro ⟨p, b, hbo, rfl⟩
      refine ⟨_, ⟨p, b, hbo, rfl⟩, ?_⟩
      simp only [Prod.map_apply, tangentMapWithin, hder, comp_apply]
  · rw [hn, ← range_comp]

variable {o : Manifold.Orientation I W} {o' : Manifold.Orientation I' W'}

omit [T2Space W] [T2Space W'] in
/-- **Images of balls.**  A map which is smooth near a ball, injective and orientation preserving
there, and maps it into the interior, carries the ball to a ball. -/
theorem Ball.exists_image (φ : Ball o) {f : W → W'} {V : Set W} (hV : IsOpen V)
    (hφV : φ.image ⊆ V) (hf : ContMDiffOn I I' ∞ f V) (hinj : InjOn f V)
    (hp : ∀ x ∈ V, I.IsInteriorPoint x → o.PreservesAt o' f x)
    (hint : ∀ x ∈ V, I.IsInteriorPoint x → I'.IsInteriorPoint (f x)) :
    ∃ ψ : Ball o', ψ.toFun = f ∘ φ.toFun := by
  obtain ⟨U, hU, hcU, hsm, hinjU, hpU, hintU⟩ := φ.exists_open'
  refine ⟨⟨f ∘ φ.toFun, U ∩ φ.toFun ⁻¹' V, hsm.continuousOn.isOpen_inter_preimage hU hV,
    fun p hp' => ⟨hcU hp', hφV (mem_image_of_mem _ hp')⟩,
    hf.comp (hsm.mono inter_subset_left) fun p hp' => hp'.2,
    fun a ha b hb h => hinjU ha.1 hb.1 (hinj ha.2 hb.2 h), fun p hp' => ?_,
    fun p hp' => hint _ hp'.2 (hintU p hp'.1)⟩, rfl⟩
  exact (hp _ hp'.2 (hintU p hp'.1)).comp (hpU p hp'.1)
    ((hf.contMDiffAt (hV.mem_nhds hp'.2)).mdifferentiableAt (by simp))
    ((hsm.contMDiffAt (hU.mem_nhds hp'.1)).mdifferentiableAt (by simp))

end Lasagna

end
