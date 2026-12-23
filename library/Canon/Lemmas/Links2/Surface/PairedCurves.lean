import Canon.Lemmas.Checks.SurfaceCurves.EmbeddedCircle
import Canon.Lemmas.Surface.PairedCurves.Basic
import Canon.Published2.GeometricSymplecticBasis

/-!
# Symplectic systems of curves by their velocities

A closed curve inside a surface is a smooth embedding of the circle exactly when it is smooth and
simple and its velocity vanishes nowhere, and two such curves are transverse at a common point
exactly when their velocities there are linearly independent.  So the curves of a symplectic system
are those that cross in pairs in the sense of `Surface.IsPairedCurves`.

## Main results

* `Published2.SymplecticSystem.isSmoothEmbedding_iff`: embedded closed curves by their velocities.
* `Published2.SymplecticSystem.isPairedCurves_iff`: symplectic systems by their velocities.
-/

open Function Module Set
open scoped ContDiff Manifold

namespace Published2.SymplecticSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The velocity of a smooth closed curve is the image under the differential of a tangent vector of
the circle that spans the tangent space. -/
theorem exists_circleVelocity_eq {c : C(Circle, S)} (hc : ContMDiff (𝓡 1) J ∞ c) (t : ℝ) :
    ∃ v : EuclideanSpace ℝ (Fin 1), v ≠ 0 ∧ _root_.Surface.circleVelocity J c t =
      (mfderiv (𝓡 1) J c (Circle.exp t) v : E) := by
  obtain ⟨A, B, hA, hB, h⟩ := Manifold.mfderiv_comp_circleExp (hc.mdifferentiableAt (by simp))
    (t := t)
  refine ⟨B 1, fun h0 => Manifold.mfderiv_circleExp_ne_zero t ?_, ?_⟩
  · rw [← hB]
    exact ContinuousLinearMap.ext_ring h0
  · rw [← hA]
    exact DFunLike.congr_fun h (1 : ℝ)

/-- A closed curve is smooth exactly when it is smooth as a function of the angle. -/
theorem contMDiff_iff {c : C(Circle, S)} : ContMDiff (𝓡 1) J ∞ c ↔
    ContMDiff 𝓘(ℝ, ℝ) J ∞ fun u : ℝ => c (Circle.exp u) := by
  refine ⟨fun h => h.comp contMDiff_circleExp, fun h => ?_⟩
  rw [← Manifold.circleDescent_comp_exp c]
  exact Manifold.contMDiff_circleDescent h (Circle.periodic_exp.comp c)

/-- A closed curve inside a Hausdorff manifold is a smooth embedding of the circle exactly when it
is smooth and simple and its velocity vanishes nowhere. -/
theorem isSmoothEmbedding_iff [FiniteDimensional ℝ E] [T2Space S] [IsManifold J ∞ S]
    {c : C(Circle, S)} (hc : ∀ z, J.IsInteriorPoint (c z)) :
    Manifold.IsSmoothEmbedding (𝓡 1) J ∞ c ↔
      ContMDiff 𝓘(ℝ, ℝ) J ∞ (fun u : ℝ => c (Circle.exp u)) ∧
        (∀ t, _root_.Surface.circleVelocity J c t ≠ 0) ∧ Injective c := by
  have : IsManifold (𝓡 1) ∞ Circle := .of_le (n := ω) le_top
  rw [← contMDiff_iff]
  refine ⟨fun h => ⟨h.contMDiff, fun t ht => ?_, h.isEmbedding.injective⟩, fun ⟨h, hv, hi⟩ => ?_⟩
  · obtain ⟨v, hv, h'⟩ := exists_circleVelocity_eq h.contMDiff t
    rw [h'] at ht
    exact hv ((h.isImmersion.isImmersionAt _).mfderiv_injective (by simp)
      (ht.trans (map_zero _).symm))
  · have hinj (z : Circle) : Injective (mfderiv (𝓡 1) J c z) := by
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      obtain ⟨v, -, h'⟩ := exists_circleVelocity_eq h t
      refine Manifold.injective_of_ne_zero_of_finrank_eq_one (V := EuclideanSpace ℝ (Fin 1))
        (W := E) (by simp) fun h0 => hv t (h'.trans ?_)
      exact DFunLike.congr_fun h0 v
    have hE : finrank ℝ (EuclideanSpace ℝ (Fin 1)) ≤ finrank ℝ E :=
      LinearMap.finrank_le_finrank_of_injective (f := (mfderiv (𝓡 1) J c 1).toLinearMap) (hinj 1)
    have h' : Manifold.IsImmersionOfComplement (EuclideanSpace ℝ (Fin (finrank ℝ E - 1))) (𝓡 1) J ∞
        c := fun z => Checks.isImmersionAtOfComplement_of_isInteriorPoint (by simp)
      (by simp at hE ⊢; omega) h (hc z) (hinj z)
    exact ⟨h'.isImmersion, (c.continuous.isClosedEmbedding hi).isEmbedding⟩

/-- At two points with the same image, the differentials of smooth closed curves of a surface span
its tangent space exactly when the velocities there are linearly independent. -/
theorem surjective_sumDeriv_iff (hE : finrank ℝ E = 2) {c d : C(Circle, S)}
    (hc : ContMDiff (𝓡 1) J ∞ c) (hd : ContMDiff (𝓡 1) J ∞ d) (s t : ℝ) :
    Surjective (Manifold.sumDeriv (𝓡 1) (𝓡 1) J c d (Circle.exp s) (Circle.exp t)) ↔
      LinearIndependent ℝ
        ![_root_.Surface.circleVelocity J c s, _root_.Surface.circleVelocity J d t] := by
  obtain ⟨v, hv, hcv⟩ := exists_circleVelocity_eq hc s
  obtain ⟨w, hw, hdw⟩ := exists_circleVelocity_eq hd t
  have h1 {v : EuclideanSpace ℝ (Fin 1)} (hv : v ≠ 0) (f : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] E) :
      LinearMap.range f = Submodule.span ℝ {f v} := by
    rw [LinearMap.range_eq_map, ← (finrank_eq_one_iff_of_nonzero v hv).1 (by simp),
      Submodule.map_span, image_singleton]
  have hr : LinearMap.range (Manifold.sumDeriv (𝓡 1) (𝓡 1) J c d (Circle.exp s) (Circle.exp t)) =
      Submodule.span ℝ (range
        ![_root_.Surface.circleVelocity J c s, _root_.Surface.circleVelocity J d t]) := by
    rw [Manifold.sumDeriv, LinearMap.range_coprod, h1 hv, h1 hw, Matrix.range_cons,
      Matrix.range_cons, Matrix.range_empty, union_empty, Submodule.span_union, hcv, hdw]
    rfl
  rw [← LinearMap.range_eq_top, hr]
  exact ⟨fun h => linearIndependent_of_top_le_span_of_card_eq_finrank h.ge (by simp [hE]),
    fun h => h.span_eq_top_of_card_eq_finrank (by simp [hE])⟩

/-- Inside a surface the paired curves are the symplectic systems. -/
theorem isPairedCurves_iff [T2Space S] [IsManifold J ∞ S] (hE : finrank ℝ E = 2) {g : ℕ}
    {c : Fin g ⊕ Fin g → C(Circle, S)} (hc : ∀ x z, J.IsInteriorPoint (c x z)) :
    _root_.Surface.IsPairedCurves J c ↔
      IsSymplecticSystem J (fun i => c (.inl i)) fun i => c (.inr i) := by
  have : FiniteDimensional ℝ E := .of_finrank_eq_succ hE
  constructor
  · intro h
    have he (x) : Manifold.IsSmoothEmbedding (𝓡 1) J ∞ (c x) :=
      (isSmoothEmbedding_iff (hc x)).2 ⟨h.contMDiff x, h.velocity_ne_zero x, h.injective x⟩
    have hd {x y} (hxy : Sum.elim id id x ≠ Sum.elim id id y) :
        Disjoint (range (c x)) (range (c y)) := by
      rw [disjoint_left]
      rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
      exact h.disjoint x y hxy z w hw.symm
    refine ⟨⟨fun i => he _, fun i => he _, fun i j hij => hd hij, fun i => ?_, fun i z w hzw => ?_⟩,
      fun i j hij => ⟨hd hij, hd hij⟩⟩ <;>
      obtain ⟨s, t, hst, honly, hli⟩ := h.cross i
    · refine ⟨_, ⟨⟨Circle.exp s, rfl⟩, Circle.exp t, hst.symm⟩, ?_⟩
      rintro _ ⟨⟨z, rfl⟩, w, hw⟩
      exact congrArg _ (honly z w hw.symm).1
    · obtain ⟨rfl, rfl⟩ := honly z w hzw
      exact (surjective_sumDeriv_iff hE (he _).contMDiff (he _).contMDiff s t).2 hli
  · intro h
    have he (x) : Manifold.IsSmoothEmbedding (𝓡 1) J ∞ (c x) :=
      x.rec h.isSmoothEmbedding_left h.isSmoothEmbedding_right
    have he' (x) := (isSmoothEmbedding_iff (hc x)).1 (he x)
    refine ⟨fun x => (he' x).1, fun x => (he' x).2.1, fun x => (he' x).2.2, fun i => ?_, ?_⟩
    · obtain ⟨_, ⟨⟨z, rfl⟩, w, hw⟩, hp⟩ := h.existsUnique_mem i
      obtain ⟨s, rfl⟩ := Circle.exp_surjective z
      obtain ⟨t, rfl⟩ := Circle.exp_surjective w
      refine ⟨s, t, hw.symm, fun z w' hzw => ⟨(he' _).2.2 (hp _ ⟨⟨z, rfl⟩, w', hzw.symm⟩),
        (he' _).2.2 ((hzw.symm.trans (hp _ ⟨⟨z, rfl⟩, w', hzw.symm⟩)).trans hw.symm)⟩,
        (surjective_sumDeriv_iff hE (he _).contMDiff (he _).contMDiff s t).1
          (h.transverse i _ _ hw.symm)⟩
    · have hd {x y} (hxy : Sum.elim id id x ≠ Sum.elim id id y) :
          Disjoint (range (c x)) (range (c y)) := by
        match x, y with
        | .inl i, .inl j => exact (h.disjoint_pairs hxy).1
        | .inl i, .inr j => exact h.disjoint i j hxy
        | .inr i, .inl j => exact (h.disjoint j i fun h => hxy h.symm).symm
        | .inr i, .inr j => exact (h.disjoint_pairs hxy).2
      exact fun x y hxy z w hzw => disjoint_left.1 (hd hxy) ⟨z, rfl⟩ ⟨w, hzw.symm⟩

end Published2.SymplecticSystem
