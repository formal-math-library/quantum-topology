/-
One-ball diagrams moved by diffeomorphisms of the unit ball, with renamed ball.
-/
import Canon.Lasagna.Theory
import Canon.Lemmas.Lasagna.DiagramReindex
import Canon.Lemmas.Lasagna.KoszulSign
import Canon.Lemmas.Lasagna.Transport.Pushforward
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Moved one-ball diagrams

A diffeomorphism of the unit ball that fixes the unit sphere with its differential carries a
diagram with one ball to a diagram, whose ball may be indexed by any type with one element; a
lasagna algebra gives the two diagrams the same values.

## Main results

* `Lasagna.Diagram.exists_moved`: the moved diagram.
* `Lasagna.Theory.of_evaluate_eq_of_moved`: its values.
-/

open scoped Manifold ContDiff DirectSum
open Metric Module Set

noncomputable section

namespace Lasagna

universe v w

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {ι : Type} [Finite ι] {L : ι → SphereLink} {K T : SphereLink}

/-- **The moved diagram.** -/
theorem Diagram.exists_moved (D : Diagram (fun _ : Unit => K) T)
    (f : EuclideanSpace ℝ (Fin 4) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4))
    (hf : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) f)
    (hcb : f '' closedBall 0 1 = closedBall 0 1) (hob : f '' Metric.ball 0 1 = Metric.ball 0 1)
    (hsph : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      f p = p ∧ fderiv ℝ f p = ContinuousLinearMap.id ℝ _)
    (e : Unit ≃ ι) (hL : ∀ i, L i = K) :
    ∃ D' : Diagram L T, D'.surface = D.surface.push f ∧
      ∀ i, D'.ball i = (D.ball ()).push f hf := by
  have hsub : Subsingleton ι := e.symm.subsingleton
  have hf1 : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, f (Ball.standard.toFun p) =
      Ball.standard.toFun p := fun p => (hsph p).1
  refine ⟨{
    ball := fun _ => (D.ball ()).push f hf
    surface := D.surface.push f
    disjoint' := fun i j h => absurd (Subsingleton.elim i j) h
    inter_image' := fun i => ?_
    crosses' := fun i => by rw [hL i]; exact (D.crosses' ()).push f hf
    image_subset' := fun _ => by
      rw [Ball.image_push, ← hob]
      exact image_mono (D.image_subset' ())
    carrier_subset' := by
      rw [← hcb]
      exact image_mono D.carrier_subset'
    crosses_standard' := ⟨?_, fun v hv => ?_, ?_⟩
    boundary_eq' := ?_ }, rfl, fun _ => rfl⟩
  · change f '' D.surface.carrier ∩ _ = (f ∘ (D.ball ()).sphereMap) '' _
    rw [Ball.image_push, ← image_inter (f := ⇑f) f.injective, D.inter_image', image_comp, hL i]
  · have h := congrArg (f '' ·) D.crosses_standard'.1
    simp only [image_inter (f := ⇑f) f.injective, ← range_comp, ← image_comp] at h
    have e : (f ∘ Ball.standard.sphereMap) = Ball.standard.sphereMap := funext hf1
    rwa [e] at h
  · obtain ⟨a, ha, hfr⟩ := D.crosses_standard'.2.1 v hv
    refine ⟨a, ha, ⟨_, hfr, ?_⟩⟩
    have key : ∀ w : EuclideanSpace ℝ (Fin 4), tangentMap (𝓡 4) (𝓡 4) f
        ⟨(v.proj : EuclideanSpace ℝ (Fin 4)), w⟩ = ⟨(v.proj : EuclideanSpace ℝ (Fin 4)), w⟩ :=
      fun w => Bundle.TotalSpace.ext (hsph v.proj).1 (heq_of_eq (by
        show mfderiv (𝓡 4) (𝓡 4) f v.proj w = w
        rw [mfderiv_eq_fderiv, (hsph v.proj).2]
        rfl))
    exact Prod.ext (key _) (key _)
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨_, D.crosses_standard'.2.2 (mem_image_of_mem _ hv), ?_⟩
    exact Bundle.TotalSpace.ext (hsph v.proj).1 (heq_of_eq (by
      show mfderiv (𝓡 4) (𝓡 4) f v.proj _ = _
      rw [mfderiv_eq_fderiv, (hsph v.proj).2]
      rfl))
  · change f '' D.surface.boundary = _
    rw [D.boundary_eq', image_union, image_iUnion, ← image_comp,
      show f ∘ Ball.standard.sphereMap = Ball.standard.sphereMap from funext hf1]
    refine congrArg₂ (· ∪ ·) rfl ?_
    ext x
    simp only [mem_iUnion, ← image_comp, hL]
    exact ⟨fun ⟨_, h⟩ => ⟨e (), h⟩, fun ⟨_, h⟩ => ⟨(), h⟩⟩

/-- **The values of the moved diagram.** -/
theorem Theory.of_evaluate_eq_of_moved {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N)
    {ι : Type} [Fintype ι] [LinearOrder ι] {L : ι → SphereLink} (e : Unit ≃ ι)
    (hL : ∀ i, L i = K) (D : Diagram (fun _ : Unit => K) T) (D' : Diagram L T)
    (f : EuclideanSpace ℝ (Fin 4) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4))
    (hf : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) f)
    (hcb : f '' closedBall 0 1 = closedBall 0 1)
    (hsph : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, f p = p)
    (hS : D'.surface = D.surface.push f) (hb : ∀ i, D'.ball i = (D.ball ()).push f hf)
    (q : ℤ × ℤ) (x : A.space K q) (d : ι → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i))
    (hd : ∀ i, d i = q) (hv : ∀ i, HEq (v i) x) :
    DirectSum.of (fun p => A.space T p) (D'.surface.degree N d) (A.evaluate D' d v) =
      DirectSum.of (fun p => A.space T p) (D.surface.degree N fun _ => q)
        (A.evaluate D (fun _ => q) fun _ => x) := by
  obtain rfl : L = fun _ => K := funext hL
  obtain rfl : d = fun _ => q := funext hd
  have key := A.evaluate_natural' D D' f e
    (fun _ => Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)
    (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)
    ⟨by rw [hS]; rfl, by rw [hS]; rfl, by rw [hS]; rfl, fun u => by rw [hb, Ball.image_push],
      fun u p => by rw [hb]; rfl, fun _ => Manifold.Orientation.Preserves.id _,
      fun _ => K.isMappedTo_refl⟩
    hf hcb hsph (Manifold.Orientation.Preserves.id _) T.isMappedTo_refl
    (fun _ => q) (fun _ => q) (fun _ => x) v
    fun u => by rw [A.transport_refl', eq_of_heq (hv (e u))]
  erw [A.transport_refl'] at key
  rwa [koszulSign_of_subsingleton, Units.val_one, one_smul] at key

end Lasagna

end
