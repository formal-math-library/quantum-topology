/-
The map of a lasagna diagram in an arbitrary 4-ball, given by a lasagna algebra for `S³`.
-/
import Canon.Lemmas.Lasagna.EverySphere.Proofs.Carried
import Canon.Lemmas.Lasagna.EverySphere.Proofs.Reading
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.Marking

/-!
# The map of a lasagna diagram in any 4-ball

A link in a 3-sphere is identified with a link in `S³` by some diffeomorphism.  A lasagna algebra
for links in `S³` then gives every lasagna diagram in a 4-ball a map: that of any of its readings.

## Main results

* `Lasagna.exists_standard`: links in 3-spheres are links in `S³`.
* `Lasagna.Theory.exists_value`: the map of a diagram.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set Function FurtherTheorems.LinksInSpheres

noncomputable section

namespace Lasagna

universe v w

/-- The sphere `S³`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- A link in a 3-sphere corresponds to a link in `S³` under some diffeomorphism that keeps
orientation. -/
theorem exists_standard (X : LinkInSphere) :
    ∃ (g : X.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (K : SphereLink),
      X.sphere.orientation.Preserves (Manifold.sphereOrientation 3) g ∧ X.link.IsMappedTo g K := by
  obtain ⟨e, he⟩ := exists_preserves X.isSphere'
  obtain ⟨K, hK⟩ := X.link.exists_isMappedTo e.symm
  exact ⟨e.symm, K, he.diffeomorph_symm, hK⟩

/-- The parametrisation of the boundary of a ball is injective. -/
theorem Ball.injective_sphereMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] [IsManifold I ∞ W] {o : Manifold.Orientation I W} (b : Ball o) :
    Injective b.sphereMap := fun p q h =>
  let ⟨_, _, hU, _, hinj, _⟩ := b.exists_open'
  Subtype.ext (hinj (hU (sphere_subset_closedBall p.2)) (hU (sphere_subset_closedBall q.2)) h)

namespace BallDiagram

variable {ι : Type} {B : FourBall} {X : ι → LinkInSphere} {Y : LinkInSphere}

/-- The identity carries a diagram to itself. -/
theorem isCarriedTo_refl [Finite ι] (D : BallDiagram B X Y) :
    D.IsCarriedTo (Diffeomorph.refl (𝓡∂ 4) B.carrier ∞) (Equiv.refl ι)
      (fun i => Diffeomorph.refl (𝓡 3) (X i).sphere.carrier ∞)
      (Diffeomorph.refl (𝓡 3) Y.sphere.carrier ∞) D := by
  simp [IsCarriedTo, Diffeomorph.coe_refl, tangentMap_id, Prod.map]

/-- Readings of two diagrams with the same boundary spheres, in the same coordinate and with the
same parametrisations of the balls, have the same links. -/
theorem IsReading.eq_of_eqOn [Finite ι] {D D' : BallDiagram B X Y}
    {j : B.carrier → EuclideanSpace ℝ (Fin 4)}
    {k k' : ∀ i, (X i).sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    {k₀ k₀' : Y.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {L L' : ι → SphereLink} {T T' : SphereLink}
    {D₀ : Diagram L T} {D₀' : Diagram L' T'} (h : D.IsReading j k k₀ D₀)
    (h' : D'.IsReading j k' k₀' D₀') (ho : D.outer = D'.outer) (hi : D.inner = D'.inner)
    (hb : ∀ i, EqOn (D₀.ball i).toFun (D₀'.ball i).toFun (closedBall 0 1)) :
    k = k' ∧ k₀ = k₀' ∧ L = L' ∧ T = T' := by
  obtain rfl : k = k' := funext fun i => Diffeomorph.ext fun x =>
    (D₀'.ball i).injective_sphereMap <| by
      rw [← (h'.inner i).2.2, ← hi, (h.inner i).2.2]
      exact (hb i (sphere_subset_closedBall (k i x).2)).symm
  obtain rfl : k₀ = k₀' := Diffeomorph.ext fun x => Subtype.ext <| by
    rw [← h.outer.2.2, ← h'.outer.2.2, ho]
  exact ⟨rfl, rfl, funext fun i => (h.inner i).2.1.unique (h'.inner i).2.1,
    h.outer.2.1.unique h'.outer.2.1⟩

/-- A diagram and its readings have the same bidegree. -/
theorem IsReading.degree_eq [Fintype ι] {D : BallDiagram B X Y}
    {j : B.carrier → EuclideanSpace ℝ (Fin 4)} {k : ∀ i, (X i).sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    {k₀ : Y.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {L : ι → SphereLink} {T : SphereLink}
    {D₀ : Diagram L T} (h : D.IsReading j k k₀ D₀) (N : ℕ) (d : ι → ℤ × ℤ) :
    D₀.surface.degree N d = D.surface.degree N d := by
  have := h.isUnitBall.1
  have e : D.surface.carrier ≃ₜ D₀.surface.carrier :=
    ((h.isUnitBall.contMDiff.continuous.isClosedEmbedding
      h.isUnitBall.injective).isEmbedding.homeomorphImage D.surface.carrier).trans
      (Homeomorph.setCongr h.surface.1)
  simp only [Surface.degree, AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph e]

end BallDiagram

/-- A diffeomorphism of the 3-sphere of a link with `S³`. -/
def toStandard (X : LinkInSphere) : X.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 :=
  (exists_standard X).choose

/-- The link of `S³` that corresponds to a link in a 3-sphere. -/
def standardLink (X : LinkInSphere) : SphereLink :=
  (exists_standard X).choose_spec.choose

theorem preserves_toStandard (X : LinkInSphere) :
    X.sphere.orientation.Preserves (Manifold.sphereOrientation 3) (toStandard X) :=
  (exists_standard X).choose_spec.choose_spec.1

theorem isMappedTo_toStandard (X : LinkInSphere) :
    X.link.IsMappedTo (toStandard X) (standardLink X) :=
  (exists_standard X).choose_spec.choose_spec.2

namespace Theory

variable {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N) {X Y : LinkInSphere}
  {K : SphereLink}

/-- The module of a link in a 3-sphere, in the coordinates of a diffeomorphism with `S³`. -/
def coordinate (g : X.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
    (hg : X.sphere.orientation.Preserves (Manifold.sphereOrientation 3) g)
    (hK : X.link.IsMappedTo g K) (p : ℤ × ℤ) : A.space (standardLink X) p ≃ₗ[R] A.space K p :=
  A.transport ((toStandard X).symm.trans g)
    ((preserves_toStandard X).diffeomorph_symm.diffeomorph_trans hg) _ _
    ((isMappedTo_toStandard X).symm.diffeomorph_trans hK) p

/-- Changing the coordinates of a link. -/
theorem transport_coordinate {K' : SphereLink} {g g' : X.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    {l : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {hg hK hg' hK' hl hlK} (h : ∀ x, l (g x) = g' x) (p : ℤ × ℤ)
    (x : A.space (standardLink X) p) :
    A.transport l hl K K' hlK p (A.coordinate g hg hK p x) = A.coordinate g' hg' hK' p x := by
  obtain rfl : g' = g.trans l := Diffeomorph.ext fun x => (h x).symm
  exact (A.transport_trans' _ _ _ _ _ _ _ _ _ _ _ _ _).symm

/-- **The map of a diagram.**  It is that of every reading of the diagram. -/
theorem exists_value {ι : Type} [Fintype ι] [LinearOrder ι] {B : FourBall} {X : ι → LinkInSphere}
    (D : BallDiagram B X Y) (d : ι → ℤ × ℤ) :
    ∃ m : MultilinearMap R (fun i => A.space (standardLink (X i)) (d i))
        (A.space (standardLink Y) (D.surface.degree N d)),
      ∀ {j : B.carrier → EuclideanSpace ℝ (Fin 4)}
        {g : ∀ i, (X i).sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
        {g₀ : Y.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {L : ι → SphereLink} {T : SphereLink}
        (D₀ : Diagram L T) (h : D.IsReading j g g₀ D₀)
        (v : ∀ i, A.space (standardLink (X i)) (d i)),
        DirectSum.of (fun p => A.space T p) (D.surface.degree N d)
            (A.coordinate g₀ h.outer.1 h.outer.2.1 _ (m v)) =
          DirectSum.of (fun p => A.space T p) (D₀.surface.degree N d)
            (A.evaluate D₀ d fun i =>
              A.coordinate (g i) (h.inner i).1 (h.inner i).2.1 (d i) (v i)) := by
  obtain ⟨j, hj⟩ := B.exists_isUnitBall'
  obtain ⟨b, hb⟩ := D.exists_ball
  obtain ⟨g, g₀, L, T, D₀, h, -⟩ := D.exists_isReading hj hb
  obtain ⟨m, hm⟩ : ∃ m : MultilinearMap R (fun i => A.space (standardLink (X i)) (d i))
      (A.space (standardLink Y) (D.surface.degree N d)), ∀ v,
      DirectSum.of (fun p => A.space (standardLink Y) p) _ (m v) =
        DirectSum.of (fun p => A.space (standardLink Y) p) (D₀.surface.degree N d)
          ((A.coordinate g₀ h.outer.1 h.outer.2.1 _).symm (A.evaluate D₀ d fun i =>
            A.coordinate (g i) (h.inner i).1 (h.inner i).2.1 (d i) (v i))) := by
    rw [← h.degree_eq N d]
    exact ⟨(A.coordinate g₀ h.outer.1 h.outer.2.1 _).symm.toLinearMap.compMultilinearMap
      ((A.evaluate D₀ d).compLinearMap fun i =>
        (A.coordinate (g i) (h.inner i).1 (h.inner i).2.1 (d i)).toLinearMap), fun _ => rfl⟩
  refine ⟨m, fun {j' g' g₀' L' T'} D₀' h' v => ?_⟩
  have hl : ∀ i, (L i).IsMappedTo ((g i).symm.trans (g' i)) (L' i) := fun i =>
    (h.inner i).2.1.symm.diffeomorph_trans (h'.inner i).2.1
  have hl₀ : T.IsMappedTo (g₀.symm.trans g₀') T' := h.outer.2.1.symm.diffeomorph_trans h'.outer.2.1
  refine Eq.trans ?_ (h.of_evaluate_eq A h' D.isCarriedTo_refl
    (Manifold.Orientation.preserves_diffeomorph_refl _)
    (fun i => Manifold.Orientation.preserves_diffeomorph_refl _)
    (fun i => (X i).link.isMappedTo_refl)
    (l := fun i => (g i).symm.trans (g' i)) (fun i x => congrArg (g' i) ((g i).symm_apply_apply x))
    (hlo := fun i => (h.inner i).1.diffeomorph_symm.diffeomorph_trans (h'.inner i).1) (hlL := hl)
    (l₀ := g₀.symm.trans g₀') (fun x => congrArg g₀' (g₀.symm_apply_apply x))
    (hlo₀ := h.outer.1.diffeomorph_symm.diffeomorph_trans h'.outer.1) (hlT := hl₀) (d := d)
    (v := fun i => A.coordinate (g i) (h.inner i).1 (h.inner i).2.1 (d i) (v i)) fun i => ?_).symm
  · rw [koszulSign_refl, Units.val_one, one_smul]
    refine (of_apply_eq_of_eq (fun p => A.coordinate g₀' h'.outer.1 h'.outer.2.1 p) (hm v)).trans ?_
    rw [← A.transport_coordinate (g := g₀) (l := g₀.symm.trans g₀') (hg := h.outer.1)
      (hK := h.outer.2.1) (hl := h.outer.1.diffeomorph_symm.diffeomorph_trans h'.outer.1)
      (hlK := hl₀) (fun x => by simp), LinearEquiv.apply_symm_apply]
  · exact congrArg _ (A.transport_coordinate (g := g i) (g' := g' i)
      (l := (g i).symm.trans (g' i)) (fun x => by simp) (d i) (v i)).symm

end Theory

end Lasagna

end
