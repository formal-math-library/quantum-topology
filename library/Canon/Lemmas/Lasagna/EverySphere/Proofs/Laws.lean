/-
The laws of the maps of lasagna diagrams in arbitrary 4-balls.
-/
import Canon.Lemmas.Lasagna.EverySphere.Proofs.Value

/-!
# Laws of the maps of lasagna diagrams in any 4-ball

A lasagna algebra for links in `S³` gives a module to every link in an oriented 3-sphere and a map
to every lasagna diagram in an oriented 4-ball.  The maps commute with diffeomorphisms of diagrams.

## Main results

* `Lasagna.Theory.of_value_eq_of_isCarriedTo`: diffeomorphic diagrams.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set Function FurtherTheorems.LinksInSpheres

noncomputable section

namespace Lasagna

universe v w

/-- The sphere `S³`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- Homogeneous elements are equal if their images under isomorphisms of all degrees are. -/
theorem of_eq_of_apply_eq {R : Type*} [Semiring R] {ι : Type*} [DecidableEq ι] {V W : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, AddCommMonoid (W i)] [∀ i, Module R (V i)]
    [∀ i, Module R (W i)] (f : ∀ i, V i ≃ₗ[R] W i) {i j : ι} {x : V i} {y : V j}
    (h : DirectSum.of W i (f i x) = DirectSum.of W j (f j y)) :
    DirectSum.of V i x = DirectSum.of V j y := by
  simpa using of_apply_eq_of_eq (fun i => (f i).symm) h

namespace Theory

variable {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N) {X Y Z : LinkInSphere}

/-- The isomorphism of a diffeomorphism of 3-spheres. -/
def sphereTransport (g : X.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y.sphere.carrier)
    (hg : X.sphere.orientation.Preserves Y.sphere.orientation g) (hX : X.link.IsMappedTo g Y.link)
    (p : ℤ × ℤ) : A.space (standardLink X) p ≃ₗ[R] A.space (standardLink Y) p :=
  A.coordinate (g.trans (toStandard Y)) (hg.diffeomorph_trans (preserves_toStandard Y))
    (hX.diffeomorph_trans (isMappedTo_toStandard Y)) p

/-- Transport in coordinates. -/
theorem coordinate_sphereTransport {K : SphereLink}
    {f : X.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y.sphere.carrier}
    {g : X.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {g' : Y.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    {hf hX hg hK hg' hK'} (h : ∀ x, g' (f x) = g x) (p : ℤ × ℤ) (x : A.space (standardLink X) p) :
    A.coordinate (K := K) g' hg' hK' p (A.sphereTransport f hf hX p x) =
      A.coordinate g hg hK p x :=
  A.transport_coordinate (fun x => by simp [h]) p x

theorem sphereTransport_refl {h hX} (p : ℤ × ℤ) (x : A.space (standardLink X) p) :
    A.sphereTransport (Diffeomorph.refl (𝓡 3) X.sphere.carrier ∞) h hX p x = x := by
  have key : ∀ (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) hg hK, (∀ y, g y = y) →
      A.transport g hg (standardLink X) (standardLink X) hK p x = x := fun g hg hK h => by
    obtain rfl : g = Diffeomorph.refl (𝓡 3) S3 ∞ := Diffeomorph.ext h
    exact A.transport_refl' _ _ _ _ _
  exact key _ _ _ fun y => (toStandard X).apply_symm_apply y

theorem sphereTransport_trans {f : X.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y.sphere.carrier}
    {g : Y.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Z.sphere.carrier} {hf hX hg hY hfg hXZ} (p : ℤ × ℤ)
    (x : A.space (standardLink X) p) :
    A.sphereTransport (f.trans g) hfg hXZ p x =
      A.sphereTransport g hg hY p (A.sphereTransport f hf hX p x) :=
  (A.coordinate_sphereTransport (fun _ => rfl) p x).symm

section Value

variable {ι ι' : Type} [Fintype ι] [LinearOrder ι] [Fintype ι'] [LinearOrder ι'] {B B' : FourBall}
  {X : ι → LinkInSphere} {X' : ι' → LinkInSphere} {Y Y' : LinkInSphere}

/-- The map of a diagram. -/
def value (D : BallDiagram B X Y) (d : ι → ℤ × ℤ) :
    MultilinearMap R (fun i => A.space (standardLink (X i)) (d i))
      (A.space (standardLink Y) (D.surface.degree N d)) :=
  (A.exists_value D d).choose

/-- The map of a diagram is that of its readings. -/
theorem of_coordinate_value {D : BallDiagram B X Y} {j : B.carrier → EuclideanSpace ℝ (Fin 4)}
    {g : ∀ i, (X i).sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {g₀ : Y.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    {L : ι → SphereLink} {T : SphereLink} {D₀ : Diagram L T} (h : D.IsReading j g g₀ D₀)
    (d : ι → ℤ × ℤ) (v : ∀ i, A.space (standardLink (X i)) (d i)) :
    DirectSum.of (fun p => A.space T p) (D.surface.degree N d)
        (A.coordinate g₀ h.outer.1 h.outer.2.1 _ (A.value D d v)) =
      DirectSum.of (fun p => A.space T p) (D₀.surface.degree N d)
        (A.evaluate D₀ d fun i => A.coordinate (g i) (h.inner i).1 (h.inner i).2.1 (d i) (v i)) :=
  (A.exists_value D d).choose_spec D₀ h v

/-- **Diffeomorphic diagrams.**  The maps of diagrams commute with diffeomorphisms of the diagrams,
up to the sign of renumbering. -/
theorem of_value_eq_of_isCarriedTo (D : BallDiagram B X Y) (D' : BallDiagram B' X' Y')
    (f : B.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ B'.carrier) (e : ι ≃ ι')
    (g : ∀ i, (X i).sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (X' (e i)).sphere.carrier)
    (g₀ : Y.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y'.sphere.carrier)
    (h : D.IsCarriedTo f e (fun i => g i) g₀ D') (hf : B.orientation.Preserves B'.orientation f)
    (hg : ∀ i, (X i).sphere.orientation.Preserves (X' (e i)).sphere.orientation (g i))
    (hX : ∀ i, (X i).link.IsMappedTo (g i) (X' (e i)).link)
    (hg₀ : Y.sphere.orientation.Preserves Y'.sphere.orientation g₀)
    (hY : Y.link.IsMappedTo g₀ Y'.link) (d : ι → ℤ × ℤ) (d' : ι' → ℤ × ℤ)
    (v : ∀ i, A.space (standardLink (X i)) (d i)) (v' : ∀ i, A.space (standardLink (X' i)) (d' i))
    (hv : ∀ i, DirectSum.of (fun p => A.space (standardLink (X' (e i))) p) (d' (e i)) (v' (e i)) =
      DirectSum.of (fun p => A.space (standardLink (X' (e i))) p) (d i)
        (A.sphereTransport (g i) (hg i) (hX i) (d i) (v i))) :
    DirectSum.of (fun p => A.space (standardLink Y') p) (D'.surface.degree N d')
        (A.value D' d' v') =
      (koszulSign e d : ℤ) • DirectSum.of (fun p => A.space (standardLink Y') p)
        (D.surface.degree N d) (A.sphereTransport g₀ hg₀ hY _ (A.value D d v)) := by
  obtain ⟨j, hj⟩ := B.exists_isUnitBall'
  obtain ⟨b, hb⟩ := D.exists_ball
  obtain ⟨k, k₀, L, T, D₀, hD, -⟩ := D.exists_isReading hj hb
  obtain ⟨j', hj'⟩ := B'.exists_isUnitBall'
  obtain ⟨b', hb'⟩ := D'.exists_ball
  obtain ⟨k', k₀', L', T', D₀', hD', -⟩ := D'.exists_isReading hj' hb'
  have hl : ∀ i, (L i).IsMappedTo ((k i).symm.trans ((g i).trans (k' (e i)))) (L' (e i)) :=
    fun i => (hD.inner i).2.1.symm.diffeomorph_trans
      ((hX i).diffeomorph_trans (hD'.inner (e i)).2.1)
  have hl₀ : T.IsMappedTo (k₀.symm.trans (g₀.trans k₀')) T' :=
    hD.outer.2.1.symm.diffeomorph_trans (hY.diffeomorph_trans hD'.outer.2.1)
  rw [← map_zsmul]
  refine of_eq_of_apply_eq (fun p => A.coordinate k₀' hD'.outer.1 hD'.outer.2.1 p) ?_
  have hlo₀ := hD.outer.1.diffeomorph_symm.diffeomorph_trans (hg₀.diffeomorph_trans hD'.outer.1)
  rw [map_zsmul, map_zsmul, A.of_coordinate_value hD', A.coordinate_sphereTransport
    (g := g₀.trans k₀') (hg := hg₀.diffeomorph_trans hD'.outer.1)
    (hK := hY.diffeomorph_trans hD'.outer.2.1) (fun _ => rfl),
    ← A.transport_coordinate (g := k₀) (l := k₀.symm.trans (g₀.trans k₀')) (hg := hD.outer.1)
      (hK := hD.outer.2.1) (hl := hlo₀) (hlK := hl₀) (fun x => by simp),
    of_apply_eq_of_eq (fun p => A.transport (k₀.symm.trans (g₀.trans k₀')) hlo₀ T T' hl₀ p)
      (A.of_coordinate_value hD d v)]
  refine hD.of_evaluate_eq A hD' h hf hg hX
    (l := fun i => (k i).symm.trans ((g i).trans (k' (e i))))
    (fun i x => by simp) (fun x => by simp) (hlo := fun i =>
      (hD.inner i).1.diffeomorph_symm.diffeomorph_trans
        ((hg i).diffeomorph_trans (hD'.inner (e i)).1)) (hlL := hl) fun i => ?_
  refine (of_apply_eq_of_eq (fun p => A.coordinate (k' (e i)) (hD'.inner (e i)).1
    (hD'.inner (e i)).2.1 p) (hv i)).trans (congrArg _ ?_)
  rw [A.transport_coordinate (g' := (g i).trans (k' (e i)))
    (hg' := (hg i).diffeomorph_trans (hD'.inner (e i)).1)
    (hK' := (hX i).diffeomorph_trans (hD'.inner (e i)).2.1) (fun x => by simp)]
  exact A.coordinate_sphereTransport (fun _ => rfl) (d i) (v i)

end Value

end Theory

end Lasagna

end
