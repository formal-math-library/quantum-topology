/-
Diagrams with renamed balls and their values.
-/
import Canon.Lasagna.Theory
import Canon.Lemmas.Lasagna.KoszulSign
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# Renaming the balls of a diagram

A diagram may have its balls renamed along a bijection.  In a lasagna algebra this keeps the value
if the order of the balls is kept, and so does every diffeomorphism fixing the unit sphere, up to
the sign of the renumbering.

## Main results

* `Lasagna.Diagram.reindex`: the diagram with renamed balls.
* `Lasagna.Theory.of_evaluate_eq_of_isCarriedTo`: naturality relative to the unit sphere.
* `Lasagna.Theory.of_evaluate_reindex`: renaming in the same order.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function

noncomputable section

namespace Lasagna

universe v w

/-- The identity carries a link to itself. -/
theorem SphereLink.isMappedTo_refl (L : SphereLink) :
    L.IsMappedTo (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) L := by
  simp [OrientedFramedLink.IsMappedTo, Diffeomorph.coe_refl, tangentMap_id]

variable {ι ι' : Type} {L : ι → SphereLink} {L' : ι' → SphereLink} {T : SphereLink}

/-- A diagram with its balls renamed along a bijection. -/
def Diagram.reindex [Finite ι] [Finite ι'] (D : Diagram L T) (e : ι' ≃ ι) :
    Diagram (fun i => L (e i)) T where
  ball i := D.ball (e i)
  surface := D.surface
  disjoint' _ _ h := D.disjoint' (e.injective.ne h)
  inter_image' i := D.inter_image' (e i)
  crosses' i := D.crosses' (e i)
  image_subset' i := D.image_subset' (e i)
  carrier_subset' := D.carrier_subset'
  crosses_standard' := D.crosses_standard'
  boundary_eq' := D.boundary_eq'.trans (congrArg (_ ∪ ·)
    (e.surjective.iUnion_comp fun i => (D.ball i).sphereMap '' (L i).carrier).symm)

/-- A diagram with its balls renamed, the links given by a family equal to the renamed one. -/
theorem Diagram.exists_relabel [Finite ι] [Finite ι'] (D : Diagram L T) (e : ι' ≃ ι)
    (hL : ∀ i, L' i = L (e i)) :
    ∃ D' : Diagram L' T, (∀ i, D'.ball i = D.ball (e i)) ∧ D'.surface = D.surface := by
  obtain rfl := funext hL
  exact ⟨D.reindex e, fun _ => rfl, rfl⟩

/-- A diagram with an empty family of balls in front of its balls. -/
theorem Diagram.exists_relabel_emptySum [Finite ι] (D : Diagram L T) :
    ∃ D' : Diagram (Sum.elim (fun e : Empty => (e.elim : SphereLink)) L) T,
      D'.ball = Sum.elim (fun e : Empty => e.elim) D.ball ∧ D'.surface = D.surface := by
  obtain ⟨D', hball, hS⟩ := D.exists_relabel (Equiv.emptySum Empty ι)
    (L' := Sum.elim (fun e : Empty => e.elim) L) fun i => match i with
      | .inl e => e.elim
      | .inr _ => rfl
  refine ⟨D', funext fun i => ?_, hS⟩
  rcases i with e | j
  · exact e.elim
  · exact hball (.inr j)

namespace Theory

variable {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N) [Fintype ι] [Fintype ι']
  [LinearOrder ι] [LinearOrder ι']

/-- A diffeomorphism which fixes the unit sphere and carries one diagram to another keeps the
value, up to the sign of the renumbering. -/
theorem of_evaluate_eq_of_isCarriedTo (D : Diagram L T) (D' : Diagram L' T)
    {f : EuclideanSpace ℝ (Fin 4) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4)} {e : ι ≃ ι'}
    {g : ι → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hG : IsCarriedTo f e g D.ball L D.surface D'.ball L' D'.surface)
    (hf : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) f)
    (hball : f '' closedBall 0 1 = closedBall 0 1)
    (hfix : ∀ p ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, f p = p)
    {d : ι → ℤ × ℤ} {d' : ι' → ℤ × ℤ} {v : ∀ i, A.space (L i) (d i)}
    {v' : ∀ i, A.space (L' i) (d' i)}
    (hv : ∀ i, DirectSum.of (fun p => A.space (L' (e i)) p) (d' (e i)) (v' (e i)) =
      DirectSum.of (fun p => A.space (L' (e i)) p) (d i)
        (A.transport (g i) (hG.2.2.2.2.2.1 i) (L i) (L' (e i)) (hG.2.2.2.2.2.2 i) (d i) (v i))) :
    DirectSum.of (fun p => A.space T p) (D'.surface.degree N d') (A.evaluate D' d' v') =
      (koszulSign e d : ℤ) •
        DirectSum.of (fun p => A.space T p) (D.surface.degree N d) (A.evaluate D d v) :=
  (A.evaluate_natural' D D' f e g (Diffeomorph.refl _ _ ∞) hG hf hball (fun p => hfix p p.2)
    (Manifold.Orientation.preserves_diffeomorph_refl _) T.isMappedTo_refl d d' v v' hv).trans
    (by rw [A.transport_refl'])

/-- The value of a diagram depends on the balls only through their values on the closed unit
ball. -/
theorem of_evaluate_eq_of_eqOn (D D' : Diagram L T)
    (hb : ∀ i, EqOn (D'.ball i).toFun (D.ball i).toFun (closedBall 0 1))
    (hc : D.surface.carrier = D'.surface.carrier) (hfr : D.surface.frames = D'.surface.frames)
    (hn : D.surface.normal = D'.surface.normal) (d : ι → ℤ × ℤ)
    (v : ∀ i, A.space (L i) (d i)) :
    DirectSum.of (fun p => A.space T p) (D'.surface.degree N d) (A.evaluate D' d v) =
      DirectSum.of (fun p => A.space T p) (D.surface.degree N d) (A.evaluate D d v) := by
  refine (A.of_evaluate_eq_of_isCarriedTo D D' (f := Diffeomorph.refl _ _ ∞) (e := Equiv.refl _)
    (g := fun _ => Diffeomorph.refl _ _ ∞)
    ⟨?_, ?_, ?_, fun i => ?_, fun i p => (hb i (sphere_subset_closedBall p.2)).symm,
      fun _ => Manifold.Orientation.preserves_diffeomorph_refl _, fun i => (L i).isMappedTo_refl⟩
    (Manifold.Orientation.preserves_diffeomorph_refl _) (by simp [Diffeomorph.coe_refl])
    (fun p _ => rfl) fun i => congrArg _ (A.transport_refl' _ _ _ _ _).symm).trans
    (by rw [koszulSign_refl, Units.val_one, one_smul]; rfl)
  · simpa [Diffeomorph.coe_refl] using hc
  · simpa [tangentMap_id, Prod.map, Diffeomorph.coe_refl] using hfr
  · simpa [tangentMap_id, Diffeomorph.coe_refl] using hn
  · simp only [Diffeomorph.coe_refl, image_id]
    exact ((hb i).image_eq).symm

/-- Renaming the balls keeps the value up to the sign of the renumbering. -/
theorem of_evaluate_eq_reindex (D : Diagram L T) (e : ι' ≃ ι) (d : ι → ℤ × ℤ)
    (v : ∀ i, A.space (L i) (d i)) :
    DirectSum.of (fun p => A.space T p) (D.surface.degree N d) (A.evaluate D d v) =
      (koszulSign e (fun i => d (e i)) : ℤ) • DirectSum.of (fun p => A.space T p)
        ((D.reindex e).surface.degree N fun i => d (e i))
        (A.evaluate (D.reindex e) (fun i => d (e i)) fun i => v (e i)) :=
  A.of_evaluate_eq_of_isCarriedTo (D.reindex e) D (f := Diffeomorph.refl _ _ ∞) (e := e)
    (g := fun _ => Diffeomorph.refl _ _ ∞)
    ⟨by simp [Diagram.reindex, Diffeomorph.coe_refl],
      by simp [Diagram.reindex, tangentMap_id, Prod.map, Diffeomorph.coe_refl],
      by simp [Diagram.reindex, tangentMap_id, Diffeomorph.coe_refl],
      fun i => by simp [Diagram.reindex, Diffeomorph.coe_refl], fun i p => rfl,
      fun _ => Manifold.Orientation.preserves_diffeomorph_refl _,
      fun i => (L (e i)).isMappedTo_refl⟩
    (Manifold.Orientation.preserves_diffeomorph_refl _) (by simp [Diffeomorph.coe_refl])
    (fun p _ => rfl) fun i => congrArg _ (A.transport_refl' _ _ _ _ _).symm

/-- Renaming the balls in the same order keeps the value. -/
theorem of_evaluate_reindex (D : Diagram L T) (e : ι' ≃ ι) (he : StrictMono e) (d : ι → ℤ × ℤ)
    (v : ∀ i, A.space (L i) (d i)) :
    DirectSum.of (fun p => A.space T p) ((D.reindex e).surface.degree N fun i => d (e i))
        (A.evaluate (D.reindex e) (fun i => d (e i)) fun i => v (e i)) =
      DirectSum.of (fun p => A.space T p) (D.surface.degree N d) (A.evaluate D d v) := by
  rw [A.of_evaluate_eq_reindex D e, koszulSign_of_strictMono he, Units.val_one, one_smul]

end Theory

end Lasagna

end
