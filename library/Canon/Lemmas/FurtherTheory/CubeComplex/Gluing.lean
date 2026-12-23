/-
Cube complexes as quotients of disjoint unions of cubes.
-/
import Canon.Lemmas.Topology.CubeComplex.Combinatorial
import Mathlib.Topology.Homeomorph.Defs

/-!
# A cube complex is glued from its cubes by the isometric identifications of their faces

The points of the disjoint union of the cubes that have one image in the complex are exactly
those that a chain of face identifications joins, and the complex is the quotient space.
-/

universe u

namespace FurtherTheory.CubeComplexes

open CubeComplex

variable {X : Type u} [TopologicalSpace X] (K : CubeComplex X)

/-- The disjoint union of the cubes of a complex. -/
abbrev Total : Type u :=
  Σ p : Σ n, K.cell n, Cube p.1

/-- The image in the complex of a point of the disjoint union of its cubes. -/
def totalMap (p : Total K) : X :=
  K.map p.1.2 p.2

/-- A point of a face of a cube is identified with the point of the cube of one dimension less
to which the isometry that glues the face carries it. -/
def FaceStep (p q : Total K) : Prop :=
  ∃ (n : ℕ) (e : K.cell (n + 1)) (i : Fin (n + 1)) (b : Bool) (e' : K.cell n)
    (σ : CubeIsometry n) (x : Cube n),
    (∀ y, K.map e (faceInclusion i b y) = K.map e' (σ.apply y)) ∧
      p = ⟨⟨n + 1, e⟩, faceInclusion i b x⟩ ∧ q = ⟨⟨n, e'⟩, σ.apply x⟩

/-- Identified points have one image. -/
theorem totalMap_eq_of_faceStep {p q : Total K} (h : FaceStep K p q) :
    totalMap K p = totalMap K q := by
  obtain ⟨n, e, i, b, e', σ, x, hσ, rfl, rfl⟩ := h
  exact hσ x

/-- Face identifications lead from every point of a cube to an interior point of a cube. -/
theorem exists_eqvGen_isInterior : ∀ {n : ℕ} (e : K.cell n) (x : Cube n),
    ∃ (m : ℕ) (f : K.cell m) (y : Cube m),
      IsInterior y ∧ Relation.EqvGen (FaceStep K) ⟨⟨n, e⟩, x⟩ ⟨⟨m, f⟩, y⟩ := by
  intro n
  induction n with
  | zero => exact fun e x => ⟨0, e, x, fun i => i.elim0, Relation.EqvGen.refl _⟩
  | succ n ih =>
    intro e x
    by_cases hx : IsInterior x
    · exact ⟨n + 1, e, x, hx, Relation.EqvGen.refl _⟩
    obtain ⟨i, b, y, rfl⟩ := exists_faceInclusion_eq hx
    obtain ⟨e', σ, hσ⟩ := K.exists_face e i b
    obtain ⟨m, f, z, hz, hzy⟩ := ih e' (σ.apply y)
    exact ⟨m, f, z, hz, (Relation.EqvGen.rel _ _
      (show FaceStep K _ _ from ⟨n, e, i, b, e', σ, y, hσ, rfl, rfl⟩)).trans _ _ _ hzy⟩

/-- Two points of cubes have one image exactly when face identifications join them. -/
theorem totalMap_eq_iff (p q : Total K) :
    totalMap K p = totalMap K q ↔ Relation.EqvGen (FaceStep K) p q := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨⟨n, e⟩, x⟩ := p
    obtain ⟨⟨m, f⟩, y⟩ := q
    obtain ⟨k, g, z, hz, hxz⟩ := exists_eqvGen_isInterior K e x
    obtain ⟨k', g', z', hz', hyz'⟩ := exists_eqvGen_isInterior K f y
    have hsound : ∀ {p q : Total K}, Relation.EqvGen (FaceStep K) p q →
        totalMap K p = totalMap K q := fun h => by
      induction h with
      | rel p q h => exact totalMap_eq_of_faceStep K h
      | refl p => rfl
      | symm p q _ ih => exact ih.symm
      | trans p q r _ _ ih ih' => exact ih.trans ih'
    have he := K.eq_of_interior_eq hz hz'
      (((hsound hxz).symm.trans h).trans (hsound hyz') : totalMap K _ = totalMap K _)
    simp only [Sigma.mk.injEq] at he
    obtain ⟨rfl, he⟩ := he
    simp only [heq_eq_eq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact hxz.trans _ _ _ (Relation.EqvGen.symm _ _ hyz')
  · induction h with
    | rel p q h => exact totalMap_eq_of_faceStep K h
    | refl p => rfl
    | symm p q _ ih => exact ih.symm
    | trans p q r _ _ ih ih' => exact ih.trans ih'

/-- The complex is homeomorphic to the quotient of the disjoint union of its cubes by the face
identifications, by the map that the characteristic maps give. -/
theorem exists_homeomorph_quot :
    ∃ h : Quot (FaceStep K) ≃ₜ X, ∀ (n : ℕ) (e : K.cell n) (x : Cube n),
      h (Quot.mk _ ⟨⟨n, e⟩, x⟩) = K.map e x := by
  let g : Quot (FaceStep K) → X :=
    Quot.lift (totalMap K) fun p q h => totalMap_eq_of_faceStep K h
  have hg : Continuous g :=
    continuous_quot_lift _ (continuous_sigma fun p => (K.map p.2).continuous)
  have hinj : Function.Injective g := by
    rintro ⟨p⟩ ⟨q⟩ h
    exact Quot.eqvGen_sound ((totalMap_eq_iff K p q).1 h)
  have hsurj : Function.Surjective g := fun x => by
    obtain ⟨⟨n, e, y⟩, ⟨-, hy⟩, -⟩ := K.existsUnique_interior x
    exact ⟨Quot.mk _ ⟨⟨n, e⟩, y⟩, hy⟩
  have hclosed : IsClosedMap g := fun s hs => K.isClosed_of_preimage _ fun n e => by
    have hc : Continuous fun x : Cube n => Quot.mk (FaceStep K) (⟨⟨n, e⟩, x⟩ : Total K) :=
      continuous_quot_mk.comp
        (continuous_sigmaMk (σ := fun p : Σ n, K.cell n => Cube p.1) (i := ⟨n, e⟩))
    have hpre : K.map e ⁻¹' (g '' s) = (fun x : Cube n => Quot.mk (FaceStep K)
        (⟨⟨n, e⟩, x⟩ : Total K)) ⁻¹' s := Set.ext fun x =>
      hinj.mem_set_image (s := s) (a := Quot.mk _ (⟨⟨n, e⟩, x⟩ : Total K))
    rw [hpre]
    exact hs.preimage hc
  exact ⟨(Equiv.ofBijective g ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed hg hclosed,
    fun n e x => rfl⟩

end FurtherTheory.CubeComplexes
