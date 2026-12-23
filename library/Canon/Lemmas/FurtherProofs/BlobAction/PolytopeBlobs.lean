import Canon.Lemmas.FurtherProofs.PLTopology.PolytopeParts

/-!
# Polytopes in blobs

A chart of a blob `T` maps its ball to the cube.  Each polytope of full dimension in the cube is a
blob inside `T`.

## Main definitions

* `PLBlob.Blob.chart T`: a chart of the ball of the blob `T`.
* `PLBlob.Blob.sub T h`: the blob that is a given polytope in the chart of `T`.

## Main results

* `PLBlob.Blob.sub_mono`: smaller polytopes give smaller blobs.
-/

open Set PLTopology

noncomputable section

namespace PLBlob.Blob

variable {k : ℕ} {X : Manifold (k + 1)} {P Q : Polytope (k + 1) (k + 1)}

/-- A chart of the ball of a blob. -/
def chart (T : Blob X) : PLHomeo T.ball.carrier (cube (k + 1)) := T.isBall_ball.some

/-- The embedding of a polytope in the chart of a blob. -/
def ofChart (T : Blob X) (h : P.carrier ⊆ cube (k + 1)) : P.toManifold → T.ball :=
  T.chart.symm ∘ inclusion h

theorem isPart_ofChart (T : Blob X) (h : P.carrier ⊆ cube (k + 1)) : IsPart (T.ofChart h) := by
  let C : Polytope (k + 1) (k + 1) := ⟨cube (k + 1), isPolytope_cube _, ⟨0, by simp⟩,
    finrank_vectorSpan_cube _⟩
  exact (isPart_homeo (D := C.toManifold) T.chart.symm).comp (Polytope.isPart_incl (P := P) h)

theorem isPiece_ofChart (T : Blob X) (h : P.carrier ⊆ cube (k + 1)) :
    IsPiece (T.ofChart h) {y | (T.chart y).1 ∈ P.carrier} where
  isPL := (T.isPart_ofChart h).isPL
  injective := (EquivLike.injective T.chart.symm).comp (inclusion_injective _)
  range_eq := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      have h' := T.chart.apply_symm_apply (inclusion h x)
      exact (congrArg (fun z : cube (k + 1) => z.1 ∈ P.carrier) h').mpr x.2
    · exact fun hy => ⟨⟨(T.chart y).1, hy⟩, T.chart.symm_apply_apply y⟩

theorem exists_sub (T : Blob X) (h : P.carrier ⊆ cube (k + 1)) :
    ∃ (E : Blob X) (e : E.ball.Homeo P.toManifold), (T.map ∘ T.ofChart h) ∘ e = E.map :=
  exists_of_isPart P.isBall (T.isPart_map.comp (T.isPart_ofChart h))

/-- The blob that is a given polytope in the chart of the blob `T`. -/
def sub (T : Blob X) (h : P.carrier ⊆ cube (k + 1)) : Blob X := (T.exists_sub h).choose

/-- The ball of the blob that is a given polytope in a chart. -/
def subHomeo (T : Blob X) (h : P.carrier ⊆ cube (k + 1)) : (T.sub h).ball.Homeo P.toManifold :=
  (T.exists_sub h).choose_spec.choose

theorem map_ofChart (T : Blob X) (h : P.carrier ⊆ cube (k + 1)) (x : (T.sub h).ball) :
    T.map (T.ofChart h (T.subHomeo h x)) = (T.sub h).map x :=
  congrFun (T.exists_sub h).choose_spec.choose_spec x

theorem range_sub (T : Blob X) (h : P.carrier ⊆ cube (k + 1)) :
    range (T.sub h).map = T.map '' {y | (T.chart y).1 ∈ P.carrier} := by
  rw [← (T.isPiece_ofChart h).range_eq, ← range_comp, ← (EquivLike.surjective
    (T.subHomeo h)).range_comp]
  exact congrArg range (funext fun x => (T.map_ofChart h x).symm)

/-- **Smaller polytopes are smaller blobs.** -/
theorem sub_mono (T : Blob X) (h : P.carrier ⊆ cube (k + 1)) (h' : Q.carrier ⊆ cube (k + 1))
    (hPQ : P.carrier ⊆ Q.carrier) : T.sub h ≤ T.sub h' := by
  refine ⟨(T.subHomeo h').symm ∘ Polytope.incl hPQ ∘ T.subHomeo h, (isPart_homeo _).comp
    ((Polytope.isPart_incl hPQ).comp (isPart_homeo _)), funext fun x => ?_⟩
  rw [Function.comp_apply, ← T.map_ofChart h', Function.comp_apply, PLHomeo.apply_symm_apply,
    ← T.map_ofChart h]
  rfl

theorem sub_le (T : Blob X) (h : P.carrier ⊆ cube (k + 1)) : T.sub h ≤ T :=
  ⟨T.ofChart h ∘ T.subHomeo h, (T.isPart_ofChart h).comp (isPart_homeo _),
    funext (T.map_ofChart h)⟩

/-- The whole cube is the blob itself. -/
theorem sub_eq (T : Blob X) (h : P.carrier = cube (k + 1)) : T.sub h.subset = T := by
  let e : T.ball.Homeo P.toManifold := T.chart.trans (.ofEq h.symm)
  refine (T.sub_le _).antisymm ⟨(T.subHomeo h.subset).symm ∘ e, (isPart_homeo _).comp
    (isPart_homeo e), funext fun x => ?_⟩
  rw [Function.comp_apply, ← T.map_ofChart h.subset, Function.comp_apply, PLHomeo.apply_symm_apply]
  exact congrArg T.map (T.chart.symm_apply_apply x)

end PLBlob.Blob
