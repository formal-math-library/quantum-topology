/-
The families of bordisms without points, in the proofs and officially.
-/
import Canon.CobordismLow.Structured.Proofs.Continuous.Comparison
import Canon.FusionFieldTheory.Proofs.Rotation.EmptyFamily
import Canon.Lemmas.Bordism.Higher.CircleLoop
import Canon.Published2.EmptyFamily

/-!
# Families of bordisms without points

Over every grid of intervals there is one family of bordisms without points.  In the proofs the
intervals and the families vary continuously over the topological simplex, officially smoothly over
the extended simplex.  For the intervals of the official kind the restriction of the official empty
family is the one of the proofs; the same holds for the families with an `(X, E)`-structure.  For all
grids, and for all types of fields, the families of the proofs are determined like the official ones:
each is the only family over its grid that has no points.

## Main results

* `Published2.Links.HigherBordism.emptyBordism_eq`: the empty families.
* `Published2.Links.HigherBordism.emptyFamily_eq`: the empty families with a structure.
* `Published2.Links.HigherBordism.eq_emptyBordism_iff`,
  `Published2.Links.HigherBordism.eq_emptyFamily_iff`: uniqueness over every grid, and with every
  type of fields.
-/

open CategoryTheory Bundle HigherBord Canon.Bordism CobordismLow FusionFieldTheory.Rotation

namespace Published2.Links.HigherBordism

variable {n : ℕ} (m : ℕ) (K : (Fin n → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
  (I : ((IntN n).obj K).obj L)

/-- **Empty families of bordisms.**  For every official family of intervals `I`, the intervals of
the empty family of the proofs are the restrictions of those of the official empty family in any
`ℝ^r`, and each of its `m` parts is the restriction of the official empty family. -/
theorem emptyBordism_eq (r : ℕ) :
    let σ : PBordSimplex r n n (fun i => (K.unop i).len) L.unop.len :=
      ((Published2.EmptyFamily.bordism r n n).app K).app L I
    (emptyBordism (toGrid I) : BordismFamily n m _ _).intervals = toGrid σ.I ∧
      ∀ β, (emptyBordism (toGrid I) : BordismFamily n m _ _).part β =
        restrictStd (Total.toInf '' σ.M) :=
  ⟨rfl, fun _ => congrArg restrictStd (Set.image_empty _).symm⟩

/-- **Uniqueness without a structure.**  The empty family of the proofs over any grid `J`, and the
official one over any family of intervals `I`, are the only ones over them without points. -/
theorem eq_emptyBordism_iff {k : Fin n → ℕ} {l : ℕ} (J : IntervalGrid k l)
    (σ : BordismFamily n m k l) (r : ℕ)
    (τ : PBordSimplex r n n (fun i => (K.unop i).len) L.unop.len) :
    (σ = emptyBordism J ↔ σ.intervals = J ∧ ∀ β, σ.part β = ∅) ∧
      (τ = ((Published2.EmptyFamily.bordism r n n).app K).app L I ↔ τ.I = I ∧ τ.M = ∅) := by
  refine ⟨⟨?_, fun h => BordismFamily.ext h.1 (funext h.2)⟩, ?_, fun h => PBordSimplex.ext h.1 h.2⟩
  · rintro rfl
    exact ⟨rfl, fun _ => rfl⟩
  · rintro rfl
    exact ⟨rfl, rfl⟩

/-- **Uniqueness with fields.**  For every type of fields `D` and every grid `J` the empty family of
the proofs is the only family over `J` without points. -/
theorem eq_emptyFamily_iff (D : FieldType n) {k : Fin n → ℕ} {a : SimplexCategory}
    (J : IntervalGrid k a.len) (σ : StructuredFamily (fieldStructure D) m k a) :
    σ = emptyFamily D J ↔ σ.family.intervals = J ∧ σ.family.total = ∅ := by
  refine ⟨?_, fun h => eq_emptyFamily h.1 h.2⟩
  rintro rfl
  exact ⟨rfl, total_emptyFamily J⟩

variable {X : Type} [TopologicalSpace X] (E : X → Type)
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- **Empty families with a structure.**  Let `E` be a vector bundle of rank `n` with inner
products.  For every official family of intervals `I` there is the tuple of `m` copies of the
official empty family with an `(X, E)`-structure, and its restriction is the empty family of the
proofs with a field of classes of frames of `E`. -/
theorem emptyFamily_eq :
    ∃ p : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n m (fun i => (K.unop i).len) L.unop.len,
      (p.1.1 = I ∧ ∀ β, p.1.2 β = (((Published2.EmptyFamily.structured
        (EuclideanSpace ℝ (Fin n)) E n n).app K).app L I).1.2) ∧
      strToFields p = emptyFamily (structureClassType n (OrthonormalFrameB n E)) (toGrid I) := by
  refine ⟨StableStrTuple.empty _ E n m I, ⟨rfl, fun _ => rfl⟩, eq_emptyFamily rfl ?_⟩
  refine Set.eq_empty_of_forall_notMem fun p hp => ?_
  obtain ⟨β, _, h, -⟩ := Set.mem_iUnion.1 hp
  exact h

end Published2.Links.HigherBordism
