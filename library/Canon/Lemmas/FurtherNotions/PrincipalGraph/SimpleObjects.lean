import Canon.Lemmas.Checks.PrincipalGraph.BasicConstruction

/-!
# The vertices of the principal graph as simple objects

The projections of the algebras `P (+, n)` of a subfactor planar algebra are the objects of a
category, whose maps are the diagrams between them.  Projections of one algebra are isomorphic when
they are equivalent, and `p` is isomorphic to the projection `p e` two levels higher, where `e` is
the last Jones projection; these isomorphisms generate all others.  The minimal projections are the
simple objects.  Every simple object is isomorphic to exactly one vertex of the principal graph.

## Main definitions

* `FurtherNotions.SimpleObjects.Class O`: the isomorphism classes of simple objects.

## Main results

* `FurtherNotions.SimpleObjects.graphVertexEquiv`: they are the vertices of the principal graph.
-/

noncomputable section

namespace FurtherNotions.SimpleObjects

open ShadedPlanar ShadedPlanar.Operations PlanarEmbedding Checks.PrincipalGraph

universe u

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]

/-- The isomorphisms that generate all others: those between equivalent projections of one algebra,
and that between `p` and `p e`, two levels higher, for the last Jones projection `e`. -/
inductive Iso (O : Operations P) : (Σ n, P (false, n)) → (Σ n, P (false, n)) → Prop
  | equiv {n : ℕ} {p q : P (false, n)} (H : O.MvNEquiv p q) : Iso O ⟨n, p⟩ ⟨n, q⟩
  | cup {n : ℕ} (p : P (false, n)) :
      Iso O ⟨n, p⟩ ⟨n + 2, O.mul (O.incl (O.incl p)) (O.jonesProjection n)⟩

/-- The isomorphism classes of simple objects: the classes of the minimal projections of all the
algebras `P (+, n)`. -/
def Class (O : Operations P) : Type u :=
  Quot fun a b : {a : Σ n, P (false, n) // O.IsMinimalProjection a.2} => Iso O a.1 b.1

variable {O : Operations P} {δ : ℝ} (h : IsSubfactor O δ) {n : ℕ}

/-- The class of a minimal projection. -/
def Class.mk (p : P (false, n)) (hp : O.IsMinimalProjection p) : Class O :=
  Quot.mk _ ⟨⟨n, p⟩, hp⟩

include h

/-- Equivalence of minimal projections is transitive. -/
theorem mvNEquiv_trans {p q r : P (false, n)} (hp : O.IsMinimalProjection p)
    (hr : O.IsMinimalProjection r) (H : O.MvNEquiv p q) (H' : O.MvNEquiv q r) :
    O.MvNEquiv p r := by
  rw [mvNEquiv_iff h] at H H' ⊢
  exact H.trans ((PlanarEmbedding.isMinimalProjection_iff h p).1 hp).1.isIdempotentElem
    ((PlanarEmbedding.isMinimalProjection_iff h r).1 hr).1.isIdempotentElem H'

/-- Equivalence of projections is symmetric. -/
theorem mvNEquiv_symm {p q : P (false, n)} (H : O.MvNEquiv p q) : O.MvNEquiv q p := by
  rw [mvNEquiv_iff h] at H ⊢
  exact H.symm

/-- A minimal projection is equivalent to itself. -/
theorem mvNEquiv_refl {p : P (false, n)} (hp : O.IsMinimalProjection p) : O.MvNEquiv p p := by
  rw [mvNEquiv_iff h]
  exact .refl ((PlanarEmbedding.isMinimalProjection_iff h p).1 hp).1

/-- Equivalent minimal projections are in the ideal of the last Jones projection together. -/
theorem mem_basicIdeal_of_mvNEquiv {p q : P (false, n)} (hp : O.IsMinimalProjection p)
    (hq : O.IsMinimalProjection q) (H : O.MvNEquiv p q) (hI : p ∈ O.basicIdeal n) :
    q ∈ O.basicIdeal n := by
  match n, p, q with
  | 0, _, _ => exact absurd ((Submodule.mem_bot ℂ).1 hI) hp.2.1
  | 1, _, _ => exact absurd ((Submodule.mem_bot ℂ).1 hI) hp.2.1
  | m + 2, p, q =>
    obtain ⟨r, hr, hpr⟩ := (mem_basicIdeal_iff_exists_mvNEquiv h hp).1 hI
    exact (mem_basicIdeal_iff_exists_mvNEquiv h hq).2 ⟨r, hr, mvNEquiv_trans h hq
      (isMinimalProjection_mul_jonesProjection h hr) (mvNEquiv_symm h H) hpr⟩

open Classical in
/-- The vertex of a minimal projection: a projection outside the ideal gives its own class, and one
in the ideal the vertex of the projection two levels lower from which it comes. -/
def vertexOf : ∀ {n : ℕ} (p : P (false, n)), O.IsMinimalProjection p → O.GraphVertex
  | 0, p, hp => O.vertexMk p ⟨hp, fun hI => hp.2.1 ((Submodule.mem_bot ℂ).1 hI)⟩
  | 1, p, hp => O.vertexMk p ⟨hp, fun hI => hp.2.1 ((Submodule.mem_bot ℂ).1 hI)⟩
  | m + 2, p, hp =>
    if hI : p ∈ O.basicIdeal (m + 2) then
      vertexOf (((mem_basicIdeal_iff_exists_mvNEquiv h hp).1 hI).choose)
        ((mem_basicIdeal_iff_exists_mvNEquiv h hp).1 hI).choose_spec.1
    else O.vertexMk p ⟨hp, hI⟩

/-- A projection outside the ideal gives its own class. -/
theorem vertexOf_of_notMem {p : P (false, n)} (hp : O.IsMinimalProjection p ∧ p ∉ O.basicIdeal n) :
    vertexOf h p hp.1 = O.vertexMk p hp := by
  match n, p with
  | 0, _ => rfl
  | 1, _ => rfl
  | m + 2, p => rw [vertexOf, dif_neg hp.2]

/-- Equivalent projections have the same vertex. -/
theorem vertexOf_eq_of_mvNEquiv : ∀ {n : ℕ} {p q : P (false, n)} (hp : O.IsMinimalProjection p)
    (hq : O.IsMinimalProjection q), O.MvNEquiv p q → vertexOf h p hp = vertexOf h q hq
  | 0, _, _, _, _, H => congrArg (Sigma.mk 0) (Quot.sound H)
  | 1, _, _, _, _, H => congrArg (Sigma.mk 1) (Quot.sound H)
  | m + 2, p, q, hp, hq, H => by
    by_cases hI : p ∈ O.basicIdeal (m + 2)
    · have hJ := mem_basicIdeal_of_mvNEquiv h hp hq H hI
      rw [vertexOf, vertexOf, dif_pos hI, dif_pos hJ]
      have h1 := ((mem_basicIdeal_iff_exists_mvNEquiv h hp).1 hI).choose_spec
      have h2 := ((mem_basicIdeal_iff_exists_mvNEquiv h hq).1 hJ).choose_spec
      refine vertexOf_eq_of_mvNEquiv h1.1 h2.1
        ((mvNEquiv_mul_jonesProjection_iff h h1.1 h2.1).1 ?_)
      have e1 := isMinimalProjection_mul_jonesProjection h h1.1
      have e2 := isMinimalProjection_mul_jonesProjection h h2.1
      exact mvNEquiv_trans h e1 e2 (mvNEquiv_symm h h1.2) (mvNEquiv_trans h hp e2 H h2.2)
    · have hJ : q ∉ O.basicIdeal (m + 2) := fun hJ =>
        hI (mem_basicIdeal_of_mvNEquiv h hq hp (mvNEquiv_symm h H) hJ)
      rw [vertexOf, vertexOf, dif_neg hI, dif_neg hJ]
      exact congrArg (Sigma.mk (m + 2)) (Quot.sound H)

/-- The projection `p e` has the vertex of `p`. -/
theorem vertexOf_mul_jonesProjection {p : P (false, n)} (hp : O.IsMinimalProjection p) :
    vertexOf h (O.mul (O.incl (O.incl p)) (O.jonesProjection n))
      (isMinimalProjection_mul_jonesProjection h hp) = vertexOf h p hp := by
  have he := isMinimalProjection_mul_jonesProjection h hp
  have hI : O.mul (O.incl (O.incl p)) (O.jonesProjection n) ∈ O.basicIdeal (n + 2) :=
    (mem_basicIdeal_iff_exists_mvNEquiv h he).2 ⟨p, hp, mvNEquiv_refl h he⟩
  rw [vertexOf, dif_pos hI]
  have h1 := ((mem_basicIdeal_iff_exists_mvNEquiv h he).1 hI).choose_spec
  exact vertexOf_eq_of_mvNEquiv h h1.1 hp ((mvNEquiv_mul_jonesProjection_iff h h1.1 hp).1
    (mvNEquiv_symm h h1.2))

omit h in
/-- Isomorphic projections have the same class. -/
theorem Class.mk_eq_of_mvNEquiv {p q : P (false, n)} (hp : O.IsMinimalProjection p)
    (hq : O.IsMinimalProjection q) (H : O.MvNEquiv p q) : Class.mk p hp = Class.mk q hq :=
  Quot.sound (.equiv H)

/-- The projection `p e` has the class of `p`. -/
theorem Class.mk_mul_jonesProjection {p : P (false, n)} (hp : O.IsMinimalProjection p) :
    Class.mk (O.mul (O.incl (O.incl p)) (O.jonesProjection n))
      (isMinimalProjection_mul_jonesProjection h hp) = Class.mk p hp :=
  (Quot.sound (.cup p)).symm

omit h in
/-- The isomorphism class of a vertex of the principal graph. -/
def classOf (v : O.GraphVertex) : Class O :=
  Quot.lift (fun p : {p : P (false, v.1) // O.IsMinimalProjection p ∧ p ∉ O.basicIdeal v.1} =>
    Class.mk p.1 p.2.1) (fun p q H => Class.mk_eq_of_mvNEquiv p.2.1 q.2.1 H) v.2

/-- Every minimal projection is isomorphic to its vertex. -/
theorem classOf_vertexOf : ∀ {n : ℕ} {p : P (false, n)} (hp : O.IsMinimalProjection p),
    classOf (vertexOf h p hp) = Class.mk p hp
  | 0, _, _ => rfl
  | 1, _, _ => rfl
  | m + 2, p, hp => by
    by_cases hI : p ∈ O.basicIdeal (m + 2)
    · have h1 := ((mem_basicIdeal_iff_exists_mvNEquiv h hp).1 hI).choose_spec
      rw [vertexOf, dif_pos hI, classOf_vertexOf h1.1, ← Class.mk_mul_jonesProjection h h1.1]
      exact (Class.mk_eq_of_mvNEquiv hp (isMinimalProjection_mul_jonesProjection h h1.1) h1.2).symm
    · rw [vertexOf, dif_neg hI]
      rfl

/-- The vertices of the principal graph are the isomorphism classes of simple objects. -/
def graphVertexEquiv : O.GraphVertex ≃ Class O where
  toFun := classOf
  invFun := Quot.lift (fun a => vertexOf h a.1.2 a.2) (by
    rintro ⟨⟨n, p⟩, hp⟩ ⟨⟨m, q⟩, hq⟩ H
    cases H with
    | equiv H => exact vertexOf_eq_of_mvNEquiv h hp hq H
    | cup => exact (vertexOf_mul_jonesProjection h hp).symm)
  left_inv := by
    rintro ⟨n, ⟨p⟩⟩
    exact vertexOf_of_notMem h p.2
  right_inv := by
    rintro ⟨⟨⟨n, p⟩, hp⟩⟩
    exact classOf_vertexOf h hp

/-- The vertex `[p]` is the isomorphism class of `p`. -/
theorem graphVertexEquiv_vertexMk (p : P (false, n))
    (hp : O.IsMinimalProjection p ∧ p ∉ O.basicIdeal n) :
    graphVertexEquiv h (O.vertexMk p hp) = Class.mk p hp.1 := rfl

end FurtherNotions.SimpleObjects
