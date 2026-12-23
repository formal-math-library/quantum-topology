/-
Paths of cut systems of smooth curves as edge paths of a two-dimensional complex.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.PathClass
import Canon.Published2.EdgePathGroupoid
import Canon.Published2.ElementaryHomotopy

/-!
# Paths of cut systems as edge paths

A path of maximal cut systems of smooth curves on a surface `F` is a list in which neighbours differ
by a step, and it may stand still.  Elementary changes replace one side of a face by the other.  The
cut systems, the steps between different ones and the boundaries of the faces form a two-dimensional
complex.  A path runs through an edge path of this complex, from which the places where the path
stands still are left out.

## Main results

* `Published2.Links.CutVertexPaths.isElementaryHomotopy_of_isMove`: an elementary change of a path
  is an elementary homotopy of its edge path.
* `Published2.Links.CutVertexPaths.isHomotopic_iff_eqvGen`: sequences of elementary changes are
  sequences of elementary homotopies.
* `Published2.Links.CutVertexPaths.pathClassEquiv`: the classes of paths are the classes of edge
  paths, with the same composition.
-/

noncomputable section

open CategoryTheory SimpleGraph Canon.CutVertex

namespace Published2.Links.CutVertexPaths

variable (n : ℕ) (F : Type) [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- The graph of cut systems: the edges are the steps between different cut systems. -/
def stepGraph : SimpleGraph (Canon.CutVertex n F) where
  Adj x y := x ≠ y ∧ x.IsStep y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {n F} {x y z : Canon.CutVertex n F} {l m : List (Canon.CutVertex n F)}

/-- The list `l` of cut systems runs through the edge path `p`: it lists the vertices of `p` in
their order, and may repeat a vertex where it stands still. -/
inductive Runs : List (Canon.CutVertex n F) → ∀ {x y : Canon.CutVertex n F},
    (stepGraph n F).Walk x y → Prop
  /-- One cut system is the edge path without edges. -/
  | single (x : Canon.CutVertex n F) : Runs [x] (.nil : (stepGraph n F).Walk x x)
  /-- Standing still is left out. -/
  | stay {x y : Canon.CutVertex n F} {l : List (Canon.CutVertex n F)}
      {p : (stepGraph n F).Walk x y} : x.IsStep x → Runs (x :: l) p → Runs (x :: x :: l) p
  /-- A step between different cut systems is an edge. -/
  | step {x y z : Canon.CutVertex n F} {l : List (Canon.CutVertex n F)}
      {p : (stepGraph n F).Walk y z} (h : (stepGraph n F).Adj x y) :
      Runs (y :: l) p → Runs (x :: y :: l) (.cons h p)

namespace Runs

/-- A list that runs through an edge path is a path with the same ends. -/
theorem isPathBetween {p : (stepGraph n F).Walk x y} (h : Runs l p) : IsPathBetween x y l := by
  induction h with
  | single x => exact ⟨List.isChain_singleton x, rfl, rfl⟩
  | stay hx _ ih => exact ⟨List.IsChain.cons_cons hx ih.1, rfl, by simpa using ih.2.2⟩
  | step h _ ih => exact ⟨List.IsChain.cons_cons h.2 ih.1, rfl, by simpa using ih.2.2⟩

end Runs

/-- Every path runs through an edge path. -/
theorem exists_runs (h : IsPathBetween x y l) : ∃ p : (stepGraph n F).Walk x y, Runs l p := by
  obtain ⟨r, rfl⟩ := h.exists_cons
  induction r generalizing x with
  | nil =>
    obtain rfl : x = y := by simpa using h.2.2
    exact ⟨_, .single x⟩
  | cons w r ih =>
    have hw := List.isChain_cons_cons.1 h.1
    obtain ⟨p, hp⟩ := ih ⟨hw.2, rfl, by simpa using h.2.2⟩
    by_cases hxw : x = w
    · subst hxw
      exact ⟨p, .stay hw.1 hp⟩
    · exact ⟨_, .step ⟨hxw, hw.1⟩ hp⟩

/-- Every edge path is run through by a path. -/
theorem exists_runs_walk (p : (stepGraph n F).Walk x y) : ∃ l, Runs l p := by
  induction p with
  | nil => exact ⟨_, .single _⟩
  | cons h p ih =>
    obtain ⟨l, hl⟩ := ih
    obtain ⟨r, rfl⟩ := hl.isPathBetween.exists_cons
    exact ⟨_, .step h hl⟩

/-- A path runs through one edge path only. -/
theorem Runs.unique {p q : (stepGraph n F).Walk x y} (hp : Runs l p) (hq : Runs l q) : p = q := by
  induction hp with
  | single x => cases hq; rfl
  | stay hx h ih =>
    cases hq with
    | stay _ h' => exact ih h'
    | step h' => exact absurd rfl h'.1
  | step h _ ih =>
    cases hq with
    | stay _ h' => exact absurd rfl h.1
    | step h' hq => rw [ih hq]

/-- If a path passes `a`, its edge path is composed of the edge paths before and after. -/
theorem Runs.split {a : Canon.CutVertex n F} {p : (stepGraph n F).Walk x y}
    (h : Runs (l ++ a :: m) p) : ∃ (q : (stepGraph n F).Walk x a) (r : (stepGraph n F).Walk a y),
      Runs (l ++ [a]) q ∧ Runs (a :: m) r ∧ p = q.append r := by
  induction l generalizing x with
  | nil =>
    obtain rfl : a = x := by simpa using h.isPathBetween.2.1
    exact ⟨.nil, p, .single a, h, rfl⟩
  | cons b l ih =>
    obtain rfl : b = x := by simpa using h.isPathBetween.2.1
    obtain ⟨w, k, hk⟩ : ∃ w k, l ++ a :: m = w :: k ∧ ∃ k', l ++ [a] = w :: k' := by
      cases l with
      | nil => exact ⟨a, m, rfl, [], rfl⟩
      | cons c l => exact ⟨c, l ++ a :: m, rfl, l ++ [a], rfl⟩
    obtain ⟨hk, k', hk'⟩ := hk
    rw [List.cons_append, hk] at h
    rw [List.cons_append, hk']
    cases h with
    | stay hx h =>
      obtain ⟨q, r, hq, hr, e⟩ := ih (hk ▸ h)
      exact ⟨q, r, .stay hx (hk' ▸ hq), hr, e⟩
    | step hx h =>
      obtain ⟨q, r, hq, hr, rfl⟩ := ih (hk ▸ h)
      exact ⟨.cons hx q, r, .step hx (hk' ▸ hq), hr, rfl⟩

/-- If the piece `s` of a path leads from `a` to `b`, then the edge path of the whole is composed of
the edge paths before `a`, from `a` to `b` and after `b`. -/
theorem Runs.split_three {a b : Canon.CutVertex n F} {s : List (Canon.CutVertex n F)}
    {p : (stepGraph n F).Walk x y} (h : Runs (l ++ s ++ m) p) (ha : s.head? = some a)
    (hb : s.getLast? = some b) :
    ∃ (q : (stepGraph n F).Walk x a) (c : (stepGraph n F).Walk a b) (r : (stepGraph n F).Walk b y),
      Runs (l ++ [a]) q ∧ Runs s c ∧ Runs (b :: m) r ∧ p = q.append (c.append r) := by
  obtain ⟨k, rfl⟩ : ∃ k, s = a :: k := List.head?_eq_some_iff.1 ha
  obtain ⟨k', hk'⟩ : ∃ k', a :: k = k' ++ [b] := List.getLast?_eq_some_iff.1 hb
  rw [List.append_assoc, List.cons_append] at h
  obtain ⟨q, p', hq, hp', rfl⟩ := h.split
  rw [← List.cons_append, hk', List.append_assoc, List.singleton_append] at hp'
  obtain ⟨c, r, hc, hr, rfl⟩ := hp'.split
  exact ⟨q, c, r, hq, hk' ▸ hc, hr, rfl⟩

/-! ### The complex -/

variable (n F) in
/-- The two-dimensional complex of cut systems: the edges are the steps between different cut
systems, and each two-cell is attached along one side of a face followed by the reverse of the other
side. -/
def stepComplex : Surface.TwoComplex (Canon.CutVertex n F) where
  toSimpleGraph := stepGraph n F
  cells x := {c | ∃ (y : Canon.CutVertex n F) (p q : (stepGraph n F).Walk x y)
    (s t : List (Canon.CutVertex n F)), Face s t ∧ Runs s p ∧ Runs t q ∧ c = p.append q.reverse}

/-- **Elementary changes.**  If one elementary change leads from the path `l` to the path `m`, then
the edge paths of `l` and `m` differ by an elementary homotopy. -/
theorem isElementaryHomotopy_of_isMove (h : IsMove l m) {p q : (stepGraph n F).Walk x y}
    (hp : Runs l p) (hq : Runs m q) : IsElementaryHomotopy (stepComplex n F) p q := by
  obtain ⟨u, v, s, t, hst, rfl, rfl, -, -⟩ := h
  obtain ⟨hh, hl, hs, ht⟩ := hst.ends
  obtain ⟨a, ha⟩ : ∃ a, s.head? = some a := Option.ne_none_iff_exists'.1 (by simpa using hs)
  obtain ⟨b, hb⟩ : ∃ b, s.getLast? = some b := Option.ne_none_iff_exists'.1 (by simpa using hs)
  obtain ⟨r, c, e, hr, hc, he, rfl⟩ := hp.split_three ha hb
  obtain ⟨r', c', e', hr', hc', he', rfl⟩ := hq.split_three (hh ▸ ha) (hl ▸ hb)
  obtain rfl := hr.unique hr'
  obtain rfl := he.unique he'
  exact .inr ⟨a, b, a, r, c, c', e, c.append c'.reverse, .nil, rfl, rfl, (Walk.append_nil _).symm,
    .inl ⟨b, c, c', s, t, hst, hc, hc', rfl⟩⟩

/-- Homotopic paths run through edge paths that are joined by elementary homotopies. -/
theorem eqvGen_of_isHomotopic (h : IsHomotopic l m) : ∀ {p q : (stepGraph n F).Walk x y},
    Runs l p → Runs m q → Relation.EqvGen (IsElementaryHomotopy (stepComplex n F)) p q := by
  induction h with
  | rel l m h => exact fun hp hq => .rel _ _ (isElementaryHomotopy_of_isMove h hp hq)
  | refl => exact fun hp hq => hp.unique hq ▸ .refl _
  | symm _ _ _ ih => exact fun hp hq => (ih hq hp).symm
  | trans _ _ _ h _ ih ih' =>
    intro p q hp hq
    have hl := hp.isPathBetween
    obtain ⟨r, hr⟩ := exists_runs ⟨(IsHomotopic.isPath_iff h).1 hl.1,
      (IsHomotopic.ends h).1 ▸ hl.2.1, (IsHomotopic.ends h).2 ▸ hl.2.2⟩
    exact (ih hp hr).trans _ _ _ (ih' hr hq)

/-- Edge paths that are joined by elementary homotopies are homotopic. -/
theorem walkHomotopic_of_eqvGen {V : Type*} {K : Surface.TwoComplex V} {u v : V} {p q : K.Walk u v}
    (h : Relation.EqvGen (IsElementaryHomotopy K) p q) : WalkHomotopic K.cells p q := by
  induction h with
  | rel p q h =>
    obtain ⟨a, b, r, h, s, e⟩ | ⟨a, b, c, r, x, y, s, d, e, rfl, rfl, hxy, hc⟩ := h
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 e
      · exact .backtrack r h s
      · exact (WalkHomotopic.backtrack r h s).symm
    · have h : WalkHomotopic K.cells (e.append d) .nil := hc.elim .of_mem fun hc => by
        simpa using (WalkHomotopic.of_mem hc).reverse_nil_of_nil
      refine .append_left r (.append_right (.of_append_reverse_nil ?_) s)
      exact hxy ▸ h.rotate_nil
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-! ### Classes -/

/-- The class of paths of cut systems that an edge path gives. -/
def classOf : ∀ {x y : Canon.CutVertex n F}, (stepGraph n F).Walk x y → (x ⟶ y)
  | _, _, .nil => 𝟙 _
  | _, _, .cons h p => ofStep h.2 ≫ classOf p

/-- The class of an edge path is the class of each path that runs through it. -/
theorem Runs.classOf_eq {p : (stepGraph n F).Walk x y} (h : Runs l p) :
    classOf p = PathClass.mk l h.isPathBetween := by
  induction h with
  | single => rfl
  | stay hx h ih => rw [mk_cons_cons, ofStep_self, Category.id_comp, ih]
  | step h _ ih => rw [mk_cons_cons, classOf, ih]

theorem classOf_append (p : (stepGraph n F).Walk x y) (q : (stepGraph n F).Walk y z) :
    classOf (p.append q) = classOf p ≫ classOf q := by
  induction p with
  | nil => exact (Category.id_comp _).symm
  | cons h p ih => rw [Walk.cons_append, classOf, classOf, ih, Category.assoc]

theorem classOf_comp_reverse (p : (stepGraph n F).Walk x y) :
    classOf p ≫ classOf p.reverse = 𝟙 x := by
  induction p with
  | nil => exact Category.id_comp _
  | cons h p ih =>
    rw [Walk.reverse_cons, classOf_append, classOf, Category.assoc, ← Category.assoc (classOf p),
      ih, Category.id_comp]
    exact (congrArg _ (Category.comp_id _)).trans (ofStep_comp_ofStep_symm _ _)

/-- Homotopic edge paths give one class of paths. -/
theorem classOf_eq_of_walkHomotopic {p q : (stepGraph n F).Walk x y}
    (h : WalkHomotopic (stepComplex n F).cells p q) : classOf p = classOf q := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | backtrack p h q =>
    rw [classOf_append, classOf_append, classOf, classOf, ← Category.assoc (ofStep _),
      ofStep_comp_ofStep_symm, Category.id_comp]
  | cell p hc q =>
    obtain ⟨y, c, d, s, t, hst, hc, hd, rfl⟩ := hc
    have h : classOf c = classOf d := by rw [hc.classOf_eq, hd.classOf_eq, mk_eq_mk_of_face hst]
    rw [classOf_append, classOf_append, classOf_append, classOf_append, h, classOf_comp_reverse,
      Category.id_comp]

/-- Paths are homotopic exactly when the edge paths through which they run are. -/
theorem isHomotopic_iff_walkHomotopic {p q : (stepGraph n F).Walk x y} (hp : Runs l p)
    (hq : Runs m q) : IsHomotopic l m ↔ WalkHomotopic (stepComplex n F).cells p q := by
  refine ⟨fun h => walkHomotopic_of_eqvGen (K := stepComplex n F) (eqvGen_of_isHomotopic h hp hq),
    fun h => ?_⟩
  have h' := classOf_eq_of_walkHomotopic h
  rw [hp.classOf_eq, hq.classOf_eq] at h'
  exact isHomotopic_of_mk_eq h'

/-- **Sequences of changes.**  Two paths are joined by elementary changes exactly when the edge
paths through which they run are joined by elementary homotopies. -/
theorem isHomotopic_iff_eqvGen {p q : (stepGraph n F).Walk x y} (hp : Runs l p) (hq : Runs m q) :
    Relation.EqvGen IsMove l m ↔
      Relation.EqvGen (IsElementaryHomotopy (stepComplex n F)) p q :=
  ⟨fun h => eqvGen_of_isHomotopic h hp hq, fun h =>
    (isHomotopic_iff_walkHomotopic hp hq).2 (walkHomotopic_of_eqvGen (K := stepComplex n F) h)⟩

/-- Edge paths that give one class of paths are homotopic. -/
theorem classOf_eq_iff {p q : (stepGraph n F).Walk x y} :
    classOf p = classOf q ↔ WalkHomotopic (stepComplex n F).cells p q := by
  refine ⟨fun h => ?_, classOf_eq_of_walkHomotopic⟩
  obtain ⟨l, hl⟩ := exists_runs_walk p
  obtain ⟨m, hm⟩ := exists_runs_walk q
  rw [hl.classOf_eq, hm.classOf_eq] at h
  exact (isHomotopic_iff_walkHomotopic hl hm).1 (isHomotopic_of_mk_eq h)

/-- The class of paths of cut systems that a class of edge paths gives. -/
def ofEdgePathClass : EdgePathClass (stepComplex n F) x y → PathClass x y :=
  Quot.lift (classOf (x := x) (y := y)) fun _ _ => classOf_eq_of_walkHomotopic

theorem ofEdgePathClass_bijective :
    Function.Bijective (ofEdgePathClass : EdgePathClass (stepComplex n F) x y → PathClass x y) := by
  constructor
  · rintro ⟨p⟩ ⟨q⟩ h
    exact Quot.sound (classOf_eq_iff.1 h)
  · rintro ⟨l, hl⟩
    obtain ⟨p, hp⟩ := exists_runs hl
    exact ⟨EdgePathClass.mk (K := stepComplex n F) p, hp.classOf_eq⟩

theorem ofEdgePathClass_comp (f : EdgePathClass (stepComplex n F) x y)
    (g : EdgePathClass (stepComplex n F) y z) :
    ofEdgePathClass (f.comp g) = (ofEdgePathClass f).comp (ofEdgePathClass g) := by
  obtain ⟨p⟩ := f
  obtain ⟨q⟩ := g
  exact classOf_append p q

/-- **Classes of paths.**  The classes of paths of cut systems from `x` to `y` are the homotopy
classes of edge paths from `x` to `y` in the complex of cut systems. -/
def pathClassEquiv (x y : Canon.CutVertex n F) :
    PathClass x y ≃ EdgePathClass (stepComplex n F) x y :=
  (Equiv.ofBijective _ ofEdgePathClass_bijective).symm

/-- The class of a path of cut systems is the class of the edge path through which it runs. -/
theorem pathClassEquiv_mk {p : (stepGraph n F).Walk x y} (hp : Runs l p) :
    pathClassEquiv x y (PathClass.mk l hp.isPathBetween) =
      EdgePathClass.mk (K := stepComplex n F) p :=
  (Equiv.symm_apply_eq _).2 hp.classOf_eq.symm

/-- The composition of classes of paths of cut systems is the composition of classes of edge
paths. -/
theorem pathClassEquiv_comp (f : PathClass x y) (g : PathClass y z) :
    pathClassEquiv x z (f.comp g) = (pathClassEquiv x y f).comp (pathClassEquiv y z g) := by
  obtain ⟨f, rfl⟩ := ofEdgePathClass_bijective.surjective f
  obtain ⟨g, rfl⟩ := ofEdgePathClass_bijective.surjective g
  have h (x y : Canon.CutVertex n F) (f : EdgePathClass (stepComplex n F) x y) :
      pathClassEquiv x y (ofEdgePathClass f) = f := Equiv.ofBijective_symm_apply_apply _ _ f
  rw [h, h, ← ofEdgePathClass_comp, h]

end Published2.Links.CutVertexPaths
