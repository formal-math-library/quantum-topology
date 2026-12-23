import Canon.Lemmas.HigherCat.HoCatLine
import Canon.Lemmas.HigherCat.BarGammaMonoidal

/-!
# The Segal functors of the homotopy categories of the lines

The homotopy category of the value at `⟨m⟩` of the `Γ`-object `lineGamma` of the even and odd
lines is the category of `m`-tuples of lines: a morphism is a tuple of automorphisms, so it has
equal source and target and is determined by its `m` signs (`lineTuplesHom_ext`), and every
tuple of signs occurs (`lineLoops`).

Hence the functors induced by the Segal morphisms behave as for a symmetric monoidal category:
the homotopy category over `⟨0⟩` has one object and it is connected, the functor from the
homotopy category over `⟨2⟩` to the product of two copies of the one over `⟨1⟩` is an
equivalence, and every triple of lines comes from an object over `⟨3⟩`.

## Main results

* `HigherCat.lineLoops p s`: the automorphism with signs `s` of a tuple of lines;
  `HigherCat.exists_eq_eqToHom_comp_lineLoops`, `HigherCat.lineTuplesHom_ext`: the normal form
  of the morphisms over `⟨m⟩`.
* `HigherCat.lineGamma_nonempty_hom_zero`: any two objects over `⟨0⟩` are joined by a morphism.
* `HigherCat.lineGamma_segal_two_isEquivalence`: the Segal functor over `⟨2⟩` is an
  equivalence.
* `HigherCat.lineGamma_segal_three`: the Segal functor over `⟨3⟩` is essentially surjective.
-/

namespace HigherCat

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace

/-! ### Tuples of automorphisms -/

/-- The degree of the entry `i` of an edge of the simplicial set of tuples is the degree of the
entry `i` of its source. -/
theorem lineTuples_edge_fst {m : ℕ} {x y : (lineTuples m) _⦋0⦌} (e : (lineTuples m).Edge x y)
    (i : Fin m) : (e.edge i).1 = (x i).1 :=
  congrArg (fun v : (lineTuples m) _⦋0⦌ => (v i).1) e.src_eq

/-- Two edges of the simplicial set of tuples with the same source, the same target and the
same signs are equal. -/
theorem lineTuples_edge_ext {m : ℕ} {x y : (lineTuples m) _⦋0⦌} {e e' : (lineTuples m).Edge x y}
    (h : ∀ i, lineEdgeSign (e.edge i) = lineEdgeSign (e'.edge i)) : e = e' := by
  have key : ∀ i, e.edge i = e'.edge i := fun i =>
    Prod.ext ((lineTuples_edge_fst e i).trans (lineTuples_edge_fst e' i).symm)
      ((signCocycles.eq_signCoboundary _).trans
        ((congrArg (fun s => signCoboundary ![0, s]) (h i)).trans
          (signCocycles.eq_signCoboundary _).symm))
  exact SSet.Edge.ext (funext key)

/-- The edge from a tuple of lines to itself with signs `s`. -/
def lineLoopsEdge {m : ℕ} (x : (lineTuples m) _⦋0⦌) (s : Fin m → ZMod 2) :
    (lineTuples m).Edge x x :=
  SSet.Edge.mk (fun i => ((x i).1, signCoboundary ![0, s i]))
    (lineTuples_vertex_ext fun _ => rfl) (lineTuples_vertex_ext fun _ => rfl)

/-- The automorphism with signs `s` of an object of the homotopy category of the tuples of
lines. -/
noncomputable def lineLoops {m : ℕ} (p : hoCat (lineGamma.obj m)) (s : Fin m → ZMod 2) : p ⟶ p :=
  hoCat.homMk (X := lineGamma.obj m)
    ((discreteSpace.homObjEquiv (lineTuples m) p.as p.as).symm (lineLoopsEdge p.as s))

/-- The sign at the entry `i` of the automorphism with signs `s` is `s i`. -/
theorem lineSgn_lineLoops {m : ℕ} (p : hoCat (lineGamma.obj m)) (s : Fin m → ZMod 2)
    (i : Fin m) : lineSgn i (lineLoops p s) = s i := by
  refine (lineSgn_homMk i _).trans ?_
  rw [Equiv.apply_symm_apply]
  exact zero_add (s i)

/-- The edge with signs `0` is the degenerate edge. -/
theorem lineLoopsEdge_zero {m : ℕ} (x : (lineTuples m) _⦋0⦌) :
    lineLoopsEdge x 0 = SSet.Edge.id x := by
  refine SSet.Edge.ext (funext fun i => Prod.ext rfl (Subtype.ext (funext fun a =>
    funext fun b => ?_)))
  have key : ∀ (d : signCocycles 0) (u v : Fin (0 + 1)), d.1 u v = 0 := fun d u v => by
    rw [signCocycles.eq_zero d]
    rfl
  have hz : ((lineTuples m).σ 0 x i).2.1 a b = 0 := key _ _ _
  refine Eq.trans ?_ hz.symm
  fin_cases a <;> fin_cases b <;> rfl

/-- The automorphism with signs `0` is the identity. -/
theorem lineLoops_zero {m : ℕ} (p : hoCat (lineGamma.obj m)) : lineLoops p 0 = 𝟙 p :=
  (congrArg (fun e => hoCat.homMk (X := lineGamma.obj m)
      ((discreteSpace.homObjEquiv (lineTuples m) p.as p.as).symm e))
    (lineLoopsEdge_zero p.as)).trans
    ((congrArg (hoCat.homMk (X := lineGamma.obj m)) ((Equiv.symm_apply_eq _).2
      (discreteSpace.homObjEquiv_idHom (lineTuples m) p.as).symm)).trans
        (hoCat.homMk_idHom (X := lineGamma.obj m) p.as))

/-- The triangle with edges of signs `s`, `s'` and `s + s'` on a tuple of lines. -/
def lineLoopsTriangle {m : ℕ} (x : (lineTuples m) _⦋0⦌) (s s' : Fin m → ZMod 2) :
    SSet.Edge.CompStruct (lineLoopsEdge x s) (lineLoopsEdge x s') (lineLoopsEdge x (s + s')) := by
  have key : ∀ s s' : ZMod 2, s + s = 0 + 0 ∧ s + (s + s') = 0 + s' ∧ s + s' + s = s' + 0 ∧
      s + s' + (s + s') = s' + s' := by decide
  refine SSet.Edge.CompStruct.mk
    (fun i => ((x i).1, signCoboundary ![0, s i, s i + s' i])) ?_ ?_ ?_
  · refine funext fun i => Prod.ext rfl (Subtype.ext (funext fun a => funext fun b => ?_))
    fin_cases a <;> fin_cases b <;> rfl
  · refine funext fun i => Prod.ext rfl (Subtype.ext (funext fun a => funext fun b => ?_))
    fin_cases a <;> fin_cases b
    · exact (key (s i) (s' i)).1
    · exact (key (s i) (s' i)).2.1
    · exact (key (s i) (s' i)).2.2.1
    · exact (key (s i) (s' i)).2.2.2
  · refine funext fun i => Prod.ext rfl (Subtype.ext (funext fun a => funext fun b => ?_))
    fin_cases a <;> fin_cases b <;> rfl

/-- The composite of the automorphisms with signs `s` and `s'` is the automorphism with signs
`s + s'`. -/
theorem lineLoops_comp {m : ℕ} (p : hoCat (lineGamma.obj m)) (s s' : Fin m → ZMod 2) :
    lineLoops p s ≫ lineLoops p s' = lineLoops p (s + s') :=
  discreteSpace.homMk_symm_comp_of_compStruct (lineTuples m) (lineLoopsTriangle p.as s s')

/-- Every morphism of the homotopy category of the tuples of lines is a tuple of automorphisms:
its source and target are equal, and up to the transport along this equality it is the
automorphism with some signs `s`. -/
theorem exists_eq_eqToHom_comp_lineLoops {m : ℕ} {p q : hoCat (lineGamma.obj m)} (f : p ⟶ q) :
    ∃ (h : p = q) (s : Fin m → ZMod 2), f = eqToHom h ≫ lineLoops q s := by
  refine hoCat.hom_induction (X := lineGamma.obj m)
    (P := fun {x y} f => ∃ (h : hoCat.mk (X := lineGamma.obj m) x = hoCat.mk y)
      (s : Fin m → ZMod 2), f = eqToHom h ≫ lineLoops (hoCat.mk y) s)
    (fun x => ⟨rfl, 0, ?_⟩) (fun {x y z} f a ih => ?_) f
  · rw [lineLoops_zero]
    exact (Category.comp_id _).symm
  · obtain ⟨h, s, rfl⟩ := ih
    have hyz : y = z := lineTuples_vertex_ext fun i => by
      have h₁ : ((discreteSpace.homObjEquiv (lineTuples m) y z a).edge i).1 = (y i).1 :=
        congrArg (fun v : (lineTuples m) _⦋0⦌ => (v i).1)
          (discreteSpace.homObjEquiv (lineTuples m) y z a).src_eq
      have h₂ : ((discreteSpace.homObjEquiv (lineTuples m) y z a).edge i).1 = (z i).1 :=
        congrArg (fun v : (lineTuples m) _⦋0⦌ => (v i).1)
          (discreteSpace.homObjEquiv (lineTuples m) y z a).tgt_eq
      exact h₁.symm.trans h₂
    subst hyz
    have ha : a = (discreteSpace.homObjEquiv (lineTuples m) y y).symm (lineLoopsEdge y
        (fun i => lineEdgeSign ((discreteSpace.homObjEquiv (lineTuples m) y y a).edge i))) :=
      (Equiv.eq_symm_apply _).2 (lineTuples_edge_ext fun i => (zero_add _).symm)
    have ha' : hoCat.homMk (X := lineGamma.obj m) a = lineLoops (hoCat.mk y)
        (fun i => lineEdgeSign ((discreteSpace.homObjEquiv (lineTuples m) y y a).edge i)) :=
      congrArg (hoCat.homMk (X := lineGamma.obj m)) ha
    refine ⟨h, s + fun i =>
      lineEdgeSign ((discreteSpace.homObjEquiv (lineTuples m) y y a).edge i), ?_⟩
    exact (Category.assoc _ _ _).trans (congrArg (eqToHom h ≫ ·)
      ((congrArg (lineLoops (hoCat.mk y) s ≫ ·) ha').trans (lineLoops_comp _ s _)))

/-- Two morphisms of the homotopy category of the tuples of lines with the same source, the
same target and the same signs are equal. -/
theorem lineTuplesHom_ext {m : ℕ} {p q : hoCat (lineGamma.obj m)} {f g : p ⟶ q}
    (h : ∀ i, lineSgn i f = lineSgn i g) : f = g := by
  obtain ⟨h₁, s, rfl⟩ := exists_eq_eqToHom_comp_lineLoops f
  obtain ⟨h₂, s', rfl⟩ := exists_eq_eqToHom_comp_lineLoops g
  have hs : s = s' := funext fun i => by
    have hi := h i
    rw [lineSgn_comp, lineSgn_comp, lineSgn_eqToHom, lineSgn_lineLoops, lineSgn_lineLoops,
      zero_add, zero_add] at hi
    exact hi
  rw [hs]

/-- Two objects of the homotopy category of the tuples of lines with the same entries are
equal. -/
theorem lineObj_ext {m : ℕ} {p q : hoCat (lineGamma.obj m)} (h : ∀ i, lineEl p i = lineEl q i) :
    p = q :=
  congrArg (hoCat.mk (X := lineGamma.obj m)) (funext h)

/-! ### The Segal functors -/

/-- The functor induced by the Segal morphism `γ_β` picks the entry at `β` of an object. -/
theorem lineEl_segalMorphism {m : ℕ} (β : Fin m) (T : hoCat (lineGamma.obj m)) (j : Fin 1) :
    lineEl ((hoCat.map (lineGamma.map (SegalGamma.segalMorphism m β))).obj T) j = lineEl T β :=
  gammaPush_segalMorphism m β (lineEl T) j

/-- The functor induced by the Segal morphism `γ_β` picks the sign at `β` of a morphism. -/
theorem lineSgn_segalMorphism {m : ℕ} (β : Fin m) {p q : hoCat (lineGamma.obj m)} (f : p ⟶ q) :
    lineSgn 0 ((hoCat.map (lineGamma.map (SegalGamma.segalMorphism m β))).map f) =
      lineSgn β f :=
  (lineSgn_map (SegalGamma.segalMorphism m β) 0 f).trans
    (gammaPush_segalMorphism m β (fun i => lineSgn i f) 0)

/-- Any two objects of the homotopy category of the value at `⟨0⟩` of the Γ-object of the lines
are joined by a morphism: there is only the empty tuple. -/
theorem lineGamma_nonempty_hom_zero (p q : hoCat (lineGamma.obj (0 : ℕ))) : Nonempty (p ⟶ q) :=
  ⟨eqToHom (lineObj_ext fun i => i.elim0)⟩

/-- The object over `⟨m⟩` with given entries over `⟨1⟩`. -/
def lineTupleObj {m : ℕ} (X : Fin m → hoCat (lineGamma.obj (1 : ℕ))) : hoCat (lineGamma.obj m) :=
  lineObj fun i => lineEl (X i) 0

/-- The functor induced by the Segal morphism `γ_β` sends the object with entries `X` to
`X β`. -/
theorem segalMorphism_obj_lineTupleObj {m : ℕ} (X : Fin m → hoCat (lineGamma.obj (1 : ℕ)))
    (β : Fin m) :
    (hoCat.map (lineGamma.map (SegalGamma.segalMorphism m β))).obj (lineTupleObj X) = X β :=
  lineObj_ext fun j => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact lineEl_segalMorphism β (lineTupleObj X) 0

/-- The Segal functor from the homotopy category of the value at `⟨2⟩` of the Γ-object of the
lines to the product of two copies of the homotopy category of the lines is an equivalence:
a pair of lines is an object over `⟨2⟩`, and a morphism over `⟨2⟩` is a pair of signs. -/
theorem lineGamma_segal_two_isEquivalence :
    ((hoCat.map (lineGamma.map (SegalGamma.segalMorphism 2 0))).prod'
      (hoCat.map (lineGamma.map (SegalGamma.segalMorphism 2 1)))).IsEquivalence where
  faithful :=
    { map_injective := fun {T T'} f g h => lineTuplesHom_ext fun i => by
        have h₀ := congrArg (fun φ => lineSgn 0 φ.1) h
        have h₁ := congrArg (fun φ => lineSgn 0 φ.2) h
        fin_cases i
        · exact (lineSgn_segalMorphism 0 f).symm.trans (h₀.trans (lineSgn_segalMorphism 0 g))
        · exact (lineSgn_segalMorphism 1 f).symm.trans (h₁.trans (lineSgn_segalMorphism 1 g)) }
  full :=
    { map_surjective := fun {T T'} φ => by
        have hT : T = T' := lineObj_ext fun i => by
          fin_cases i
          · exact (lineEl_segalMorphism 0 T 0).symm.trans
              ((congrArg (fun p => lineEl p 0) (eq_of_lineHom φ.1)).trans
                (lineEl_segalMorphism 0 T' 0))
          · exact (lineEl_segalMorphism 1 T 0).symm.trans
              ((congrArg (fun p => lineEl p 0) (eq_of_lineHom φ.2)).trans
                (lineEl_segalMorphism 1 T' 0))
        refine ⟨eqToHom hT ≫ lineLoops T' ![lineSgn 0 φ.1, lineSgn 0 φ.2], ?_⟩
        refine Prod.ext (lineHom_ext ?_) (lineHom_ext ?_)
        · refine (lineSgn_segalMorphism 0 _).trans ?_
          rw [lineSgn_comp, lineSgn_eqToHom, lineSgn_lineLoops, zero_add]
          rfl
        · refine (lineSgn_segalMorphism 1 _).trans ?_
          rw [lineSgn_comp, lineSgn_eqToHom, lineSgn_lineLoops, zero_add]
          rfl }
  essSurj :=
    { mem_essImage := fun P => ⟨lineTupleObj ![P.1, P.2], ⟨eqToIso (Prod.ext
        (segalMorphism_obj_lineTupleObj ![P.1, P.2] 0)
        (segalMorphism_obj_lineTupleObj ![P.1, P.2] 1))⟩⟩ }

/-- Every triple of lines is the image of an object over `⟨3⟩` under the three Segal
morphisms. -/
theorem lineGamma_segal_three (X Y Z : hoCat (lineGamma.obj (1 : ℕ))) :
    ∃ T : hoCat (lineGamma.obj (3 : ℕ)),
      Nonempty ((hoCat.map (lineGamma.map (SegalGamma.segalMorphism 3 0))).obj T ≅ X) ∧
        Nonempty ((hoCat.map (lineGamma.map (SegalGamma.segalMorphism 3 1))).obj T ≅ Y) ∧
          Nonempty ((hoCat.map (lineGamma.map (SegalGamma.segalMorphism 3 2))).obj T ≅ Z) :=
  ⟨lineTupleObj ![X, Y, Z], ⟨eqToIso (segalMorphism_obj_lineTupleObj ![X, Y, Z] 0)⟩,
    ⟨eqToIso (segalMorphism_obj_lineTupleObj ![X, Y, Z] 1)⟩,
    ⟨eqToIso (segalMorphism_obj_lineTupleObj ![X, Y, Z] 2)⟩⟩

end HigherCat
