/-
The superspace of nondegenerate braided fusion categories and the Duskin nerve.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.NondegenerateGroupoid
import Canon.Lemmas.Links3.HigherCategory.DuskinNerve
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.NondegenerateSpace
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-!
# The superspace of nondegenerate braided fusion categories and the Duskin nerve

The simplices of the superspace `BMF1C^ndeg(sVect)` are pseudofunctors to a 2-groupoid that need not
be strictly unital.  The strictly unital ones are the simplices of the Duskin nerve.  In any simplex
the edges from a vertex to itself can be replaced by identities, along the only isomorphisms that
respect their cells.  The replacement commutes with faces and degeneracies and is joined to the
identity by a homotopy.

## Main results

* `HigherFusion.exists_deformationRetraction_nondegenerateSpace`: the Duskin nerve is a deformation
  retract of the superspace.
* `HigherFusion.exists_isWeakEquivalence_bmfNondegenerate`: the nerve of the category of compatible
  braided equivalences is weakly equivalent to the Duskin nerve.
-/

universe u

open CategoryTheory Bicategory MonoidalCategory.BraidedEquivalenceGroupoid Simplicial SSet
open stdSimplex Published2.DuskinNerve

noncomputable section

namespace HigherFusion

open SVectNondegenerate FurtherProofs.MultifusionClassification

variable {k : Type u} [Field k]

namespace NondegenerateSimplex

section Normal

variable {ι : Type} [Preorder ι]

/-- The edges from a vertex to itself are identities, and so are the cells on them. -/
def IsNormal (x : NondegenerateSimplex k ι) : Prop :=
  ∀ i, ∃ h : x.edge (le_refl i) = Hom.id (x.obj i),
    x.unitIso i = eqToIso (congrArg Hom.toEquivalence h)

/-- An edge that is the edge from its first vertex to itself is isomorphic to the identity. -/
def unitEdge {A : SVectNondegenerate k} {g : Hom A A}
    (u : Hom.toEquivalence g ≅ 𝟙 A.toBraidedFusionCat) (z : Σ B, Hom A B) (h : z = ⟨A, g⟩) :
    Σ F : A.toBraidedFusionCat ⟶ z.1.toBraidedFusionCat, F ≅ Hom.toEquivalence z.2 :=
  h ▸ ⟨𝟙 A.toBraidedFusionCat, u.symm⟩

open Classical in
/-- The identity in place of an edge from a vertex labelled `1` that is the same as the edge from
this vertex to itself; any other edge is kept. -/
def normalEdge (s : ι → Fin 2) (x : NondegenerateSimplex k ι) {i j : ι} (p : i ≤ j) : x.EdgeIso p :=
  if h : s i = 1 ∧ (⟨x.obj j, x.edge p⟩ : Σ B, Hom (x.obj i) B) =
      ⟨x.obj i, x.edge (le_refl i)⟩ then
    unitEdge (g := x.edge (le_refl i)) (x.unitIso i) ⟨x.obj j, x.edge p⟩ h.2
  else ⟨x.hom p, Iso.refl _⟩

/-- A simplex made normal at the vertices that are labelled `1`. -/
def normaliseAt (s : ι → Fin 2) (x : NondegenerateSimplex k ι) : NondegenerateSimplex k ι :=
  x.changeEdges (normalEdge s x)

/-- Without a vertex labelled `1` nothing changes. -/
theorem normaliseAt_of_ne {s : ι → Fin 2} (x : NondegenerateSimplex k ι) (h : ∀ i, s i ≠ 1) :
    normaliseAt s x = x := by
  refine Eq.trans ?_ x.changeEdges_refl
  unfold normaliseAt
  congr 1
  funext i j p
  exact dif_neg fun hc => h i hc.1

/-- In a normal simplex nothing changes. -/
theorem IsNormal.normaliseAt_eq {x : NondegenerateSimplex k ι} (hx : IsNormal x)
    (s : ι → Fin 2) : normaliseAt s x = x := by
  refine Eq.trans ?_ x.changeEdges_refl
  unfold normaliseAt
  congr 1
  funext i j p
  by_cases h : s i = 1 ∧ (⟨x.obj j, x.edge p⟩ : Σ B, Hom (x.obj i) B) =
      ⟨x.obj i, x.edge (le_refl i)⟩
  · refine (dif_pos h).trans ?_
    obtain ⟨h1, h2⟩ := hx i
    have key : ∀ {A : SVectNondegenerate k} {g : Hom A A} (hg : g = Hom.id A) (z : Σ B, Hom A B)
        (h : z = ⟨A, g⟩), unitEdge (eqToIso (congrArg Hom.toEquivalence hg)) z h =
          ⟨Hom.toEquivalence z.2, Iso.refl _⟩ := by
      rintro A g rfl z rfl
      rfl
    rw [h2]
    exact key h1 _ h.2
  · exact dif_neg h

/-- The isomorphism of the edge from a vertex to itself with the identity is determined by its
cell. -/
theorem eq_unitIso (x : NondegenerateSimplex k ι) {i : ι}
    (u : x.hom (le_refl i) ≅ 𝟙 (x.obj i).toBraidedFusionCat)
    (h : x.comp (le_refl i) (le_refl i) = x.hom (le_refl i) ◁ u.hom ≫ (ρ_ _).hom) :
    u = x.unitIso i :=
  Iso.ext (whiskerLeft_injective _ ((cancel_mono _).1 (h.symm.trans (x.comp_refl_right _))))

/-- A simplex becomes normal when the edges from a vertex to itself are replaced by identities. -/
theorem isNormal_changeEdges (x : NondegenerateSimplex k ι)
    {u : ∀ {i j : ι} (p : i ≤ j), x.EdgeIso p}
    (hu : ∀ i, u (le_refl i) = ⟨𝟙 _, (x.unitIso i).symm⟩) : IsNormal (x.changeEdges u) := by
  intro i
  have h1 : (x.changeEdges u).edge (le_refl i) = Hom.id (x.obj i) := by
    have key : ∀ v : x.EdgeIso (le_refl i), v = ⟨𝟙 _, (x.unitIso i).symm⟩ →
        ∀ hm, ofEquivalence v.1 (Functor.isoWhiskerLeft (x.obj i).embedding
          (asIso (natTrans v.2.hom)) ≪≫ x.iso (le_refl i)) hm = Hom.id (x.obj i) := by
      rintro _ rfl hm
      refine Hom.ext' rfl HEq.rfl (fun _ _ => HEq.rfl) fun e => heq_of_eq ?_
      exact (congrArg ((natTrans (x.unitIso i).inv).app _ ≫ ·) (x.iso_refl i e)).trans
        (congrArg (fun η => (natTrans η).app ((x.obj i).embedding.obj e)) (x.unitIso i).inv_hom_id)
    exact key _ (hu i) _
  refine ⟨h1, ((x.changeEdges u).eq_unitIso _ ?_).symm⟩
  have key : ∀ v : x.EdgeIso (le_refl i), v = ⟨𝟙 _, (x.unitIso i).symm⟩ → ∀ h : v.1 = 𝟙 _,
      v.2.hom ▷ v.1 ≫ x.hom (le_refl i) ◁ v.2.hom ≫ x.comp (le_refl i) (le_refl i) ≫ v.2.inv =
        v.1 ◁ (eqToIso h).hom ≫ (ρ_ _).hom := by
    rintro _ rfl h
    rw [x.comp_refl_right]
    simp
  exact key _ (hu i) (congrArg Hom.toEquivalence h1)

/-- With all vertices labelled `1` the simplex becomes normal. -/
theorem isNormal_normaliseAt {s : ι → Fin 2} (x : NondegenerateSimplex k ι) (h : ∀ i, s i = 1) :
    IsNormal (normaliseAt s x) :=
  x.isNormal_changeEdges fun i => dif_pos ⟨h i, rfl⟩

end Normal

section Diagram

variable {n : ℕ}

theorem eqToHom_val {A B : SVectNondegenerate k} {f g : Hom A B} (h : f = g) :
    (eqToHom h : f ⟶ g).1 = eqToHom (congrArg Hom.toEquivalence h) := by
  subst h
  rfl

/-- In a normal simplex the cells on triangles that are degenerate at the first edge are left
unitors. -/
theorem IsNormal.comp_refl_left_eq {ι : Type} [Preorder ι] {x : NondegenerateSimplex k ι}
    (hx : IsNormal x) {i j : ι} (p : i ≤ j)
    (h : (x.edge (le_refl i)).comp (x.edge p) = (Hom.id _).comp (x.edge p)) :
    x.comp (le_refl i) p = eqToHom (congrArg Hom.toEquivalence h) ≫ (λ_ (x.hom p)).hom := by
  obtain ⟨h1, h2⟩ := hx i
  rw [x.comp_refl_left, h2]
  exact congrArg (· ≫ _) (eqToHom_whiskerRight (congrArg Hom.toEquivalence h1) (x.hom p))

/-- In a normal simplex the cells on triangles that are degenerate at the second edge are right
unitors. -/
theorem IsNormal.comp_refl_right_eq {ι : Type} [Preorder ι] {x : NondegenerateSimplex k ι}
    (hx : IsNormal x) {i j : ι} (p : i ≤ j)
    (h : (x.edge p).comp (x.edge (le_refl j)) = (x.edge p).comp (Hom.id _)) :
    x.comp p (le_refl j) = eqToHom (congrArg Hom.toEquivalence h) ≫ (ρ_ (x.hom p)).hom := by
  obtain ⟨h1, h2⟩ := hx j
  rw [x.comp_refl_right, h2]
  exact congrArg (· ≫ _) (whiskerLeft_eqToHom (x.hom p) (congrArg Hom.toEquivalence h1))

/-- The simplex of the Duskin nerve that a normal simplex is. -/
def toDiagram {x : NondegenerateSimplex k (Fin (n + 1))} (hx : IsNormal x) :
    Diagram (Δ[n] : SSet.{u + 1}) (NondegenerateGroupoid k) where
  obj v := x.obj (v 0)
  map e := x.edge (le_of_edge e)
  comp {_ _ _ e f _} _ := CompatibleCell.isoMk
    (f := (x.edge (le_of_edge e)).comp (x.edge (le_of_edge f)))
    (@asIso _ _ _ _ (x.comp (le_of_edge e) (le_of_edge f)) (isIso_cell _)) fun e' => by
      rw [Hom.comp_iso]
      exact x.comp_iso _ _ e'
  map_id v := (hx (v 0)).choose
  comp_idComp e := Subtype.ext ((hx.comp_refl_left_eq (le_of_edge e)
    (congrArg (Hom.comp · (x.edge (le_of_edge e))) (hx _).choose)).trans
      (congrArg (· ≫ _) (eqToHom_val _).symm))
  comp_compId e := Subtype.ext ((hx.comp_refl_right_eq (le_of_edge e)
    (congrArg ((x.edge (le_of_edge e)).comp ·) (hx _).choose)).trans
      (congrArg (· ≫ _) (eqToHom_val _).symm))
  comp_assoc {_ _ _ _ ab bc cd _ _ _} _ _ _ _ _ _ _ _ _ :=
    Subtype.ext (x.comp_assoc (le_of_edge ab) (le_of_edge bc) (le_of_edge cd))

/-- The tetrahedron with the vertices `i`, `j`, `l` and `m` of a standard simplex. -/
def stdTetrahedron {i j l m : Fin (n + 1)} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) :
    (Δ[n] : SSet.{u}) _⦋3⦌ :=
  objMk ⟨![i, j, l, m], Fin.monotone_iff_le_succ.2 fun k => by fin_cases k <;> assumption⟩

/-- The simplex that a simplex of the Duskin nerve is. -/
def ofDiagram (X : Diagram (Δ[n] : SSet.{u + 1}) (NondegenerateGroupoid k)) :
    NondegenerateSimplex k (Fin (n + 1)) where
  obj i := X.obj (obj₀Equiv.symm i)
  hom p := Hom.toEquivalence (X.map (stdEdge p))
  iso p := Hom.iso (X.map (stdEdge p))
  iso_isMonoidal p := Hom.isMonoidal (X.map (stdEdge p))
  comp p q := (X.comp (stdTriangle p q)).hom.1
  comp_iso p q e := ((X.comp (stdTriangle p q)).hom.2 e).trans (Hom.comp_iso _ _ e)
  comp_assoc p q r := congrArg Subtype.val (X.comp_assoc (stdTriangle q r)
    (stdTriangle (p.trans q) r) (stdTriangle p (q.trans r)) (stdTriangle p q)
    (stdTetrahedron p q r) (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
    (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl))

variable (X : Diagram (Δ[n] : SSet.{u + 1}) (NondegenerateGroupoid k))

/-- The edges of this simplex are the 1-cells of the diagram. -/
theorem edge_ofDiagram {i j : Fin (n + 1)} (p : i ≤ j) :
    (ofDiagram X).edge p = X.map (stdEdge p) :=
  ofEquivalence_toEquivalence (X.map (stdEdge p))

/-- The simplices of the Duskin nerve are normal. -/
theorem isNormal_ofDiagram : IsNormal (ofDiagram X) := by
  intro i
  have h : X.map (stdEdge (le_refl i)) = Hom.id (X.obj (obj₀Equiv.symm i)) :=
    (congrArg X.map (stdEdge_refl i)).trans (X.map_id _)
  refine ⟨(edge_ofDiagram X _).trans h, ((ofDiagram X).eq_unitIso _ ?_).symm⟩
  have h' := congrArg Subtype.val (X.comp_of_eq_compId (stdTriangle (le_refl i) (le_refl i))
    (stdEdge_refl i) (by ext j; fin_cases j <;> rfl)
    (congrArg ((X.map (stdEdge (le_refl i))).comp ·) h))
  refine h'.trans (congrArg (· ≫ _) ((eqToHom_val _).trans ?_))
  exact (whiskerLeft_eqToHom (Hom.toEquivalence (X.map (stdEdge (le_refl i))))
    (congrArg Hom.toEquivalence h)).symm

/-- The 2-cells of diagrams are determined by the isomorphisms of equivalences. -/
theorem iso_heq {A B C A' B' C' : NondegenerateGroupoid k} (hA : A = A') (hB : B = B') (hC : C = C')
    {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C} {f' : A' ⟶ B'} {g' : B' ⟶ C'} {h' : A' ⟶ C'} (hf : f ≍ f')
    (hg : g ≍ g') (hh : h ≍ h') {i : f ≫ g ≅ h} {i' : f' ≫ g' ≅ h'} (hi : i.hom.1 ≍ i'.hom.1) :
    i ≍ i' := by
  subst hA hB hC hf hg hh
  exact heq_of_eq (Iso.ext (Subtype.ext (eq_of_heq hi)))

/-- The simplex of the Duskin nerve is recovered. -/
theorem toDiagram_ofDiagram : toDiagram (isNormal_ofDiagram X) = X := by
  refine Diagram.ext_heq (fun v => congrArg X.obj (obj₀Equiv.symm_apply_apply v)) (fun e => ?_)
    fun {x y z e f g} t => ?_
  · exact (heq_of_eq (edge_ofDiagram X (le_of_edge e))).trans (X.map_heq (stdEdge_edge e))
  · refine HEq.trans ?_ (X.comp_heq (stdTriangle_simplex t))
    have h1 := edge_ofDiagram X (le_of_edge e)
    have h2 := edge_ofDiagram X (le_of_edge f)
    have h3 := edge_ofDiagram X (le_of_edge g)
    exact iso_heq (i := (toDiagram (isNormal_ofDiagram X)).comp t)
      (i' := X.comp (stdTriangle (le_of_edge e) (le_of_edge f))) rfl rfl rfl
      (heq_of_eq h1) (heq_of_eq h2) (heq_of_eq h3) HEq.rfl

end Diagram

variable (k) in
/-- The normal simplices of the superspace. -/
def normalNerve : (nondegenerateSpace k).X.Subcomplex where
  obj _ := {x | IsNormal x}
  map f _ hx i := hx (f.unop.toOrderHom i)

open scoped MonoidalCategory in
variable (k) in
/-- The homotopy that makes the simplices normal, one vertex after the other. -/
def normalHomotopy : (nondegenerateSpace k).X ⊗ Δ[1] ⟶ (nondegenerateSpace k).X where
  app _ := ↾fun p => normaliseAt (stdSimplex.objEquiv p.2).toOrderHom p.1
  naturality _ _ _ := rfl

variable (k) in
/-- The retraction to the normal simplices. -/
def toNormalNerve : (nondegenerateSpace k).X ⟶ normalNerve k where
  app _ := ↾fun x => ⟨normaliseAt (fun _ => 1) x, isNormal_normaliseAt x fun _ => rfl⟩
  naturality _ _ _ := rfl

variable (k) in
/-- The normal simplices are a deformation retract. -/
theorem exists_deformationRetraction : ∃ r : (nondegenerateSpace k).X ⟶ normalNerve k,
    (normalNerve k).ι ≫ r = 𝟙 _ ∧
      Nonempty (SSet.Homotopy (𝟙 (nondegenerateSpace k).X) (r ≫ (normalNerve k).ι)) := by
  refine ⟨toNormalNerve k, ?_, ⟨{ h := normalHomotopy k, h₀ := ?_, h₁ := ?_, rel := ?_ }⟩⟩
  · ext n x
    exact Subtype.ext (IsNormal.normaliseAt_eq x.2 _)
  · ext n x
    exact normaliseAt_of_ne x fun _ => (zero_ne_one : (0 : Fin 2) ≠ 1)
  · ext n x
    rfl
  · ext n x
    exact x.1.2.elim

variable (k) in
/-- The normal simplices are those of the Duskin nerve. -/
def normalNerveIso : (normalNerve k : SSet.{u + 1}) ≅ duskinNerve (NondegenerateGroupoid k) :=
  NatIso.ofComponents (fun n => Equiv.toIso
    { toFun x := toDiagram (n := n.unop.len) x.2
      invFun X := ⟨ofDiagram (n := n.unop.len) X, isNormal_ofDiagram (n := n.unop.len) X⟩
      left_inv _ := rfl
      right_inv X := toDiagram_ofDiagram (n := n.unop.len) X }) fun _ => rfl

/-- The strict composites of a string of equivalences are a normal simplex. -/
theorem isNormal_ofString {ι : Type} [Preorder ι] (x : ι ⥤ SVectNondegenerate k) :
    IsNormal (ofString x) := by
  intro i
  have h : x.map (homOfLE (le_refl i)) = Hom.id (x.obj i) := x.map_id i
  refine ⟨(ofEquivalence_toEquivalence (x.map (homOfLE (le_refl i)))).trans h,
    ((ofString x).eq_unitIso _ ?_).symm⟩
  have key : ∀ {A : SVectNondegenerate k} {f : A ⟶ A} (hf : f = Hom.id A) (w : f = f ≫ f),
      Hom.toEquivalenceComp f f f w =
        Hom.toEquivalence f ◁ (eqToIso (congrArg Hom.toEquivalence hf)).hom ≫ (ρ_ _).hom := by
    rintro A _ rfl w
    refine hom_ext fun X => (natTrans_eqToHom (congrArg Hom.toEquivalence w).symm X).trans ?_
    exact (Category.comp_id _).symm
  exact key h (x.map_comp (homOfLE (le_refl i)) (homOfLE (le_refl i)))

end NondegenerateSimplex

open NondegenerateSimplex

variable (k) in
/-- **The superspace `BMF1C^ndeg(sVect)` is the nerve of a 2-groupoid.**  The Duskin nerve of the
2-groupoid of braided fusion categories with an identification of their Müger centre with `sVect`,
compatible braided equivalences and compatible natural isomorphisms consists of the strictly unital
simplices of the superspace and is a deformation retract of it. -/
theorem exists_deformationRetraction_nondegenerateSpace :
    ∃ (i : duskinNerve (NondegenerateGroupoid k) ⟶ (nondegenerateSpace k).X)
      (r : (nondegenerateSpace k).X ⟶ duskinNerve (NondegenerateGroupoid k)),
      (∀ (n : ℕ) (X : Diagram Δ[n] (NondegenerateGroupoid k)), i.app (.op ⦋n⦌) X = ofDiagram X) ∧
        i ≫ r = 𝟙 _ ∧ Nonempty (SSet.Homotopy (𝟙 (nondegenerateSpace k).X) (r ≫ i)) := by
  obtain ⟨r, hr, h⟩ := exists_deformationRetraction k
  refine ⟨(normalNerveIso k).inv ≫ (normalNerve k).ι, r ≫ (normalNerveIso k).hom,
    fun _ _ => rfl, ?_, ?_⟩
  · rw [Category.assoc, reassoc_of% hr, Iso.inv_hom_id]
  · simpa using h

variable (k) in
/-- **The superspace `BMF1C^ndeg(sVect)` from strings of equivalences.**  The nerve of the category
of compatible braided equivalences is weakly equivalent to the Duskin nerve of the 2-groupoid that
also has the compatible natural isomorphisms, by the map that takes a string to its strict
composites. -/
theorem exists_isWeakEquivalence_bmfNondegenerate :
    ∃ j : (bmfNondegenerate k).X ⟶ duskinNerve (NondegenerateGroupoid k),
      HigherCat.IsWeakEquivalence j ∧
        ∀ (n : ℕ) (x : ComposableArrows (SVectNondegenerate k) n),
          ofDiagram (j.app (.op ⦋n⦌) x) = ofString x := by
  obtain ⟨i, r, hi, hir, ⟨h⟩⟩ := exists_deformationRetraction_nondegenerateSpace k
  let j : (bmfNondegenerate k).X ⟶ duskinNerve (NondegenerateGroupoid k) :=
    { app n := ↾fun x => toDiagram (n := n.unop.len) (isNormal_ofString x)
      naturality _ _ _ := rfl }
  refine ⟨j, ?_, fun _ _ => rfl⟩
  have hw : HigherCat.IsWeakEquivalence i := HigherCat.isWeakEquivalence_of_homotopyInverse i r
    (by rw [hir]) (Quot.sound ⟨h⟩).symm
  refine hw.of_comp_right ?_
  have : j ≫ i = (HigherFusion.ofStrings k).hom := by
    ext n x
    exact hi _ _
  rw [this]
  exact isWeakEquivalence_ofStrings_nondegenerateSpace k

end HigherFusion

end
