/-
Plain graded sums of triangulations with a functional of the values on a set.
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.RimTriangulation

/-!
# Plain graded sums of triangulations with a rim functional

The labels of an edge of a triangulation are those of its degree, the states of a triangle those
of its labels, and the sum of the products of the weights carries a functional of the labels and
states at the middles.  For named vertices the sum depends only on the names, on their order on
the edges and on the signs by names.

## Main definitions

* `FieldTheoryResults.HQFTComparison.rimValue`: the sum.
* `FieldTheoryResults.HQFTComparison.nameSum`: the sum by names.

## Main results

* `FieldTheoryResults.HQFTComparison.rimValue_eq_nameSum`: the two sums agree.
* `FieldTheoryResults.HQFTComparison.rimValue_congr`: named triangulations with the same ordered faces.
* `FieldTheoryResults.HQFTComparison.rimValue_trans_homeomorph`: homeomorphisms that fix the set.
-/

open Function Set StateSum PreAbstractSimplicialComplex
open FieldTheoryResults.RimSystem (IsRimFunctional edgePoint trianglePoint injective_edgePoint
  injective_trianglePoint)
open scoped Classical

noncomputable section

namespace FieldTheoryResults.HQFTComparison

/-- A triangulation with names for its vertices. -/
structure NamedTriangulation (W : Type) [TopologicalSpace W] (V : Type*) where
  /-- The triangulation. -/
  T : TriangulationB W
  /-- The names of the vertices. -/
  name : Fin T.numVertices ↪ V

namespace NamedTriangulation

variable {W : Type} [TopologicalSpace W] {V : Type*}

/-- The faces by names, with the empty one. -/
def faces [DecidableEq V] (p : NamedTriangulation W V) : Set (Finset V) :=
  {t | ∃ u : Finset (Fin p.T.numVertices), (u = ∅ ∨ u ∈ p.T.faces) ∧ u.image p.name = t}

/-- The order of the vertices by names. -/
def Before (p : NamedTriangulation W V) (x y : V) : Prop :=
  ∃ i j, p.name i = x ∧ p.name j = y ∧ i < j

/-- The degrees of the edges for degrees of pairs of names. -/
def degrees {G : Type*} (p : NamedTriangulation W V) (D : V → V → G) :
    Fin p.T.numVertices → Fin p.T.numVertices → G :=
  fun i j => D (p.name i) (p.name j)

/-- The barycentric coordinates by names. -/
def coord (p : NamedTriangulation W V) (x : p.T.complex.stdRealization) : V → ℝ :=
  Function.extend p.name x.1 fun _ => 0

/-- Points with the same coordinates by names are one point. -/
def Coincide (p q : NamedTriangulation W V) : Prop :=
  ∀ x y, p.coord x = q.coord y → p.T.toHomeomorph x = q.T.toHomeomorph y

private theorem Coincide.symm {p q : NamedTriangulation W V} (h : Coincide p q) : Coincide q p :=
  fun y x e => (h x y e.symm).symm

private theorem coord_name (p : NamedTriangulation W V) (x : p.T.complex.stdRealization)
    (a : Fin p.T.numVertices) : p.coord x (p.name a) = x.1 a :=
  p.name.injective.extend_apply _ _ a

private theorem before_iff (p : NamedTriangulation W V) (i j : Fin p.T.numVertices) :
    p.Before (p.name i) (p.name j) ↔ i < j := by
  refine ⟨?_, fun h => ⟨i, j, rfl, rfl, h⟩⟩
  rintro ⟨i', j', hi, hj, h⟩
  rwa [p.name.injective hi, p.name.injective hj] at h

private theorem Before.not_before {p : NamedTriangulation W V} {x y : V} (h : p.Before x y) :
    ¬p.Before y x := by
  obtain ⟨i, j, rfl, rfl, h⟩ := h
  exact fun h' => lt_asymm h ((p.before_iff _ _).1 h')

private theorem before_or_before {p : NamedTriangulation W V} {x y : V}
    (hx : ∃ a, p.name a = x) (hy : ∃ a, p.name a = y) (hne : x ≠ y) :
    p.Before x y ∨ p.Before y x := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  have hij : i ≠ j := fun e => hne (by rw [e])
  rcases lt_or_gt_of_ne hij with h | h
  · exact Or.inl ⟨i, j, rfl, rfl, h⟩
  · exact Or.inr ⟨j, i, rfl, rfl, h⟩

private theorem singleton_mem_faces_iff [DecidableEq V] {p : NamedTriangulation W V} {x : V} :
    {x} ∈ p.faces ↔ ∃ a, p.name a = x := by
  constructor
  · rintro ⟨u, -, e⟩
    have hx : x ∈ u.image p.name := by
      rw [e]
      exact Finset.mem_singleton_self x
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hx
    exact ⟨a, ha⟩
  · rintro ⟨a, rfl⟩
    exact ⟨{a}, Or.inr (p.T.complex.singleton_mem a), Finset.image_singleton _ _⟩

private theorem mem_faces_of_subset [DecidableEq V] (p : NamedTriangulation W V) {s t : Finset V}
    (ht : t ∈ p.faces) (hst : s ⊆ t) : s ∈ p.faces := by
  obtain ⟨u, hu, rfl⟩ := ht
  obtain ⟨v, hv, rfl⟩ := Finset.subset_image_iff.1 hst
  refine ⟨v, ?_, rfl⟩
  rcases v.eq_empty_or_nonempty with h | h
  · exact Or.inl h
  · have hu' := hu.resolve_left (h.mono hv).ne_empty
    right
    exact (p.T.complex.isRelLowerSet_faces hu').2 hv h

private theorem image_name_mem_faces [DecidableEq V] (p : NamedTriangulation W V)
    (s : p.T.Simplex 3) : s.1.image p.name ∈ p.faces :=
  ⟨s.1, Or.inr s.2.1, rfl⟩

end NamedTriangulation

/-- A function of quadruples carried along a map, zero off the image. -/
def push {U V : Type*} (φ : U → V) (f : (Fin 4 → U) → ℤ) : (Fin 4 → V) → ℤ :=
  Function.extend (fun g : Fin 4 → U => φ ∘ g) f fun _ => 0

/-- The signs of the orderings of the tetrahedra, zero at the other quadruples. -/
def signedTuples {W : Type} [TopologicalSpace W] (T : TriangulationB W)
    (ε : T.Simplex 3 → ℤˣ) : (Fin 4 → Fin T.numVertices) → ℤ :=
  Function.extend (fun y : T.Simplex 3 × Equiv.Perm (Fin 4) => y.1.vertex ∘ y.2)
    (fun y => (Equiv.Perm.sign y.2 : ℤ) * (ε y.1 : ℤ)) fun _ => 0

private theorem injective_vertex_comp {W : Type} [TopologicalSpace W] (T : TriangulationB W) :
    Injective fun y : T.Simplex 3 × Equiv.Perm (Fin 4) => y.1.vertex ∘ y.2 := by
  rintro ⟨σ, π⟩ ⟨τ, ρ⟩ h'
  have h : σ.vertex ∘ π = τ.vertex ∘ ρ := h'
  have hr : ∀ σ : T.Simplex 3, Set.range σ.vertex = (σ.1 : Set (Fin T.numVertices)) :=
    fun σ => Finset.range_orderEmbOfFin σ.1 σ.2.2
  obtain rfl : σ = τ := Subtype.ext (Finset.coe_injective
    ((hr σ).symm.trans ((π.surjective.range_comp _).symm.trans
      ((congrArg Set.range h).trans ((ρ.surjective.range_comp _).trans (hr τ))))))
  obtain rfl : π = ρ := Equiv.ext fun i =>
    (σ.1.orderEmbOfFin σ.2.2).injective (congrFun h i)
  rfl

private theorem push_signedTuples_vertex_comp {W : Type} [TopologicalSpace W]
    {T : TriangulationB W} {V : Type*} {φ : Fin T.numVertices ↪ V} {ε : T.Simplex 3 → ℤˣ}
    (σ : T.Simplex 3) (π : Equiv.Perm (Fin 4)) :
    push φ (signedTuples T ε) (φ ∘ σ.vertex ∘ π) = (Equiv.Perm.sign π : ℤ) * (ε σ : ℤ) := by
  have h : push φ (signedTuples T ε) (φ ∘ σ.vertex ∘ π) = signedTuples T ε (σ.vertex ∘ π) :=
    φ.injective.comp_left.extend_apply _ _ (σ.vertex ∘ π)
  exact h.trans ((injective_vertex_comp T).extend_apply _ _ (σ, π))

variable {W : Type} [TopologicalSpace W] {G : Type*} {k : Type*} [Field k] {J I₀ : Type*}
  (gp gn : TetWeights k J I₀) (col : G → Finset J) (st : J → J → J → Finset I₀) (d : J → k) (c : k)

/-- The ordered edges of a triangulation are finitely many. -/
instance fintypeOrdEdge (T : TriangulationB W) :
    Fintype T.complex.toPreAbstractSimplicialComplex.OrdEdge :=
  have : Finite T.complex.toPreAbstractSimplicialComplex.OrdEdge := Subtype.finite
  Fintype.ofFinite _

/-- The ordered triangles of a triangulation are finitely many. -/
instance fintypeOrdTriangle (T : TriangulationB W) :
    Fintype T.complex.toPreAbstractSimplicialComplex.OrdTriangle :=
  have : Finite T.complex.toPreAbstractSimplicialComplex.OrdTriangle := Subtype.finite
  Fintype.ofFinite _

/-- The ordered tetrahedra of a triangulation are finitely many. -/
instance fintypeOrdTetrahedron (T : TriangulationB W) :
    Fintype T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron :=
  have : Finite T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron := Subtype.finite
  Fintype.ofFinite _

/-- **The plain graded sum of a triangulation with a functional.** A tetrahedron is positive when
its sign is `-1`, as in `Filling.value`. -/
def rimValue [Nonempty J] [Nonempty I₀] (Φ : (W → J) → (W → I₀) → k) (T : TriangulationB W)
    (ε : T.Simplex 3 → ℤˣ) (h : Fin T.numVertices → Fin T.numVertices → G) : k :=
  c⁻¹ ^ T.numVertices *
    ∑ l ∈ Fintype.piFinset fun e : T.complex.toPreAbstractSimplicialComplex.OrdEdge =>
        col (h e.1.1 e.1.2),
      (∏ e, d (l e)) *
        ∑ s ∈ Fintype.piFinset fun f : T.complex.toPreAbstractSimplicialComplex.OrdTriangle =>
            st (l f.edge0) (l f.edge1) (l f.edge2),
          Φ (extend (edgePoint T) l fun _ => Classical.arbitrary J)
              (extend (trianglePoint T) s fun _ => Classical.arbitrary I₀) *
            ∏ x : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
              tetScalar gp gn (T.signedOrderings fun s => -ε s) l s x

section Names

variable (p : NamedTriangulation W ℕ)

/-- An edge by the names of its ends, in order. -/
def edgeKey (e : p.T.complex.toPreAbstractSimplicialComplex.OrdEdge) : ℕ × ℕ :=
  (p.name e.1.1, p.name e.1.2)

/-- A triangle by the names of its vertices, in order. -/
def triangleKey (f : p.T.complex.toPreAbstractSimplicialComplex.OrdTriangle) : ℕ × ℕ × ℕ :=
  (p.name f.1.1, p.name f.1.2.1, p.name f.1.2.2)

/-- The names of the edges. -/
def edgeKeys : Finset (ℕ × ℕ) :=
  Finset.univ.image (edgeKey p)

/-- The names of the triangles. -/
def triangleKeys : Finset (ℕ × ℕ × ℕ) :=
  Finset.univ.image (triangleKey p)

/-- The names of the tetrahedra. -/
def tetKeys : Finset (Fin 4 → ℕ) :=
  Finset.univ.image fun x : p.T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron =>
    ⇑p.name ∘ x.toFun

theorem injective_edgeKey : Injective (edgeKey p) := fun _ _ h =>
  Subtype.ext (Prod.ext (p.name.injective (congrArg Prod.fst h))
    (p.name.injective (congrArg Prod.snd h)))

theorem injective_triangleKey : Injective (triangleKey p) := fun _ _ h =>
  Subtype.ext (Prod.ext (p.name.injective (congrArg Prod.fst h))
    (Prod.ext (p.name.injective (congrArg (fun y => y.2.1) h))
      (p.name.injective (congrArg (fun y => y.2.2) h))))

theorem injective_name_comp_toFun : Injective
    fun x : p.T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron => ⇑p.name ∘ x.toFun :=
  fun x y h => by
    have e : ∀ i, x.toFun i = y.toFun i := fun i => p.name.injective (congrFun h i)
    exact Subtype.ext (Prod.ext (e 0) (Prod.ext (e 1) (Prod.ext (e 2) (e 3))))

variable {p}

theorem mem_faces_image_iff {s : Finset (Fin p.T.numVertices)} (hs : s.Nonempty) :
    s.image p.name ∈ p.faces ↔ s ∈ p.T.faces := by
  refine ⟨?_, fun h => ⟨s, Or.inr h, rfl⟩⟩
  rintro ⟨u, hu, e⟩
  obtain rfl : u = s := Finset.image_injective p.name.injective e
  exact hu.resolve_left hs.ne_empty

/-- The names of the edges are the ordered pairs of names spanning faces. -/
theorem mem_edgeKeys {x : ℕ × ℕ} :
    x ∈ edgeKeys p ↔ p.Before x.1 x.2 ∧ {x.1, x.2} ∈ p.faces := by
  simp only [edgeKeys, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨(p.before_iff _ _).2 e.2.1, ⟨_, Or.inr e.2.2, by simp [edgeKey]⟩⟩
  · obtain ⟨x, y⟩ := x
    rintro ⟨⟨i, j, rfl, rfl, hij⟩, hm⟩
    exact ⟨⟨(i, j), hij, (mem_faces_image_iff ⟨i, by simp⟩).1 (by simpa using hm)⟩, rfl⟩

/-- The names of the triangles are the ordered triples of names spanning faces. -/
theorem mem_triangleKeys {x : ℕ × ℕ × ℕ} : x ∈ triangleKeys p ↔
    p.Before x.1 x.2.1 ∧ p.Before x.2.1 x.2.2 ∧ {x.1, x.2.1, x.2.2} ∈ p.faces := by
  simp only [triangleKeys, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨(p.before_iff _ _).2 f.2.1, (p.before_iff _ _).2 f.2.2.1,
      ⟨_, Or.inr f.2.2.2, by simp [triangleKey]⟩⟩
  · obtain ⟨x, y, z⟩ := x
    rintro ⟨⟨i, j, rfl, rfl, hij⟩, ⟨j', l, hj, rfl, hjl⟩, hm⟩
    obtain rfl := p.name.injective hj
    exact ⟨⟨(i, j', l), hij, hjl, (mem_faces_image_iff ⟨i, by simp⟩).1 (by simpa using hm)⟩, rfl⟩

/-- The names of the tetrahedra are the ordered quadruples of names spanning faces. -/
theorem mem_tetKeys {g : Fin 4 → ℕ} : g ∈ tetKeys p ↔
    (∀ i j, i < j → p.Before (g i) (g j)) ∧ Finset.univ.image g ∈ p.faces := by
  simp only [tetKeys, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, rfl⟩
    have hx : StrictMono x.toFun := Fin.strictMono_iff_lt_succ.2 fun i => by
      fin_cases i
      exacts [x.2.1, x.2.2.1, x.2.2.2.1]
    obtain ⟨s, hs⟩ := TriangulationB.exists_simplex_toFun x
    refine ⟨fun i j hij => (p.before_iff _ _).2 (hx hij), ?_⟩
    rw [← Finset.image_image, ← hs]
    exact p.image_name_mem_faces s
  · rintro ⟨hord, hm⟩
    have hex : ∀ i, ∃ a, p.name a = g i := fun i =>
      NamedTriangulation.singleton_mem_faces_iff.1 (p.mem_faces_of_subset hm
        (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem g (Finset.mem_univ i))))
    choose a ha using hex
    have hlt : ∀ i j, i < j → a i < a j := fun i j hij =>
      (p.before_iff _ _).1 (by rw [ha, ha]; exact hord i j hij)
    refine ⟨⟨(a 0, a 1, a 2, a 3), hlt _ _ (by decide), hlt _ _ (by decide), hlt _ _ (by decide),
      (mem_faces_image_iff ⟨a 0, by simp⟩).1 ?_⟩, funext fun i => ?_⟩
    · convert hm using 1
      ext v
      simp [Fin.exists_fin_succ, ha, eq_comm]
    · fin_cases i <;> exact ha _

/-- The weight of a tetrahedron for values on the names, positive when its sign is `-1`. -/
def nameWeight (ω : (Fin 4 → ℕ) → ℤ) (χ : ℕ × ℕ → J) (s : ℕ × ℕ × ℕ → I₀) (g : Fin 4 → ℕ) : k :=
  (if ω g = -1 then gp else gn) (χ (g 0, g 1)) (χ (g 0, g 2)) (χ (g 1, g 2)) (χ (g 2, g 3))
    (χ (g 1, g 3)) (χ (g 0, g 3)) (s (g 1, g 2, g 3)) (s (g 0, g 2, g 3)) (s (g 0, g 1, g 3))
    (s (g 0, g 1, g 2))

/-- The states of a triangle for labels on the names. -/
def nameStates (χ : ℕ × ℕ → J) (x : ℕ × ℕ × ℕ) : Finset I₀ :=
  st (χ (x.2.1, x.2.2)) (χ (x.1, x.2.2)) (χ (x.1, x.2.1))

variable (p) [Nonempty J] [Nonempty I₀]

/-- The labels at the middles of the edges, elsewhere a fixed one. -/
def labelPoints (χ : ℕ × ℕ → J) : W → J :=
  extend (edgePoint p.T) (χ ∘ edgeKey p) fun _ => Classical.arbitrary J

/-- The states at the middles of the triangles, elsewhere a fixed one. -/
def statePoints (s : ℕ × ℕ × ℕ → I₀) : W → I₀ :=
  extend (trianglePoint p.T) (s ∘ triangleKey p) fun _ => Classical.arbitrary I₀

/-- **The sum by names**, with base assignments that matter only off the triangulation. -/
def nameSum (Φ : (W → J) → (W → I₀) → k) (ω : (Fin 4 → ℕ) → ℤ) (D : ℕ → ℕ → G) (bE : ℕ × ℕ → J)
    (bF : ℕ × ℕ × ℕ → I₀) : k :=
  c⁻¹ ^ p.T.numVertices * assignSum (fun x => col (D x.1 x.2)) (edgeKeys p) bE fun χ =>
    (∏ x ∈ edgeKeys p, d (χ x)) * assignSum (nameStates st χ) (triangleKeys p) bF fun s =>
      Φ (labelPoints p χ) (statePoints p s) * ∏ g ∈ tetKeys p, nameWeight gp gn ω χ s g

/-- **The sum of a named triangulation is the sum by names.** -/
theorem rimValue_eq_nameSum (Φ : (W → J) → (W → I₀) → k) (ε : p.T.Simplex 3 → ℤˣ)
    (D : ℕ → ℕ → G) (bE : ℕ × ℕ → J) (bF : ℕ × ℕ × ℕ → I₀) :
    rimValue gp gn col st d c Φ p.T ε (p.degrees D) =
      nameSum gp gn col st d c p Φ (push p.name (signedTuples p.T ε)) D bE bF := by
  rw [rimValue, nameSum]
  refine congrArg _ (Eq.symm ?_)
  refine (assignSum_image (W := ℕ × ℕ) (col := fun x => col (D x.1 x.2)) (E := edgeKeys p)
    (b := bE) (S := Finset.univ) (injective_edgeKey p).injOn
    (by unfold edgeKeys; congr; exact Subsingleton.elim _ _)
    (fun e => col (p.degrees D e.1.1 e.1.2)) (fun _ _ => rfl) (fun _ => Classical.arbitrary J)
    (H := fun l => (∏ e, d (l e)) *
      ∑ s ∈ Fintype.piFinset fun f : p.T.complex.toPreAbstractSimplicialComplex.OrdTriangle =>
          st (l f.edge0) (l f.edge1) (l f.edge2),
        Φ (extend (edgePoint p.T) l fun _ => Classical.arbitrary J)
            (extend (trianglePoint p.T) s fun _ => Classical.arbitrary I₀) *
          ∏ x : p.T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
            tetScalar gp gn (p.T.signedOrderings fun s => -ε s) l s x)
    fun χ _ _ => ?_).trans (by simp only [Finset.mem_univ, if_true])
  simp only [Finset.mem_univ, if_true]
  refine congrArg₂ (· * ·) (Finset.prod_image (injective_edgeKey p).injOn) ?_
  refine (assignSum_image (W := ℕ × ℕ × ℕ) (col := nameStates st χ) (E := triangleKeys p)
    (b := bF) (S := Finset.univ) (injective_triangleKey p).injOn
    (by unfold triangleKeys; congr; exact Subsingleton.elim _ _)
    (fun f => st (χ (edgeKey p f.edge0)) (χ (edgeKey p f.edge1)) (χ (edgeKey p f.edge2)))
    (fun _ _ => rfl) (fun _ => Classical.arbitrary I₀)
    (H := fun s => Φ (extend (edgePoint p.T) (χ ∘ edgeKey p) fun _ => Classical.arbitrary J)
        (extend (trianglePoint p.T) s fun _ => Classical.arbitrary I₀) *
      ∏ x : p.T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
        tetScalar gp gn (p.T.signedOrderings fun s => -ε s) (χ ∘ edgeKey p) s x)
    fun s _ _ => ?_).trans (by simp only [Finset.mem_univ, if_true, comp_def])
  simp only [Finset.mem_univ, if_true]
  rw [tetKeys, Finset.prod_image (injective_name_comp_toFun p).injOn]
  refine congrArg _ (Finset.prod_congr rfl fun x _ => ?_)
  obtain ⟨σ, hσ⟩ := TriangulationB.exists_simplex_toFun x
  have hv : x.toFun = σ.vertex := Finset.orderEmbOfFin_unique σ.2.2 (fun i => by simp [hσ])
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; exacts [x.2.1, x.2.2.1, x.2.2.2.1])
  have hω : push p.name (signedTuples p.T ε) (⇑p.name ∘ x.toFun) = (ε σ : ℤ) := by
    rw [hv]
    simpa using push_signedTuples_vertex_comp (φ := p.name) (ε := ε) σ 1
  have hiff : x.toFun ∈ p.T.signedOrderings (fun s => -ε s) ↔
      push p.name (signedTuples p.T ε) (⇑p.name ∘ x.toFun) = -1 := by
    rw [TriangulationB.toFun_mem_signedOrderings_iff _ x σ hσ, hω]
    rcases Int.units_eq_one_or (ε σ) with e | e <;> simp [e]
  simp only [tetScalar, nameWeight, hiff]
  rfl

end Names

section Congruence

variable [Nonempty J] [Nonempty I₀] {p q : NamedTriangulation W ℕ}

omit [Nonempty J] [Nonempty I₀] in
/-- Middles with equal names are one point in triangulations that coincide. -/
theorem map_barycenter_eq {n : ℕ} (hco : NamedTriangulation.Coincide p q)
    {f : Fin n → Fin p.T.numVertices} {f' : Fin n → Fin q.T.numVertices}
    (h : ∀ i, p.name (f i) = q.name (f' i)) [NeZero n]
    {hz : (stdSimplex.map f stdSimplex.barycenter : Fin p.T.numVertices → ℝ) ∈
      p.T.complex.stdRealization}
    {hz' : (stdSimplex.map f' stdSimplex.barycenter : Fin q.T.numVertices → ℝ) ∈
      q.T.complex.stdRealization} :
    p.T.toHomeomorph ⟨_, hz⟩ = q.T.toHomeomorph ⟨_, hz'⟩ := by
  have key : ∀ (r : NamedTriangulation W ℕ) (g : Fin n → Fin r.T.numVertices) hg (v : ℕ),
      r.coord ⟨(stdSimplex.map g stdSimplex.barycenter : Fin r.T.numVertices → ℝ), hg⟩ v =
        ∑ i, if r.name (g i) = v then (stdSimplex.barycenter : stdSimplex ℝ (Fin n)).1 i
          else 0 := by
    intro r g hg v
    by_cases hv : ∃ a, r.name a = v
    · obtain ⟨a, rfl⟩ := hv
      rw [r.coord_name]
      simp only [r.name.injective.eq_iff]
      rw [← Finset.sum_filter]
      show (stdSimplex.map g stdSimplex.barycenter : Fin r.T.numVertices → ℝ) a = _
      rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
      rfl
    · rw [NamedTriangulation.coord, Function.extend_apply' _ _ _ hv]
      exact (Finset.sum_eq_zero fun i _ => if_neg fun e => hv ⟨_, e⟩).symm
  exact hco _ _ (funext fun v => by rw [key p f hz v, key q f' hz' v]; simp only [h])

omit [Nonempty J] [Nonempty I₀] in
theorem edgePoint_eq_of_key (hco : NamedTriangulation.Coincide p q)
    {e : p.T.complex.toPreAbstractSimplicialComplex.OrdEdge}
    {e' : q.T.complex.toPreAbstractSimplicialComplex.OrdEdge}
    (h : edgeKey q e' = edgeKey p e) : edgePoint q.T e' = edgePoint p.T e :=
  (map_barycenter_eq hco fun i => by
    fin_cases i
    exacts [(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm]).symm

omit [Nonempty J] [Nonempty I₀] in
theorem trianglePoint_eq_of_key (hco : NamedTriangulation.Coincide p q)
    {f : p.T.complex.toPreAbstractSimplicialComplex.OrdTriangle}
    {f' : q.T.complex.toPreAbstractSimplicialComplex.OrdTriangle}
    (h : triangleKey q f' = triangleKey p f) : trianglePoint q.T f' = trianglePoint p.T f :=
  (map_barycenter_eq hco fun i => by
    fin_cases i
    exacts [(congrArg Prod.fst h).symm, (congrArg (fun y => y.2.1) h).symm,
      (congrArg (fun y => y.2.2) h).symm]).symm

omit [TopologicalSpace W] in
/-- The extensions by named points agree where the named points with one value agree. -/
theorem eqOn_extend {κ ι ι' J' : Type*} {B : Set W} {f : ι → W} {f' : ι' → W} {key : ι → κ}
    {key' : ι' → κ} (hf' : ∀ j j', f' j = f' j' → key' j = key' j')
    (h : ∀ i, f i ∈ B → ∃ j, key' j = key i ∧ f' j = f i)
    (h' : ∀ j, f' j ∈ B → ∃ i, key i = key' j ∧ f i = f' j) {χ χ' : κ → J'}
    (hχ : ∀ i, f i ∈ B → χ (key i) = χ' (key i)) (a : J') :
    EqOn (extend f (χ ∘ key) fun _ => a) (extend f' (χ' ∘ key') fun _ => a) B := by
  intro x hx
  simp only [extend_def]
  by_cases he : ∃ i, f i = x
  · have hi := he.choose_spec
    obtain ⟨j, hj, hjx⟩ := h he.choose (by rwa [hi])
    have he' : ∃ j, f' j = x := ⟨j, hjx.trans hi⟩
    rw [dif_pos he, dif_pos he', comp_apply, comp_apply, hχ _ (by rwa [hi]), ← hj,
      hf' he'.choose j (he'.choose_spec.trans (hjx.trans hi).symm)]
  · rw [dif_neg he, dif_neg fun he' => he ?_]
    obtain ⟨i, -, hi⟩ := h' he'.choose (by rwa [he'.choose_spec])
    exact ⟨i, hi.trans he'.choose_spec⟩

/-- **Named triangulations with the same ordered faces have one sum.** -/
theorem rimValue_congr {B : Set W} {Φ : (W → J) → (W → I₀) → k} (hΦ : IsRimFunctional B Φ)
    {ε : p.T.Simplex 3 → ℤˣ} {η : q.T.Simplex 3 → ℤˣ} {D D' : ℕ → ℕ → G}
    (hf : q.faces = p.faces) (hco : NamedTriangulation.Coincide p q)
    (hord : ∀ x y, {x, y} ∈ p.faces → p.Before x y → q.Before x y)
    (hpush : push p.name (signedTuples p.T ε) = push q.name (signedTuples q.T η))
    (hD : ∀ x y, {x, y} ∈ p.faces → D' x y = D x y) :
    rimValue gp gn col st d c Φ q.T η (q.degrees D') =
      rimValue gp gn col st d c Φ p.T ε (p.degrees D) := by
  have hord' : ∀ x y, {x, y} ∈ p.faces → q.Before x y → p.Before x y := by
    intro x y hxy hq
    have hne : x ≠ y := by
      obtain ⟨i, j, rfl, rfl, h⟩ := hq
      exact q.name.injective.ne h.ne
    refine (NamedTriangulation.before_or_before
      (NamedTriangulation.singleton_mem_faces_iff.1
        (p.mem_faces_of_subset hxy (by simp)))
      (NamedTriangulation.singleton_mem_faces_iff.1
        (p.mem_faces_of_subset hxy (by simp))) hne).resolve_right fun h => ?_
    exact hq.not_before (hord y x (Finset.pair_comm x y ▸ hxy) h)
  have hsub : ∀ {s t : Finset ℕ}, t ∈ p.faces → s ⊆ t → s ∈ p.faces := fun ht hst =>
    p.mem_faces_of_subset ht hst
  have hE : edgeKeys q = edgeKeys p := by
    ext ⟨x, y⟩
    rw [mem_edgeKeys, mem_edgeKeys, hf]
    exact and_congr_left fun h => ⟨hord' x y h, hord x y h⟩
  have hF : triangleKeys q = triangleKeys p := by
    ext ⟨x, y, z⟩
    rw [mem_triangleKeys, mem_triangleKeys, hf]
    constructor
    · rintro ⟨h₁, h₂, h⟩
      exact ⟨hord' x y (hsub h (by simp [Finset.insert_subset_iff])) h₁,
        hord' y z (hsub h (by simp)) h₂, h⟩
    · rintro ⟨h₁, h₂, h⟩
      exact ⟨hord x y (hsub h (by simp [Finset.insert_subset_iff])) h₁,
        hord y z (hsub h (by simp)) h₂, h⟩
  have hT : tetKeys q = tetKeys p := by
    ext g
    rw [mem_tetKeys, mem_tetKeys, hf]
    refine and_congr_left fun h => forall_congr' fun i => forall_congr' fun j => ?_
    have hm : ({g i, g j} : Finset ℕ) ∈ p.faces := hsub h (by simp [Finset.insert_subset_iff])
    exact imp_congr_right fun _ => ⟨hord' _ _ hm, hord _ _ hm⟩
  have hV : q.T.numVertices = p.T.numVertices := by
    have : Finset.univ.map q.name = Finset.univ.map p.name := by
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, true_and]
      rw [← NamedTriangulation.singleton_mem_faces_iff,
        ← NamedTriangulation.singleton_mem_faces_iff, hf]
    simpa using congrArg Finset.card this
  rw [rimValue_eq_nameSum gp gn col st d c q Φ η D' (fun _ => Classical.arbitrary J)
      fun _ => Classical.arbitrary I₀,
    rimValue_eq_nameSum gp gn col st d c p Φ ε D (fun _ => Classical.arbitrary J)
      fun _ => Classical.arbitrary I₀, nameSum, nameSum, hE, hF, hT, hpush]
  refine congrArg₂ (· * ·) (congrArg (c⁻¹ ^ ·) hV) ?_
  rw [assignSum_congr_col (col' := fun x => col (D x.1 x.2)) fun x hx => by
    rw [hD _ _ (mem_edgeKeys.1 hx).2]]
  refine assignSum_congr fun χ _ _ => congrArg _ (assignSum_congr fun s _ _ => ?_)
  have hkey : ∀ e, ∃ e',
      edgeKey q e' = edgeKey p e ∧ edgePoint q.T e' = edgePoint p.T e := fun e => by
    obtain ⟨e', -, he'⟩ := Finset.mem_image.1
      (hE.symm ▸ Finset.mem_image_of_mem (edgeKey p) (Finset.mem_univ e) : edgeKey p e ∈ edgeKeys q)
    exact ⟨e', he', edgePoint_eq_of_key hco he'⟩
  have hkey' : ∀ f, ∃ f', triangleKey q f' = triangleKey p f ∧
      trianglePoint q.T f' = trianglePoint p.T f := fun f => by
    obtain ⟨f', -, hf'⟩ := Finset.mem_image.1 (hF.symm ▸
      Finset.mem_image_of_mem (triangleKey p) (Finset.mem_univ f) :
        triangleKey p f ∈ triangleKeys q)
    exact ⟨f', hf', trianglePoint_eq_of_key hco hf'⟩
  refine congrArg (· * _) (hΦ (eqOn_extend ?_ (fun i _ => hkey i) ?_ (fun _ _ => rfl) _).symm
    (eqOn_extend ?_ (fun i _ => hkey' i) ?_ (fun _ _ => rfl) _).symm)
  · exact fun e e' h => congrArg _ (injective_edgePoint q.T h)
  · intro e _
    obtain ⟨e', -, he'⟩ := Finset.mem_image.1
      (hE ▸ Finset.mem_image_of_mem (edgeKey q) (Finset.mem_univ e) : edgeKey q e ∈ edgeKeys p)
    exact ⟨e', he', (edgePoint_eq_of_key hco.symm he')⟩
  · exact fun e e' h => congrArg _ (injective_trianglePoint q.T h)
  · intro e _
    obtain ⟨e', -, he'⟩ := Finset.mem_image.1
      (hF ▸ Finset.mem_image_of_mem (triangleKey q) (Finset.mem_univ e) :
        triangleKey q e ∈ triangleKeys p)
    exact ⟨e', he', (trianglePoint_eq_of_key hco.symm he')⟩

end Congruence

/-- Extensions along points moved by a homeomorphism agree where it fixes the points. -/
theorem eqOn_extend_trans {ι J' : Type*} {B : Set W} (e : W ≃ₜ W) (he : ∀ x ∈ B, e x = x)
    {f : ι → W} (hf : Injective f) (l : ι → J') (a : J') :
    EqOn (extend (e ∘ f) l fun _ => a) (extend f l fun _ => a) B := by
  intro x hx
  by_cases hx' : ∃ i, f i = x
  · obtain ⟨i, rfl⟩ := hx'
    rw [hf.extend_apply]
    conv_lhs => rw [← he (f i) hx]
    exact (e.injective.comp hf).extend_apply l _ i
  · have hn : ¬∃ i, (⇑e ∘ f) i = x := fun ⟨i, hi⟩ =>
      hx' ⟨i, e.injective (hi.trans (he x hx).symm)⟩
    rw [extend_apply' _ _ _ hx', extend_apply' _ _ _ hn]

/-- **A homeomorphism that fixes a set keeps the sums with functionals of the values there.** -/
theorem rimValue_trans_homeomorph [Nonempty J] [Nonempty I₀] {B : Set W}
    {Φ : (W → J) → (W → I₀) → k} (hΦ : IsRimFunctional B Φ) (T : TriangulationB W) (e : W ≃ₜ W)
    (he : ∀ x ∈ B, e x = x) (ε : T.Simplex 3 → ℤˣ)
    (h : Fin T.numVertices → Fin T.numVertices → G) :
    rimValue gp gn col st d c Φ
        (TriangulationB.ofHomeomorph T.complex (T.toHomeomorph.trans e)) ε h =
      rimValue gp gn col st d c Φ T ε h := by
  refine congrArg _ (Finset.sum_congr rfl fun l _ => congrArg _
    (Finset.sum_congr rfl fun s _ => congrArg (· * _) ?_))
  exact hΦ (eqOn_extend_trans e he (injective_edgePoint T) l _)
    (eqOn_extend_trans e he (injective_trianglePoint T) s _)

end FieldTheoryResults.HQFTComparison

end
