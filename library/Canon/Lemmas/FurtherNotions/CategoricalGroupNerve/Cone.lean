/-
Horns in the nerve of a categorical group have fillers.
-/
import Canon.Lemmas.FurtherTheory.FourthInvariant.PullbackFunctoriality
import Canon.Lemmas.TensorCat.Picard.Nerve.SquarePentagon

/-!
# Cones over simplices of a categorical group

Join a new first vertex to a simplex of a categorical group `K`. The edges from the new vertex and
the triangles at it are free data, and they fix the triangles of the simplex, since tensoring with
an object is an equivalence. So cones have no equations, and cones on the faces of a simplex that
agree where they meet come from a cone on the whole.

Every simplex is the base of a cone whose new vertex is joined to the others as a chosen vertex `k`
is. This cone is natural in the faces with the vertex `k`, hence every horn has a filler.

* `FurtherNotions.CategoricalGroupNerve.SimplexCone`: a cone, and `SimplexCone.base` its base.
* `FurtherNotions.CategoricalGroupNerve.SimplexCone.ofApex`: the cone of a simplex at one of its
  vertices.
* `FurtherNotions.CategoricalGroupNerve.exists_filler`: simplices on the faces with the vertex `k` that
  agree on their common faces are the faces of one simplex.
-/

noncomputable section

universe v u

namespace FurtherNotions.CategoricalGroupNerve

open CategoryTheory MonoidalCategory IsCategoricalGroup FurtherTheory.FourthInvariant

/-- A cone over a simplex with vertices `ι` in a monoidal category: an object on the edge from the
apex to each vertex, an object on each edge of the base, and on the triangle that an edge spans with
the apex a morphism from the product of the first two edges to the third. -/
structure SimplexCone (K : Type u) [Category.{v} K] [MonoidalCategory K] (ι : Type)
    [Preorder ι] where
  /-- The object on the edge from the apex to a vertex. -/
  vertex (i : ι) : K
  /-- The object on an edge of the base, with the morphism on its triangle with the apex. -/
  edge (i j : ι) (h : i ≤ j) : Σ E : K, (vertex i ⊗ E ⟶ vertex j)

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [IsCategoricalGroup K]

/-- Every morphism between products with `X` on the left comes from one of the other factors. -/
theorem exists_whiskerLeft_eq (X : K) {A B : K} (f : X ⊗ A ⟶ X ⊗ B) : ∃ g : A ⟶ B, X ◁ g = f :=
  (tensorLeft X).map_surjective f

/-- Every object is a product with a given first factor. -/
theorem exists_rightFactor (A B : K) : ∃ P : K, Nonempty (A ⊗ P ⟶ B) := by
  obtain ⟨Y, ⟨e⟩, -⟩ := exists_tensorInverse A
  exact ⟨Y ⊗ B, ⟨(α_ _ _ _).inv ≫ e.hom ▷ B ≫ (λ_ B).hom⟩⟩

/-- The second factor of `B` as a product with first factor `A`. -/
def rightFactor (A B : K) : K := (exists_rightFactor A B).choose

/-- The morphism from that product to `B`. -/
def rightFactorHom (A B : K) : A ⊗ rightFactor A B ⟶ B := (exists_rightFactor A B).choose_spec.some

namespace SimplexCone

section Base

variable {ι : Type} [Preorder ι] (c : SimplexCone K ι)

/-- Every triangle of the base has a morphism that makes its tetrahedron with the apex commute. -/
theorem exists_triangle {i j l : ι} (p : i ≤ j) (q : j ≤ l) :
    ∃ t : (c.edge i j p).1 ⊗ (c.edge j l q).1 ⟶ (c.edge i l (p.trans q)).1,
      (c.edge i j p).2 ▷ _ ≫ (c.edge j l q).2 =
        (α_ _ _ _).hom ≫ c.vertex i ◁ t ≫ (c.edge i l (p.trans q)).2 := by
  obtain ⟨t, ht⟩ := exists_whiskerLeft_eq (c.vertex i)
    ((α_ _ _ _).inv ≫ (c.edge i j p).2 ▷ _ ≫ (c.edge j l q).2 ≫ inv (c.edge i l (p.trans q)).2)
  exact ⟨t, by simp [ht]⟩

/-- The base of a cone. -/
def base : Simplex K ι where
  edge i j p := (c.edge i j p).1
  triangle p q := (c.exists_triangle p q).choose
  triangle_assoc p q r :=
    square_of_squares₀ (c.exists_triangle q r).choose_spec
      (c.exists_triangle (p.trans q) r).choose_spec (c.exists_triangle p (q.trans r)).choose_spec
      (c.exists_triangle p q).choose_spec
  exists_unit i := by
    obtain ⟨t, ht⟩ : ∃ t, t = (c.exists_triangle (le_refl i) (le_refl i)).choose := ⟨_, rfl⟩
    have h := (c.exists_triangle (le_refl i) (le_refl i)).choose_spec
    rw [← ht] at h ⊢
    obtain ⟨U, hU⟩ := exists_whiskerLeft_eq (c.vertex i)
      ((c.edge i i le_rfl).2 ≫ (ρ_ (c.vertex i)).inv)
    refine ⟨asIso U, (tensorLeft (c.vertex i)).map_injective ?_⟩
    rw [← cancel_epi (α_ _ _ _).hom]
    simp [MonoidalCategory.tensorHom_def, hU, ← reassoc_of% h, ← associator_naturality_middle_assoc]

/-- A morphism that makes the tetrahedron with the apex commute is that of the base. -/
theorem base_triangle_eq {i j l : ι} (p : i ≤ j) (q : j ≤ l)
    {t : (c.edge i j p).1 ⊗ (c.edge j l q).1 ⟶ (c.edge i l (p.trans q)).1}
    (ht : (c.edge i j p).2 ▷ _ ≫ (c.edge j l q).2 =
      (α_ _ _ _).hom ≫ c.vertex i ◁ t ≫ (c.edge i l (p.trans q)).2) : c.base.triangle p q = t := by
  have h := ht.symm.trans (c.exists_triangle p q).choose_spec
  rw [cancel_epi, cancel_mono] at h
  exact (tensorLeft (c.vertex i)).map_injective h.symm

/-- A cone pulled back along a monotone map of vertices. -/
def pullback {κ : Type} [Preorder κ] (f : κ →o ι) : SimplexCone K κ where
  vertex i := c.vertex (f i)
  edge i j p := c.edge (f i) (f j) (f.monotone p)

end Base

section Apex

/-! ### The cone of a simplex at one of its vertices

The edge from the apex to a vertex `i` is the one that a vertex `m i` below both `k` and `i` gives:
the product of the edge from `m i` to `k` with it is the edge from `m i` to `i`. -/

variable {ι : Type} [Preorder ι] (x : Simplex K ι) {k : ι} {m : ι →o ι} (h₁ : ∀ i, m i ≤ i)
  (h₂ : ∀ i, m i ≤ k)

/-- The edge from the apex to a vertex. -/
def apexVertex (i : ι) : K := rightFactor (x.edge (m i) k (h₂ i)) (x.edge (m i) i (h₁ i))

/-- A vertex below `m i` is joined to `i` through the apex. -/
theorem exists_fromBelow {a i : ι} (p : a ≤ m i) :
    ∃ f : x.edge a k (p.trans (h₂ i)) ⊗ apexVertex x h₁ h₂ i ⟶ x.edge a i (p.trans (h₁ i)),
      x.triangle p (h₂ i) ▷ _ ≫ f =
        (α_ _ _ _).hom ≫ x.edge a (m i) p ◁ rightFactorHom _ _ ≫ x.triangle p (h₁ i) :=
  ⟨inv (x.triangle p (h₂ i) ▷ _) ≫
    (α_ _ _ _).hom ≫ x.edge a (m i) p ◁ rightFactorHom _ _ ≫ x.triangle p (h₁ i),
    IsIso.hom_inv_id_assoc _ _⟩

/-- The triangle of a vertex below `m i`, the apex and `i`. -/
def fromBelow {a i : ι} (p : a ≤ m i) :
    x.edge a k (p.trans (h₂ i)) ⊗ apexVertex x h₁ h₂ i ⟶ x.edge a i (p.trans (h₁ i)) :=
  (exists_fromBelow x h₁ h₂ p).choose

/-- These triangles are associative with the edges below `m i`. -/
theorem fromBelow_assoc {a b i : ι} (p : a ≤ b) (q : b ≤ m i) :
    x.triangle p (q.trans (h₂ i)) ▷ _ ≫ fromBelow x h₁ h₂ (p.trans q) =
      (α_ _ _ _).hom ≫ x.edge a b p ◁ fromBelow x h₁ h₂ q ≫ x.triangle p (q.trans (h₁ i)) :=
  square_of_squares₂ (exists_fromBelow x h₁ h₂ q).choose_spec
    (exists_fromBelow x h₁ h₂ (p.trans q)).choose_spec (x.triangle_assoc p q (h₁ i))
      (x.triangle_assoc p q (h₂ i))

/-- An edge from `i` spans a triangle with the apex that is associative over `m i`. -/
theorem exists_apexTriangle {i j : ι} (p : i ≤ j) :
    ∃ f : apexVertex x h₁ h₂ i ⊗ x.edge i j p ⟶ apexVertex x h₁ h₂ j,
      fromBelow x h₁ h₂ (le_refl (m i)) ▷ _ ≫ x.triangle (h₁ i) p =
        (α_ _ _ _).hom ≫ x.edge (m i) k (h₂ i) ◁ f ≫ fromBelow x h₁ h₂ (m.monotone p) := by
  obtain ⟨f, hf⟩ := exists_whiskerLeft_eq (x.edge (m i) k (h₂ i))
    ((α_ _ _ _).inv ≫ fromBelow x h₁ h₂ (le_refl (m i)) ▷ _ ≫ x.triangle (h₁ i) p ≫
      inv (fromBelow x h₁ h₂ (m.monotone p)))
  exact ⟨f, by simp [hf]⟩

/-- The triangle that an edge spans with the apex. -/
def apexTriangle {i j : ι} (p : i ≤ j) :
    apexVertex x h₁ h₂ i ⊗ x.edge i j p ⟶ apexVertex x h₁ h₂ j :=
  (exists_apexTriangle x h₁ h₂ p).choose

/-- These triangles are associative over every vertex below `m i`. -/
theorem apexTriangle_assoc {a i j : ι} (q : a ≤ m i) (p : i ≤ j) :
    fromBelow x h₁ h₂ q ▷ _ ≫ x.triangle (q.trans (h₁ i)) p =
      (α_ _ _ _).hom ≫ x.edge a k (q.trans (h₂ i)) ◁ apexTriangle x h₁ h₂ p ≫
        fromBelow x h₁ h₂ (q.trans (m.monotone p)) :=
  square_of_squares₁ (exists_apexTriangle x h₁ h₂ p).choose_spec (x.triangle_assoc q (h₁ i) p)
    (fromBelow_assoc x h₁ h₂ q (m.monotone p)) (fromBelow_assoc x h₁ h₂ q le_rfl)

/-- The cone over a simplex whose apex is joined to the vertices as the vertex `k` is. -/
def ofApex : SimplexCone K ι where
  vertex := apexVertex x h₁ h₂
  edge i j p := ⟨x.edge i j p, apexTriangle x h₁ h₂ p⟩

/-- Its base is the simplex. -/
theorem base_ofApex : (ofApex x h₁ h₂).base = x :=
  Simplex.ext_triangle rfl fun {i _ _} p q => heq_of_eq <| base_triangle_eq _ p q <|
    square_of_squares₀ (x.triangle_assoc (h₁ i) p q) (apexTriangle_assoc x h₁ h₂ (m.monotone p) q)
      (apexTriangle_assoc x h₁ h₂ le_rfl (p.trans q)) (apexTriangle_assoc x h₁ h₂ le_rfl p)

end Apex

section Glue

variable {ι : Type} [LinearOrder ι] {k : ι}

/-- The lower of a vertex and `k`, on a set of vertices with `k` in it. -/
def meet {p : ι → Prop} (hk : p k) : {i // p i} →o {i // p i} where
  toFun i := ⟨min i.1 k, by rcases min_choice i.1 k with h | h <;> rw [h]; exacts [i.2, hk]⟩
  monotone' _ _ h := min_le_min_right k h

/-- The cone at the vertex `k` over a simplex on a set of vertices with `k` in it. -/
def ofVertex {p : ι → Prop} (hk : p k) (x : Simplex K {i // p i}) : SimplexCone K {i // p i} :=
  ofApex x (k := ⟨k, hk⟩) (m := meet hk) (fun _ => min_le_left _ _) fun _ => min_le_right _ _

/-- The inclusion of the vertices other than `j` and `j'` in those other than `j`. -/
abbrev inclLeft (j j' : ι) : {i // i ≠ j ∧ i ≠ j'} →o {i // i ≠ j} :=
  (Subtype.orderEmbedding fun _ h => h.1).toOrderHom

/-- The inclusion of the vertices other than `j` and `j'` in those other than `j'`. -/
abbrev inclRight (j j' : ι) : {i // i ≠ j ∧ i ≠ j'} →o {i // i ≠ j'} :=
  (Subtype.orderEmbedding fun _ h => h.2).toOrderHom

/-- **Cones glue**: cones on the faces opposite to the vertices other than `k` that agree on the
common faces come from one cone. -/
theorem exists_glue (c : ∀ j, j ≠ k → SimplexCone K {i : ι // i ≠ j})
    (hc : ∀ j j' hj hj', (c j hj).pullback (inclLeft j j') = (c j' hj').pullback (inclRight j j')) :
    ∃ d : SimplexCone K ι, ∀ j hj, d.pullback (OrderHom.Subtype.val _) = c j hj := by
  have hv (i : ι) : ∃ P, ∀ j hj (h : i ≠ j), (c j hj).vertex ⟨i, h⟩ = P := by
    by_cases h : ∃ j, j ≠ k ∧ i ≠ j
    · obtain ⟨j, hj, hi⟩ := h
      exact ⟨(c j hj).vertex ⟨i, hi⟩, fun j' hj' h' =>
        congrArg (fun b : SimplexCone K {i // i ≠ j' ∧ i ≠ j} => b.vertex ⟨i, h', hi⟩)
          (hc j' j hj' hj)⟩
    · exact ⟨𝟙_ K, fun j hj hi => (h ⟨j, hj, hi⟩).elim⟩
  choose P hP using hv
  have he (j : ι) (hj : j ≠ k) : ∃ e : ∀ a b : {i // i ≠ j}, a ≤ b → Σ E : K, (P a ⊗ E ⟶ P b),
      c j hj = ⟨fun i => P i, e⟩ := by
    obtain ⟨b, hb⟩ : ∃ b, b = c j hj := ⟨_, rfl⟩
    have h : b.vertex = fun i : {i // i ≠ j} => P i := funext fun i => by rw [hb, hP i j hj i.2]
    rw [← hb]
    obtain ⟨v, e⟩ := b
    obtain rfl : v = _ := h
    exact ⟨e, rfl⟩
  choose e he using he
  have agree (j j' : ι) (hj : j ≠ k) (hj' : j' ≠ k) {a b : ι} (p : a ≤ b) (ha : a ≠ j) (hb : b ≠ j)
      (ha' : a ≠ j') (hb' : b ≠ j') : e j hj ⟨a, ha⟩ ⟨b, hb⟩ p = e j' hj' ⟨a, ha'⟩ ⟨b, hb'⟩ p := by
    have h := hc j j' hj hj'
    rw [he, he] at h
    injection h with _ h
    exact congrFun (congrFun (congrFun h ⟨a, ha, ha'⟩) ⟨b, hb, hb'⟩) p
  have hE (a b : ι) (p : a ≤ b) : ∃ E : Σ E : K, (P a ⊗ E ⟶ P b),
      ∀ j hj (ha : a ≠ j) (hb : b ≠ j), e j hj ⟨a, ha⟩ ⟨b, hb⟩ p = E := by
    by_cases h : ∃ j, j ≠ k ∧ a ≠ j ∧ b ≠ j
    · obtain ⟨j, hj, ha, hb⟩ := h
      exact ⟨_, fun j' hj' ha' hb' => agree j' j hj' hj p ha' hb' ha hb⟩
    · exact ⟨⟨_, rightFactorHom _ _⟩, fun j hj ha hb => (h ⟨j, hj, ha, hb⟩).elim⟩
  choose E hE using hE
  refine ⟨⟨P, E⟩, fun j hj => ?_⟩
  rw [he]
  exact congrArg (SimplexCone.mk _) (funext fun a => funext fun b => funext fun p =>
    (hE a b p j hj a.2 b.2).symm)

end Glue

end SimplexCone

open SimplexCone in
/-- **Horns have fillers**: simplices on the faces opposite to the vertices other than `k` that
agree on the common faces are faces of one simplex. -/
theorem exists_filler {ι : Type} [LinearOrder ι] {k : ι}
    (x : ∀ j, j ≠ k → Simplex K {i : ι // i ≠ j})
    (hx : ∀ j j' hj hj', (x j hj).pullback (inclLeft j j') = (x j' hj').pullback (inclRight j j')) :
    ∃ y : Simplex K ι, ∀ j hj, y.pullback (OrderHom.Subtype.val _) = x j hj := by
  obtain ⟨d, hd⟩ := exists_glue (fun j hj => ofVertex hj.symm (x j hj)) fun j j' hj hj' =>
    congrArg (ofVertex (p := fun i => i ≠ j ∧ i ≠ j') ⟨hj.symm, hj'.symm⟩) (hx j j' hj hj')
  exact ⟨d.base, fun j hj => (congrArg base (hd j hj)).trans (base_ofApex _ _ _)⟩

end FurtherNotions.CategoricalGroupNerve

end
