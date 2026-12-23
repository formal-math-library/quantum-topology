import Canon.Lemmas.LinkPoly.FoamEvaluation.Binding
import Canon.Lemmas.LinkPoly.FoamEvaluation.Selection
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Order.SymmDiff
import Mathlib.Data.Finset.SymmDiff

/-!
# Kempe moves

A Kempe move exchanges two pigments `a` and `b` on a union of components of their bichrome
surface.  The moves of one colouring form a class with one element for each set of components.

* `GlFoam.Colouring.IsKempeClosed`, `GlFoam.Colouring.kempe`: a union of components and the move.
* `GlFoam.Colouring.componentUnion`: the union of some components.
* `GlFoam.Colouring.sum_mem_of_kempe_classes`: a sum over colourings is the sum of those over the
  classes.
* `GlFoam.Colouring.bichrome_kempe`, `GlFoam.Colouring.bichrome_kempe_left`,
  `GlFoam.Colouring.bichrome_kempe_right`: the bichrome surfaces after a move.
-/

namespace GlFoam

open Triangulation Foam Foam.IsUnitCycle
open scoped symmDiff

variable {α : Type} [DecidableEq α]

namespace Colouring

variable {N : ℕ} {F : Foam α} (c : Colouring N F) (a b : Fin N)

/-- The oriented bichrome surface of two pigments as a weight. -/
def pairWeight (t : Fin F.numTriangles) : ℤ := c.indicator a t - c.indicator b t

/-- The bichrome surface carries the difference of the two indicators. -/
theorem selection_pairWeight : selection F (c.pairWeight a b) = c.bichrome a b := by
  ext t
  unfold selection bichrome pairWeight indicator
  rw [Finset.mem_filter, Finset.mem_filter]
  by_cases ha : a ∈ c.pigments t <;> by_cases hb : b ∈ c.pigments t <;> simp [ha, hb]

/-- Membership of the bichrome surface. -/
theorem mem_bichrome {t : Fin F.numTriangles} :
    t ∈ c.bichrome a b ↔ ¬ (a ∈ c.pigments t ↔ b ∈ c.pigments t) := by
  simp [bichrome]

/-- A union of components of the bichrome surface of `a` and `b`. -/
def IsKempeClosed (A : Finset (Fin F.numTriangles)) : Prop :=
  A ⊆ c.bichrome a b ∧
    ∀ t ∈ A, ∀ u ∈ c.bichrome a b, ∀ k l, F.vertex u k = F.vertex t l → u ∈ A

variable {c a b} {A B : Finset (Fin F.numTriangles)}

/-- Triangles joined across a regular edge have the same pigments and a common vertex. -/
theorem regularAdj_pigments {t u : Fin F.numTriangles} (h : RegularAdj F.vertex t u) :
    c.pigments u = c.pigments t ∧ ∃ k l, F.vertex u k = F.vertex t l := by
  obtain ⟨-, k, l, he, hr⟩ := h
  refine ⟨c.pigments_eq_of_regular hr he.symm, ?_⟩
  rcases ends_of_edge_eq he.symm with ⟨h, -⟩ | ⟨h, -⟩
  · exact ⟨l, k, h⟩
  · exact ⟨l, k + 1, h⟩

/-- A union of components is a union of facets. -/
theorem IsKempeClosed.mem_iff_of_facet_eq (hA : c.IsKempeClosed a b A) {t u : Fin F.numTriangles}
    (h : F.facet t = F.facet u) : t ∈ A ↔ u ∈ A := by
  have key : ∀ {t u}, RegularAdj F.vertex t u → (t ∈ A ↔ u ∈ A) := by
    intro t u h
    obtain ⟨hp, k, l, hkl⟩ := regularAdj_pigments (c := c) h
    constructor
    · intro ht
      refine hA.2 t ht u ?_ k l hkl
      rw [mem_bichrome, hp, ← mem_bichrome]
      exact hA.1 ht
    · intro hu
      refine hA.2 u hu t ?_ l k hkl.symm
      rw [mem_bichrome, ← hp, ← mem_bichrome]
      exact hA.1 hu
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel t u h => exact key h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Pigments which both or neither lie in a set are exchanged without changing it. -/
theorem map_swap_of_iff {s : Finset (Fin N)} (h : a ∈ s ↔ b ∈ s) :
    s.map (Equiv.swap a b).toEmbedding = s := by
  ext i
  simp only [Finset.mem_map_equiv, Equiv.symm_swap]
  rcases eq_or_ne i a with rfl | ha
  · rw [Equiv.swap_apply_left]; exact h.symm
  rcases eq_or_ne i b with rfl | hb
  · rw [Equiv.swap_apply_right]; exact h
  · rw [Equiv.swap_apply_of_ne_of_ne ha hb]

variable (c) in
/-- The facets' pigments after exchanging `a` and `b` on the triangles of `A`. -/
noncomputable def kempePigments (a b : Fin N) (A : Finset (Fin F.numTriangles))
    (f : Facet F.vertex) : Finset (Fin N) := by
  classical exact if ∃ t ∈ A, F.facet t = f then (c.1 f).map (Equiv.swap a b).toEmbedding else c.1 f

/-- The pigments of a triangle after a move. -/
theorem kempePigments_facet (hA : c.IsKempeClosed a b A) (t : Fin F.numTriangles) :
    c.kempePigments a b A (F.facet t) =
      if t ∈ A then (c.pigments t).map (Equiv.swap a b).toEmbedding else c.pigments t := by
  classical
  unfold kempePigments pigments
  refine if_congr ⟨fun ⟨u, hu, h⟩ => (hA.mem_iff_of_facet_eq h).1 hu, fun h => ⟨t, h, rfl⟩⟩
    rfl rfl

variable (c) in
/-- The Kempe move on a union of components: `a` and `b` are exchanged there. -/
noncomputable def kempe (hA : c.IsKempeClosed a b A) : Colouring N F := by
  refine ⟨c.kempePigments a b A, fun f => ?_, fun s hs => ?_⟩
  · unfold kempePigments
    split_ifs
    · rw [Finset.card_map, c.2.1]
    · exact c.2.1 f
  · classical
    rw [kempePigments_facet hA, kempePigments_facet hA, kempePigments_facet hA]
    have e1 := edge_prev hs.1
    have e2 := (edge_prev (isBinding_prev hs.1)).trans e1
    have near : ∀ x y : F.Side, edge F.vertex y = edge F.vertex x → x.1 ∈ A →
        (if y.1 ∈ A then (c.pigments y.1).map (Equiv.swap a b).toEmbedding else c.pigments y.1) =
          (c.pigments y.1).map (Equiv.swap a b).toEmbedding := by
      intro x y he hx
      split_ifs with hy
      · rfl
      · refine (map_swap_of_iff (not_not.1 fun h => hy ?_)).symm
        rcases ends_of_edge_eq he with ⟨h', -⟩ | ⟨h', -⟩
        · exact hA.2 _ hx _ ((mem_bichrome c a b).2 h) y.2 x.2 h'
        · exact hA.2 _ hx _ ((mem_bichrome c a b).2 h) y.2 (x.2 + 1) h'
    have hc : c.pigments (F.prev s).1 ∪ c.pigments (F.prev (F.prev s)).1 = c.pigments s.1 :=
      c.2.2 s hs
    by_cases h : ∃ x : F.Side, edge F.vertex x = edge F.vertex s ∧ x.1 ∈ A
    · obtain ⟨x, hxe, hx⟩ := h
      rw [near x _ (e1.trans hxe.symm) hx, near x _ (e2.trans hxe.symm) hx,
        near x _ hxe.symm hx, ← Finset.map_union, hc]
    · rw [if_neg fun h' => h ⟨_, e1, h'⟩, if_neg fun h' => h ⟨_, e2, h'⟩,
        if_neg fun h' => h ⟨_, rfl, h'⟩, hc]

/-- The pigments of a triangle after a Kempe move. -/
theorem pigments_kempe (hA : c.IsKempeClosed a b A) (t : Fin F.numTriangles) :
    (c.kempe hA).pigments t =
      if t ∈ A then (c.pigments t).map (Equiv.swap a b).toEmbedding else c.pigments t :=
  kempePigments_facet hA t

/-- A pigment other than `a` and `b` stays. -/
theorem mem_pigments_kempe_of_ne (hA : c.IsKempeClosed a b A) {k : Fin N} (hka : k ≠ a)
    (hkb : k ≠ b) (t : Fin F.numTriangles) :
    k ∈ (c.kempe hA).pigments t ↔ k ∈ c.pigments t := by
  rw [pigments_kempe]
  split_ifs
  · simp [Equiv.swap_apply_of_ne_of_ne hka hkb]
  · rfl

/-- The pigment `a` after a move: it changes exactly on `A`. -/
theorem mem_pigments_kempe_left (hA : c.IsKempeClosed a b A) (t : Fin F.numTriangles) :
    a ∈ (c.kempe hA).pigments t ↔ ¬ (a ∈ c.pigments t ↔ t ∈ A) := by
  rw [pigments_kempe]
  split_ifs with h
  · have := (mem_bichrome c a b).1 (hA.1 h)
    simp [h]
    tauto
  · simp [h]

/-- The pigment `b` after a move: it changes exactly on `A`. -/
theorem mem_pigments_kempe_right (hA : c.IsKempeClosed a b A) (t : Fin F.numTriangles) :
    b ∈ (c.kempe hA).pigments t ↔ ¬ (b ∈ c.pigments t ↔ t ∈ A) := by
  rw [pigments_kempe]
  split_ifs with h
  · have := (mem_bichrome c a b).1 (hA.1 h)
    simp [h]
    tauto
  · simp [h]

/-- The bichrome surface of the moved pair stays. -/
theorem bichrome_kempe (hA : c.IsKempeClosed a b A) :
    (c.kempe hA).bichrome a b = c.bichrome a b := by
  ext t
  rw [mem_bichrome, mem_bichrome, mem_pigments_kempe_left, mem_pigments_kempe_right]
  tauto

/-- The bichrome surface of two other pigments stays. -/
theorem bichrome_kempe_of_ne (hA : c.IsKempeClosed a b A) {k l : Fin N} (hka : k ≠ a)
    (hkb : k ≠ b) (hla : l ≠ a) (hlb : l ≠ b) :
    (c.kempe hA).bichrome k l = c.bichrome k l := by
  ext t
  rw [mem_bichrome, mem_bichrome, mem_pigments_kempe_of_ne hA hka hkb,
    mem_pigments_kempe_of_ne hA hla hlb]

/-- The bichrome surface of `a` and another pigment changes exactly on `A`. -/
theorem bichrome_kempe_left (hA : c.IsKempeClosed a b A) {k : Fin N} (hka : k ≠ a)
    (hkb : k ≠ b) : (c.kempe hA).bichrome a k = c.bichrome a k ∆ A := by
  ext t
  rw [mem_bichrome, Finset.mem_symmDiff, mem_bichrome, mem_pigments_kempe_left,
    mem_pigments_kempe_of_ne hA hka hkb]
  tauto

/-- The bichrome surface of `b` and another pigment changes exactly on `A`. -/
theorem bichrome_kempe_right (hA : c.IsKempeClosed a b A) {k : Fin N} (hka : k ≠ a)
    (hkb : k ≠ b) : (c.kempe hA).bichrome b k = c.bichrome b k ∆ A := by
  ext t
  rw [mem_bichrome, Finset.mem_symmDiff, mem_bichrome, mem_pigments_kempe_right,
    mem_pigments_kempe_of_ne hA hka hkb]
  tauto

variable (c a b) in
/-- The two bichrome surfaces with a third pigment differ by the moved one. -/
theorem bichrome_right_eq_symmDiff (k : Fin N) :
    c.bichrome b k = c.bichrome a k ∆ c.bichrome a b := by
  ext t
  simp only [Finset.mem_symmDiff, mem_bichrome]
  tauto

variable (c a b) in
/-- The bichrome surface does not depend on the order of the pigments. -/
theorem bichrome_comm : c.bichrome a b = c.bichrome b a := by
  ext t
  simp only [mem_bichrome]
  tauto

/-- A union of components for the moved colouring is one for the old one. -/
theorem isKempeClosed_kempe_iff (hA : c.IsKempeClosed a b A) :
    (c.kempe hA).IsKempeClosed a b B ↔ c.IsKempeClosed a b B := by
  rw [IsKempeClosed, IsKempeClosed, bichrome_kempe]

/-- Unions of components are closed under symmetric differences. -/
theorem IsKempeClosed.symmDiff (hA : c.IsKempeClosed a b A) (hB : c.IsKempeClosed a b B) :
    c.IsKempeClosed a b (A ∆ B) := by
  refine ⟨fun t ht => ?_, fun t ht u hu k l h => ?_⟩
  · rcases Finset.mem_symmDiff.1 ht with ⟨h, -⟩ | ⟨h, -⟩
    · exact hA.1 h
    · exact hB.1 h
  · rw [Finset.mem_symmDiff] at ht ⊢
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hA.2 t h1 u hu k l h, fun h' => h2 (hB.2 u h' t (hA.1 h1) l k h.symm)⟩
    · exact Or.inr ⟨hB.2 t h1 u hu k l h, fun h' => h2 (hA.2 u h' t (hB.1 h1) l k h.symm)⟩

/-- A colouring is determined by the pigments of its triangles. -/
theorem ext_pigments {c d : Colouring N F} (h : ∀ t, c.pigments t = d.pigments t) : c = d :=
  Subtype.ext (funext fun f => Quot.inductionOn f h)

/-- Two moves in succession are the move on the symmetric difference. -/
theorem kempe_kempe (hA : c.IsKempeClosed a b A) (hB : c.IsKempeClosed a b B) :
    (c.kempe hA).kempe ((isKempeClosed_kempe_iff hA).2 hB) = c.kempe (hA.symmDiff hB) := by
  refine ext_pigments fun t => ?_
  rw [pigments_kempe, pigments_kempe, pigments_kempe]
  ext i
  by_cases h1 : t ∈ A <;> by_cases h2 : t ∈ B <;> simp [h1, h2, Finset.mem_symmDiff]

/-- The empty move. -/
theorem kempe_empty (h : c.IsKempeClosed a b ∅) : c.kempe h = c :=
  ext_pigments fun t => by simp [pigments_kempe]

/-- The empty set is a union of components. -/
theorem isKempeClosed_empty : c.IsKempeClosed a b ∅ :=
  ⟨Finset.empty_subset _, fun t ht => absurd ht (Finset.notMem_empty t)⟩

/-- Different unions of components give different moves. -/
theorem kempe_inj (hA : c.IsKempeClosed a b A) (hB : c.IsKempeClosed a b B)
    (h : c.kempe hA = c.kempe hB) : A = B := by
  ext t
  have h1 := mem_pigments_kempe_left hA t
  rw [h, mem_pigments_kempe_left hB] at h1
  tauto

/-- The components of a surface in a foam are finitely many. -/
@[implicit_reducible]
noncomputable def fintypeComponent {F : Foam α} (w : Fin F.numTriangles → ℤ) :
    Fintype (Component F w) :=
  Fintype.ofFinite _

attribute [local instance] fintypeComponent

variable (c a b)

open scoped Classical in
/-- The union of some components of the bichrome surface of `a` and `b`. -/
noncomputable def componentUnion (J : Finset (Component F (c.pairWeight a b))) :
    Finset (Fin F.numTriangles) :=
  J.biUnion fun C => selection F (cut F (c.pairWeight a b) C)

variable {c a b}

/-- Membership of a union of components. -/
theorem mem_componentUnion {J : Finset (Component F (c.pairWeight a b))}
    {t : Fin F.numTriangles} :
    t ∈ c.componentUnion a b J ↔
      ∃ h : c.pairWeight a b t ≠ 0, Quot.mk _ ⟨t, h⟩ ∈ J := by
  simp only [componentUnion, Finset.mem_biUnion, mem_selection_cut]
  constructor
  · rintro ⟨C, hC, h, rfl⟩; exact ⟨h, hC⟩
  · rintro ⟨h, hC⟩; exact ⟨_, hC, h, rfl⟩

/-- The triangles of the bichrome surface are those where the weight does not vanish. -/
theorem pairWeight_ne_zero {t : Fin F.numTriangles} :
    c.pairWeight a b t ≠ 0 ↔ t ∈ c.bichrome a b := by
  rw [← selection_pairWeight]
  simp [selection]

/-- Bichrome triangles with a common vertex lie in one component. -/
theorem component_eq_of_vertex_eq {w : Fin F.numTriangles → ℤ} {t u : Fin F.numTriangles}
    (ht : w t ≠ 0) (hu : w u ≠ 0) {k l : Fin 3} (h : F.vertex u k = F.vertex t l) :
    (Quot.mk _ ⟨u, hu⟩ : Component F w) = Quot.mk _ ⟨t, ht⟩ := by
  refine Quot.sound ⟨if 0 < w u then k else -k, if 0 < w t then l else -l, ?_⟩
  unfold orientedVertex
  split_ifs <;> simpa using h

/-- A union of components is Kempe closed. -/
theorem isKempeClosed_componentUnion (J : Finset (Component F (c.pairWeight a b))) :
    c.IsKempeClosed a b (c.componentUnion a b J) := by
  refine ⟨fun t ht => pairWeight_ne_zero.1 (mem_componentUnion.1 ht).1,
    fun t ht u hu k l h => ?_⟩
  obtain ⟨ht, hJ⟩ := mem_componentUnion.1 ht
  refine mem_componentUnion.2 ⟨pairWeight_ne_zero.2 hu, ?_⟩
  rwa [component_eq_of_vertex_eq ht (pairWeight_ne_zero.2 hu) h]

/-- Different families of components have different unions. -/
theorem componentUnion_injective : Function.Injective (c.componentUnion a b) := by
  intro J J' h
  ext C
  induction C using Quot.inductionOn with
  | h t =>
    have hm : ∀ J, t.1 ∈ c.componentUnion a b J ↔ Quot.mk _ t ∈ J := fun J =>
      ⟨fun h => (mem_componentUnion.1 h).2, fun h => mem_componentUnion.2 ⟨t.2, h⟩⟩
    rw [← hm, h, hm]

/-- Every Kempe closed set is a union of components. -/
theorem exists_componentUnion_eq (hA : c.IsKempeClosed a b A) :
    ∃ J, c.componentUnion a b J = A := by
  classical
  refine ⟨(A.attach.image fun t => Quot.mk _ ⟨t.1, pairWeight_ne_zero.2 (hA.1 t.2)⟩), ?_⟩
  ext t
  simp only [mem_componentUnion, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨h, u, hu, he⟩
    have key : ∀ {x y : {t // c.pairWeight a b t ≠ 0}},
        Relation.EqvGen (LinkPoly.FoamEvaluation.TrianglesMeet
          (orientedVertex F (c.pairWeight a b))) x y → (x.1 ∈ A ↔ y.1 ∈ A) := by
      intro x y hxy
      induction hxy with
      | rel x y h =>
        obtain ⟨k, l, hkl⟩ := h
        exact ⟨fun hx => hA.2 _ hx _ (pairWeight_ne_zero.1 y.2) _ _ hkl.symm,
          fun hy => hA.2 _ hy _ (pairWeight_ne_zero.1 x.2) _ _ hkl⟩
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    exact (key (Quot.eqvGen_exact he)).1 hu
  · exact fun h => ⟨pairWeight_ne_zero.2 (hA.1 h), t, h, rfl⟩

variable (a b) in
open scoped Classical in
/-- **Kempe classes.**  If, for every colouring, the sum of `f` over its moves lies in an additive
submonoid, so does the sum of `f` over all colourings. -/
theorem sum_mem_of_kempe_classes {M : Type*} [AddCommMonoid M] (S : AddSubmonoid M)
    (f : Colouring N F → M)
    (h : ∀ c : Colouring N F, ∑ J : Finset (Component F (c.pairWeight a b)),
      f (c.kempe (isKempeClosed_componentUnion J)) ∈ S) :
    ∑ c, f c ∈ S := by
  let r : Setoid (Colouring N F) :=
    { r := fun c d => ∃ A, ∃ hA : c.IsKempeClosed a b A, d = c.kempe hA
      iseqv :=
        { refl := fun c => ⟨∅, isKempeClosed_empty, (kempe_empty _).symm⟩
          symm := by
            rintro c d ⟨A, hA, rfl⟩
            exact ⟨A, (isKempeClosed_kempe_iff hA).2 hA, by
              rw [kempe_kempe hA hA]; simp only [symmDiff_self, Finset.bot_eq_empty, kempe_empty]⟩
          trans := by
            rintro c d e ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
            have hB' := (isKempeClosed_kempe_iff hA).1 hB
            exact ⟨A ∆ B, hA.symmDiff hB', kempe_kempe hA hB'⟩ } }
  rw [← Finset.sum_fiberwise Finset.univ (Quotient.mk r) f]
  refine sum_mem fun q _ => Quotient.inductionOn q fun c => ?_
  convert h c using 1
  refine (Finset.sum_bij (fun J _ => c.kempe (isKempeClosed_componentUnion J))
    (fun J _ => ?_) (fun J _ J' _ he => componentUnion_injective (kempe_inj _ _ he))
    (fun d hd => ?_) fun J _ => rfl).symm
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (Quotient.sound (s := r) ⟨_, isKempeClosed_componentUnion J, rfl⟩).symm⟩
  · obtain ⟨A, hA, rfl⟩ := Quotient.exact (Finset.mem_filter.1 hd).2.symm
    obtain ⟨J, rfl⟩ := exists_componentUnion_eq hA
    exact ⟨J, Finset.mem_univ _, rfl⟩

end Colouring

end GlFoam
