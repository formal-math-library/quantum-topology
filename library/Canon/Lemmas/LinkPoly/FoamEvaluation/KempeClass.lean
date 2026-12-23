import Canon.LinkPoly.FoamEvaluation.Evaluation
import Canon.Lemmas.LinkPoly.FoamEvaluation.KempeMove
import Canon.Lemmas.LinkPoly.FoamEvaluation.RegularAlongDiagonal

/-!
# The values on a Kempe class add up without a pole along `X a = X b`

* `GlFoam.eulerChar_symmDiff`: how the Euler characteristic changes on a union of components.
* `GlFoam.DecoratedFoam.numerator_kempe`, `GlFoam.Colouring.denominator_kempe`: the effect of
  a Kempe move on `P` and `Q`.
* `GlFoam.DecoratedFoam.evaluation_mem_regularAlong`: the evaluation has no pole along
  `X a = X b`, if Kempe moves change the sign exponent by half the Euler characteristic.
-/

namespace GlFoam

open Triangulation Foam Foam.IsUnitCycle LinkPoly.FoamEvaluation
open scoped symmDiff

attribute [local instance] Colouring.fintypeComponent

section Counting

variable {τ β : Type*} [DecidableEq τ] [DecidableEq β] (img : τ → Finset β)

/-- Changing a set `X` on a part `A` of `S` that is closed under common cells changes the number
of cells only among those of `A`. -/
theorem card_biUnion_symmDiff {A S X : Finset τ} (hAS : A ⊆ S)
    (hA : ∀ t ∈ A, ∀ u ∈ S, ¬ Disjoint (img u) (img t) → u ∈ A) :
    (((X ∆ A).biUnion img).card : ℤ) - (X.biUnion img).card =
      (((X ∆ S).biUnion img ∩ A.biUnion img).card : ℤ) -
        (X.biUnion img ∩ A.biUnion img).card := by
  have h1 : (X ∆ A).biUnion img ∩ A.biUnion img = (X ∆ S).biUnion img ∩ A.biUnion img := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_symmDiff]
    refine and_congr_left fun ⟨t, ht, hvt⟩ => exists_congr fun u => and_congr_left fun hvu => ?_
    have : u ∈ S → u ∈ A := fun hu =>
      hA t ht u hu (Finset.not_disjoint_iff.2 ⟨v, hvu, hvt⟩)
    have := @hAS u
    tauto
  have h2 : (X ∆ A).biUnion img \ A.biUnion img = X.biUnion img \ A.biUnion img := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_symmDiff]
    refine and_congr_left fun hv => exists_congr fun u => and_congr_left fun hvu => ?_
    have : u ∉ A := fun hu => hv ⟨u, hu, hvu⟩
    tauto
  rw [← Finset.card_inter_add_card_sdiff ((X ∆ A).biUnion img) (A.biUnion img),
    ← Finset.card_inter_add_card_sdiff (X.biUnion img) (A.biUnion img), h1, h2]
  push_cast
  exact add_sub_add_right_eq_sub _ _ _

/-- The cells of some sets with no common cell are counted separately. -/
theorem card_inter_biUnion_biUnion {ι : Type*} [DecidableEq ι] (Y : Finset β) (J : Finset ι)
    (A : ι → Finset τ)
    (h : ∀ C ∈ J, ∀ C' ∈ J, C ≠ C' → Disjoint ((A C).biUnion img) ((A C').biUnion img)) :
    (Y ∩ (J.biUnion A).biUnion img).card = ∑ C ∈ J, (Y ∩ (A C).biUnion img).card := by
  rw [Finset.biUnion_biUnion, Finset.inter_biUnion, Finset.card_biUnion]
  exact fun C hC C' hC' hne =>
    (h C hC C' hC' hne).mono Finset.inter_subset_right Finset.inter_subset_right

end Counting

variable {α : Type} [DecidableEq α]

section Delta

variable {T : ℕ} (vertex : Fin T → Fin 3 → α)

/-- The vertices of a triangle. -/
def triVertices (t : Fin T) : Finset α := Finset.univ.image fun k => tail vertex (t, k)

/-- The edges of a triangle. -/
def triEdges (t : Fin T) : Finset (Sym2 α) := Finset.univ.image fun k => edge vertex (t, k)

/-- The change of the Euler characteristic of `X` when it is exchanged with `X ∆ S` on the cells
of `A`. -/
def eulerShift (S X A : Finset (Fin T)) : ℤ :=
  ((((X ∆ S).biUnion (triVertices vertex) ∩ A.biUnion (triVertices vertex)).card : ℤ) -
      (X.biUnion (triVertices vertex) ∩ A.biUnion (triVertices vertex)).card) -
    ((((X ∆ S).biUnion (triEdges vertex) ∩ A.biUnion (triEdges vertex)).card : ℤ) -
      (X.biUnion (triEdges vertex) ∩ A.biUnion (triEdges vertex)).card) +
    ((((X ∆ S).biUnion singleton ∩ A.biUnion singleton).card : ℤ) -
      (X.biUnion singleton ∩ A.biUnion singleton).card)

/-- The Euler characteristic counts the cells of the triangles. -/
theorem eulerChar_eq_biUnion (A : Finset (Fin T)) :
    eulerChar vertex A = ((A.biUnion (triVertices vertex)).card : ℤ) -
      (A.biUnion (triEdges vertex)).card + (A.biUnion singleton).card := by
  have hv : (A ×ˢ Finset.univ).image (fun s => tail vertex s) = A.biUnion (triVertices vertex) := by
    ext v; simp [triVertices]
  have he : (A ×ˢ Finset.univ).image (fun s => edge vertex s) = A.biUnion (triEdges vertex) := by
    ext v; simp [triEdges]
  unfold eulerChar
  rw [hv, he, Finset.biUnion_singleton_eq_self]

/-- Triangles with a common edge or vertex have a common vertex. -/
theorem exists_vertex_eq_of_not_disjoint {t u : Fin T}
    (h : ¬ Disjoint (triVertices vertex u) (triVertices vertex t) ∨
      ¬ Disjoint (triEdges vertex u) (triEdges vertex t) ∨ u = t) :
    ∃ k l, vertex u k = vertex t l := by
  rcases h with h | h | rfl
  · obtain ⟨v, hu, ht⟩ := Finset.not_disjoint_iff.1 h
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨l, -, hl⟩ := Finset.mem_image.1 ht
    exact ⟨k, l, hl.symm⟩
  · obtain ⟨v, hu, ht⟩ := Finset.not_disjoint_iff.1 h
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨l, -, hl⟩ := Finset.mem_image.1 ht
    rcases Sym2.eq_iff.1 hl with ⟨h', -⟩ | ⟨h', -⟩
    · exact ⟨k, l, h'.symm⟩
    · exact ⟨k + 1, l, h'.symm⟩
  · exact ⟨0, 0, rfl⟩

/-- The Euler characteristic after changing `X` on a union of components of `S`. -/
theorem eulerChar_symmDiff {A S : Finset (Fin T)} (X : Finset (Fin T)) (hAS : A ⊆ S)
    (hA : ∀ t ∈ A, ∀ u ∈ S, ∀ k l, vertex u k = vertex t l → u ∈ A) :
    eulerChar vertex (X ∆ A) = eulerChar vertex X + eulerShift vertex S X A := by
  have hv := card_biUnion_symmDiff (triVertices vertex) (X := X) hAS fun t ht u hu h => by
    obtain ⟨k, l, hkl⟩ := exists_vertex_eq_of_not_disjoint vertex (Or.inl h)
    exact hA t ht u hu k l hkl
  have he := card_biUnion_symmDiff (triEdges vertex) (X := X) hAS fun t ht u hu h => by
    obtain ⟨k, l, hkl⟩ := exists_vertex_eq_of_not_disjoint vertex (Or.inr (Or.inl h))
    exact hA t ht u hu k l hkl
  have hf := card_biUnion_symmDiff (singleton : Fin T → Finset (Fin T)) (X := X) hAS
    fun t ht u _ h => by
      have : u = t := by simpa using h
      exact this ▸ ht
  rw [eulerChar_eq_biUnion, eulerChar_eq_biUnion, eulerShift, ← hv, ← he, ← hf]
  ring

/-- Complementing `X` in `S` changes the sign of the shift. -/
theorem eulerShift_symmDiff (S X A : Finset (Fin T)) :
    eulerShift vertex S (X ∆ S) A = -eulerShift vertex S X A := by
  unfold eulerShift
  rw [symmDiff_symmDiff_cancel_right]
  ring

/-- The shift is additive over sets of triangles without a common vertex. -/
theorem eulerShift_biUnion {ι : Type*} [DecidableEq ι] (S X : Finset (Fin T)) (J : Finset ι)
    (A : ι → Finset (Fin T))
    (h : ∀ C ∈ J, ∀ C' ∈ J, C ≠ C' → ∀ t ∈ A C, ∀ u ∈ A C', ∀ k l, vertex u k ≠ vertex t l) :
    eulerShift vertex S X (J.biUnion A) = ∑ C ∈ J, eulerShift vertex S X (A C) := by
  have hd : ∀ C ∈ J, ∀ C' ∈ J, C ≠ C' →
      Disjoint ((A C).biUnion (triVertices vertex)) ((A C').biUnion (triVertices vertex)) ∧
      Disjoint ((A C).biUnion (triEdges vertex)) ((A C').biUnion (triEdges vertex)) ∧
      Disjoint ((A C).biUnion singleton) ((A C').biUnion singleton) := by
    intro C hC C' hC' hne
    simp only [Finset.disjoint_biUnion_left, Finset.disjoint_biUnion_right]
    have key : ∀ t ∈ A C, ∀ u ∈ A C', ¬(¬ Disjoint (triVertices vertex u) (triVertices vertex t) ∨
        ¬ Disjoint (triEdges vertex u) (triEdges vertex t) ∨ u = t) := fun t ht u hu h' => by
      obtain ⟨k, l, hkl⟩ := exists_vertex_eq_of_not_disjoint vertex h'
      exact h C hC C' hC' hne t ht u hu k l hkl
    refine ⟨fun u hu t ht => ?_, fun u hu t ht => ?_, fun u hu t ht => ?_⟩ <;>
      by_contra h'
    · exact key t ht u hu (Or.inl fun d => h' d.symm)
    · exact key t ht u hu (Or.inr (Or.inl fun d => h' d.symm))
    · exact key t ht u hu (Or.inr (Or.inr (by simpa [eq_comm] using h')))
  unfold eulerShift
  simp only [card_inter_biUnion_biUnion _ _ J A fun C hC C' hC' hne => (hd C hC C' hC' hne).1,
    card_inter_biUnion_biUnion _ _ J A fun C hC C' hC' hne => (hd C hC C' hC' hne).2.1,
    card_inter_biUnion_biUnion _ _ J A fun C hC C' hC' hne => (hd C hC C' hC' hne).2.2,
    Nat.cast_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- The Euler characteristic of a union of components is the shift of the empty set. -/
theorem eulerChar_eq_eulerShift {A S : Finset (Fin T)} (hAS : A ⊆ S)
    (hA : ∀ t ∈ A, ∀ u ∈ S, ∀ k l, vertex u k = vertex t l → u ∈ A) :
    eulerChar vertex A = eulerShift vertex S ∅ A := by
  have := eulerChar_symmDiff vertex ∅ hAS hA
  rw [show (∅ : Finset (Fin T)) ∆ A = A from bot_symmDiff A] at this
  rw [this]
  simp [eulerChar]

end Delta

namespace Colouring

variable {N : ℕ} {F : Foam α} {c : Colouring N F} {a b : Fin N}

/-- The Euler characteristics of the bichrome surfaces are even. -/
theorem even_eulerChar_bichrome (hF : F.IsClosed) (c : Colouring N F) (i j : Fin N) :
    Even (eulerChar F.vertex (c.bichrome i j)) := by
  rw [← selection_pairWeight]
  exact even_eulerChar hF (c.isUnitCycle_sub i j)

variable (c a b) in
/-- The triangles of one component of the bichrome surface. -/
noncomputable def componentPart (C : Component F (c.pairWeight a b)) :
    Finset (Fin F.numTriangles) :=
  selection F (cut F (c.pairWeight a b) C)

/-- Different components have no common vertex. -/
theorem componentPart_vertex_ne {C C' : Component F (c.pairWeight a b)} (hne : C ≠ C')
    {t u : Fin F.numTriangles} (ht : t ∈ c.componentPart a b C) (hu : u ∈ c.componentPart a b C')
    (k l : Fin 3) : F.vertex u k ≠ F.vertex t l := fun h => by
  obtain ⟨ht', rfl⟩ := mem_selection_cut.1 ht
  obtain ⟨hu', rfl⟩ := mem_selection_cut.1 hu
  exact hne (component_eq_of_vertex_eq ht' hu' h).symm

open scoped Classical in
/-- A union of components is the union of the parts. -/
theorem componentUnion_eq (J : Finset (Component F (c.pairWeight a b))) :
    c.componentUnion a b J = J.biUnion (c.componentPart a b) := rfl

/-- One component is Kempe closed. -/
theorem isKempeClosed_componentPart (C : Component F (c.pairWeight a b)) :
    c.IsKempeClosed a b (c.componentPart a b C) := by
  classical
  have := isKempeClosed_componentUnion {C}
  rwa [componentUnion_eq, Finset.singleton_biUnion] at this

variable (c a b) in
/-- Half the Euler characteristic of a component. -/
noncomputable def componentExponent (C : Component F (c.pairWeight a b)) : ℤ :=
  eulerChar F.vertex (c.componentPart a b C) / 2

variable (c a b) in
/-- Half the change of the Euler characteristic of the bichrome surface of `a` and `k` when `a`
and `b` are exchanged on a component. -/
noncomputable def componentShift (C : Component F (c.pairWeight a b)) (k : Fin N) : ℤ :=
  eulerShift F.vertex (c.bichrome a b) (c.bichrome a k) (c.componentPart a b C) / 2

/-- The Euler characteristic of a component is even and at most two. -/
theorem componentExponent_spec (hF : F.IsClosed) (C : Component F (c.pairWeight a b)) :
    eulerChar F.vertex (c.componentPart a b C) = 2 * c.componentExponent a b C ∧
      c.componentExponent a b C ≤ 1 := by
  have h1 := even_eulerChar hF (isUnitCycle_cut (c.isUnitCycle_sub a b) C)
  have h2 := eulerChar_component_le_two hF (c.isUnitCycle_sub a b) C
  obtain ⟨m, hm⟩ := h1
  unfold componentExponent componentPart pairWeight
  omega

/-- The Euler characteristic of a union of components. -/
theorem eulerChar_componentUnion (hF : F.IsClosed)
    (J : Finset (Component F (c.pairWeight a b))) :
    eulerChar F.vertex (c.componentUnion a b J) = 2 * ∑ C ∈ J, c.componentExponent a b C := by
  classical
  have hJ := isKempeClosed_componentUnion J
  rw [eulerChar_eq_eulerShift F.vertex hJ.1 hJ.2, componentUnion_eq,
    eulerShift_biUnion F.vertex _ _ J _ fun C _ C' _ hne t ht u hu =>
      componentPart_vertex_ne hne ht hu, Finset.mul_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [← (componentExponent_spec hF C).1,
    eulerChar_eq_eulerShift F.vertex (isKempeClosed_componentPart C).1
      (isKempeClosed_componentPart C).2]

/-- All components together make up the bichrome surface. -/
theorem componentUnion_univ : c.componentUnion a b Finset.univ = c.bichrome a b := by
  ext t
  rw [mem_componentUnion, ← pairWeight_ne_zero]
  exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, Finset.mem_univ _⟩⟩

/-- The change of the half Euler characteristics of the bichrome surfaces with a third pigment. -/
theorem half_eulerChar_kempe (hF : F.IsClosed) (J : Finset (Component F (c.pairWeight a b)))
    {k : Fin N} (hka : k ≠ a) (hkb : k ≠ b) :
    eulerChar F.vertex ((c.kempe (isKempeClosed_componentUnion J)).bichrome a k) / 2 =
        eulerChar F.vertex (c.bichrome a k) / 2 + ∑ C ∈ J, c.componentShift a b C k ∧
      eulerChar F.vertex ((c.kempe (isKempeClosed_componentUnion J)).bichrome b k) / 2 =
        eulerChar F.vertex (c.bichrome b k) / 2 - ∑ C ∈ J, c.componentShift a b C k := by
  classical
  have hJ := isKempeClosed_componentUnion J
  have hC : ∀ C, eulerShift F.vertex (c.bichrome a b) (c.bichrome a k) (c.componentPart a b C) =
      2 * c.componentShift a b C k := by
    intro C
    have h1 := bichrome_kempe_left (isKempeClosed_componentPart C) hka hkb
    obtain ⟨m, hm⟩ := (c.kempe (isKempeClosed_componentPart C)).even_eulerChar_bichrome hF a k
    obtain ⟨n, hn⟩ := c.even_eulerChar_bichrome hF a k
    rw [h1, eulerChar_symmDiff F.vertex _ (isKempeClosed_componentPart C).1
      (isKempeClosed_componentPart C).2] at hm
    unfold componentShift
    omega
  have hsum : eulerShift F.vertex (c.bichrome a b) (c.bichrome a k) (c.componentUnion a b J) =
      2 * ∑ C ∈ J, c.componentShift a b C k := by
    rw [componentUnion_eq, eulerShift_biUnion F.vertex _ _ J _ fun C _ C' _ hne t ht u hu =>
      componentPart_vertex_ne hne ht hu, Finset.mul_sum]
    exact Finset.sum_congr rfl fun C _ => hC C
  obtain ⟨n, hn⟩ := c.even_eulerChar_bichrome hF a k
  obtain ⟨n', hn'⟩ := c.even_eulerChar_bichrome hF b k
  rw [bichrome_kempe_left hJ hka hkb, bichrome_kempe_right hJ hka hkb,
    eulerChar_symmDiff F.vertex _ hJ.1 hJ.2, eulerChar_symmDiff F.vertex _ hJ.1 hJ.2]
  rw [c.bichrome_right_eq_symmDiff a b k] at hn' ⊢
  rw [eulerShift_symmDiff, hsum]
  omega

/-- The pigments other than `a` and `b`. -/
def otherPigments (a b : Fin N) : Finset (Fin N) := Finset.univ.filter fun k => k ≠ a ∧ k ≠ b

/-- The difference of the variables of two pigments, the smaller pigment first. -/
noncomputable def orderedDiagonal (x k : Fin N) : FractionRing (MvPolynomial (Fin N) ℤ) :=
  diagonal ℤ (min x k) (max x k)

/-- The differences of different variables are not zero. -/
theorem orderedDiagonal_ne_zero {x k : Fin N} (h : x ≠ k) : orderedDiagonal x k ≠ 0 :=
  diagonal_ne_zero (by rcases lt_or_gt_of_ne h with h' | h' <;> simp [h'.le, h'.ne])

/-- The effect of a Kempe move on the product of the differences of the variables. -/
theorem denominator_kempe (hF : F.IsClosed) (hab : a ≠ b)
    (J : Finset (Component F (c.pairWeight a b))) :
    (c.kempe (isKempeClosed_componentUnion J)).denominator =
      c.denominator * ∏ k ∈ otherPigments a b,
        (orderedDiagonal a k / orderedDiagonal b k) ^ ∑ C ∈ J, c.componentShift a b C k := by
  classical
  set d := c.kempe (isKempeClosed_componentUnion J) with hd
  let e : Fin N × Fin N → ℤ := fun p => eulerChar F.vertex (c.bichrome p.1 p.2) / 2
  let e' : Fin N × Fin N → ℤ := fun p => eulerChar F.vertex (d.bichrome p.1 p.2) / 2
  let P := Finset.univ.filter fun p : Fin N × Fin N => p.1 < p.2
  let g : Fin N × Fin N → FractionRing (MvPolynomial (Fin N) ℤ) :=
    fun p => diagonal ℤ p.1 p.2 ^ (e' p - e p)
  have hne : ∀ p ∈ P, diagonal ℤ p.1 p.2 ≠ 0 := fun p hp =>
    diagonal_ne_zero (Finset.mem_filter.1 hp).2.ne
  have hsplit : d.denominator = c.denominator * ∏ p ∈ P, g p := by
    show ∏ p ∈ P, diagonal ℤ p.1 p.2 ^ e' p = (∏ p ∈ P, diagonal ℤ p.1 p.2 ^ e p) * _
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [← zpow_add₀ (hne p hp), add_sub_cancel]
  let ord : Fin N → Fin N → Fin N × Fin N := fun x k => (min x k, max x k)
  have hord : ∀ x k, x ≠ k → ord x k ∈ P := fun x k h => by
    simp only [P, ord, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases lt_or_gt_of_ne h with h' | h' <;> simp [h'.le, h']
  have hval : ∀ x, ∀ k ∈ otherPigments a b, x = a ∨ x = b →
      e' (ord x k) - e (ord x k) =
        if x = a then ∑ C ∈ J, c.componentShift a b C k
        else -∑ C ∈ J, c.componentShift a b C k := by
    intro x k hk hx
    obtain ⟨hka, hkb⟩ := (Finset.mem_filter.1 hk).2
    obtain ⟨h1, h2⟩ := half_eulerChar_kempe (c := c) hF J hka hkb
    have hsym : ∀ c : Colouring N F,
        eulerChar F.vertex (c.bichrome (min x k) (max x k)) =
          eulerChar F.vertex (c.bichrome x k) := fun c => by
      rcases le_total x k with h | h <;> simp [h, c.bichrome_comm k x]
    simp only [e, e', ord, hsym]
    rcases hx with rfl | rfl
    · rw [if_pos rfl, h1]; exact add_sub_cancel_left _ _
    · rw [if_neg hab.symm, h2]; exact sub_eq_iff_eq_add'.2 (sub_eq_add_neg _ _)
  have hsub : (otherPigments a b).image (ord a) ∪ (otherPigments a b).image (ord b) ⊆ P := by
    intro p hp
    simp only [Finset.mem_union, Finset.mem_image, otherPigments, Finset.mem_filter,
      Finset.mem_univ, true_and] at hp
    rcases hp with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · exact hord _ _ hk.1.symm
    · exact hord _ _ hk.2.symm
  have hprod : ∏ p ∈ P, g p = ∏ p ∈ (otherPigments a b).image (ord a) ∪
      (otherPigments a b).image (ord b), g p := by
    refine (Finset.prod_subset hsub fun p hp hnot => ?_).symm
    obtain ⟨i, j⟩ := p
    have hij : i < j := (Finset.mem_filter.1 hp).2
    suffices e' (i, j) = e (i, j) by simp [g, this]
    simp only [Finset.mem_union, Finset.mem_image, otherPigments, Finset.mem_filter,
      Finset.mem_univ, true_and, not_or, not_exists, not_and, ord, Prod.mk.injEq] at hnot
    show eulerChar F.vertex (d.bichrome i j) / 2 = eulerChar F.vertex (c.bichrome i j) / 2
    congr 2
    by_cases hi : i = a ∨ i = b
    · have hj : j = a ∨ j = b := by
        by_contra hj
        simp only [not_or] at hj
        rcases hi with rfl | rfl
        · exact hnot.1 j hj (min_eq_left hij.le) (max_eq_right hij.le)
        · exact hnot.2 j hj (min_eq_left hij.le) (max_eq_right hij.le)
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd hij (lt_irrefl _)
      · exact bichrome_kempe _
      · rw [d.bichrome_comm, c.bichrome_comm i j]; exact bichrome_kempe _
      · exact absurd hij (lt_irrefl _)
    · simp only [not_or] at hi
      by_cases hj : j = a ∨ j = b
      · exfalso
        rcases hj with rfl | rfl
        · exact hnot.1 i hi (min_eq_right hij.le) (max_eq_left hij.le)
        · exact hnot.2 i hi (min_eq_right hij.le) (max_eq_left hij.le)
      · simp only [not_or] at hj
        exact bichrome_kempe_of_ne _ hi.1 hi.2 hj.1 hj.2
  have hinj : ∀ x, Set.InjOn (ord x) (otherPigments a b) := fun x k _ l _ h => by
    simp only [ord, Prod.mk.injEq] at h
    rcases le_total x k with h1 | h1 <;> rcases le_total x l with h2 | h2 <;>
      simp [h1, h2] at h <;> grind
  have hdisj :
      Disjoint ((otherPigments a b).image (ord a)) ((otherPigments a b).image (ord b)) := by
    simp only [Finset.disjoint_left, Finset.mem_image, otherPigments, Finset.mem_filter,
      Finset.mem_univ, true_and, not_exists, not_and, ord]
    rintro p ⟨k, hk, rfl⟩ l hl h
    simp only [Prod.mk.injEq] at h
    rcases le_total a k with h1 | h1 <;> rcases le_total b l with h2 | h2 <;>
      simp [h1, h2] at h <;> grind
  rw [hsplit, hprod, Finset.prod_union hdisj, Finset.prod_image (hinj a),
    Finset.prod_image (hinj b), ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  simp only [g, hval a k hk (Or.inl rfl), hval b k hk (Or.inr rfl), if_pos, if_neg hab.symm]
  rw [div_zpow, div_eq_mul_inv, ← zpow_neg]
  rfl

end Colouring

namespace DecoratedFoam

variable {F : DecoratedFoam α} {N : ℕ} {a b : Fin N}

/-- The factor of a facet in the product of the decorations. -/
noncomputable def facetFactor (c : Colouring N F.toFoam) (f : Facet F.vertex) :
    MvPolynomial (Fin N) ℤ :=
  MvPolynomial.rename ((c.1 f).orderEmbOfFin (c.2.1 f)) (F.decoration f).1

/-- A symmetric polynomial at two enumerations of one set of variables has one value. -/
theorem rename_eq_of_range_eq {l : ℕ} {g g' : Fin l → Fin N} (hg : Function.Injective g)
    (hg' : Function.Injective g') (h : Set.range g = Set.range g')
    {p : MvPolynomial (Fin l) ℤ} (hp : p.IsSymmetric) :
    MvPolynomial.rename g p = MvPolynomial.rename g' p := by
  let π : Equiv.Perm (Fin l) :=
    ((Equiv.ofInjective g hg).trans (Equiv.setCongr h)).trans (Equiv.ofInjective g' hg').symm
  have hπ : g' ∘ π = g := funext fun x => by
    simp [π, Equiv.apply_ofInjective_symm]
  rw [← hπ, ← MvPolynomial.rename_rename, hp π]

/-- The factor of a facet when its pigments are permuted. -/
theorem rename_facetFactor (c d : Colouring N F.toFoam) (π : Equiv.Perm (Fin N))
    (f : Facet F.vertex) (h : d.1 f = (c.1 f).map π.toEmbedding) :
    facetFactor d f = MvPolynomial.rename π (facetFactor c f) := by
  unfold facetFactor
  rw [MvPolynomial.rename_rename]
  refine rename_eq_of_range_eq (Finset.orderEmbOfFin _ _).injective
    (π.injective.comp (Finset.orderEmbOfFin _ _).injective) ?_
    ((MvPolynomial.mem_symmetricSubalgebra _).1 (F.decoration f).2)
  rw [Finset.range_orderEmbOfFin, Set.range_comp, Finset.range_orderEmbOfFin, h,
    Finset.coe_map]
  rfl

open scoped Classical in
/-- The product of the decorations of the facets of one component. -/
noncomputable def componentFactor (c : Colouring N F.toFoam) (a b : Fin N)
    (C : Component F.toFoam (c.pairWeight a b)) : MvPolynomial (Fin N) ℤ :=
  ∏ f ∈ (c.componentPart a b C).image F.facet, facetFactor c f

open scoped Classical in
/-- The effect of a Kempe move on the product of the decorations. -/
theorem numerator_kempe (c : Colouring N F.toFoam) (a b : Fin N) :
    ∃ out : MvPolynomial (Fin N) ℤ, ∀ J : Finset (Component F.toFoam (c.pairWeight a b)),
      F.numerator (c.kempe (Colouring.isKempeClosed_componentUnion J)) =
        out * ((∏ C ∈ J, MvPolynomial.rename (Equiv.swap a b) (componentFactor c a b C)) *
          ∏ C ∈ Finset.univ \ J, componentFactor c a b C) := by
  classical
  let _ : Fintype (Facet F.vertex) := Fintype.ofFinite _
  let Φ := fun C => (c.componentPart a b C).image F.facet
  refine ⟨∏ f ∈ Finset.univ \ Finset.univ.biUnion Φ, facetFactor c f, fun J => ?_⟩
  set d := c.kempe (Colouring.isKempeClosed_componentUnion J) with hd
  have hmem : ∀ C f, f ∈ Φ C → ∀ t, F.facet t = f → t ∈ c.componentPart a b C := by
    intro C f hf t ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hf
    exact ((Colouring.isKempeClosed_componentPart C).mem_iff_of_facet_eq ht).2 hu
  have hdisj : (↑(Finset.univ : Finset (Component F.toFoam (c.pairWeight a b))) :
      Set _).PairwiseDisjoint Φ := fun C _ C' _ hne => by
    refine Finset.disjoint_left.2 fun f hf hf' => ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hf
    exact Colouring.componentPart_vertex_ne hne hu (hmem C' _ hf' u rfl) 0 0 rfl
  have hfac : ∀ f, facetFactor d f =
      if f ∈ J.biUnion Φ then MvPolynomial.rename (Equiv.swap a b) (facetFactor c f)
      else facetFactor c f := by
    intro f
    induction f using Quot.inductionOn with
    | h t =>
      have hiff : Quot.mk _ t ∈ J.biUnion Φ ↔ t ∈ c.componentUnion a b J := by
        rw [Colouring.componentUnion_eq, Finset.mem_biUnion, Finset.mem_biUnion]
        exact exists_congr fun C => and_congr_right fun _ =>
          ⟨fun h => hmem C _ h t rfl, fun h => Finset.mem_image.2 ⟨t, h, rfl⟩⟩
      have hp := Colouring.pigments_kempe (Colouring.isKempeClosed_componentUnion J) t
      by_cases h : t ∈ c.componentUnion a b J
      · rw [if_pos h] at hp
        rw [if_pos (hiff.2 h)]
        exact rename_facetFactor c d _ _ hp
      · rw [if_neg h] at hp
        rw [if_neg (mt hiff.1 h)]
        refine (rename_facetFactor c d 1 _ ?_).trans (MvPolynomial.rename_id_apply _)
        exact hp.trans Finset.map_refl.symm
  show ∏ f, facetFactor d f = _
  rw [← Finset.prod_sdiff (Finset.subset_univ (Finset.univ.biUnion Φ))]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun f hf => ?_) ?_
  · rw [hfac, if_neg]
    intro h
    exact (Finset.mem_sdiff.1 hf).2 (Finset.biUnion_subset_biUnion_of_subset_left Φ
      (Finset.subset_univ J) h)
  · rw [Finset.prod_biUnion hdisj, ← Finset.prod_sdiff (Finset.subset_univ J), mul_comm]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun C hC => ?_)
      (Finset.prod_congr rfl fun C hC => ?_)
    · rw [componentFactor, map_prod]
      refine Finset.prod_congr rfl fun f hf => ?_
      rw [hfac, if_pos (Finset.mem_biUnion.2 ⟨C, hC, hf⟩)]
    · refine Finset.prod_congr rfl fun f hf => ?_
      rw [hfac, if_neg]
      intro h
      obtain ⟨C', hC', hf'⟩ := Finset.mem_biUnion.1 h
      exact Finset.disjoint_left.1 (hdisj (Finset.mem_univ C) (Finset.mem_univ C')
        fun e => (Finset.mem_sdiff.1 hC).2 (e ▸ hC')) hf hf'

/-- The swap of two neighbouring variables carries the differences of `a` with a third variable
to those of `b`. -/
theorem permuteVars_orderedDiagonal (hside : ∀ k, k ≠ a → k ≠ b → (a < k ↔ b < k)) {k : Fin N}
    (hka : k ≠ a) (hkb : k ≠ b) :
    permuteVars (Equiv.swap a b) (Colouring.orderedDiagonal a k) =
      Colouring.orderedDiagonal b k := by
  unfold Colouring.orderedDiagonal
  rw [permuteVars_diagonal]
  rcases lt_or_gt_of_ne hka.symm with h | h
  · have h' := (hside k hka hkb).1 h
    simp [h.le, h'.le, Equiv.swap_apply_of_ne_of_ne hka hkb]
  · have h' : k < b := (lt_or_gt_of_ne hkb).resolve_right fun h' =>
      lt_asymm h ((hside k hka hkb).2 h')
    simp [h.le, h'.le, Equiv.swap_apply_of_ne_of_ne hka hkb]

/-- **No pole along `X a = X b`.**  For neighbouring pigments `a < b` of a closed foam, if every
Kempe move along a union of components changes the sign exponent by half its Euler
characteristic modulo two, the evaluation is regular along `X a = X b`. -/
theorem evaluation_mem_regularAlong (hF : F.toFoam.IsClosed) (hab : a < b)
    (hside : ∀ k, k ≠ a → k ≠ b → (a < k ↔ b < k))
    (hsign : ∀ (c : Colouring N F.toFoam) (A : Finset (Fin F.numTriangles))
      (hA : c.IsKempeClosed a b A),
      Even ((c.kempe hA).sign - c.sign -
        eulerChar F.vertex A / 2)) :
    F.evaluation N ∈ regularAlong (R := ℤ) a b := by
  classical
  refine Colouring.sum_mem_of_kempe_classes a b (regularAlong (R := ℤ) a b).toAddSubmonoid
    F.colourValue fun c => ?_
  show _ ∈ regularAlong (R := ℤ) a b
  obtain ⟨out, hout⟩ := numerator_kempe c a b
  let K := FractionRing (MvPolynomial (Fin N) ℤ)
  let am := algebraMap (MvPolynomial (Fin N) ℤ) K
  let D := Colouring.orderedDiagonal (N := N)
  let O := Colouring.otherPigments a b
  let ell := c.componentShift a b
  let e := c.componentExponent a b
  let T : Component F.toFoam (c.pairWeight a b) → K := fun C =>
    am (componentFactor c a b C) * ∏ k ∈ O, D a k ^ ell C k
  let P := (Finset.univ.filter fun p : Fin N × Fin N => p.1 < p.2).erase (a, b)
  let rest : K := ∏ p ∈ P, diagonal ℤ p.1 p.2 ^
    (eulerChar F.vertex (c.bichrome p.1 p.2) / 2)
  let pre : K := (-1) ^ c.sign * am out *
    (rest * ∏ C, ∏ k ∈ O, D a k ^ ell C k)⁻¹
  have hO : ∀ k ∈ O, k ≠ a ∧ k ≠ b := fun k hk => (Finset.mem_filter.1 hk).2
  have hD : ∀ k ∈ O, D a k ≠ 0 ∧ D b k ≠ 0 := fun k hk =>
    ⟨Colouring.orderedDiagonal_ne_zero (hO k hk).1.symm,
      Colouring.orderedDiagonal_ne_zero (hO k hk).2.symm⟩
  have hDmem : ∀ k ∈ O, ∀ n : ℤ, D a k ^ n ∈ regularAlong (R := ℤ) a b := by
    intro k hk n
    obtain ⟨hka, hkb⟩ := hO k hk
    refine zpow_diagonal_mem_regularAlong ?_ ?_ ?_ n
    · rcases lt_or_gt_of_ne hka with h | h <;> simp [h.le, h.ne]
    · intro h
      simp only [Prod.mk.injEq] at h
      rcases le_total a k with h' | h' <;> simp [h'] at h <;> grind
    · intro h
      simp only [Prod.mk.injEq] at h
      rcases le_total a k with h' | h' <;> simp [h'] at h <;> grind
  have hpre : pre ∈ regularAlong (R := ℤ) a b := by
    refine mul_mem (mul_mem ?_ (algebraMap_mem_regularAlong a b out)) ?_
    · rcases Int.even_or_odd c.sign with h | h
      · rw [h.neg_one_zpow]; exact one_mem _
      · rw [h.neg_one_zpow]; exact neg_mem (one_mem _)
    · rw [mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib]
      refine mul_mem (prod_mem fun p hp => ?_) (prod_mem fun C _ => ?_)
      · obtain ⟨hne, hp⟩ := Finset.mem_erase.1 hp
        have hlt := (Finset.mem_filter.1 hp).2
        rw [← zpow_neg]
        exact zpow_diagonal_mem_regularAlong hlt.ne hne
          (fun h => by simp only [Prod.ext_iff] at h; exact lt_asymm hab (h.1 ▸ h.2 ▸ hlt)) _
      · rw [← Finset.prod_inv_distrib]
        exact prod_mem fun k hk => by rw [← zpow_neg]; exact hDmem k hk _
  have hτT : ∀ C, permuteVars (Equiv.swap a b) (T C) =
      am (MvPolynomial.rename (Equiv.swap a b) (componentFactor c a b C)) *
        ∏ k ∈ O, D b k ^ ell C k := by
    intro C
    show permuteVars (Equiv.swap a b) (am (componentFactor c a b C) * ∏ k ∈ O, D a k ^ ell C k) = _
    rw [map_mul, permuteVars_algebraMap, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [map_zpow₀, permuteVars_orderedDiagonal hside (hO k hk).1 (hO k hk).2]
  have hd : diagonal ℤ a b ≠ 0 := diagonal_ne_zero hab.ne
  have hden : c.denominator = diagonal ℤ a b ^ (∑ C, e C) * rest := by
    show ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2),
      diagonal ℤ p.1 p.2 ^ (eulerChar F.vertex (c.bichrome p.1 p.2) / 2) = _
    rw [← Finset.mul_prod_erase _ _ (show (a, b) ∈ _ from Finset.mem_filter.2
      ⟨Finset.mem_univ _, hab⟩)]
    congr 2
    show eulerChar F.vertex (c.bichrome a b) / 2 = _
    rw [← Colouring.componentUnion_univ, Colouring.eulerChar_componentUnion hF]
    simp [e]
  have hzsum : ∀ {x : K}, x ≠ 0 → ∀ (f : Component F.toFoam (c.pairWeight a b) → ℤ)
      (J : Finset _), x ^ (∑ C ∈ J, f C) = ∏ C ∈ J, x ^ f C := fun hx f J => by
    induction J using Finset.induction_on with
    | empty => simp
    | insert C J hC ih => rw [Finset.sum_insert hC, Finset.prod_insert hC, zpow_add₀ hx, ih]
  have key : ∀ J : Finset (Component F.toFoam (c.pairWeight a b)),
      F.colourValue (c.kempe (Colouring.isKempeClosed_componentUnion J)) =
        pre * (diagonal ℤ a b ^ (-∑ C, e C) * ((-1) ^ (∑ C ∈ J, e C) *
          (∏ C ∈ J, permuteVars (Equiv.swap a b) (T C)) * ∏ C ∈ Jᶜ, T C)) := by
    intro J
    have hsgn : (-1 : K) ^ (c.kempe (Colouring.isKempeClosed_componentUnion J)).sign =
        (-1) ^ c.sign * (-1) ^ (∑ C ∈ J, e C) := by
      have h := hsign c _ (Colouring.isKempeClosed_componentUnion J)
      rw [Colouring.eulerChar_componentUnion hF, Int.mul_ediv_cancel_left _ (by norm_num)] at h
      obtain ⟨m, hm⟩ := h
      rw [← zpow_add₀ (neg_ne_zero.2 one_ne_zero), show
        (c.kempe (Colouring.isKempeClosed_componentUnion J)).sign =
          c.sign + (∑ C ∈ J, e C) + (m + m) by simp only [e]; omega,
        zpow_add₀ (neg_ne_zero.2 one_ne_zero) _ (m + m), (Even.add_self m).neg_one_zpow,
        mul_one]
    have hratio : ∏ k ∈ O, (D a k / D b k) ^ ∑ C ∈ J, ell C k =
        (∏ C ∈ J, ∏ k ∈ O, D a k ^ ell C k) / ∏ C ∈ J, ∏ k ∈ O, D b k ^ ell C k := by
      have h : ∀ k ∈ O, (D a k / D b k) ^ ∑ C ∈ J, ell C k =
          ∏ C ∈ J, D a k ^ ell C k / D b k ^ ell C k := fun k hk => by
        rw [hzsum (div_ne_zero (hD k hk).1 (hD k hk).2)]
        exact Finset.prod_congr rfl fun C _ => div_zpow _ _ _
      rw [Finset.prod_congr rfl h, Finset.prod_comm]
      simp only [Finset.prod_div_distrib]
    have hne : ∀ x, (x = a ∨ x = b) → ∀ S : Finset (Component F.toFoam (c.pairWeight a b)),
        (∏ C ∈ S, ∏ k ∈ O, D x k ^ ell C k) ≠ 0 := fun x hx S =>
      Finset.prod_ne_zero_iff.2 fun C _ => Finset.prod_ne_zero_iff.2 fun k hk =>
        zpow_ne_zero _ (by rcases hx with rfl | rfl; exacts [(hD k hk).1, (hD k hk).2])
    have hrest : rest ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp =>
      zpow_ne_zero _ (diagonal_ne_zero (Finset.mem_filter.1 (Finset.mem_erase.1 hp).2).2.ne)
    rw [colourValue, hout J, Colouring.denominator_kempe hF hab.ne J, hsgn, hden, hratio]
    simp only [pre, hτT, T, map_mul, map_prod, Finset.prod_mul_distrib,
      ← Finset.compl_eq_univ_sdiff]
    rw [← Finset.prod_mul_prod_compl J fun C => ∏ k ∈ O, D a k ^ ell C k, zpow_neg]
    have h1 := hne a (Or.inl rfl) J
    have h2 := hne a (Or.inl rfl) Jᶜ
    have h3 := hne b (Or.inr rfl) J
    have h4 := zpow_ne_zero (∑ C, e C) hd
    simp only [am]
    field_simp
    rfl
  rw [Finset.sum_congr rfl fun J _ => key J, ← Finset.mul_sum, ← Finset.mul_sum]
  refine mul_mem hpre (sum_swap_terms_mem_regularAlong hab.ne e
    (fun C => (Colouring.componentExponent_spec hF C).2) T fun C => ?_)
  exact mul_mem (algebraMap_mem_regularAlong a b _) (prod_mem fun k hk => hDmem k hk _)

end DecoratedFoam

end GlFoam
