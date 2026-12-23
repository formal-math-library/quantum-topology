/-
The simplices of the second barycentric subdivision of a gluing of tetrahedra.
-/
import Canon.Lemmas.Links2.EdgeDegree
import Canon.Published2.GluingFlag.SecondSubdivision
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The second barycentric subdivision of a gluing

The tetrahedra of the second barycentric subdivision are the flags of the first one.  Their vertices
form the maximal chains of simplices of the first subdivision, and flags that have some vertices in
common are joined by the involutions that keep these vertices.

## Main results

* `Published2.GluingFlag.simplex_subset_iff`: the simplices of the first subdivision correspond to a
  nonempty set of dimensions and a cell of flags.
* `Published2.GluingFlag.secondVertex`: the vertices of the tetrahedra of the second subdivision.
* `Published2.GluingFlag.mem_secondComplex_iff`: the simplices of the second subdivision.
* `Published2.GluingFlag.mk_eq_of_secondVertex_eq`: the tetrahedra with given common vertices.
-/

noncomputable section

namespace Published2.GluingFlag

universe u

open Equiv

variable {τ : Type u} {g : TetrahedralGluing τ}

/-- A simplex of the barycentric subdivision belongs to all the tetrahedra that an involution joins
without changing a vertex of the simplex. -/
theorem simplex_adjacent {j : Fin 4} (F : Flag τ) {s : Finset (Fin 4)} (hj : j ∉ s) :
    EdgeDegree.simplex (barycentricSubdivision g) (adjacent g j F) s =
      EdgeDegree.simplex (barycentricSubdivision g) F s :=
  (EdgeDegree.simplex_eq_of_eqvGen (g := barycentricSubdivision g) (x := (F, s))
    (y := (adjacent g j F, s)) (.rel _ _ ⟨j, hj, rfl, s.map_refl.symm⟩)).symm

/-- Faces of small tetrahedra that a chain of face pairings connects have the same numbers, and
their flags lie in one cell. -/
theorem mk_eq_of_eqvGen {x y : Flag τ × Finset (Fin 4)}
    (h : Relation.EqvGen (EdgeDegree.FaceGlued (barycentricSubdivision g)) x y) :
    x.2 = y.2 ∧
      ∀ J : Set (Fin 4), (x.2 : Set (Fin 4))ᶜ ⊆ J → Cell.mk g J x.1 = Cell.mk g J y.1 := by
  induction h with
  | rel x y h =>
    obtain ⟨j, hj, h1, h2⟩ := h
    refine ⟨x.2.map_refl.symm.trans h2.symm, fun J hJ => ?_⟩
    rw [← h1]
    exact (Cell.mk_adjacent (hJ hj) x.1).symm
  | refl => exact ⟨rfl, fun _ _ => rfl⟩
  | symm x y _ ih => exact ⟨ih.1.symm, fun J hJ => (ih.2 J (ih.1 ▸ hJ)).symm⟩
  | trans x y z _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun J hJ => (ih.2 J hJ).trans (ih'.2 J (ih.1 ▸ hJ))⟩

/-- **The simplices of the barycentric subdivision.** A simplex of a small tetrahedron lies in a
simplex of another one exactly when its vertices have numbers that occur there and the flags of the
two tetrahedra lie in the same cell for the remaining numbers. -/
theorem simplex_subset_iff {F F' : Flag τ} {s s' : Finset (Fin 4)} (hs : s.Nonempty) :
    EdgeDegree.simplex (barycentricSubdivision g) F s ⊆
        EdgeDegree.simplex (barycentricSubdivision g) F' s' ↔
      s ⊆ s' ∧ Cell.mk g (s : Set (Fin 4))ᶜ F = Cell.mk g (s : Set (Fin 4))ᶜ F' := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := EdgeDegree.exists_support_eq F hs
    have hp' : ∀ a, a ∈ s ↔ (p : Fin 4 → ℝ) a ≠ 0 := fun a => by
      rw [← show (EdgeDegree.support ⟨F, p⟩).2 = s from congrArg Prod.snd hp]
      simp [EdgeDegree.support]
    obtain ⟨q, hq, hpq⟩ := h ⟨p, fun a ha => not_not.1 (mt (hp' a).2 ha), rfl⟩
    have key := mk_eq_of_eqvGen (EdgeDegree.eqvGen_support (Quot.eqvGen_exact hpq.symm))
    rw [hp] at key
    refine ⟨fun a ha => ?_, key.2 _ subset_rfl⟩
    rw [show s = (EdgeDegree.support ⟨F', q⟩).2 from key.1] at ha
    by_contra hne
    exact (Finset.mem_filter.1 ha).2 (hq a hne)
  · rintro ⟨h, h'⟩
    rw [eq_of_mk_eq (f := fun F => EdgeDegree.simplex (barycentricSubdivision g) F s)
      (fun j hj F => simplex_adjacent F hj) h']
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, fun a ha => hp a fun ha' => ha (h ha'), rfl⟩

/-- The vertex `i` of a tetrahedron of the second barycentric subdivision.  The tetrahedron is a
flag of the first subdivision, and its vertex `i` is the simplex of dimension `i` of this flag. -/
def secondVertex (g : TetrahedralGluing τ) (Φ : Flag (Flag τ)) (i : Fin 4) :
    simplices (barycentricSubdivision g) :=
  ⟨EdgeDegree.simplex (barycentricSubdivision g) Φ.1 ((Finset.Iic i).map Φ.2.toEmbedding),
    Φ.1, _, Finset.nonempty_Iic.map, rfl⟩

/-- The order of the vertices of two tetrahedra of the second subdivision. -/
theorem secondVertex_le_iff {Φ Ψ : Flag (Flag τ)} {i j : Fin 4} :
    secondVertex g Φ i ≤ secondVertex g Ψ j ↔
      (Finset.Iic i).map Φ.2.toEmbedding ⊆ (Finset.Iic j).map Ψ.2.toEmbedding ∧
        Cell.mk g (↑((Finset.Iic i).map Φ.2.toEmbedding))ᶜ Φ.1 =
          Cell.mk g (↑((Finset.Iic i).map Φ.2.toEmbedding))ᶜ Ψ.1 :=
  simplex_subset_iff (Finset.nonempty_Iic.map)

/-- The vertices of a tetrahedron of the second subdivision are in order. -/
theorem strictMono_secondVertex (Φ : Flag (Flag τ)) : StrictMono (secondVertex g Φ) := by
  intro i j h
  refine lt_of_le_not_ge (secondVertex_le_iff.2 ⟨Finset.map_subset_map.2
    (Finset.Iic_subset_Iic.2 h.le), rfl⟩) fun h' => ?_
  exact h.not_ge (Finset.Iic_subset_Iic.1 (Finset.map_subset_map.1 (secondVertex_le_iff.1 h').1))

/-- Vertices of two tetrahedra that agree have the same number. -/
theorem eq_of_secondVertex_eq {Φ Ψ : Flag (Flag τ)} {i j : Fin 4}
    (h : secondVertex g Φ i = secondVertex g Ψ j) : i = j := by
  have h1 := Finset.card_le_card (secondVertex_le_iff.1 h.le).1
  have h2 := Finset.card_le_card (secondVertex_le_iff.1 h.ge).1
  simp only [Finset.card_map, Fin.card_Iic] at h1 h2
  exact Fin.ext (by omega)

/-- Vertices of two tetrahedra agree when the initial segments of the orderings and the cells do. -/
theorem secondVertex_eq_iff {Φ Ψ : Flag (Flag τ)} {i : Fin 4} :
    secondVertex g Φ i = secondVertex g Ψ i ↔
      (Finset.Iic i).map Φ.2.toEmbedding = (Finset.Iic i).map Ψ.2.toEmbedding ∧
        Cell.mk g (↑((Finset.Iic i).map Φ.2.toEmbedding))ᶜ Φ.1 =
          Cell.mk g (↑((Finset.Iic i).map Φ.2.toEmbedding))ᶜ Ψ.1 := by
  constructor
  · intro h
    exact ⟨(secondVertex_le_iff.1 h.le).1.antisymm (secondVertex_le_iff.1 h.ge).1,
      (secondVertex_le_iff.1 h.le).2⟩
  · rintro ⟨h1, h2⟩
    refine (secondVertex_le_iff.2 ⟨h1.subset, h2⟩).antisymm
      (secondVertex_le_iff.2 ⟨h1.symm.subset, ?_⟩)
    rw [← h1]
    exact h2.symm

/-- An involution changes only the vertex with its number. -/
theorem secondVertex_adjacent {i j : Fin 4} (h : i ≠ j) (Φ : Flag (Flag τ)) :
    secondVertex g (adjacent (barycentricSubdivision g) j Φ) i = secondVertex g Φ i := by
  rw [secondVertex_eq_iff]
  by_cases h3 : j = 3
  · subst h3
    refine ⟨rfl, Cell.mk_adjacent (j := Φ.2 3) (Set.mem_compl fun hm => ?_) Φ.1⟩
    obtain ⟨k, hk, hk'⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hm)
    obtain rfl : k = 3 := Φ.2.injective hk'
    exact h (le_antisymm (Fin.le_last i) (Finset.mem_Iic.1 hk))
  · rw [adjacent_of_ne h3]
    refine ⟨?_, rfl⟩
    have key : ∀ i j : Fin 4, i ≠ j → j ≠ 3 →
        (Finset.Iic i).map (swap j (j + 1)).toEmbedding = Finset.Iic i := by decide
    conv_rhs => rw [← key i j h h3]
    rw [Finset.map_map]
    rfl

/-- **Tetrahedra of the second subdivision with common vertices.** If two of them have the same
vertices with numbers outside `J`, and there is such a number, then the involutions numbered in `J`
lead from one to the other. -/
theorem mk_eq_of_secondVertex_eq {Φ Ψ : Flag (Flag τ)} {J : Set (Fin 4)} (hJ : Jᶜ.Nonempty)
    (h : ∀ i ∉ J, secondVertex g Φ i = secondVertex g Ψ i) :
    Cell.mk (barycentricSubdivision g) J Φ = Cell.mk (barycentricSubdivision g) J Ψ := by
  obtain ⟨F, σ⟩ := Φ
  obtain ⟨F', σ'⟩ := Ψ
  obtain ⟨l, hl, hmax⟩ := (Set.toFinite Jᶜ).exists_maximal hJ
  have hle : ∀ i ∉ J, i ≤ l := fun i hi => not_lt.1 fun hlt => hlt.not_ge (hmax hi hlt.le)
  -- the flags of the first subdivision are joined behind the last common vertex
  have h1 : Cell.mk (barycentricSubdivision g) J (F, σ) =
      Cell.mk (barycentricSubdivision g) J (F', σ) := by
    refine eq_of_mk_eq (f := fun F => Cell.mk (barycentricSubdivision g) J (F, σ))
      (fun m hm F => ?_) (secondVertex_eq_iff.1 (h l hl)).2
    obtain ⟨i, rfl⟩ := σ.surjective m
    have hi : l < i := not_le.1 fun hi => hm (Finset.mem_map_of_mem _ (Finset.mem_Iic.2 hi))
    refine Cell.mk_cross (g := barycentricSubdivision g) (i := i) ?_ (fun t σ => ?_) F σ
    · by_contra h3
      exact ((Fin.le_last i).trans (hle 3 h3)).not_gt hi
    · refine Cell.mk_mul t σ _ fun j hj k hk => ?_
      have hki : k < i := (hk.trans (hle j hj)).trans_lt hi
      have hk3 : k < 3 := hki.trans_le (Fin.le_last i)
      rwa [swap_apply_of_ne_of_ne hki.ne hk3.ne]
  refine h1.trans ?_
  obtain ⟨π, rfl⟩ : ∃ π, σ = σ' * π := ⟨σ'⁻¹ * σ, by simp⟩
  refine Cell.mk_mul F' σ' π fun i hi k hk => ?_
  have hm := Finset.mem_map_of_mem (σ' * π).toEmbedding (Finset.mem_Iic.2 hk)
  rw [(secondVertex_eq_iff.1 (h i hi)).1] at hm
  simpa using hm

/-- **The simplices of the second subdivision.** They are the nonempty sets of vertices of one of
its tetrahedra. -/
theorem mem_secondComplex_iff {c : Finset (simplices (barycentricSubdivision g))} :
    c ∈ (secondComplex g).faces ↔ ∃ Φ, ∃ J : Finset (Fin 4), J.Nonempty ∧
      J.map ⟨secondVertex g Φ, (strictMono_secondVertex Φ).injective⟩ = c := by
  classical
  constructor
  · rintro ⟨hne, hc⟩
    -- the largest simplex of the chain belongs to a flag `F`, which has all the others as faces
    obtain ⟨m, hm, hmax⟩ := c.exists_maximal hne
    obtain ⟨F, s, -, hF⟩ := m.2
    have hface : ∀ x ∈ c, ∃ s : Finset (Fin 4), s.Nonempty ∧
        EdgeDegree.simplex (barycentricSubdivision g) F s = x.1 := by
      rintro ⟨x, F', s', hs', rfl⟩ hx
      have h : EdgeDegree.simplex (barycentricSubdivision g) F' s' ⊆
          EdgeDegree.simplex (barycentricSubdivision g) F s :=
        hF ▸ (hc.total hx hm).elim id fun h => hmax hx h
      have h' := ((simplex_subset_iff hs').1 h).2
      exact ⟨s', hs', ((simplex_subset_iff hs').2 ⟨subset_rfl, h'.symm⟩).antisymm
        ((simplex_subset_iff hs').2 ⟨subset_rfl, h'⟩)⟩
    choose! S hS hS' using hface
    have hmono : ∀ x ∈ c, ∀ y ∈ c, x ≤ y → S x ⊆ S y := fun x hx y hy h =>
      ((simplex_subset_iff (F := F) (F' := F) (hS x hx)).1
        ((hS' x hx).subset.trans (Set.Subset.trans h (hS' y hy).symm.subset))).1
    -- the sets of dimensions are initial segments of an ordering
    let f : Fin 4 → ℕ := fun a => (c.filter fun x => a ∉ S x).card
    have hf : ∀ x ∈ c, ∀ a ∈ S x, ∀ b ∉ S x, f a < f b := by
      refine fun x hx a ha b hb => Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2
        ⟨x, by simp [hx, hb], by simp [ha]⟩)
      intro y hy
      obtain ⟨hy, hay⟩ := Finset.mem_filter.1 hy
      refine Finset.mem_filter.2 ⟨hy, fun hby => ?_⟩
      exact (hc.total hx hy).elim (fun h => hay (hmono x hx y hy h ha))
        fun h => hb (hmono y hy x hx h hby)
    let σ : Perm (Fin 4) := Tuple.sort f
    have hσ : ∀ x ∈ c, ∃ i, secondVertex g (F, σ) i = x := by
      intro x hx
      obtain ⟨i, hi, hmax⟩ := (Finset.univ.filter fun i => σ i ∈ S x).exists_maximal <| by
        obtain ⟨a, ha⟩ := hS x hx
        exact ⟨σ.symm a, by simpa using ha⟩
      refine ⟨i, Subtype.ext ((congrArg _ (Finset.ext fun a => ?_)).trans (hS' x hx))⟩
      obtain ⟨k, rfl⟩ := σ.surjective a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hmax
      refine (Finset.mem_map' σ.toEmbedding).trans
        (Finset.mem_Iic.trans ⟨fun hk => ?_, fun hk => ?_⟩)
      · by_contra h
        exact (Tuple.monotone_sort f hk).not_gt (hf x hx _ hi _ h)
      · exact (le_total k i).elim id (hmax hk)
    refine ⟨(F, σ), Finset.univ.filter fun i => secondVertex g (F, σ) i ∈ c, ?_, ?_⟩
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨i, rfl⟩ := hσ x hx
      exact ⟨i, by simpa using hx⟩
    · ext x
      constructor
      · intro hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hx
        exact (Finset.mem_filter.1 hi).2
      · intro hx
        obtain ⟨i, rfl⟩ := hσ x hx
        exact Finset.mem_map_of_mem _ (by simpa using hx)
  · rintro ⟨Φ, J, hJ, rfl⟩
    refine ⟨hJ.map, ?_⟩
    rw [Finset.coe_map]
    exact (strictMono_secondVertex Φ).monotone.isChain_image (isChain_of_trichotomous _)

end Published2.GluingFlag
