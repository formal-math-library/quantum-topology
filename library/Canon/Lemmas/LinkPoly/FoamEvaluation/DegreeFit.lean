import Canon.LinkPoly.FoamEvaluation.Degree
import Canon.Lemmas.LinkPoly.FoamEvaluation.DegreeStar

/-!
# The degree of a foam and its bichrome surfaces

Every stratum of a closed foam lies in as many bichrome surfaces of a colouring as its weight
says, so the degree is minus the sum of their Euler characteristics.

* `GlFoam.Colouring.sum_eulerChar_bichrome`: the sum of the Euler characteristics of the bichrome
  surfaces is minus the degree.
-/

namespace GlFoam

open Triangulation

variable {α : Type} [DecidableEq α] {N : ℕ} {F : Foam α}

/-- The unordered pairs of pigments, as increasing pairs. -/
def pigmentPairs (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p => p.1 < p.2

/-- The pairs parted by two disjoint sets are as many as the product of their sizes. -/
theorem card_parted_pairs {X Y : Finset (Fin N)} (h : Disjoint X Y) :
    ((pigmentPairs N).filter fun p => (p.1 ∈ X ∧ p.2 ∈ Y) ∨ (p.1 ∈ Y ∧ p.2 ∈ X)).card =
      X.card * Y.card := by
  rw [← Finset.card_product]
  refine Finset.card_nbij' (fun p => if p.1 ∈ X then p else p.swap)
    (fun p => if p.1 < p.2 then p else p.swap) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [pigmentPairs, Finset.mem_coe, Finset.mem_filter] at hp
    simp only [Finset.mem_coe, Finset.mem_product]
    rcases hp.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, h2]
    · simp [Finset.disjoint_right.1 h h1, h1, h2]
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_product] at hp
    simp only [pigmentPairs, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    have hne : p.1 ≠ p.2 := fun e => Finset.disjoint_left.1 h hp.1 (e ▸ hp.2)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · simp [hlt, hp]
    · simp [hlt, hp, not_lt.2 hlt.le]
  · intro p hp
    simp only [pigmentPairs, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    by_cases hX : p.1 ∈ X
    · simp [hX, hp.1]
    · simp [hX, not_lt.2 hp.1.le]
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_product] at hp
    by_cases hlt : p.1 < p.2
    · simp [hlt, hp.1]
    · have hn : p.2 ∉ X := fun e => Finset.disjoint_left.1 h e hp.2
      simp [hlt, hn]

namespace Colouring

variable (c : Colouring N F)

/-- The pairs of pigments told apart by some triangle of a set. -/
def separatedPairs (A : Finset (Fin F.numTriangles)) : Finset (Fin N × Fin N) :=
  (pigmentPairs N).filter fun p => ∃ t ∈ A, ¬(p.1 ∈ c.pigments t ↔ p.2 ∈ c.pigments t)

/-- The pairs of pigments parted at a thick side are as many as its product of thin
thicknesses. -/
theorem card_circlePairs {s : F.Side} (hs : IsThick F.vertex F.prev s)
    [DecidablePred fun p : Fin N × Fin N => c.IsCircleSide p.1 p.2 s] :
    (((pigmentPairs N).filter fun p => c.IsCircleSide p.1 p.2 s).card : ℤ) = F.thinProduct s := by
  have h := card_parted_pairs (c.disjoint_pigments_thin hs)
  have e : ((pigmentPairs N).filter fun p => c.IsCircleSide p.1 p.2 s) =
      (pigmentPairs N).filter fun p =>
        (p.1 ∈ c.pigments (F.prev s).1 ∧ p.2 ∈ c.pigments (F.prev (F.prev s)).1) ∨
          (p.1 ∈ c.pigments (F.prev (F.prev s)).1 ∧ p.2 ∈ c.pigments (F.prev s).1) := by
    ext p
    simp only [Finset.mem_filter, IsCircleSide, hs, true_and]
    tauto
  rw [e, h, Nat.cast_mul]
  simp [Foam.thinProduct, pigments, c.2.1]

/-- Among triangles with a full one, the pairs told apart are those split by the full one and
those of its own pigments that are parted. -/
theorem card_separatedPairs {A : Finset (Fin F.numTriangles)} {t : Fin F.numTriangles}
    (ht : t ∈ A) (hfull : ∀ t' ∈ A, c.pigments t' ⊆ c.pigments t) (P : Fin N × Fin N → Prop)
    [DecidablePred P]
    (hP : ∀ p ∈ pigmentPairs N, P p ↔
      p.1 ∈ c.pigments t ∧ p.2 ∈ c.pigments t ∧
        ∃ t' ∈ A, ¬(p.1 ∈ c.pigments t' ↔ p.2 ∈ c.pigments t')) :
    ((c.separatedPairs A).card : ℤ) = F.topWeight N A + ((pigmentPairs N).filter P).card := by
  classical
  set U := c.pigments t with hU
  have hsup : (A.sup fun x => F.thickness (F.facet x)) = U.card := by
    refine le_antisymm (Finset.sup_le fun x hx => ?_) ?_
    · rw [← c.2.1 (F.facet x)]
      exact Finset.card_le_card (hfull x hx)
    · rw [hU, pigments, c.2.1]
      exact Finset.le_sup (f := fun x => F.thickness (F.facet x)) ht
  have hle : U.card ≤ N := (Finset.card_le_univ U).trans_eq (Fintype.card_fin N)
  have h1 := card_parted_pairs (X := U) (Y := Uᶜ) disjoint_compl_right
  rw [Finset.card_compl, Fintype.card_fin] at h1
  have e : c.separatedPairs A =
      ((pigmentPairs N).filter fun p => (p.1 ∈ U ∧ p.2 ∈ Uᶜ) ∨ (p.1 ∈ Uᶜ ∧ p.2 ∈ U)) ∪
        (pigmentPairs N).filter P := by
    ext p
    simp only [separatedPairs, Finset.mem_union, Finset.mem_filter, Finset.mem_compl]
    constructor
    · rintro ⟨hp, t', ht', hsep⟩
      have h3 := @hfull t' ht' p.1
      have h4 := @hfull t' ht' p.2
      by_cases a : p.1 ∈ U
      · by_cases b : p.2 ∈ U
        · exact Or.inr ⟨hp, (hP p hp).2 ⟨a, b, t', ht', hsep⟩⟩
        · exact Or.inl ⟨hp, Or.inl ⟨a, b⟩⟩
      · by_cases b : p.2 ∈ U
        · exact Or.inl ⟨hp, Or.inr ⟨a, b⟩⟩
        · exact absurd ⟨fun h => absurd (h3 h) a, fun h => absurd (h4 h) b⟩ hsep
    · rintro (⟨hp, h⟩ | ⟨hp, h⟩)
      · exact ⟨hp, t, ht, by tauto⟩
      · exact ⟨hp, ((hP p hp).1 h).2.2⟩
  rw [e, Finset.card_union_of_disjoint, h1, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hle]
  · simp [Foam.topWeight, hsup]
  · refine Finset.disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨hp1, h⟩ := Finset.mem_filter.1 hp
    obtain ⟨-, hPp⟩ := Finset.mem_filter.1 hp'
    obtain ⟨a, b, -⟩ := (hP p hp1).1 hPp
    simp only [Finset.mem_compl] at h
    tauto

/-- A circle side tells its pigments apart. -/
theorem separated_of_circleSide {i j : Fin N} {s : F.Side} (hs : c.IsCircleSide i j s) :
    ∃ a : F.Side, edge F.vertex a = edge F.vertex s ∧
      ¬(i ∈ c.pigments a.1 ↔ j ∈ c.pigments a.1) := by
  obtain ⟨a, -, ea, -, ha, -, -⟩ := c.mem_parts_of_circleSide hs
  simp only [only, Finset.mem_filter, Finset.mem_univ, true_and] at ha
  exact ⟨a, ea, fun h => ha.2 (h.1 ha.1)⟩

/-- A triangle weight counts the bichrome surfaces through the triangle. -/
theorem card_separatedPairs_singleton (t : Fin F.numTriangles) :
    ((c.separatedPairs {t}).card : ℤ) = F.topWeight N {t} := by
  rw [c.card_separatedPairs (Finset.mem_singleton_self t)
    (fun t' h => by rw [Finset.mem_singleton.1 h]) (fun _ => False)
    (fun p _ => ⟨False.elim, ?_⟩)]
  · simp
  · rintro ⟨h1, h2, t', ht', hsep⟩
    rw [Finset.mem_singleton.1 ht'] at hsep
    exact hsep ⟨fun _ => h2, fun _ => h1⟩

open scoped Classical in
/-- An edge weight counts the bichrome surfaces through the edge. -/
theorem card_separatedPairs_edge (hF : F.IsClosed) (r : F.Side) :
    ((c.separatedPairs ((Finset.univ.filter fun s =>
        edge F.vertex s = edge F.vertex r).image Prod.fst)).card : ℤ) =
      F.edgeWeight N (edge F.vertex r) := by
  set A := (Finset.univ.filter fun s : F.Side => edge F.vertex s = edge F.vertex r).image Prod.fst
    with hA
  have memA : ∀ t, t ∈ A ↔ ∃ s : F.Side, edge F.vertex s = edge F.vertex r ∧ s.1 = t := fun t => by
    simp only [hA, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨d, hde, hfull, hd⟩ : ∃ d : F.Side, edge F.vertex d = edge F.vertex r ∧
      (∀ t ∈ A, c.pigments t ⊆ c.pigments d.1) ∧
      ∀ s, edge F.vertex s = edge F.vertex r → IsThick F.vertex F.prev s → s = d := by
    rcases hF.regular_or_binding r with h | h
    · refine ⟨r, rfl, fun t ht => ?_, fun s hs hth => ?_⟩
      · obtain ⟨s, hs, rfl⟩ := (memA t).1 ht
        rw [c.pigments_eq_of_regular h hs]
      · have h3 : (sidesAlong F.vertex s).card = 3 := hth.1
        have h2 : (sidesAlong F.vertex r).card = 2 := h
        rw [Foam.sidesAlong_congr hs, h2] at h3
        omega
    · obtain ⟨d, ⟨hd, hde⟩, hu⟩ := Foam.existsUnique_thick h
      refine ⟨d, hde, fun t ht => ?_, fun s hs hth => hu s ⟨hth, hs⟩⟩
      obtain ⟨s, hs, rfl⟩ := (memA t).1 ht
      have hm := Foam.mem_sidesAlong.2 (hs.trans hde.symm)
      rw [(Foam.sidesAlong_of_binding hd.1).2.2.2] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact subset_rfl
      · exact fun i hi => (c.mem_pigments_thick hd i).2 (Or.inl hi)
      · exact fun i hi => (c.mem_pigments_thick hd i).2 (Or.inr hi)
  rw [c.card_separatedPairs ((memA _).2 ⟨d, hde, rfl⟩) hfull
    (fun p => c.IsCircleSide p.1 p.2 d) fun p _ => ⟨fun h => ?_, ?_⟩]
  · unfold Foam.edgeWeight
    rw [← hA]
    congr 1
    by_cases hth : IsThick F.vertex F.prev d
    · rw [c.card_circlePairs hth]
      refine (Finset.sum_eq_single_of_mem d (Finset.mem_filter.2 ⟨Finset.mem_univ _, hde, hth⟩)
        fun s hs hne => absurd ?_ hne).symm
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hs
      exact hd s h1 h2
    · rw [Finset.filter_false_of_mem fun p _ h => hth h.1, Finset.card_empty, Nat.cast_zero]
      refine (Finset.sum_eq_zero fun s hs => absurd ?_ hth).symm
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hs
      exact hd s h1 h2 ▸ h2
  · obtain ⟨-, -, -, -, -, -, h3⟩ := c.mem_parts_of_circleSide h
    simp only [common, Finset.mem_filter, Finset.mem_univ, true_and] at h3
    obtain ⟨a, ea, hsep⟩ := c.separated_of_circleSide h
    exact ⟨h3.1, h3.2, a.1, (memA _).2 ⟨a, ea.trans hde, rfl⟩, hsep⟩
  · rintro ⟨hi, hj, t', ht', hsep⟩
    obtain ⟨s, hse, rfl⟩ := (memA t').1 ht'
    obtain ⟨x, hx, hxe⟩ := c.exists_circleSide_of_edge hF (r := d) (r' := s)
      (hse.trans hde.symm) (Or.inl hi)
      (by by_contra h
          simp only [not_or] at h
          exact hsep ⟨fun e => absurd e h.1, fun e => absurd e h.2⟩)
      fun h => hsep ⟨fun e => h.2.1 hj, fun e => h.1.1 hi⟩
    rwa [← hd x (hxe.trans hde) hx.1]

open scoped Classical in
/-- A vertex weight counts the bichrome surfaces through the vertex. -/
theorem card_separatedPairs_vertex (hF : F.IsClosed) {v : α} (hv : v ∈ points F.vertex) :
    ((c.separatedPairs (F.starTriangles v)).card : ℤ) = F.vertexWeight N v := by
  obtain ⟨⟨t₀, k⟩, -, hk⟩ := Finset.mem_image.1 hv
  obtain ⟨t, ht, hfull⟩ := c.exists_full_triangle hF (Foam.mem_starTriangles.2 ⟨k, hk⟩)
  let P : Fin N × Fin N → Prop := fun p => (c.circleSidesAt p.1 p.2 v).Nonempty
  rw [c.card_separatedPairs ht hfull P fun p _ => ⟨fun h => ?_, ?_⟩]
  · have hsum : ∑ s ∈ F.thickAt v, F.thinProduct s =
        2 * (((pigmentPairs N).filter P).card : ℤ) := by
      rw [Finset.sum_congr rfl fun s hs => (c.card_circlePairs (Foam.mem_thickAt.1 hs).2).symm,
        Finset.card_filter P, Nat.cast_sum, Finset.mul_sum]
      simp only [Finset.card_filter, Nat.cast_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Nat.cast_sum, ← Finset.card_filter]
      show ((c.circleSidesAt p.1 p.2 v).card : ℤ) = _
      by_cases h : P p
      · simp [h, c.card_circleSidesAt hF h]
      · simp only [h, if_false, Nat.cast_zero, mul_zero]
        simp [Finset.not_nonempty_iff_eq_empty.1 h]
    have htop : F.starTriangles v = Finset.univ.filter fun t => ∃ k, F.vertex t k = v := by
      ext x; simp [Foam.mem_starTriangles]
    have hth : F.thickAt v =
        Finset.univ.filter fun s => v ∈ edge F.vertex s ∧ IsThick F.vertex F.prev s := by
      ext x; simp [Foam.mem_thickAt]
    unfold Foam.vertexWeight
    rw [← htop, ← hth, hsum]
    congr 1
    by_cases h0 : ((pigmentPairs N).filter P).card = 0
    · simp [h0]
    · obtain ⟨p, hp⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h0)
      have h2 := c.card_circleSidesAt hF (Finset.mem_filter.1 hp).2
      have h3 : (c.circleSidesAt p.1 p.2 v).card ≤ (F.thickAt v).card :=
        Finset.card_le_card fun s hs => by
          obtain ⟨a, b⟩ := c.mem_circleSidesAt.1 hs
          exact Foam.mem_thickAt.2 ⟨b, a.1⟩
      rw [show max 1 (min 2 ((F.thickAt v).card : ℤ)) = 2 by omega]
      omega
  · obtain ⟨s, hs⟩ := h
    obtain ⟨hs1, hs2⟩ := c.mem_circleSidesAt.1 hs
    obtain ⟨-, -, -, -, -, -, h3⟩ := c.mem_parts_of_circleSide hs1
    simp only [common, Finset.mem_filter, Finset.mem_univ, true_and] at h3
    obtain ⟨a, ea, hsep⟩ := c.separated_of_circleSide hs1
    have hst := Foam.mem_starTriangles_of_mem_edge hs2
    exact ⟨hfull _ hst h3.1, hfull _ hst h3.2, a.1,
      Foam.mem_starTriangles_of_mem_edge (ea ▸ hs2), hsep⟩
  · rintro ⟨hi, hj, t', ht', hsep⟩
    obtain ⟨s, hs, hsv⟩ := c.exists_circle_of_separated hF ht' ht ht hi hj hsep
    exact ⟨s, c.mem_circleSidesAt.2 ⟨hs, hsv⟩⟩

open scoped Classical in
/-- The Euler characteristics of the bichrome surfaces of a colouring add up to minus the degree
as soon as the weight of every edge and vertex counts the pairs of pigments told apart there. -/
theorem sum_eulerChar_bichrome_of_weights
    (hedge : ∀ r : F.Side, ((c.separatedPairs ((Finset.univ.filter fun s =>
      edge F.vertex s = edge F.vertex r).image Prod.fst)).card : ℤ) =
        F.edgeWeight N (edge F.vertex r))
    (hvert : ∀ v ∈ points F.vertex,
      ((c.separatedPairs (F.starTriangles v)).card : ℤ) = F.vertexWeight N v) :
    ∑ p ∈ pigmentPairs N, eulerChar F.vertex (c.bichrome p.1 p.2) = -F.degree N := by
  have swap : ∀ {β : Type} (S : Finset β) (A : β → Finset (Fin F.numTriangles)),
      ∑ p ∈ pigmentPairs N, ((S.filter fun x => ∃ t ∈ A x, t ∈ c.bichrome p.1 p.2).card : ℤ) =
        ∑ x ∈ S, ((c.separatedPairs (A x)).card : ℤ) := by
    intro β S A
    simp only [Finset.card_filter, separatedPairs, Nat.cast_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => ?_
    simp only [mem_bichrome]
  have eV : ∀ p : Fin N × Fin N,
      (((c.bichrome p.1 p.2) ×ˢ Finset.univ).image fun s => tail F.vertex s) =
        (points F.vertex).filter fun v => ∃ t ∈ F.starTriangles v, t ∈ c.bichrome p.1 p.2 := by
    intro p
    ext v
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true,
      Finset.mem_filter, points, true_and, Foam.mem_starTriangles, tail]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s, rfl⟩, s.1, ⟨s.2, rfl⟩, hs⟩
    · rintro ⟨-, t, ⟨k, rfl⟩, ht⟩
      exact ⟨(t, k), ht, rfl⟩
  have eE : ∀ p : Fin N × Fin N,
      (((c.bichrome p.1 p.2) ×ˢ Finset.univ).image fun s => edge F.vertex s) =
        (Finset.univ.image (edge F.vertex)).filter fun e =>
          ∃ t ∈ (Finset.univ.filter fun s => edge F.vertex s = e).image Prod.fst,
            t ∈ c.bichrome p.1 p.2 := by
    intro p
    ext e
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true,
      Finset.mem_filter, true_and]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s, rfl⟩, s.1, ⟨s, rfl, rfl⟩, hs⟩
    · rintro ⟨-, t, ⟨s, rfl, rfl⟩, ht⟩
      exact ⟨s, ht, rfl⟩
  have eT : ∀ p : Fin N × Fin N, c.bichrome p.1 p.2 =
      (Finset.univ : Finset (Fin F.numTriangles)).filter fun x =>
        ∃ t ∈ ({x} : Finset (Fin F.numTriangles)), t ∈ c.bichrome p.1 p.2 := by
    intro p; ext x; simp
  unfold eulerChar
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hV : ∑ p ∈ pigmentPairs N,
      ((((c.bichrome p.1 p.2) ×ˢ Finset.univ).image fun s => tail F.vertex s).card : ℤ) =
      ∑ v ∈ points F.vertex, F.vertexWeight N v := by
    rw [Finset.sum_congr rfl fun p _ => by rw [eV p], swap (points F.vertex) F.starTriangles]
    exact Finset.sum_congr rfl fun v hv => hvert v hv
  have hE : ∑ p ∈ pigmentPairs N,
      ((((c.bichrome p.1 p.2) ×ˢ Finset.univ).image fun s => edge F.vertex s).card : ℤ) =
      ∑ e ∈ Finset.univ.image (edge F.vertex), F.edgeWeight N e := by
    rw [Finset.sum_congr rfl fun p _ => by rw [eE p],
      swap (Finset.univ.image (edge F.vertex))
        fun e => (Finset.univ.filter fun s => edge F.vertex s = e).image Prod.fst]
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 he
    exact hedge r
  have hT : ∑ p ∈ pigmentPairs N, ((c.bichrome p.1 p.2).card : ℤ) =
      ∑ t, F.topWeight N {t} := by
    rw [Finset.sum_congr rfl fun p _ => by rw [eT p],
      swap Finset.univ fun x => ({x} : Finset (Fin F.numTriangles))]
    exact Finset.sum_congr rfl fun t _ => c.card_separatedPairs_singleton t
  rw [hV, hE, hT, Foam.degree]
  ring

/-- **The degree fits**: the Euler characteristics of the bichrome surfaces of a colouring of a
closed foam add up to minus the degree of the foam. -/
theorem sum_eulerChar_bichrome (hF : F.IsClosed) :
    ∑ p ∈ pigmentPairs N, eulerChar F.vertex (c.bichrome p.1 p.2) = -F.degree N :=
  c.sum_eulerChar_bichrome_of_weights (c.card_separatedPairs_edge hF)
    fun _ hv => c.card_separatedPairs_vertex hF hv

end Colouring

end GlFoam
