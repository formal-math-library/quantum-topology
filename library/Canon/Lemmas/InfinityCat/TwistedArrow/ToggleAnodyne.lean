import Canon.Lemmas.InfinityCat.RightAnodyne
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PairingCore
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Rank
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RankNat

/-!
# Inner anodyne subcomplexes of a simplex by toggling a vertex

A subcomplex of `Δ[N]` is determined by the set of vertex sets of its nondegenerate simplices.
If the missing vertex sets are paired by toggling a vertex which is never the first one, in a
well-founded way, then the inclusion of the subcomplex lifts against right fibrations; it is inner
anodyne if the vertex is never the last one either.

## Main results

* `SSet.stdSimplex.simplexOfFinset`: the nondegenerate simplices are their vertex sets.
* `SSet.Toggle.innerAnodyneExtensions`, `SSet.Toggle.exists_lift_of_isRightFibration`: the
  criteria.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace SSet

namespace stdSimplex

variable {N : ℕ}

/-- The vertex set of a simplex of `Δ[N]`. -/
def vertexSet {d : ℕ} (x : (Δ[N] : SSet.{u}) _⦋d⦌) : Finset (Fin (N + 1)) :=
  Finset.univ.image fun i => x i

/-- A vertex belongs to the vertex set when it is a value. -/
lemma mem_vertexSet {d : ℕ} {x : (Δ[N] : SSet.{u}) _⦋d⦌} {j : Fin (N + 1)} :
    j ∈ vertexSet x ↔ ∃ i, x i = j := by
  simp [vertexSet]

/-- The vertex set of a nondegenerate `d`-simplex has `d + 1` elements. -/
lemma card_vertexSet {d : ℕ} {x : (Δ[N] : SSet.{u}) _⦋d⦌}
    (hx : x ∈ (Δ[N] : SSet.{u}).nonDegenerate d) : (vertexSet x).card = d + 1 := by
  rw [vertexSet, Finset.card_image_of_injective _
    ((mem_nonDegenerate_iff_strictMono _).1 hx).injective]
  simp

/-- The nondegenerate simplex with a given vertex set. -/
def simplexOfFinset {d : ℕ} (s : Finset (Fin (N + 1))) (h : s.card = d + 1) :
    (Δ[N] : SSet.{u}) _⦋d⦌ :=
  objEquiv.symm (SimplexCategory.Hom.mk (s.orderEmbOfFin h).toOrderHom)

/-- The simplex with a given vertex set is nondegenerate. -/
lemma simplexOfFinset_mem_nonDegenerate {d : ℕ} (s : Finset (Fin (N + 1)))
    (h : s.card = d + 1) : simplexOfFinset.{u} s h ∈ (Δ[N] : SSet.{u}).nonDegenerate d :=
  (mem_nonDegenerate_iff_strictMono _).2 fun _ _ hab => (s.orderEmbOfFin h).strictMono hab

/-- The vertex set of the simplex with vertex set `s` is `s`. -/
lemma vertexSet_simplexOfFinset {d : ℕ} (s : Finset (Fin (N + 1))) (h : s.card = d + 1) :
    vertexSet (simplexOfFinset.{u} s h) = s := by
  apply Finset.coe_injective
  simp only [vertexSet, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact s.range_orderEmbOfFin h

/-- Nondegenerate simplices with the same vertex set are equal as simplices of any dimension. -/
lemma mk_eq_mk_of_vertexSet_eq {d d' : ℕ} {x : (Δ[N] : SSet.{u}) _⦋d⦌}
    {y : (Δ[N] : SSet.{u}) _⦋d'⦌} (hx : x ∈ (Δ[N] : SSet.{u}).nonDegenerate d)
    (hy : y ∈ (Δ[N] : SSet.{u}).nonDegenerate d') (h : vertexSet x = vertexSet y) :
    S.mk x = S.mk y := by
  obtain rfl : d = d' := by
    have := card_vertexSet hx
    rw [h, card_vertexSet hy] at this
    omega
  have : x = y := by
    refine stdSimplex.ext _ _ fun i => ?_
    have e₁ := Finset.orderEmbOfFin_unique (card_vertexSet hy) (f := fun i => x i)
      (fun i => h ▸ mem_vertexSet.2 ⟨i, rfl⟩) ((mem_nonDegenerate_iff_strictMono _).1 hx)
    have e₂ := Finset.orderEmbOfFin_unique (card_vertexSet hy) (f := fun i => y i)
      (fun i => mem_vertexSet.2 ⟨i, rfl⟩) ((mem_nonDegenerate_iff_strictMono _).1 hy)
    exact (congrFun e₁ i).trans (congrFun e₂ i).symm
  rw [this]

/-- The vertex set of a face of a nondegenerate simplex. -/
lemma vertexSet_δ {d : ℕ} {x : (Δ[N] : SSet.{u}) _⦋d + 1⦌}
    (hx : x ∈ (Δ[N] : SSet.{u}).nonDegenerate (d + 1)) (i : Fin (d + 2)) :
    vertexSet ((Δ[N] : SSet.{u}).δ i x) = (vertexSet x).erase (x i) := by
  ext j
  simp only [Finset.mem_erase, mem_vertexSet]
  constructor
  · rintro ⟨l, rfl⟩
    refine ⟨fun h => Fin.succAbove_ne i l
      (((mem_nonDegenerate_iff_strictMono _).1 hx).injective ?_), i.succAbove l, rfl⟩
    exact h
  · rintro ⟨hne, l, rfl⟩
    obtain rfl | ⟨l, rfl⟩ := Fin.eq_self_or_eq_succAbove i l
    · exact absurd rfl hne
    · exact ⟨l, rfl⟩

end stdSimplex

/-- Toggle data for a subcomplex `A` of `Δ[N]`: the vertex sets `Missing` of the nondegenerate
simplices outside `A`, a vertex `pivot s` that can be added to or removed from a missing set
without leaving the missing sets or changing the pivot, and that is never first, and a rank
that decreases along the faces of a set with its pivot added. -/
structure Toggle {N : ℕ} (A : (Δ[N] : SSet.{u}).Subcomplex) where
  /-- the vertex sets of the missing simplices -/
  Missing : Finset (Fin (N + 1)) → Prop
  /-- the toggled vertex -/
  pivot : Finset (Fin (N + 1)) → Fin (N + 1)
  /-- the rank -/
  rank : Finset (Fin (N + 1)) → ℕ
  missing_iff : ∀ {d : ℕ} (x : (Δ[N] : SSet.{u}) _⦋d⦌),
    x ∈ (Δ[N] : SSet.{u}).nonDegenerate d →
      (Missing (stdSimplex.vertexSet x) ↔ x ∉ A.obj _)
  insert_mem : ∀ {s}, Missing s → pivot s ∉ s →
    Missing (insert (pivot s) s) ∧ pivot (insert (pivot s) s) = pivot s
  erase_mem : ∀ {s}, Missing s → pivot s ∈ s →
    Missing (s.erase (pivot s)) ∧ pivot (s.erase (pivot s)) = pivot s
  exists_lt : ∀ {s}, Missing s → ∃ j ∈ s, j < pivot s
  rank_lt : ∀ {s t}, Missing s → Missing t → pivot s ∉ s → pivot t ∉ t → s ≠ t →
    s.card = t.card → s ⊆ insert (pivot t) t → rank s < rank t

namespace Toggle

open stdSimplex

variable {N : ℕ} {A : (Δ[N] : SSet.{u}).Subcomplex} (T : Toggle A)

/-- The missing sets without their pivot. -/
abbrev Index := {s : Finset (Fin (N + 1)) // T.Missing s ∧ T.pivot s ∉ s}

variable {T}

lemma Index.card_pos (s : T.Index) : 0 < s.1.card := by
  obtain ⟨j, hj, -⟩ := T.exists_lt s.2.1
  exact Finset.card_pos.2 ⟨j, hj⟩

lemma Index.card_insert (s : T.Index) :
    (insert (T.pivot s.1) s.1).card = s.1.card - 1 + 1 + 1 := by
  rw [Finset.card_insert_of_notMem s.2.2]
  have := s.card_pos
  omega

/-- The simplex with the pivot. -/
noncomputable def Index.simplex (s : T.Index) : (Δ[N] : SSet.{u}) _⦋s.1.card - 1 + 1⦌ :=
  simplexOfFinset _ s.card_insert

/-- The position of the pivot. -/
noncomputable def Index.position (s : T.Index) : Fin (s.1.card - 1 + 2) :=
  ((insert (T.pivot s.1) s.1).orderIsoOfFin s.card_insert).symm ⟨_, Finset.mem_insert_self _ _⟩

/-- The simplex with the pivot is nondegenerate. -/
lemma Index.simplex_mem_nonDegenerate (s : T.Index) :
    s.simplex ∈ (Δ[N] : SSet.{u}).nonDegenerate _ :=
  simplexOfFinset_mem_nonDegenerate _ _

/-- The vertex set of the simplex with the pivot. -/
lemma Index.vertexSet_simplex (s : T.Index) :
    vertexSet s.simplex = insert (T.pivot s.1) s.1 :=
  vertexSet_simplexOfFinset _ _

lemma Index.simplex_position (s : T.Index) : s.simplex s.position = T.pivot s.1 := by
  change ((insert (T.pivot s.1) s.1).orderEmbOfFin s.card_insert) s.position = _
  rw [← Finset.coe_orderIsoOfFin_apply]
  simp [Index.position]

lemma Index.vertexSet_δ_simplex (s : T.Index) :
    vertexSet ((Δ[N] : SSet.{u}).δ s.position s.simplex) = s.1 := by
  rw [vertexSet_δ s.simplex_mem_nonDegenerate, s.simplex_position, s.vertexSet_simplex,
    Finset.erase_insert s.2.2]

lemma Index.δ_simplex_mem_nonDegenerate (s : T.Index) :
    (Δ[N] : SSet.{u}).δ s.position s.simplex ∈ (Δ[N] : SSet.{u}).nonDegenerate _ := by
  rw [mem_nonDegenerate_iff_strictMono]
  intro a b hab
  exact ((mem_nonDegenerate_iff_strictMono _).1 s.simplex_mem_nonDegenerate)
    (Fin.strictMono_succAbove _ hab)

variable (T)

/-- The pairing core of toggle data. -/
noncomputable def pairingCore : A.PairingCore where
  ι := T.Index
  dim s := s.1.card - 1
  simplex s := s.simplex
  index s := s.position
  nonDegenerate₁ _ := simplexOfFinset_mem_nonDegenerate _ _
  nonDegenerate₂ s := s.δ_simplex_mem_nonDegenerate
  notMem₁ s := (T.missing_iff _ (simplexOfFinset_mem_nonDegenerate _ _)).1
    ((vertexSet_simplexOfFinset _ _).symm ▸ (T.insert_mem s.2.1 s.2.2).1)
  notMem₂ s := (T.missing_iff _ s.δ_simplex_mem_nonDegenerate).1
    (s.vertexSet_δ_simplex.symm ▸ s.2.1)
  injective_type₁' {s t} h := by
    have h' : insert (T.pivot s.1) s.1 = insert (T.pivot t.1) t.1 := by
      have := congrArg (fun z : (Δ[N] : SSet.{u}).S => vertexSet z.simplex) h
      simpa only [Index.simplex, vertexSet_simplexOfFinset] using this
    have hp : T.pivot s.1 = T.pivot t.1 := by
      rw [← (T.insert_mem s.2.1 s.2.2).2, h', (T.insert_mem t.2.1 t.2.2).2]
    apply Subtype.ext
    rw [← Finset.erase_insert s.2.2, h', hp, Finset.erase_insert t.2.2]
  injective_type₂' {s t} h := by
    have := congrArg (fun z : (Δ[N] : SSet.{u}).S => vertexSet z.simplex) h
    exact Subtype.ext
      (s.vertexSet_δ_simplex.symm.trans (this.trans t.vertexSet_δ_simplex))
  type₁_ne_type₂' s t h := by
    have := congrArg (fun z : (Δ[N] : SSet.{u}).S => vertexSet z.simplex) h
    have h' : insert (T.pivot s.1) s.1 = t.1 :=
      (vertexSet_simplexOfFinset _ _).symm.trans (this.trans t.vertexSet_δ_simplex)
    refine t.2.2 ?_
    rw [← h', (T.insert_mem s.2.1 s.2.2).2]
    exact Finset.mem_insert_self _ _
  surjective' x := by
    have hx := (T.missing_iff _ x.nonDegenerate).2 x.notMem
    set u := vertexSet x.simplex with hu
    by_cases hp : T.pivot u ∈ u
    · obtain ⟨h₁, h₂⟩ := T.erase_mem hx hp
      refine ⟨⟨u.erase (T.pivot u), h₁, by rw [h₂]; exact Finset.notMem_erase _ _⟩,
        Or.inl (mk_eq_mk_of_vertexSet_eq x.nonDegenerate
          (simplexOfFinset_mem_nonDegenerate _ _) ?_)⟩
      rw [Index.simplex, vertexSet_simplexOfFinset]
      simp only [h₂, Finset.insert_erase hp, ← hu]
    · refine ⟨⟨u, hx, hp⟩, Or.inr (mk_eq_mk_of_vertexSet_eq x.nonDegenerate
        (Index.δ_simplex_mem_nonDegenerate _) ?_)⟩
      rw [Index.vertexSet_δ_simplex]

/-- The pivot is never the first vertex, so no horn has the index `0`. -/
lemma index_ne_zero (s : T.Index) : s.position ≠ 0 := fun h => by
  obtain ⟨j, hj, hlt⟩ := T.exists_lt s.2.1
  obtain ⟨l, hl⟩ := mem_vertexSet.1
    (show j ∈ vertexSet s.simplex by
      rw [s.vertexSet_simplex]; exact Finset.mem_insert_of_mem hj)
  rw [← hl, ← s.simplex_position] at hlt
  have : s.position ≤ l := by rw [h]; exact Fin.zero_le l
  exact absurd hlt (not_lt.2 (stdSimplex.monotone_apply s.simplex this))

/-- When the pivot is never the last vertex either, only inner horns occur. -/
lemma isInner_pairingCore (hgt : ∀ {s}, T.Missing s → ∃ j ∈ s, T.pivot s < j) :
    T.pairingCore.IsInner where
  ne_zero s := T.index_ne_zero s
  ne_last s h := by
    obtain ⟨j, hj, hlt⟩ := hgt s.2.1
    obtain ⟨l, hl⟩ := mem_vertexSet.1
      (show j ∈ vertexSet s.simplex by
        rw [s.vertexSet_simplex]; exact Finset.mem_insert_of_mem hj)
    rw [← hl, ← s.simplex_position] at hlt
    have : l ≤ s.position := by
      rw [show s.position = Fin.last _ from h]; exact Fin.le_last l
    exact absurd hlt (not_lt.2 (stdSimplex.monotone_apply s.simplex this))

/-- The pairing core of toggle data is regular. -/
lemma isRegular_pairingCore : T.pairingCore.IsRegular := by
  rw [Subcomplex.PairingCore.isRegular_iff_nonempty_weakRankFunction]
  refine ⟨⟨fun s => T.rank s.1, fun {s t} hst hd => ?_⟩⟩
  have hne : s.1 ≠ t.1 := fun h => hst.1 (Subtype.ext h)
  refine T.rank_lt s.2.1 t.2.1 s.2.2 t.2.2 hne ?_ ?_
  · have h₁ := s.card_pos
    have h₂ := t.card_pos
    have : s.1.card - 1 = t.1.card - 1 := hd
    omega
  · intro j hj
    rw [← s.vertexSet_δ_simplex, mem_vertexSet] at hj
    obtain ⟨l, rfl⟩ := hj
    obtain ⟨f, -, hf⟩ := SSet.N.le_iff_exists_mono.1
      (hst.2.le : (T.pairingCore.type₂ s).toN ≤ (T.pairingCore.type₁ t).toN)
    have e : (Δ[N] : SSet.{u}).δ s.position s.simplex l = t.simplex (f.toOrderHom l) :=
      congrArg (fun z : (Δ[N] : SSet.{u}) _⦋s.1.card - 1⦌ => z l) hf.symm
    rw [e, ← vertexSet_simplexOfFinset _ t.card_insert]
    exact mem_vertexSet.2 ⟨_, rfl⟩

include T in
/-- A subcomplex of a simplex with toggle data, the pivot never last, is an inner anodyne
extension. -/
theorem innerAnodyneExtensions (hgt : ∀ {s}, T.Missing s → ∃ j ∈ s, T.pivot s < j) :
    SSet.innerAnodyneExtensions A.ι := by
  have := T.isRegular_pairingCore
  have := T.isInner_pairingCore hgt
  exact T.pairingCore.pairing.innerAnodyneExtensions

include T in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A subcomplex of a simplex with toggle data lifts on the left against right fibrations. -/
theorem exists_lift_of_isRightFibration {E S : SSet.{u}} {q : E ⟶ S}
    (hq : InfinityCat.IsRightFibration q) (a : (A : SSet.{u}) ⟶ E) (b : Δ[N] ⟶ S)
    (h : a ≫ q = A.ι ≫ b) : ∃ l : Δ[N] ⟶ E, A.ι ≫ l = a ∧ l ≫ q = b := by
  have := T.isRegular_pairingCore
  have := InfinityCat.llp_of_pairing T.pairingCore.pairing (fun x => by
    obtain ⟨s, rfl⟩ := T.pairingCore.equivII.surjective x
    simpa using! T.index_ne_zero s) q ((InfinityCat.isRightFibration_iff_rlp q).1 hq)
  have sq : CommSq a A.ι q b := ⟨h⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

end Toggle

end SSet
