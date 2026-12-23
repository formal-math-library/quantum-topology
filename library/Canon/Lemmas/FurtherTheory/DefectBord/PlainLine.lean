/-
Undecorated defect bordisms of dimension one.
-/
import Canon.Lemmas.DefectTQFT.Bord.Examples.Bordisms
import Canon.Lemmas.DefectTQFT.Bord.Examples.LowDimensions
import Canon.Lemmas.DefectTQFT.Bord.ModelFacets

/-!
# Stratified one-manifolds

With one phase and one kind of point defect, which may have either sign, the decoration of a
bordism of dimension one carries nothing beyond its stratification.

* `DefectTQFT.FurtherTheory.plainLine`: these defect data.
* `DefectTQFT.FurtherTheory.isModelledAt_plainLine_iff`: a vertex is modelled exactly when it is
  an interior point of an oriented stratified one-manifold.
* `DefectTQFT.FurtherTheory.IsLineBordism.toBordism`: stratified one-manifolds with parametrised
  boundary as decorated bordisms.
-/

noncomputable section

open Finset

namespace DefectTQFT.FurtherTheory

open StratifiedComplex Witness

/-- One label for intervals and one for points, a point having the interval label on both
sides. -/
def plainLine : DefectData.{0} 1 :=
  lineData (fun _ => PUnit) fun _ => (PUnit.unit, PUnit.unit)

/-- The label of the intervals. -/
abbrev interval : Σ i, plainLine.Label i := ⟨Fin.last 1, PUnit.unit⟩

/-- The label of the points. -/
abbrev marked : Σ i, plainLine.Label i := ⟨0, PUnit.unit⟩

variable {K P Q : StratifiedComplex plainLine.Label 1}

/-- Every point of a link lies in an interval. -/
theorem label_eq_interval_iff {w : ℕ} :
    K.label {w} = some interval ↔ w ∈ K.vertices := by
  refine ⟨fun h => show (K.label {w}).isSome by rw [h]; rfl, fun h => ?_⟩
  obtain ⟨⟨i, y⟩, hy⟩ := Option.isSome_iff_exists.1 (show (K.label {w}).isSome from h)
  obtain rfl : i = Fin.last 1 := (index_eq_last hy).1
  exact hy

/-- One point of the given sign and nothing else. -/
def IsSignedPoint (K : StratifiedComplex plainLine.Label 1) (s : ℤˣ) : Prop :=
  ∃ a, (∀ b, K.label {b} = some interval ↔ b = a) ∧ K.orient {a} = s

theorem IsSignedPoint.of_equivalent {s : ℤˣ} (hQ : IsSignedPoint Q s) (h : Equivalent P Q) :
    IsSignedPoint P s := by
  obtain ⟨e⟩ := h
  obtain ⟨a, ha, hs⟩ := hQ
  obtain ⟨φ, hl, hinj, hsurj, ho⟩ := e.exists_point_map (x := interval) rfl
  obtain ⟨p, hp, hpa⟩ := hsurj a ((ha a).2 rfl)
  refine ⟨p, fun b => ⟨fun hb => hinj b p hb hp ?_, fun hb => hb ▸ hp⟩, ?_⟩
  · rw [(ha _).1 (hl b hb), hpa]
  · rw [← ho p hp, hpa, hs]

theorem equivalent_of_isSignedPoint {s : ℤˣ} (hP : IsSignedPoint P s) (hQ : IsSignedPoint Q s) :
    Equivalent P Q := by
  obtain ⟨a, ha, hs⟩ := hP
  obtain ⟨b, hb, ht⟩ := hQ
  have hv : ∀ v ∈ P.vertices, v = a := fun v hv => (ha v).1 (label_eq_interval_iff.2 hv)
  refine equivalent_of_renaming (n := 1) (fun _ => b)
    (fun x hx y hy _ => (hv x hx).trans (hv y hy).symm)
    (fun v hv' => ((hb b).2 rfl).trans (label_eq_interval_iff.2 hv').symm)
    (fun v hv' => by rw [hv v hv', ht, hs]) fun w hw =>
      ⟨a, label_eq_interval_iff.1 ((ha a).2 rfl), ((hb w).1 (label_eq_interval_iff.2 hw)).symm⟩

theorem equivalent_of_hasTwoPoints (hP : P.HasTwoPoints interval) (hQ : Q.HasTwoPoints interval) :
    Equivalent P Q := by
  obtain ⟨a, b, hab, hl, ho⟩ := hP
  obtain ⟨a', b', hab', hl', ho'⟩ := hQ
  have key : ∀ p q, p ≠ q → (∀ d, Q.label {d} = some interval ↔ d = p ∨ d = q) →
      Q.orient {p} = P.orient {a} → Q.orient {q} = P.orient {b} → Equivalent P Q := by
    intro p q hpq hQl hp hq
    have hv : ∀ v ∈ P.vertices, v = a ∨ v = b := fun v h => (hl v).1 (label_eq_interval_iff.2 h)
    refine equivalent_of_renaming (n := 1) (fun v => if v = a then p else q)
      (fun x hx y hy h => ?_) (fun v h => ?_) (fun v h => ?_) fun w hw => ?_
    · rcases hv x hx with rfl | rfl <;> rcases hv y hy with rfl | rfl <;>
        simp [hab.symm, hpq, hpq.symm] at h ⊢
    · exact ((hQl _).2 (by split_ifs <;> simp)).trans (label_eq_interval_iff.2 h).symm
    · rcases hv v h with rfl | rfl
      · rw [if_pos rfl, hp]
      · rw [if_neg hab.symm, hq]
    · rcases (hQl w).1 (label_eq_interval_iff.2 hw) with rfl | rfl
      · exact ⟨a, label_eq_interval_iff.1 ((hl a).2 (Or.inl rfl)), if_pos rfl⟩
      · exact ⟨b, label_eq_interval_iff.1 ((hl b).2 (Or.inr rfl)), if_neg hab.symm⟩
  by_cases h : Q.orient {a'} = P.orient {a}
  · exact key a' b' hab' hl' h (by rw [ho, ho', h])
  · refine key b' a' hab'.symm (fun d => (hl' d).trans Or.comm) ?_ ?_ <;>
      rcases Int.units_eq_one_or (Q.orient {a'}) with h1 | h1 <;>
      rcases Int.units_eq_one_or (P.orient {a}) with h2 | h2 <;>
      simp_all

/-- The transverse sphere of a point is two points of opposite signs. -/
theorem hasTwoPoints_sidePair :
    (sidePair (m := 0) (L := plainLine.Label) PUnit.unit PUnit.unit).HasTwoPoints interval := by
  refine ⟨0, 1, zero_ne_one, fun d => label_eq_interval_iff.trans mem_vertices_sidePair, ?_⟩
  obtain ⟨o0, o1⟩ := orient_sidePair (m := 0) (L := plainLine.Label) PUnit.unit PUnit.unit
  rw [o0, o1]
  rfl

/-- The link of a point in its join has two points when the transverse sphere has. -/
theorem hasTwoPoints_join_marked {S : StratifiedComplex plainLine.Label 1}
    (hS : S.HasTwoPoints interval) :
    (joinSphere 1 marked 1 S).HasTwoPoints interval := by
  obtain ⟨a, b, hab, hl, ho⟩ := hS
  have hodd : ∀ k, (joinSphere 1 marked 1 S).label {2 * k + 1} = S.label {k} := fun k => by
    have h1 : oddPart ({2 * k + 1} : Finset ℕ) = {k} := by
      ext j; simp [oddPart, filter_singleton, show (2 * k + 1) / 2 = k by omega, eq_comm]
    have h2 : evenPart ({2 * k + 1} : Finset ℕ) = ∅ := by simp [evenPart, filter_singleton]
    change joinLabel 1 marked S {2 * k + 1} = _
    rw [joinLabel, h1, h2, if_neg, if_neg (singleton_ne_empty k)]
    simp
  have heven : ∀ k, (joinSphere 1 marked 1 S).label {2 * k} = none := fun k => by
    have h2 : evenPart ({2 * k} : Finset ℕ) = {k} := by simp [evenPart, filter_singleton]
    change joinLabel 1 marked S {2 * k} = _
    rw [joinLabel, h2, if_pos]
    refine Or.inr (Or.inl fun h => ?_)
    have := card_lt_card h
    simp at this
  have hor : ∀ k, S.label {k} = some interval →
      (joinSphere 1 marked 1 S).orient {2 * k + 1} = -S.orient {k} := fun k hk => by
    refine (orient_joinSphere (index_eq_last ((hodd k).trans hk)).2).trans ?_
    have h1 : oddPart ({2 * k + 1} : Finset ℕ) = {k} := by
      ext j; simp [oddPart, filter_singleton, show (2 * k + 1) / 2 = k by omega, eq_comm]
    have h2 : evenPart ({2 * k + 1} : Finset ℕ) = ∅ := by simp [evenPart, filter_singleton]
    rw [h1, h2, if_neg (singleton_ne_empty k)]
    simp [shuffleSign]
  refine ⟨2 * a + 1, 2 * b + 1, by omega, fun d => ?_, ?_⟩
  · obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' d
    · rw [heven k]
      simp only [reduceCtorEq, false_iff]
      omega
    · rw [hodd k, hl k]
      omega
  · rw [hor a ((hl a).2 (Or.inl rfl)), hor b ((hl b).2 (Or.inr rfl)), ho]

/-- A vertex is modelled on the data exactly when two edges meet there head to tail. -/
theorem isModelledAt_plainLine_iff {K : StratifiedComplex plainLine.Label 0} {v : ℕ} :
    IsModelledAt plainLine.adjacency K v ↔
      v ∈ K.vertices ∧ (K.link v).HasTwoPoints interval := by
  constructor
  · rintro ⟨x, o, hx, -, ⟨hl, -, ⟨e⟩⟩ | ⟨i, y, ε, S, rfl, hS, -, -, ho, ⟨e⟩⟩⟩
    · refine ⟨show (K.label {v}).isSome by rw [hx]; rfl, ?_⟩
      obtain ⟨j, z⟩ := x
      obtain rfl : j = Fin.last 1 := hl
      obtain rfl : z = PUnit.unit := rfl
      exact (hasTwoPoints_joinSphere (c := 1) (x := interval) o _ rfl).of_iso e rfl
    · refine ⟨show (K.label {v}).isSome by rw [hx]; rfl, ?_⟩
      obtain rfl : i = 0 := Subsingleton.elim i 0
      obtain rfl : o = 1 := ho rfl
      have hS' : S.HasTwoPoints interval := by
        have h : Class.mk S =
            Class.mk (sidePair (m := 0) (L := plainLine.Label) PUnit.unit PUnit.unit) :=
          hS.trans (ite_self _)
        obtain ⟨e'⟩ := class_mk_eq_mk_iff.1 h
        exact hasTwoPoints_sidePair.of_iso e' rfl
      exact (hasTwoPoints_join_marked hS').of_iso e rfl
  · rintro ⟨hv, h2⟩
    obtain ⟨⟨j, y⟩, hy⟩ := Option.isSome_iff_exists.1 (show (K.label {v}).isSome from hv)
    fin_cases j
    · exact ⟨⟨0, y⟩, 1, hy, Nat.zero_le _, Or.inr ⟨0, y, K.orient {v},
        sidePair (m := 0) (L := plainLine.Label) PUnit.unit PUnit.unit, rfl, (ite_self _).symm,
        fun _ => one_mul _, fun h => absurd h (by simp), fun _ => rfl,
        equivalent_of_hasTwoPoints h2 (hasTwoPoints_join_marked hasTwoPoints_sidePair)⟩⟩
    · exact ⟨interval, 1, hy, Nat.zero_le _, Or.inl ⟨rfl, fun h => absurd h (by simp),
        equivalent_of_hasTwoPoints h2 (hasTwoPoints_joinSphere (x := interval) 1 _ rfl)⟩⟩

/-- The cone at an end is one point, with the sign of the end point times that of the end. -/
theorem isSignedPoint_endCone (M : DefectObj plainLine) {v : ℕ} (hv : v ∈ M.complex.vertices)
    (κ : ℤˣ) : IsSignedPoint (M.complex.endCone v κ) (κ * M.complex.orient {v}) := by
  have hM := label_eq_interval_iff.2 hv
  obtain ⟨a, ha⟩ := hasOnePoint_endCone (κ := κ) hM rfl
  obtain rfl : 0 = a := (ha 0).1 (by
    change (if ({0} : Finset ℕ) = ∅ ∨ v ∈ (({0} : Finset ℕ).erase 0).image (· - 1) then none
      else M.complex.label (insert v ((({0} : Finset ℕ).erase 0).image (· - 1)))) = _
    rw [erase_singleton, image_empty, if_neg (by simp), insert_empty_eq, hM])
  refine ⟨0, ha, (if_pos (index_eq_last ((ha 0).2 rfl)).2).trans ?_⟩
  simp [shuffleSign]

/-- An oriented stratified one-manifold with parametrised boundary: each end point lies in an
interval and has one edge with the orientation of the end, and at every other vertex two edges
meet head to tail. -/
structure IsLineBordism {M N : DefectObj plainLine} (W : Prebordism M N) : Prop where
  injOn_in : Set.InjOn W.inMap M.complex.vertices
  injOn_out : Set.InjOn W.outMap N.complex.vertices
  disjoint : Disjoint (W.inMap '' M.complex.vertices) (W.outMap '' N.complex.vertices)
  interval_in : ∀ v ∈ M.complex.vertices, W.complex.label {W.inMap v} = some interval
  interval_out : ∀ v ∈ N.complex.vertices, W.complex.label {W.outMap v} = some interval
  interior : ∀ v ∈ W.complex.vertices, v ∉ W.inMap '' M.complex.vertices →
    v ∉ W.outMap '' N.complex.vertices → (W.complex.link v).HasTwoPoints interval
  start : ∀ v ∈ M.complex.vertices,
    IsSignedPoint (W.complex.link (W.inMap v)) (-M.complex.orient {v})
  finish : ∀ v ∈ N.complex.vertices,
    IsSignedPoint (W.complex.link (W.outMap v)) (N.complex.orient {v})

variable {M N : DefectObj plainLine}

/-- A defect bordism of the plain line is a stratified one-manifold. -/
theorem isLineBordism_toPrebordism (W : DefectBordism M N) : IsLineBordism W.toPrebordism where
  injOn_in := W.injOn_in
  injOn_out := W.injOn_out
  disjoint := W.disjoint_ends
  interval_in v hv := by
    have h := W.label_in {v} hv
    rw [image_singleton] at h
    exact h.trans (label_eq_interval_iff.2 hv)
  interval_out v hv := by
    have h := W.label_out {v} hv
    rw [image_singleton] at h
    exact h.trans (label_eq_interval_iff.2 hv)
  interior v hv hi ho := (isModelledAt_plainLine_iff.1 (W.isModelled v hv hi ho)).2
  start v hv := by
    obtain ⟨e, -⟩ := W.cone_in v hv
    have h := isSignedPoint_endCone M hv (-1)
    rw [neg_one_mul] at h
    exact h.of_equivalent ⟨e⟩
  finish v hv := by
    obtain ⟨e, -⟩ := W.cone_out v hv
    have h := isSignedPoint_endCone N hv 1
    rw [one_mul] at h
    exact h.of_equivalent ⟨e⟩

/-- A stratified one-manifold as a defect bordism of the plain line. -/
def IsLineBordism.toBordism {W : Prebordism M N} (h : IsLineBordism W) : DefectBordism M N where
  complex := W.complex
  inMap := W.inMap
  outMap := W.outMap
  injOn_in := h.injOn_in
  injOn_out := h.injOn_out
  label_in s hs := by
    obtain ⟨v, rfl⟩ := exists_eq_singleton (n := 1) hs
    rw [image_singleton, h.interval_in v hs, label_eq_interval_iff.2 hs]
  label_out s hs := by
    obtain ⟨v, rfl⟩ := exists_eq_singleton (n := 1) hs
    rw [image_singleton, h.interval_out v hs, label_eq_interval_iff.2 hs]
  disjoint_ends := h.disjoint
  isModelled v hv hi ho := isModelledAt_plainLine_iff.2 ⟨hv, h.interior v hv hi ho⟩
  cone_in v hv := equivalentRel_of_equivalent _ _ _ _ (equivalent_of_isSignedPoint (h.start v hv)
    (by simpa using isSignedPoint_endCone M hv (-1)))
  cone_out v hv := equivalentRel_of_equivalent _ _ _ _ (equivalent_of_isSignedPoint (h.finish v hv)
    (by simpa using isSignedPoint_endCone N hv 1))

end DefectTQFT.FurtherTheory

end
