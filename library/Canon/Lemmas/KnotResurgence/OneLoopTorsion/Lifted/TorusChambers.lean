/-
The chambers of the flags in the cusp tori.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.FlagCharts

/-!
# Chambers in the cusp tori

A point of a cusp torus has its first sorted coordinate `2 / 3`, so two of the weights of the
cells are coordinates on the part of a truncation triangle sorted by one ordering.  Where all
three weights are positive the tetrahedron, the point of it and the ordering are unique.

* `TuraevViro.GluedTetrahedra.chamberPoint`: the closed chamber of a flag by its weights.
* `TuraevViro.GluedTetrahedra.openChamber`: the points with positive weights in it.
* `TuraevViro.GluedTetrahedra.openChamber_unique`: open chambers of the tori are disjoint.
* `TuraevViro.GluedTetrahedra.isOpen_preimage_openChamber`: they are relatively open.
-/

noncomputable section

open Equiv Set
open scoped Classical

namespace TuraevViro.GluedTetrahedra

/-- The sorted coordinates on a truncation triangle with given first two weights. -/
def shapePoint (a : ℝ × ℝ) : Fin 4 → ℝ :=
  ![2 / 3, a.1 + a.2 + (1 / 3 - a.1 - 2 * a.2) / 3, a.2 + (1 / 3 - a.1 - 2 * a.2) / 3,
    (1 / 3 - a.1 - 2 * a.2) / 3]

/-- The possible values of the first two weights on a torus. -/
def chamberTriangle : Set (ℝ × ℝ) := {a | 0 ≤ a.1 ∧ 0 ≤ a.2 ∧ a.1 + 2 * a.2 ≤ 1 / 3}

theorem shapePoint_mem {a : ℝ × ℝ} (ha : a ∈ chamberTriangle) (π : Perm (Fin 4))
    (J : Fin 4 → Prop) : shapePoint a ∘ π.symm ∈ truncatedTetrahedron J := by
  obtain ⟨h0, h1, h2⟩ := ha
  have key : ∀ b, 0 ≤ shapePoint a b ∧ shapePoint a b ≤ 2 / 3 := fun b => by
    refine ⟨?_, ?_⟩ <;> fin_cases b <;> simp [shapePoint] <;> linarith
  refine ⟨⟨fun i => (key _).1, ?_⟩, fun i _ => (key _).2⟩
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp π.symm (shapePoint a), Fin.sum_univ_four]
  simp [shapePoint]
  ring

/-- The shape is sorted. -/
theorem isSorted_shapePoint {a : ℝ × ℝ} (ha : a ∈ chamberTriangle) (π : Perm (Fin 4)) :
    IsSorted π (shapePoint a ∘ π.symm) := fun k => by
  obtain ⟨h0, h1, h2⟩ := ha
  simp only [Function.comp_apply, symm_apply_apply]
  fin_cases k <;> simp [shapePoint] <;> linarith

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The part of a truncation triangle sorted by an ordering, in the space. -/
def chamberPoint (t : T.Tet) (π : Perm (Fin 4)) : C(chamberTriangle, M) :=
  (T.tetMap t).comp ⟨fun a => ⟨shapePoint a.1 ∘ π.symm, shapePoint_mem a.2 π _⟩, by
    refine Continuous.subtype_mk (continuous_pi fun b => ?_) _
    simp only [Function.comp_apply]
    generalize π.symm b = b'
    fin_cases b' <;> simp [shapePoint] <;> fun_prop⟩

/-- The first two weights. -/
def chamberCoord (y : M) : ℝ × ℝ := (T.cellWeight y 0, T.cellWeight y 1)

theorem continuous_chamberCoord : Continuous T.chamberCoord :=
  ((continuous_apply 0).comp continuous_cellWeight).prodMk
    ((continuous_apply 1).comp continuous_cellWeight)

/-- The points of the closed chamber of a flag with all weights positive. -/
def openChamber (t : T.Tet) (π : Perm (Fin 4)) : Set M :=
  {y | (∀ j, 0 < T.cellWeight y j) ∧ ∃ p, IsSorted π p.1 ∧ T.tetMap t p = y}

variable {T}

/-- The weights at a point of a chamber. -/
theorem cellWeight_chamberPoint (t : T.Tet) (π : Perm (Fin 4)) (a : chamberTriangle) :
    T.cellWeight (T.chamberPoint t π a) =
      ![a.1.1, a.1.2, (1 / 3 - a.1.1 - 2 * a.1.2) / 3] := by
  refine (cellWeight_tetMap t _ (isSorted_shapePoint a.2 π)).trans ?_
  funext j
  fin_cases j <;> simp [sortedWeight, shapePoint]

/-- The weights are coordinates on a chamber. -/
theorem chamberCoord_chamberPoint (t : T.Tet) (π : Perm (Fin 4)) (a : chamberTriangle) :
    T.chamberCoord (T.chamberPoint t π a) = a.1 := by
  simp [chamberCoord, cellWeight_chamberPoint]

/-- A chamber is embedded. -/
theorem chamberPoint_injective (t : T.Tet) (π : Perm (Fin 4)) :
    Function.Injective (T.chamberPoint t π) := fun a b e => Subtype.ext <| by
  rw [← chamberCoord_chamberPoint t π a, ← chamberCoord_chamberPoint t π b, e]

variable (hI : ∀ t a, T.ideal t a)
include hI

/-- The chamber of a flag lies in the torus at its first vertex. -/
theorem chamberPoint_mem_cuspTorus (t : T.Tet) (π : Perm (Fin 4)) (a : chamberTriangle) :
    T.chamberPoint t π a ∈ T.cuspTorus (T.cuspAt t (π 0)) :=
  ⟨t, _, π 0, hI _ _, rfl, by simp [shapePoint], rfl⟩

/-- **The weights determine a sorted point of a torus.** -/
theorem sorted_eq_shapePoint {c : T.Cusp} {y : M} (hy : y ∈ T.cuspTorus c) {t : T.Tet}
    {p : truncatedTetrahedron (T.ideal t)} {π : Perm (Fin 4)} (hπ : IsSorted π p.1)
    (hp : T.tetMap t p = y) :
    T.chamberCoord y ∈ chamberTriangle ∧ (p : Fin 4 → ℝ) = shapePoint (T.chamberCoord y) ∘ π.symm ∧
      T.cellWeight y 0 + 2 * T.cellWeight y 1 + 3 * T.cellWeight y 2 = 1 / 3 := by
  have hsum : ∀ {t : T.Tet} (p : truncatedTetrahedron (T.ideal t)) {π : Perm (Fin 4)},
      IsSorted π p.1 → T.tetMap t p = y → p.1 (π 0) =
        1 - (T.cellWeight y 0 + 2 * T.cellWeight y 1 + 3 * T.cellWeight y 2) := by
    intro t p π hπ hp
    rw [← hp, cellWeight_tetMap t p hπ]
    have h := (Fin.sum_univ_four fun a => p.1 (π a)).symm.trans
      ((Equiv.sum_comp π p.1).trans p.2.1.2)
    simp [sortedWeight]
    linarith
  obtain ⟨t', p', a, -, -, ha, hp'⟩ := hy
  obtain ⟨π', hπ'⟩ := exists_isSorted p'.1
  have h23 : p'.1 (π' 0) = 2 / 3 := by
    refine le_antisymm (p'.2.2 _ (hI _ _)) ?_
    have := hπ'.antitone (Fin.zero_le (π'.symm a))
    simp only [apply_symm_apply, ha] at this
    exact this
  have e := hsum p' hπ' hp'
  have e' := hsum p hπ hp
  rw [h23] at e
  have h0 : p.1 (π 0) = 2 / 3 := e'.trans e.symm
  have hw := cellWeight_tetMap t p hπ
  rw [hp] at hw
  have n0 := cellWeight_nonneg (T := T) y 0
  have n1 := cellWeight_nonneg (T := T) y 1
  have n2 := cellWeight_nonneg (T := T) y 2
  refine ⟨⟨n0, n1, by simp only [chamberCoord]; linarith⟩, ?_, by linarith⟩
  funext b
  obtain ⟨b, rfl⟩ := π.surjective b
  have w0 : T.cellWeight y 0 = p.1 (π 1) - p.1 (π 2) := by rw [hw]; rfl
  have w1 : T.cellWeight y 1 = p.1 (π 2) - p.1 (π 3) := by rw [hw]; rfl
  have w2 : T.cellWeight y 2 = p.1 (π 3) := by rw [hw]; rfl
  fin_cases b <;> simp [shapePoint, chamberCoord, h0] <;> linarith

/-- **A point of a torus with positive weights has one chart and one sorting flag.** -/
theorem openChamber_unique {c : T.Cusp} {y : M} (hy : y ∈ T.cuspTorus c) {t t' : T.Tet}
    {π π' : Perm (Fin 4)} (ht : y ∈ T.openChamber t π)
    {p' : truncatedTetrahedron (T.ideal t')} (hπ' : IsSorted π' p'.1) (hp' : T.tetMap t' p' = y) :
    t' = t ∧ π' = π := by
  obtain ⟨hpos, p, hπ, hp⟩ := ht
  obtain ⟨-, hshape, hsum⟩ := sorted_eq_shapePoint hI hy hπ hp
  have w0 := hpos 0
  have w1 := hpos 1
  have w2 := hpos 2
  have hanti : StrictAnti (shapePoint (T.chamberCoord y)) :=
    Fin.strictAnti_iff_succ_lt.2 fun k => by
      fin_cases k <;> simp [shapePoint, chamberCoord] <;> linarith
  have hinj : Function.Injective p.1 := by
    rw [hshape]
    exact hanti.injective.comp π.symm.injective
  have hp0 : ∀ a, 0 < p.1 a := fun a => by
    rw [hshape]
    simp only [Function.comp_apply]
    have := hanti.antitone (Fin.le_last (π.symm a))
    have h3 : shapePoint (T.chamberCoord y) (Fin.last 3) =
        (1 / 3 - T.cellWeight y 0 - 2 * T.cellWeight y 1) / 3 := rfl
    linarith
  have key : ∀ a b : Σ t : T.Tet, truncatedTetrahedron (T.ideal t),
      Relation.EqvGen (GlueStep T.side T.perm T.ideal) a b →
        ((∀ i, 0 < a.2.1 i) ∨ ∀ i, 0 < b.2.1 i) → a = b := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      obtain ⟨f, -, ha, -, hb⟩ := hab
      rintro (h | h)
      · exact absurd ha (h _).ne'
      · exfalso
        refine (h (T.side (f, true)).2).ne' ?_
        rw [hb, Function.comp_apply, ← T.perm_apex f, symm_apply_apply]
        exact ha
    | refl => exact fun _ => rfl
    | symm a b _ ih => exact fun h => (ih h.symm).symm
    | trans a b d _ _ ih ih' =>
      rintro (h | h)
      · obtain rfl := ih (Or.inl h)
        exact ih' (Or.inl h)
      · obtain rfl := ih' (Or.inr h)
        exact ih (Or.inr h)
  obtain ⟨rfl, hpp⟩ := Sigma.mk.inj_iff.1
    (key ⟨t', p'⟩ ⟨t, p⟩ (Quot.eq.1 (T.homeo.injective (hp'.trans hp.symm))) (Or.inr hp0))
  obtain rfl := eq_of_heq hpp
  refine ⟨rfl, Equiv.ext fun i => hinj ?_⟩
  obtain ⟨-, hshape', -⟩ := sorted_eq_shapePoint hI hy hπ' hp'
  rw [congrFun hshape' (π' i), congrFun hshape (π i)]
  simp

/-- A point of an open chamber in a torus is the point of the chamber with its weights. -/
theorem chamberPoint_chamberCoord {c : T.Cusp} {y : M} (hy : y ∈ T.cuspTorus c) {t : T.Tet}
    {π : Perm (Fin 4)} (ht : y ∈ T.openChamber t π) :
    ∃ a : chamberTriangle, a.1 = T.chamberCoord y ∧ T.chamberPoint t π a = y := by
  obtain ⟨-, p, hπ, hp⟩ := ht
  obtain ⟨ha, hshape, -⟩ := sorted_eq_shapePoint hI hy hπ hp
  exact ⟨⟨_, ha⟩, rfl, (congrArg (T.tetMap t) (Subtype.ext hshape.symm)).trans hp⟩

/-- The flag at a point of a torus with positive weights names its chamber. -/
theorem flagAt_eq_iff {x₀ : M} (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t)) {c : T.Cusp}
    {y : M} (hy : y ∈ T.cuspTorus c) (hpos : ∀ j, 0 < T.cellWeight y j)
    (cl : Path.Homotopic.Quotient x₀ y) (t : T.Tet) (π : Perm (Fin 4)) :
    (flagAt γ cl).1 = t ∧ (flagAt γ cl).2.1 = π ↔ y ∈ T.openChamber t π := by
  obtain ⟨p, hp⟩ := (T.exists_tetMap y).choose_spec
  have hs := (exists_isSorted (T.exists_tetMap y).choose_spec.choose.1).choose_spec
  have hq := (T.exists_tetMap y).choose_spec.choose_spec
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨hpos, _, hs, hq⟩
  · intro ht
    exact openChamber_unique hI hy ht hs hq

/-- **Open chambers are relatively open in a torus, and so is the rest of the positive part.** -/
theorem isOpen_preimage_openChamber [T2Space M] {X : Type*} [TopologicalSpace X] (σ : C(X, M))
    {c : T.Cusp} (hσ : ∀ x, σ x ∈ T.cuspTorus c) (t : T.Tet) (π : Perm (Fin 4)) :
    IsOpen (σ ⁻¹' T.openChamber t π) ∧
      IsOpen {x | (∀ j, 0 < T.cellWeight (σ x) j) ∧ σ x ∉ T.openChamber t π} := by
  let A : T.Tet × Perm (Fin 4) → Set M := fun i => T.tetMap i.1 '' {p | IsSorted i.2 p.1}
  have hA : ∀ i, IsClosed (A i) := fun i => by
    have : CompactSpace (truncatedTetrahedron (T.ideal i.1)) := by
      refine isCompact_iff_compactSpace.1 ((isCompact_stdSimplex ℝ (Fin 4)).of_isClosed_subset ?_
        fun x hx => hx.1)
      simp only [truncatedTetrahedron, Set.ofPred_and, Set.ofPred_forall]
      exact (isClosed_stdSimplex ℝ (Fin 4)).inter (isClosed_iInter fun a =>
        isClosed_iInter fun _ => isClosed_le (continuous_apply a) continuous_const)
    refine ((IsClosed.isCompact ?_).image (T.tetMap i.1).continuous).isClosed
    simp only [IsSorted, Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_le
      ((continuous_apply _).comp continuous_subtype_val)
      ((continuous_apply _).comp continuous_subtype_val)
  have hP : IsOpen {x | ∀ j, 0 < T.cellWeight (σ x) j} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const
      (((continuous_apply j).comp continuous_cellWeight).comp σ.continuous)
  constructor
  · have e : σ ⁻¹' T.openChamber t π = {x | ∀ j, 0 < T.cellWeight (σ x) j} \
        σ ⁻¹' ⋃ i ∈ ({(t, π)}ᶜ : Set (T.Tet × Perm (Fin 4))), A i := by
      ext x
      simp only [mem_preimage, mem_sdiff, mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ht
        refine ⟨ht.1, ?_⟩
        rintro ⟨i, hi, p, hp, hpy⟩
        obtain ⟨e1, e2⟩ := openChamber_unique hI (hσ x) ht hp hpy
        exact hi (Prod.ext e1 e2)
      · rintro ⟨hpos, hno⟩
        obtain ⟨t', p, hp⟩ := T.exists_tetMap (σ x)
        obtain ⟨π', hπ'⟩ := exists_isSorted p.1
        by_cases hi : (t', π') = (t, π)
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hi
          exact ⟨hpos, p, hπ', hp⟩
        · exact absurd ⟨(t', π'), hi, p, hπ', hp⟩ hno
    rw [e, Set.preimage_iUnion₂]
    exact hP.sdiff ((Set.toFinite _).isClosed_biUnion fun i _ => hA i |>.preimage σ.continuous)
  · have e : {x | (∀ j, 0 < T.cellWeight (σ x) j) ∧ σ x ∉ T.openChamber t π} =
        {x | ∀ j, 0 < T.cellWeight (σ x) j} \ σ ⁻¹' A (t, π) := by
      ext x
      exact ⟨fun h => ⟨h.1, fun ⟨p, hp, hpy⟩ => h.2 ⟨h.1, p, hp, hpy⟩⟩,
        fun h => ⟨h.1, fun hO => h.2 (hO.2.imp fun p hp => ⟨hp.1, hp.2⟩)⟩⟩
    rw [e]
    exact hP.sdiff ((hA _).preimage σ.continuous)

end TuraevViro.GluedTetrahedra

end
