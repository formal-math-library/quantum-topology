/-
Sums over the discs of a conormal torus in coordinates of the conormal lift.
-/
import Canon.Lemmas.KnotContact.BoundaryOrder.ClassSum
import Canon.Lemmas.KnotContact.BoundaryOrder.Points
import Canon.Lemmas.KnotContact.BoundaryOrder.RigidDiscs
import Canon.Lemmas.KnotContact.BoundaryOrder.Variables
import Canon.Lemmas.KnotContact.BoundaryOrder.Words
import Canon.Lemmas.KnotContact.DualField.WeightUnique

/-!
# Sums over discs in coordinates

The differential of a conormal torus is a sum over the classes of rigid discs.  Every disc
represents a point of a moduli space, and its weight is the one that it has for coordinates of the
ends of the chords.  The coordinates follow the boundary up the real line and the moduli spaces run
it down, so the exponents are those of `U / λ`, `U / μ` and `U`.

## Main results

* `Supplements.hasWeight_iff`: the weight of a point of a moduli space in coordinates.
* `KnotContact.ConeDisc.exists_hasWeight_iff`: the weight of a disc in coordinates.
* `ComplementaryLemmas.HasDiscSums word v`: the values `v` are sums of sign, weight and `word` over discs.
* `ComplementaryLemmas.isConormalDifferential_iff`: the differential is such a sum.
* `ComplementaryLemmas.hasDiscSums_iff`: such sums in coordinates.
-/

open Supplements
open scoped Manifold

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}

/-- Only the values of the counted discs matter for a sum over classes. -/
theorem IsSumOverClasses.congr_value {Disc A : Type*} [Semiring A] [Algebra Coefficient A]
    {counted : Disc → Prop} {same : Disc → Disc → Prop}
    {value value' : Disc → ℤˣ → (Fin 3 → ℤ) → Prop} {word : Disc → A} {x : A}
    (h : ∀ D σ m, counted D → (value D σ m ↔ value' D σ m)) :
    IsSumOverClasses counted same value word x ↔ IsSumOverClasses counted same value' word x := by
  refine exists_congr fun n => exists_congr fun D => exists_congr fun σ => exists_congr fun m =>
    and_congr (forall_congr' fun i => and_congr_right fun hD => h _ _ _ hD)
      (and_congr_right fun _ => and_congr_left fun _ => forall_congr' fun E =>
        forall_congr' fun hE => exists_congr fun i => and_congr_right fun _ => h _ _ _ hE)

end KnotContact

namespace Supplements

open KnotContact

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} {N : ℝ → Space} {hN : IsSeifertNormal K N}
  {b : unitConormal K} {path : ∀ c : ReebChord K, CappingPath b c} {P : ∀ c, CappingCoord K N c}
  {β : Fin 2 → ℝ} {q₀ : ReebChord K} {q : List (ReebChord K)} {A : List (Fin 2 → ℤ)}
  {w : Space → Space} {m : Fin 3 → ℤ}

/-- **The weight of a point of a moduli space in coordinates.** -/
theorem hasWeight_iff (h : Fits N path P β) (x : PuncturedDisc J hN path q₀ q A)
    (hw : IsDualField K w) :
    x.HasWeight hw m ↔ ∀ D ∈ discs x, D.HasWeight hN P hw (turnExponents m) := by
  have key : ∀ D ∈ discs x, (A.sum = ![m 0, m 1] ↔ ∃ B, D.HasArcTurns hN P B ∧
      ∀ l : Fin 2, turnExponents m l.castSucc = ∑ j, B j l) := by
    rintro D ⟨⟨-, -, B, hB, rfl⟩, -⟩
    have hB' := (D.hasArcClasses_iff h).1 hB
    have e (l : Fin 2) : ∑ j, (-B (Fin.rev j)) l = -(List.ofFn B).sum l := by
      rw [List.sum_ofFn, Finset.sum_apply, ← Finset.sum_neg_distrib]
      exact Fintype.sum_equiv Fin.revPerm _ _ fun j => by simp
    refine ⟨fun hs => ⟨_, hB', fun l => ?_⟩, fun ⟨C, hC, hs⟩ => ?_⟩
    · rw [e, hs]
      fin_cases l <;> rfl
    · obtain rfl := hasArcClasses_eq D hC hB'
      ext l
      have := (hs l).trans (e l)
      fin_cases l <;> exact neg_injective this.symm
  have hsum : turnExponents m 2 + turnExponents m 0 + turnExponents m 1 = m 2 := by
    simp only [turnExponents, Matrix.cons_val]
    ring
  obtain ⟨D₀, hD₀⟩ := nonempty_discs x
  exact ⟨fun ⟨h1, h2⟩ D hD => ⟨(key D hD).1 h1, (h2 D hD).1, (h2 D hD).2.trans hsum.symm⟩,
    fun h2 => ⟨(key D₀ hD₀).2 (h2 D₀ hD₀).1, fun D hD =>
      ⟨(h2 D hD).2.1, (h2 D hD).2.2.trans hsum⟩⟩⟩

/-- **The weight of a disc in coordinates.** -/
theorem _root_.KnotContact.ConeDisc.exists_hasWeight_iff (h : Fits N path P β)
    {hw : IsDualField K w} {D : ConeDisc K J} {c : ReebChord K} (hc : D.positive = c) :
    (∃ (q : List (ReebChord K)) (A : List (Fin 2 → ℤ)) (x : PuncturedDisc J hN path c q A),
      D ∈ discs x ∧ x.HasWeight hw m) ↔ D.HasWeight hN P hw (turnExponents m) := by
  refine ⟨fun ⟨q, A, x, hD, hx⟩ => (hasWeight_iff h x hw).1 hx D hD, fun hD => ?_⟩
  obtain ⟨B, hB, -⟩ := D.existsUnique_hasArcClasses hN path
  let x : PuncturedDisc J hN path c (List.ofFn D.negative).reverse (List.ofFn B) :=
    Quot.mk _ ⟨D, hc, (List.reverse_reverse _).symm, B, hB, rfl⟩
  have hx : D ∈ discs x := ⟨_, rfl⟩
  exact ⟨_, _, x, hx, (hasWeight_iff h x hw).2 fun E hE =>
    ConeDisc.hasWeight_of_isSame ((mem_discs_iff hx).1 hE) hD⟩

end Supplements

namespace ComplementaryLemmas

open KnotContact

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} {V : Type*} [Semiring V]
  [Algebra Coefficient V] {word : ConeDisc K J → V} {v : ReebChord K → V}

/-- The values `v` on the chords are sums over the classes of rigid discs of sign, weight and
`word`, for some Seifert normal field, capping operators, endpoint paths and dual field. -/
def HasDiscSums (word : ConeDisc K J → V) (v : ReebChord K → V) : Prop :=
  ∃ (N : ℝ → Space) (hN : IsSeifertNormal K N) (cap : ∀ c : ReebChord K, CappingOperator J c)
      (b : unitConormal K) (path : ∀ c : ReebChord K, CappingPath b c) (w : Space → Space)
      (hw : IsDualField K w), ∀ c : ReebChord K, IsSumOverClasses
    (fun D : ConeDisc K J => D.positive = c ∧ D.IsRigid) (fun D D' => D.IsSame D')
    (fun D σ m => D.HasSign cap σ ∧
      ∃ (q : List (ReebChord K)) (A : List (Fin 2 → ℤ)) (x : PuncturedDisc J hN path c q A),
        D ∈ discs x ∧ x.HasWeight hw m) word (v c)

/-- **The differential is a sum over classes of discs** of sign, weight and word, with the words in
the order of the boundary. -/
theorem isConormalDifferential_iff {d : ReebChord K → FreeAlgebra Coefficient (ReebChord K)} :
    IsConormalDifferential K J d ↔
      IsRegularStructure K J ∧ HasDiscSums (boundaryWord (J := J)) d := by
  refine and_congr_right fun _ => exists_congr fun N => exists_congr fun hN => exists_congr
    fun cap => exists_congr fun b => exists_congr fun path => exists_congr fun w => exists_congr
    fun hw => forall_congr' fun c => Iff.trans ?_ (exists_sum_rigidDisc_iff hN path c)
  refine exists_congr fun _ => exists_congr fun σ => exists_congr fun m => and_congr_left' <|
    forall_congr' fun x => ⟨fun h D hD => ⟨h.1 D hD, _, _, _, hD, h.2⟩, fun h =>
      ⟨fun D hD => (h D hD).1, ?_⟩⟩
  obtain ⟨D, hD⟩ := nonempty_discs x.point
  obtain ⟨-, q, A, y, hy, hm⟩ := h D hD
  have hr : ∀ E ∈ discs y, E.IsRigid := fun E hE =>
    isRigid_of_isSame ((mem_discs_iff hy).1 hE) (exists_of_mem_discs hD).1.2
  obtain rfl : (⟨q, A, y, hr⟩ : RigidDisc J hN path c) = x := rigidDisc_eq hy hD
  exact hm

/-- **The sums in coordinates** of the conormal lift. -/
theorem hasDiscSums_iff : HasDiscSums word v ↔
    ∃ (N : ℝ → Space) (hN : IsSeifertNormal K N) (cap : ∀ c : ReebChord K, CappingOperator J c)
      (path : ∀ c : ReebChord K, CappingCoord K N c) (w : Space → Space) (hw : IsDualField K w),
    ∀ c : ReebChord K, IsSumOverClasses
      (fun D : ConeDisc K J => D.positive = c ∧ D.IsRigid) ConeDisc.IsSame
      (fun D σ m => D.HasSign cap σ ∧ D.HasWeight hN path hw (turnExponents m)) word (v c) := by
  constructor
  · rintro ⟨N, hN, cap, b, path, w, hw, h⟩
    obtain ⟨P, β, hP⟩ := exists_fits hN path
    exact ⟨N, hN, cap, P, w, hw, fun c => (IsSumOverClasses.congr_value fun D σ m hD =>
      and_congr_right fun _ => ConeDisc.exists_hasWeight_iff hP hD.1).1 (h c)⟩
  · rintro ⟨N, hN, cap, P, w, hw, h⟩
    obtain ⟨b, path, hP⟩ := exists_fits_of_coord hN P
    exact ⟨N, hN, cap, b, path, w, hw, fun c => (IsSumOverClasses.congr_value fun D σ m hD =>
      and_congr_right fun _ => ConeDisc.exists_hasWeight_iff hP hD.1).2 (h c)⟩

/-- A linear map takes sums to sums. -/
theorem HasDiscSums.map {W : Type*} [Semiring W] [Algebra Coefficient W]
    (h : HasDiscSums word v) (f : V →ₗ[Coefficient] W) :
    HasDiscSums (fun D => f (word D)) fun c => f (v c) := by
  obtain ⟨N, hN, cap, b, path, w, hw, h⟩ := h
  refine ⟨N, hN, cap, b, path, w, hw, fun c => ?_⟩
  obtain ⟨n, D, σ, m, h1, h2, h3, h4⟩ := h c
  exact ⟨n, D, σ, m, h1, h2, h3, by simp only [h4, map_sum, map_smul]⟩

end ComplementaryLemmas
