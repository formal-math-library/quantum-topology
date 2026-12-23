/-
Covers of varieties with the trivial action of the torus.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.GradedRingDiagram
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Smooth.Pi

/-!
# Covers of varieties with the trivial action

Opens of an irreducible variety are recorded by subalgebras of one algebra, opens of a variety with
equal sheets by sets of sheets.  This gives affine lines and the line with two origins.

## Main definitions

* `FurtherTheory.EquivariantSheaf.subalgebraCover`, `FurtherTheory.EquivariantSheaf.sheetCover`
* `FurtherTheory.EquivariantSheaf.doubledLine`: the line with two origins.
* `FurtherTheory.EquivariantSheaf.lines`: a disjoint union of affine lines.
-/

open AlgebraicGeometry LaurentPolynomial LaurentCoaction Polynomial

noncomputable section

namespace FurtherTheory.EquivariantSheaf

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

variable (A) in
/-- The coaction for which everything has the weight zero. -/
def trivialCoaction : A →ₐ[ℂ] A[T;T⁻¹] := IsScalarTower.toAlgHom ℂ A A[T;T⁻¹]

theorem trivialCoaction_apply (a : A) : trivialCoaction A a = LaurentPolynomial.C a * T 0 := by
  rw [T_zero, mul_one]
  rfl

theorem isCoaction_trivialCoaction : IsCoaction (trivialCoaction A) := by
  refine ⟨fun r => ?_, fun r d => ?_⟩
  · rw [trivialCoaction_apply, LaurentPolynomial.eval₂_C_mul_T]
    simp
  · rw [trivialCoaction_apply r, coeff_C_mul_T]
    split_ifs with h
    · rw [trivialCoaction_apply, h]
    · simp

theorem trivialCoaction_equivariant (g : A →ₐ[ℂ] B) (a : A) :
    trivialCoaction B (g a) = LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp g.toRingHom)
      (unitT B) (trivialCoaction A a) := by
  rw [trivialCoaction_apply, trivialCoaction_apply, LaurentPolynomial.eval₂_C_mul_T, coe_unitT_zpow]
  rfl

variable {P : Type} [Preorder P]

/-- **Opens of an irreducible variety**: their functions form subalgebras of one algebra. -/
def subalgebraCover (F : P → Subalgebra ℂ A) (hF : Monotone F) : GradedRingDiagram P where
  ring U := F U
  res h := Subalgebra.inclusion (hF h)
  res_self _ _ := rfl
  res_trans _ _ _ := rfl
  coaction U := trivialCoaction (F U)
  isCoaction _ := isCoaction_trivialCoaction
  res_equivariant _ := trivialCoaction_equivariant _

/-- **Opens of a variety with equal sheets**, each the union of the sheets in a set `S U`: their
functions are families of functions on the sheet. -/
def sheetCover (A : Type) [CommRing A] [Algebra ℂ A] {I : Type} (S : P → Set I)
    (hS : Antitone S) : GradedRingDiagram P where
  ring U := S U → A
  res h := AlgHom.pi fun i => Pi.evalAlgHom ℂ _ (Set.inclusion (hS h) i)
  res_self _ _ := rfl
  res_trans _ _ _ := rfl
  coaction U := trivialCoaction (S U → A)
  isCoaction _ := isCoaction_trivialCoaction
  res_equivariant _ := trivialCoaction_equivariant _

/-- The affine line is smooth. -/
theorem smooth_polynomial : Algebra.Smooth ℂ ℂ[X] := {}

/-- Finitely many copies of a smooth variety are smooth. -/
theorem smooth_pi (I : Type) [Finite I] [hA : Algebra.Smooth ℂ A] : Algebra.Smooth ℂ (I → A) where
  finitePresentation := by
    have : Algebra.FiniteType A (I → A) := inferInstance
    have : Algebra.FiniteType ℂ A := inferInstance
    exact Algebra.FinitePresentation.of_finiteType.1 (this.trans (S := A) inferInstance)

/-- An open inside another one, for an irreducible variety. -/
theorem isLocalizationAway_inclusion {F G : Subalgebra ℂ A} (h : F ≤ G) (g : F)
    (hg : ∃ x ∈ G, g * x = 1) (hG : ∀ x ∈ G, ∃ n : ℕ, (g : A) ^ n * x ∈ F) :
    letI := (Subalgebra.inclusion h).toRingHom.toAlgebra
    IsLocalization.Away g G := by
  let _ := (Subalgebra.inclusion h).toRingHom.toAlgebra
  obtain ⟨y, hy, h1⟩ := hg
  have hu : IsUnit (algebraMap F G g) := .of_mul_eq_one ⟨y, hy⟩ (Subtype.ext h1)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    exact (map_pow (algebraMap F G) g n).symm ▸ hu.pow n
  · intro z
    obtain ⟨n, hn⟩ := hG z z.2
    exact ⟨⟨⟨_, hn⟩, g ^ n, n, rfl⟩, Subtype.ext (mul_comm _ _)⟩
  · exact fun {x z} e => ⟨1, congrArg _ (Subtype.ext (congrArg (fun a : G => (a : A)) e :))⟩

/-- A union of some of the sheets is open in the union of more. -/
theorem isLocalizationAway_sheets {I : Type} {S T : Set I} (h : T ⊆ S) :
    letI := (AlgHom.pi (R := ℂ) fun i : T => Pi.evalAlgHom ℂ (fun _ : S => A)
      (Set.inclusion h i)).toRingHom.toAlgebra
    IsLocalization.Away (fun i : S => T.indicator (1 : I → A) i) (T → A) := by
  classical
  let _ := (AlgHom.pi (R := ℂ) fun i : T => Pi.evalAlgHom ℂ (fun _ : S => A)
      (Set.inclusion h i)).toRingHom.toAlgebra
  refine IsLocalization.away_of_isIdempotentElem_of_mul ?_ (fun x y => ⟨fun e => ?_, fun e => ?_⟩)
    fun f => ⟨fun i => if hi : (i : I) ∈ T then f ⟨i, hi⟩ else 0, ?_⟩
  · funext i
    by_cases hi : (i : I) ∈ T <;> simp [hi]
  · funext i
    by_cases hi : (i : I) ∈ T
    · simpa [hi] using show x i = y i from congrFun e ⟨i, hi⟩
    · simp [hi]
  · funext i
    show x (Set.inclusion h i) = y (Set.inclusion h i)
    simpa using congrFun e (Set.inclusion h i)
  · funext i
    exact dif_pos i.2

section Sheets

variable {I : Type} {S : P → Set I} (hS : Antitone S)

/-- Functions on some of the sheets extend to more. -/
theorem surjective_sheetCover_res {U V : P} (h : U ≤ V) :
    Function.Surjective ((sheetCover A S hS).res h) := fun f => by
  classical
  exact ⟨fun i => if hi : (i : I) ∈ S V then f ⟨i, hi⟩ else 0, funext fun i => dif_pos i.2⟩

/-- Members that meet in their intersections are cut out by functions. -/
theorem exists_function_sheetCover
    (hmeet : ∀ {V W T : P}, IsLUB {V, W} T → S V ∩ S W ⊆ S T) {U : P} (V : P) :
    ∃ g : (sheetCover A S hS).ring U, ∀ {W T : P} (hW : U ≤ W) (hT : W ≤ T), IsLUB {V, W} T →
      letI := ((sheetCover A S hS).res hT).toRingHom.toAlgebra
      IsLocalization.Away ((sheetCover A S hS).res hW g) ((sheetCover A S hS).ring T) := by
  refine ⟨fun i => (S V).indicator (1 : I → A) i, fun {W T} hW hT hlub => ?_⟩
  have h1 : S T = S V ∩ S W := subset_antisymm
    (Set.subset_inter (hS (hlub.1 (Set.mem_insert _ _)))
      (hS (hlub.1 (Set.mem_insert_of_mem _ rfl)))) (hmeet hlub)
  have h2 := isLocalizationAway_sheets (A := A) (hS hT)
  have h3 : (fun i : S W => (S T).indicator (1 : I → A) i) =
      (sheetCover A S hS).res hW fun i => (S V).indicator (1 : I → A) i := by
    funext i
    show (S T).indicator (1 : I → A) i = (S V).indicator (1 : I → A) i
    by_cases hi : (i : I) ∈ S V
    · rw [Set.indicator_of_mem hi, Set.indicator_of_mem (h1 ▸ ⟨hi, i.2⟩)]
    · rw [Set.indicator_of_notMem hi, Set.indicator_of_notMem fun h => hi (h1 ▸ h).1]
  exact h3 ▸ h2

/-- The functions on an intersection are generated by those on the two opens. -/
theorem separated_sheetCover {U V W : P} (hU : U ≤ W) (hV : V ≤ W) :
    ((sheetCover A S hS).res hU).range ⊔ ((sheetCover A S hS).res hV).range = ⊤ :=
  top_unique (((AlgHom.range_eq_top _).2 (surjective_sheetCover_res hS hU)).ge.trans le_sup_left)

end Sheets

/-- The functions on the intersections of the two charts of the line with two origins: the
polynomials on each of them, and the Laurent polynomials where they meet. -/
def doubledLineFunctions (S : {s : Finset (Fin 2) // s.Nonempty}) : Subalgebra ℂ ℂ[T;T⁻¹] :=
  if S.1 = Finset.univ then ⊤ else toLaurentAlg.range

theorem mem_doubledLineFunctions {S : {s : Finset (Fin 2) // s.Nonempty}} {f : ℂ[T;T⁻¹]} :
    f ∈ doubledLineFunctions S ↔ (S.1 ≠ Finset.univ → f ∈ (toLaurentAlg (R := ℂ)).range) := by
  unfold doubledLineFunctions
  split_ifs with h <;> simp [h]

theorem range_le_doubledLineFunctions (S : {s : Finset (Fin 2) // s.Nonempty}) :
    (toLaurentAlg (R := ℂ)).range ≤ doubledLineFunctions S := by
  unfold doubledLineFunctions
  split_ifs
  exacts [le_top, le_rfl]

theorem monotone_doubledLineFunctions : Monotone doubledLineFunctions := fun S U h => by
  by_cases hS : S.1 = Finset.univ
  · rw [show U = S from Subtype.ext (le_antisymm (hS ▸ Finset.subset_univ _) h)]
  · exact (if_neg hS).le.trans (range_le_doubledLineFunctions U)

/-- **The affine line with two origins**, with its two charts. -/
def doubledLine : GradedRingDiagram {s : Finset (Fin 2) // s.Nonempty} :=
  subalgebraCover doubledLineFunctions monotone_doubledLineFunctions

/-- Both charts of the line with two origins are smooth. -/
theorem smooth_doubledLine (S : {s : Finset (Fin 2) // s.Nonempty}) :
    Algebra.Smooth ℂ (doubledLine.ring S) := by
  show Algebra.Smooth ℂ (doubledLineFunctions S)
  have := smooth_polynomial
  by_cases hS : S.1 = Finset.univ
  · rw [doubledLineFunctions, if_pos hS]
    have h1 : Algebra.Smooth ℂ[X] ℂ[T;T⁻¹] := .of_isLocalization_Away X
    have h2 : IsScalarTower ℂ ℂ[X] ℂ[T;T⁻¹] := .of_algebraMap_eq fun r => (toLaurent_C r).symm
    have h3 : Algebra.Smooth ℂ ℂ[T;T⁻¹] := .comp ℂ ℂ[X] ℂ[T;T⁻¹]
    exact .of_equiv Subalgebra.topEquiv.symm
  · rw [doubledLineFunctions, if_neg hS]
    exact .of_equiv (AlgEquiv.ofInjective toLaurentAlg toLaurent_injective)

/-- Their intersection is the locus where the coordinate is not zero. -/
theorem exists_function_doubledLine {U V : {s : Finset (Fin 2) // s.Nonempty}} (h : U ≤ V) :
    ∃ g : doubledLine.ring U, ∀ {W T : {s : Finset (Fin 2) // s.Nonempty}} (hW : U ≤ W)
      (hT : W ≤ T), IsLUB {V, W} T →
        letI := (doubledLine.res hT).toRingHom.toAlgebra
        IsLocalization.Away (doubledLine.res hW g) (doubledLine.ring T) := by
  have hX : (T 1 : ℂ[T;T⁻¹]) ∈ doubledLineFunctions U :=
    range_le_doubledLineFunctions U ⟨X, toLaurent_X⟩
  by_cases hV : V.1 = Finset.univ
  · refine ⟨⟨T 1, hX⟩, fun {W T'} hW hT hlub => ?_⟩
    have h1 : T'.1 = Finset.univ := Finset.univ_subset_iff.1 (hV ▸ hlub.1 (Set.mem_insert _ _))
    refine isLocalizationAway_inclusion (monotone_doubledLineFunctions hT) _ ⟨T (-1), ?_, ?_⟩
      fun x _ => ?_
    · rw [doubledLineFunctions, if_pos h1]
      trivial
    · exact (T_add 1 (-1)).symm
    · obtain ⟨n, f, hf⟩ := exists_T_pow x
      refine ⟨n, range_le_doubledLineFunctions W ⟨f, hf.trans ?_⟩⟩
      rw [mul_comm]
      exact congrArg (· * x) ((T_pow 1 n).trans (by rw [mul_one])).symm
  · refine ⟨1, fun {W T'} hW hT hlub => ?_⟩
    have h1 : ∀ A B : Finset (Fin 2), A.Nonempty → A ⊆ B → B ≠ Finset.univ → B ⊆ A := by decide
    have h2 : T' ≤ W := hlub.2 (by
      rintro _ (rfl | rfl)
      exacts [(h1 _ _ U.2 h hV).trans hW, le_rfl])
    refine isLocalizationAway_inclusion (monotone_doubledLineFunctions hT) _
      ⟨1, one_mem _, mul_one _⟩ fun x hx => ⟨0, ?_⟩
    rw [pow_zero, one_mul]
    exact monotone_doubledLineFunctions h2 hx

/-- **A disjoint union of affine lines**, one for each chart; the intersection of different charts
is empty. -/
def lines (ι : Type) : GradedRingDiagram {s : Finset ι // s.Nonempty} :=
  sheetCover ℂ[X] (fun U => {i : ι | U.1 ⊆ {i}}) fun _ _ h _ hi => Finset.Subset.trans h hi

/-- Sets of charts have unions. -/
theorem exists_isLUB_charts {ι : Type} (U V : {s : Finset ι // s.Nonempty}) :
    ∃ W, IsLUB {U, V} W := by
  classical
  refine ⟨⟨U.1 ∪ V.1, U.2.mono Finset.subset_union_left⟩, ?_, fun T hT => ?_⟩
  · rintro _ (rfl | rfl)
    exacts [Finset.subset_union_left, Finset.subset_union_right]
  · exact Finset.union_subset (hT (Set.mem_insert U {V}))
      (hT (Set.mem_insert_of_mem U (Set.mem_singleton V)))

section Lines

variable {ι : Type}

/-- Affine lines are smooth. -/
theorem smooth_lines (U : {s : Finset ι // s.Nonempty}) : Algebra.Smooth ℂ ((lines ι).ring U) := by
  have h1 : Subsingleton {i : ι | U.1 ⊆ {i}} := ⟨fun i j => by
    obtain ⟨k, hk⟩ := U.2
    exact Subtype.ext ((Finset.mem_singleton.1 (i.2 hk)).symm.trans
      (Finset.mem_singleton.1 (j.2 hk)))⟩
  have := smooth_polynomial
  exact smooth_pi (A := ℂ[X]) {i : ι | U.1 ⊆ {i}}

/-- Each line is cut out in a union of lines by a function. -/
theorem exists_function_lines {U V : {s : Finset ι // s.Nonempty}} (_ : U ≤ V) :
    ∃ g : (lines ι).ring U, ∀ {W T : {s : Finset ι // s.Nonempty}} (hW : U ≤ W) (hT : W ≤ T),
      IsLUB {V, W} T →
        letI := ((lines ι).res hT).toRingHom.toAlgebra
        IsLocalization.Away ((lines ι).res hW g) ((lines ι).ring T) :=
  exists_function_sheetCover _ (fun {V W T} h i hi =>
    h.2 (show (⟨{i}, Finset.singleton_nonempty i⟩ : {s : Finset ι // s.Nonempty}) ∈
      upperBounds {V, W} by rintro _ (rfl | rfl); exacts [hi.1, hi.2])) V

/-- Unions of lines are separated. -/
theorem separated_lines {U V W : {s : Finset ι // s.Nonempty}} (hU : U ≤ W) (hV : V ≤ W) :
    ((lines ι).res hU).range ⊔ ((lines ι).res hV).range = ⊤ :=
  separated_sheetCover _ hU hV

end Lines

/-- Both points for every set of indices except the whole one, which gets one point only. -/
def wrongSheets (U : Finset (Fin 2)) : Set (Fin 2) := {i | U = Finset.univ → i = 0}

theorem antitone_wrongSheets : Antitone wrongSheets := fun _ _ h _ hi hU =>
  hi (Finset.univ_subset_iff.1 (hU ▸ h))

/-- Two points, covered by themselves three times, with one point recorded in place of the
intersection of the second and the third open. -/
def wrongIntersection : GradedRingDiagram (Finset (Fin 2)) :=
  sheetCover ℂ wrongSheets antitone_wrongSheets

end FurtherTheory.EquivariantSheaf

end
