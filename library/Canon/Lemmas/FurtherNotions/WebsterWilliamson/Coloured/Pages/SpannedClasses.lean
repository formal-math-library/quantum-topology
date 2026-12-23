import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.LevelClasses
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.ClosingHomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.FiniteCohomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.LevelClosing
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.SpannedPieces
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.EigenvalueBounds

/-!
# The Frobenius automorphism on the hypercohomology of the pieces of a coloured diagram

On the cohomology of a closed web, in one degree, a product of different linear factors annihilates
the Frobenius automorphism. So the hypercohomology of the pieces of the weight filtration of the
sheaf of a coloured diagram is spanned by generalised eigenvectors, if it is the cohomology of the
closed webs.

## Main definitions

* `FurtherNotions.WebsterWilliamson.IsAnnihilated f c`: a product of linear factors annihilates `f`.

## Main results

* `FurtherNotions.WebsterWilliamson.isAnnihilated_closedWeb`: the cohomology of a closed web.
* `FurtherNotions.WebsterWilliamson.hasSpannedCohomology_wordPiece`: the hypercohomology of the pieces.
-/

open CategoryTheory Abelian DerivedCategory Limits WebsterWilliamson QuotientStack Charts Polynomial
open _root_.StatementNotions.WebsterWilliamson StatementNotions.WebsterWilliamson.Edge
open scoped TensorProduct

universe w v u

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section Operators

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {V W : Type*} [AddCommGroup V]
  [AddCommGroup W] [Module R V] [Module R W] {f : Module.End R V} {g : Module.End R W} {c : ℕ → K}

/-- After an extension of scalars, a product of linear factors for the first elements of the
sequence `c` annihilates the operator. -/
def IsAnnihilated (f : Module.End R V) (c : ℕ → K) : Prop :=
  ∃ r : ℕ, ∀ x, aeval (f.baseChange K) (∏ i ∈ Finset.range r, (X - C (c i))) x = 0

/-- An operator on a quotient. -/
theorem IsAnnihilated.of_surjective (hf : IsAnnihilated f c) {e : V →ₗ[R] W}
    (he : Function.Surjective e) (h : ∀ x, e (f x) = g (e x)) : IsAnnihilated g c := by
  obtain ⟨r, hr⟩ := hf
  refine ⟨r, fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := LinearMap.lTensor_surjective K he y
  have h' : e.baseChange K ∘ₗ f.baseChange K = g.baseChange K ∘ₗ e.baseChange K :=
    LinearMap.ext fun y ↦ baseChange_apply_apply h y
  exact (congr($(comp_aeval_eq h' _) x)).symm.trans
    ((congrArg (e.baseChange K) (hr x)).trans (map_zero (e.baseChange K)))

/-- An operator on a submodule. -/
theorem IsAnnihilated.of_injective [Module.Flat R K] (hg : IsAnnihilated g c) {e : V →ₗ[R] W}
    (he : Function.Injective e) (h : ∀ x, e (f x) = g (e x)) : IsAnnihilated f c := by
  obtain ⟨r, hr⟩ := hg
  have h' : e.baseChange K ∘ₗ f.baseChange K = g.baseChange K ∘ₗ e.baseChange K :=
    LinearMap.ext fun y ↦ baseChange_apply_apply h y
  exact ⟨r, fun x ↦ Module.Flat.lTensor_preserves_injective_linearMap e he
    ((congr($(comp_aeval_eq h' _) x)).trans ((hr _).trans (map_zero (e.baseChange K)).symm))⟩

end Operators

section Cycles

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A] {R : Type} [CommRing R]
  [Linear R A] {K : Type} [Field K] [Algebra R K] {L : A} {μ : ℤ → K} (hμ : Function.Injective μ)
  [Module.Flat R K] (n : ℕ)

include hμ in
/-- The operator on the classes of the cycles of a complex. -/
theorem isAnnihilated_cyclesMap {Q : CochainComplex A ℤ} (hQ : ∀ p : ℤ, 0 < p → Q.ExactAt p)
    {t : Q ⟶ Q} {m : ℕ} (hm : ∀ j : ℕ, m ≤ j → IsZero (Q.X j))
    (ht : ∀ (j a : ℕ) (x : K ⊗[R] Ext (Q.X j) L a),
      extPre R K (Ext.mk₀ (t.f j)) L (zero_add a) x = μ a • x) :
    IsAnnihilated ((Ext.mk₀ (HomologicalComplex.cyclesMap t (0 : ℕ))).precompOfLinear R L
      (zero_add n)) fun i ↦ μ (n + i) := by
  let := HasDerivedCategory.standard A
  obtain ⟨r, hr⟩ := (extTower hQ hm hμ ht).exists_aeval_eq_zero 0 n
  refine ⟨r, fun y ↦ (extMaps R K _ L n).map_eq_zero_iff.1 ?_⟩
  have h : (extMaps R K (Q.cycles (0 : ℕ)) L n).toLinearMap ∘ₗ extOperator Q R K t L n =
      (extTower hQ hm hμ ht).op 0 n ∘ₗ (extMaps R K (Q.cycles (0 : ℕ)) L n).toLinearMap :=
    LinearMap.ext fun y ↦ extMaps_extPre K _ L n y
  exact (congr($(comp_aeval_eq h _) y)).trans (hr _)

attribute [local instance] Abelian.hasFiniteBiproducts

include hμ in
/-- The operator on the classes of the cycles of a cube. -/
theorem isAnnihilated_cubeCycles {N : ℕ} {P : Finset (Fin N) ⥤ A}
    (hP : ∀ p : ℤ, 0 < p → (cubeComplex.obj P).ExactAt p) {t : P ⟶ P}
    (ht : ∀ (B : Finset (Fin N)) (a : ℕ) (x : K ⊗[R] Ext (P.obj B) L a),
      extRestrict R K (t.app B) L a x = μ a • x) :
    IsAnnihilated ((Ext.mk₀ (X := cubeCycles P) (Y := cubeCycles P)
      (HomologicalComplex.cyclesMap (cubeComplex.map t) (0 : ℕ))).precompOfLinear R L (zero_add n))
        fun i ↦ μ (n + i) :=
  isAnnihilated_cyclesMap hμ n hP (isZero_cubeComplex P)
    fun _ _ x ↦ extRestrict_cubeComplex_map ht _ _ x

end Cycles

attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {S U : QuotientStack k} {N : ℕ} {b : ℤ} {ε : ℕ}
  (K : Type) [Field K] [CharZero K] [Algebra ℤ_[ℓ] K]
  {φ : Map U S} {χ χ' : Fin N → Character S} (h : φ.IsClosing χ χ') (n : ℕ)

include c h in
/-- A product of different linear factors annihilates the Frobenius automorphism on the cohomology
of a quotient stack that arises from an open web where characters agree. -/
theorem isAnnihilated_frobeniusPiece (hS : S.IsOverOpenWeb) :
    IsAnnihilated (frobeniusPiece (F := F) (ℓ := ℓ) (S := U) (b := b) (ε := ε) (n := n))
      fun i ↦ closingScalar K (Nat.card k) b n ((2 * n + ε : ℕ) + i) := by
  have := isTorsionFree_padicInt K ℓ
  exact (isAnnihilated_cubeCycles (R := ℤ_[ℓ]) (injective_closingScalar Finite.one_lt_card)
    (2 * n + ε) (exactAt_zeroCube fun s ↦ χ s / χ' s)
      fun _ _ x ↦ extRestrict_zeroCubeEnd c hS x).of_surjective (h.bijective_classMap b ε n).2
        h.classMap_comp

omit [IsAlgClosed F] [NeZero (ℓ : k)] [CharZero K]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))] in
/-- An extension of scalars. -/
theorem hasSpannedCohomology_scalarExtension [IsAlgClosure k F] {O : Type} [CommRing O]
    [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O] [Module.Projective ℤ_[ℓ] O]
    [HasFrobeniusForm ℤ_[ℓ] O] [Algebra O K] [IsScalarTower ℤ_[ℓ] O K] {X : WeilComplex S F ℓ}
    (h : hasSpannedCohomology K S F ℤ_[ℓ] X) :
    hasSpannedCohomology K S F O ((scalarExtension S F ℤ_[ℓ] O).mapDerivedPlus.obj X) :=
  (hasSpannedCohomology K S F O).prop_of_iso ((NatIso.mapDerivedPlus (Functor.isoWhiskerLeft
    (scalarExtension S F ℤ_[ℓ] O) (unitTwistOne S F))).app X)
      (hasSpannedCohomology_twistedExtension h 1)

section Levels

variable {m : ℕ} {μ : Fin m → ℕ} {w : List (Fin (m - 1) × Bool)} {c}
  {hN : ClosedBaseChange (∑ r, μ r) k F ℓ} {hε : ε ≤ 1} {j : ℤ}
  {φ : ∀ I : Levels μ w, ShiftedHom ((DerivedCategory.singleFunctor _ 0).obj (regularSheaf _ F ℓ))
    (DerivedCategory.Plus.ι.obj (adicPiece k F ℓ I)) j →ₗ[ℤ_[ℓ]]
      (c.flagTheory b hε).H ((LevelWebs.closed.web I).stack k)}
  {u : Fin w.length → ℕ → ℤ_[ℓ]ˣ}

/-- The cohomology of a piece is a part of the cohomology of a closed web, in one degree. -/
theorem IsLevelClasses.exists_piece (h : IsLevelClasses c hN hε φ u) (I : Levels μ w) :
    ∃ (n : ℕ) (f : ShiftedHom ((DerivedCategory.singleFunctor _ 0).obj (regularSheaf _ F ℓ))
        (DerivedCategory.Plus.ι.obj (adicPiece k F ℓ I)) j →ₗ[ℤ_[ℓ]]
          Piece F ℓ ((LevelWebs.closed.web I).stack k) b ε n), Function.Injective f ∧
      ∀ x, f ((DerivedCategory.singleFunctor _ 0).map (regularEnd F ℓ _) ≫ x) =
        frobeniusPiece (f x) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ i : ℕ,
      2 * (i : ℤ) + ε = j - ∑ t, (I t : ℤ) * (I t - letterSign w t) → i = n :=
    ⟨((j - ∑ t, (I t : ℤ) * (I t - letterSign w t) - ε) / 2).toNat, fun i hi ↦ by omega⟩
  refine ⟨n, DirectSum.component ℤ_[ℓ] ℕ (Piece F ℓ _ b ε) n ∘ₗ φ I,
    (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_,
      fun x ↦ congrArg (DirectSum.component ℤ_[ℓ] ℕ _ n) (h.apply_frobenius I x)⟩
  refine h.injective I (.trans (DFinsupp.ext fun i ↦ ?_) (map_zero (φ I)).symm)
  obtain rfl | hi := eq_or_ne i n
  · exact hx
  · exact (h.range_eq I).le (LinearMap.mem_range_self (φ I) x) i fun h ↦ hi (hn i h)

/-- A product of different linear factors annihilates the Frobenius automorphism on the cohomology
of a closed web. -/
theorem isAnnihilated_closedWeb (c : ChernClasses.{w} k F ℓ) (hε : ε ≤ 1) (I : Levels μ w) :
    IsAnnihilated (frobeniusPiece (F := F) (ℓ := ℓ) (S := (LevelWebs.closed.web I).stack k)
      (b := b) (ε := ε) (n := n)) fun i ↦
        closingScalar K (Nat.card k) b n ((2 * n + ε : ℕ) + i) := by
  have := isTorsionFree_padicInt K ℓ
  have h := isAnnihilated_frobeniusPiece c (b := b) (ε := ε) K
    (U := ((LevelWebs.closed.web I).flagsAt (LevelWebs.closingEdge.set I)).stack k)
    ((LevelWebs.isClosing_closing I).map k) n
      ((LevelWebs.isOpen_flagsAt_outerEdges I).isOverOpenWeb k)
  exact h.of_injective (f := frobeniusPiece) (e := pullPiece F ℓ
    ((LevelWebs.closed.web I).isSmooth_fromFlagsAt (LevelWebs.closingEdge.set I) k) b ε n)
      ((DirectSum.lmap_injective _).1
        ((c.flagTheory b hε).injective_pull_fromFlagsAt (LevelWebs.closingEdge.set I)) n)
          fun x ↦ (frobeniusPiece_pullPiece _ x).symm

/-- The cohomology of the pieces is spanned by generalised eigenvectors. -/
theorem IsLevelClasses.iSup_maxGenEigenspace (h : IsLevelClasses c hN hε φ u) (I : Levels μ w) :
    ⨆ α, (cohomologyFrobenius K (adicPiece k F ℓ I) j).maxGenEigenspace α = ⊤ := by
  have := isTorsionFree_padicInt K ℓ
  obtain ⟨n, f, hf, hF⟩ := h.exists_piece I
  obtain ⟨r, hr⟩ := (isAnnihilated_closedWeb K n c hε I).of_injective (f := Linear.leftComp ℤ_[ℓ] _
    ((DerivedCategory.singleFunctor _ 0).map (regularEnd F ℓ _))) hf hF
  exact iSup_maxGenEigenspace_eq_top ((injective_closingScalar (K := K) Finite.one_lt_card).comp
    ((add_right_injective _).comp Nat.cast_injective)) hr

/-- **The hypercohomology of the pieces** is spanned by generalised eigenvectors of the geometric
Frobenius automorphism. -/
theorem hasSpannedCohomology_wordPiece [IsAlgClosure k F] {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O]
    [Module.Finite ℤ_[ℓ] O] [Module.Projective ℤ_[ℓ] O] [HasFrobeniusForm ℤ_[ℓ] O] [Algebra O K]
    [IsScalarTower ℤ_[ℓ] O K]
    (H : ∀ (j b : ℤ) (ε : ℕ) (hε : ε ≤ 1), 2 * b + j = ε →
      ∃ φ, ∃ u : Fin w.length → ℕ → ℤ_[ℓ]ˣ, IsLevelClasses (j := j) (b := b) c hN hε φ u)
    (I : Levels μ w) : hasSpannedCohomology K _ F O (wordPiece k F ℓ O I) := by
  refine hasSpannedCohomology_scalarExtension K fun j ↦ ?_
  obtain ⟨ε, b, hε, hb⟩ : ∃ (ε : ℕ) (b : ℤ), ε ≤ 1 ∧ 2 * b + j = ε :=
    ⟨(j % 2).toNat, -(j / 2), by omega, by omega⟩
  obtain ⟨φ, u, h⟩ := H j b ε hε hb
  exact isSpanned_extendRep (h.iSup_maxGenEigenspace K I)

end Levels

end FurtherNotions.WebsterWilliamson
