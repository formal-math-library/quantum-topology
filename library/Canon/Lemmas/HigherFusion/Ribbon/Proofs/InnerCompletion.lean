/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.HigherCat.KMonoidal.Witnesses.DwyerKan
import Canon.HigherFusion.Ribbon.Proofs.Completion.RibbonComparison
import Canon.Lemmas.Links2.Proofs.HigherCat.KTuplyMonoidal
import Canon.TangleGeneral.Free.Proofs.Completion.Contractible
import Canon.TangleGeneral.Free.Proofs.Completion.DwyerKan

/-!
# Dwyer–Kan equivalences to 2-monoidal spaces are inner completions

A connected triple Segal space has an inner completion, which is 2-monoidal. A Dwyer–Kan equivalence
to another 2-monoidal space factors through it up to homotopy, by a map that is a weak equivalence
on the loopings, where both are complete, and so at every level.

## Main results

* `StatementNotions.RibbonCompletion.isInnerCompletion_of_isDwyerKanEquivalence`
-/

open CategoryTheory Simplicial Opposite HigherCat
open Canon (mapSpace IsLevelwiseWeakEquivalence)
open Canon.InjectiveReplacement (unit isInjectivelyFibrant isLevelwiseWeakEquivalence_unit)
open CartesianMonoidalCategory (toUnit toUnit_unique)

namespace StatementNotions.RibbonCompletion

/-- A map of spaces with the Segal condition is a weak equivalence at every level as soon as it is
one at those with a `0` and at those with only `1` among the first `k` indices. -/
theorem isWeakEquivalence_app_of_first {N k : ℕ} {X Y : NUpleSimplicialSpace.{0} N}
    (hX : IsNUpleSegal X) (hY : IsNUpleSegal Y) (f : X ⟶ Y)
    (h₀ : ∀ (L : Fin N → SimplexCategory) (i : Fin N), (i : ℕ) < k → L i = ⦋0⦌ →
      IsWeakEquivalence (f.app (op L)))
    (h₁ : ∀ L : Fin N → SimplexCategory, (∀ i : Fin N, (i : ℕ) < k → L i = ⦋1⦌) →
      IsWeakEquivalence (f.app (op L))) (L : Fin N → SimplexCategory) :
    IsWeakEquivalence (f.app (op L)) := by
  suffices h : ∀ c, ∀ L : Fin N → SimplexCategory,
      (∀ i : Fin N, c ≤ (i : ℕ) → (i : ℕ) < k → L i = ⦋1⦌) → IsWeakEquivalence (f.app (op L)) from
    h k L fun i hi hi' => absurd hi' hi.not_gt
  intro c
  induction c with
  | zero => exact fun L h => h₁ L fun i => h i (Nat.zero_le _)
  | succ c ih =>
    intro L h
    by_cases hc : c < N ∧ c < k
    · let i : Fin N := ⟨c, hc.1⟩
      have e : ∀ a, (sliceFunctor i L).obj a = Function.update L i a := fun a => funext fun j => by
        by_cases hj : j = i
        · subst hj; simp [sliceFunctor]
        · simp [sliceFunctor, hj]
      have hs := isWeakEquivalence_app_of_isSegalSpace (hX i L) (hY i L)
        (Functor.whiskerLeft (sliceFunctor i L).op f)
        (h₀ ((sliceFunctor i L).obj ⦋0⦌) i hc.2 (by rw [e, Function.update_self]))
        (ih ((sliceFunctor i L).obj ⦋1⦌) fun j hj hj' => by
          rw [e]
          by_cases hji : j = i
          · rw [hji, Function.update_self]
          · rw [Function.update_of_ne hji]
            exact h j (lt_of_le_of_ne hj fun e' => hji (Fin.ext e'.symm)) hj') (L i).len
      have hk : (sliceFunctor i L).obj ⦋(L i).len⦌ = L := by
        rw [e, SimplexCategory.mk_len, Function.update_eq_self]
      exact hk ▸ (hs : IsWeakEquivalence (f.app (op ((sliceFunctor i L).obj ⦋(L i).len⦌))))
    · exact ih L fun i hi hi' => h i (lt_of_le_of_ne hi fun e => hc ⟨e ▸ i.isLt, e ▸ hi'⟩) hi'

/-- A map in the component of a Dwyer–Kan equivalence into a fibrant Segal space is one. -/
theorem isDwyerKanEquivalence_of_π₀_eq {n : ℕ} {X Y : NUpleSimplicialSpace.{0} n}
    (hX : IsNFoldSegal X) (hY : IsNFoldSegal Y) (kX : ∀ K, SSet.KanComplex (X.obj K))
    (fY : Canon.IsInjectivelyFibrant Y) {f g : X ⟶ Y}
    (h : SSet.π₀.mk (mapSpace.ofHom f) = SSet.π₀.mk (mapSpace.ofHom g))
    (hf : IsDwyerKanEquivalence f) : IsDwyerKanEquivalence g := by
  obtain ⟨q, rfl, rfl⟩ := Canon.pathDiagram.exists_eval_eq_of_π₀_eq fY h
  have kP := (Canon.pathDiagram.isInjectivelyFibrant fY).kanComplex_obj
  have we : ∀ e K, IsWeakEquivalence ((Canon.pathDiagram.eval Y e).app K) := fun e K =>
    (Bridge.isWeakEquivalence_iff _).1
      (Canon.pathDiagram.isLevelwiseWeakEquivalence_eval fY.kanComplex_obj e K)
  have key : ∀ e, IsDwyerKanEquivalence q ↔
      IsDwyerKanEquivalence (q ≫ Canon.pathDiagram.eval Y e) := fun e =>
    isDwyerKanEquivalence_iff_of_levelwise (Category.id_comp _).symm hX
      ((isNFoldSegal_iff_of_levelwise _ kP fY.kanComplex_obj (we e)).2 hY) hX hY
      (fun K => isWeakEquivalence_of_isIso _) (we e) kX kP kX fY.kanComplex_obj
  exact (key 1).1 ((key 0).2 hf)

/-- A map to a space with complete inner parts is an inner completion when an equivalence from an
inner completion identifies the two up to homotopy. -/
theorem isInnerCompletion_of_levelwise {k n : ℕ} {X T' T : NUpleSimplicialSpace.{0} (k + n)}
    {c' : X ⟶ T'} (hc' : Canon.MultiSimplicialSpace.IsInnerCompletion c') {c : X ⟶ T}
    (kT : ∀ K, SSet.KanComplex (T.obj K))
    (hT : ∀ a : Canon.MultiSimplex k, Canon.MultiSimplicialSpace.IsCompleteNFoldSegalSpace
      (Canon.MultiSimplicialSpace.innerPart T a))
    {g : T' ⟶ Canon.InjectiveReplacement.obj T} (wg : IsLevelwiseWeakEquivalence g)
    (hg : SSet.π₀.mk (mapSpace.ofHom (c' ≫ g)) = SSet.π₀.mk (mapSpace.ofHom (c ≫ unit T))) :
    Canon.MultiSimplicialSpace.IsInnerCompletion c := by
  refine ⟨fun a => ⟨(hc'.level a).isNFold, hT a, fun W hW hW' => ?_⟩⟩
  let F := (Canon.MultiSimplex.innerIncl (n := n) a).op
  let ρ := Canon.InjectiveReplacement.reindex F T
  have fF := isInjectivelyFibrant (Y := F ⋙ T) fun j => kT _
  have wρ : IsLevelwiseWeakEquivalence ρ :=
    isLevelwiseWeakEquivalence_of_comp (a := Functor.whiskerLeft F (unit T))
      (fun _ => isLevelwiseWeakEquivalence_unit T _) (by
        rw [Canon.InjectiveReplacement.whiskerLeft_unit_reindex]
        exact isLevelwiseWeakEquivalence_unit _)
  have wgρ : IsLevelwiseWeakEquivalence (Functor.whiskerLeft F g ≫ ρ) := fun b =>
    (wg (F.obj b)).comp (wρ b)
  have h₁ := Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise wgρ hW'
  have h₂ : Canon.IsWeakEquivalence (mapSpace.precomp (Functor.whiskerLeft F c') W) :=
    (hc'.level a).universal W hW hW'
  have h := isWeakEquivalence_precomp_of_π₀_eq (W := W) fF
    (Canon.mapSpace.π₀_mk_ofHom_comp_right
      (Canon.mapSpace.π₀_mk_ofHom_whiskerLeft F (isInjectivelyFibrant kT) hg) ρ) (by
    rw [Functor.whiskerLeft_comp, Category.assoc, Canon.mapSpace.precomp_comp]
    exact h₁.comp h₂)
  rw [Functor.whiskerLeft_comp, Category.assoc,
    Canon.InjectiveReplacement.whiskerLeft_unit_reindex, Canon.mapSpace.precomp_comp] at h
  exact (Canon.IsWeakEquivalence.comp_iff_right
    (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise
      (isLevelwiseWeakEquivalence_unit _) hW')).1 h

/-- **A Dwyer–Kan equivalence to a 2-monoidal triple Segal space is an inner completion.** -/
theorem isInnerCompletion_of_isDwyerKanEquivalence {Y T : NUpleSimplicialSpace.{0} 3}
    (hY : IsNFoldSegal Y) (hJ : IsJConnected 1 Y) {c : Y ⟶ T} (hc : IsDwyerKanEquivalence c)
    (hT : IsKMonoidal 2 0 T) :
    Canon.MultiSimplicialSpace.IsInnerCompletion (k := 2) (n := 1) c := by
  have kY := hY.kanComplex_level
  have kT : ∀ K, SSet.KanComplex (T.obj K) := fun K => hT.1.2.1 K.unop
  have zero : ∀ {Z : NUpleSimplicialSpace.{0} 3}, IsNFoldSegal Z → IsJConnected 1 Z →
      ∀ (L : Fin 3 → SimplexCategory) (i : Fin 3), (i : ℕ) < 2 → L i = ⦋0⦌ →
        IsWeakEquivalence (toUnit (Z.obj (op L))) := fun hZ hZ' L i hi hL =>
    TangleGeneral.Free.isWeakEquivalence_toUnit_of_zero (k := 2) hZ
      (fun j hj => by obtain rfl : j = 1 := by omega
                      exact hZ') (by omega) L hi hL
  obtain ⟨T', c', hc', hT'⟩ :=
    TangleGeneral.Free.exists_innerCompletion (k := 2) (n := 1) hY kY (zero hY hJ)
  have kT' : ∀ K, SSet.KanComplex (T'.obj K) := fun K => hT'.1.2.1 K.unop
  have dc' : IsDwyerKanEquivalence c' :=
    TangleGeneral.Free.isDwyerKanEquivalence_of_isInnerCompletion (k := 2) (n := 1) hc' kY kT'
      (zero hY hJ) (zero hT'.1.1 (hT'.2 1 rfl))
  let u := unit T
  have fR := isInjectivelyFibrant kT
  have wu : ∀ K, IsWeakEquivalence (u.app K) := fun K =>
    (Bridge.isWeakEquivalence_iff _).1 (isLevelwiseWeakEquivalence_unit T K)
  have hR : IsKMonoidal 2 0 (Canon.InjectiveReplacement.obj T) :=
    ⟨(isHybrid_iff_of_levelwise u kT fR.kanComplex_obj wu).1 hT.1, fun j hj =>
      (isJConnected_iff_of_levelwise u wu).1 (hT.2 j hj)⟩
  obtain ⟨g, hg⟩ := exists_extension_innerCompletion (k := 2) (n := 1) hc' fR
    ((Published2.Links.HigherCat.isKTuplyMonoidal_iff_isHybrid (k := 2) (n := 1)).2
      hR).isComplete (c ≫ u)
  have dg : IsDwyerKanEquivalence (c' ≫ g) :=
    isDwyerKanEquivalence_of_π₀_eq hY hR.1.1 kY fR hg.symm (hc.comp_of_isNFoldSegal
      (isDwyerKanEquivalence_of_forall_isWeakEquivalence u kT fR.kanComplex_obj wu) hR.1.1)
  obtain ⟨x⟩ : Nonempty Y.Obj := by
    obtain ⟨q, -⟩ := (zero hY hJ (zeroIndex 3) 0 (by decide) rfl).bijective_mapπ₀.2
      (SSet.π₀.mk (SSet.yonedaEquiv (toUnit Δ[0])))
    obtain ⟨y, -⟩ := SSet.π₀.mk_surjective q
    exact ⟨y⟩
  -- on the loopings the spaces are complete, so `g` is a weak equivalence there
  have cpl : ∀ {Z : NUpleSimplicialSpace.{0} 3}, IsKMonoidal 2 0 Z → ∀ z : Z.Obj,
      IsCompleteNFoldSegal (NUpleSimplicialSpace.iteratedLooping (n := 1) 2 Z z) := fun hZ z => by
    have h := IsHybrid.iteratedLooping (n := 1) 2 hZ.1 z
    exact ⟨h.1, h.2.1, fun i => h.2.2.1 i (by omega)⟩
  let y := NUpleSimplicialSpace.objMap c' x
  have lc := IsDwyerKanEquivalence.iteratedLoopingMap (n := 1) 2 dc' (x := x) (y := y) rfl
  have lg := IsDwyerKanEquivalence.iteratedLoopingMap (n := 1) 2 dg (x := x)
    (y := NUpleSimplicialSpace.objMap g y) rfl
  rw [NUpleSimplicialSpace.iteratedLoopingMap_comp (n := 1) 2 c' g (y := y) rfl rfl rfl] at lg
  have wl := fun K => (lc.of_comp_left_of_isCompleteNFoldSegal lg
    (IsNFoldSegal.iteratedLooping (n := 1) 2 hY x) (cpl hT' _)
      (cpl hR _)).isWeakEquivalence_app_of_isCompleteNFoldSegal (cpl hT' _) (cpl hR _) K
  have wg : ∀ L, IsWeakEquivalence (g.app (op L)) := by
    refine isWeakEquivalence_app_of_first (k := 2) hT'.1.1.1 hR.1.1.1 g
      (fun L i hi hL => (zero hR.1.1 (hR.2 1 rfl) L i hi hL).of_comp_right ?_) fun L hL => ?_
    · rw [toUnit_unique (_ ≫ _) (toUnit _)]
      exact zero hT'.1.1 (hT'.2 1 rfl) L i hi hL
    · have e : L = NUpleSimplicialSpace.loopIndex (n := 1) 2 fun _ => L 2 := funext fun i => by
        fin_cases i
        exacts [hL 0 (by decide), hL 1 (by decide), rfl]
      rw [e]
      exact IsWeakEquivalence.of_comp_left (hT'.isWeakEquivalence_toCell (n := 1) y fun _ => L 2)
        (LoopGammaSanity.iteratedLoopingMap_toCell (n := 1) 2 g rfl (fun _ => L 2) ▸
          (wl _).comp (hR.isWeakEquivalence_toCell (n := 1) _ _))
  exact isInnerCompletion_of_levelwise (k := 2) (n := 1) hc' kT
    ((Published2.Links.HigherCat.isKTuplyMonoidal_iff_isHybrid (k := 2) (n := 1)).2 hT).isComplete
    (fun L => (Bridge.isWeakEquivalence_iff _).2 (wg L.unop)) hg

end StatementNotions.RibbonCompletion
