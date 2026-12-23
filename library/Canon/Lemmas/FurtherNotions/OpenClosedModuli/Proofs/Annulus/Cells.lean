/-
The annulus with an interval on each boundary circle, made of discs.
-/
import Canon.Lemmas.ChainFactorization.OpenPresentation.GenerationMerge
import Canon.Lemmas.FurtherNotions.CircleCap.Doubling
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.OpenCircles
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.Proofs.Caps
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.Proofs.ReachedCells

/-!
# The annulus made of discs

Up to sign, the annulus with an interval on each boundary circle is glued from discs with outgoing
boundaries.  So the system of discs sends it to a chain of annuli.

## Main definitions

* `FurtherNotions.OpenClosedModuli.HasReachedValue`: cells whose values are chains of surfaces with
  outgoing boundaries.
* `FurtherNotions.OpenClosedModuli.annulusRims`: the annulus with an interval on each boundary circle.

## Main results

* `FurtherNotions.OpenClosedModuli.closeInterval_openCircle`: the annulus arises from two annuli.
* `FurtherNotions.OpenClosedModuli.hasReachedValue_annulusRims`: **the value of this annulus.**
-/

open CategoryTheory ChainFactorization ChainFactorization.DerivedExtension
open ChainFactorization.CellItem ChainFactorization.CellList
open ChainFactorization.TheoryCalabiYau StatementNotions.OpenModuli FurtherNotions.CircleCap
open SurfaceFamily (orientationTheory)
open OrientedSimplicialSet

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

variable {K : Type u} [Field K] [CharZero K] {d m m' : ℤ} {L : Type u}
  {D : Universal.DiscSystem (fillingFlags (orientationTheory L)) K d} {X X' Y Y' Z : Open K d L}

variable (D X Y) in
/-- The value of the cell is a chain of surfaces with outgoing boundaries. -/
def HasReachedValue (m : ℤ) (l : CellList X.obj.boundary Y.obj.boundary) : Prop :=
  D.functor.map (ObjectProperty.homMk (chainClass K d l) : X ⟶ Y) ∈
    reachedChains K d (orientationTheory L) (boundaryType X) (boundaryType Y) m

namespace HasReachedValue

variable {l l' : CellList X.obj.boundary Y.obj.boundary}

theorem of_upToSign (hl : UpToSign K d l l') (h : HasReachedValue D X Y m l') :
    HasReachedValue D X Y m l := by
  obtain ⟨-, s, hs⟩ := hl
  have e : (ObjectProperty.homMk (chainClass K d l) : X ⟶ Y) =
      ((s : ℤ) : K) • ObjectProperty.homMk (chainClass K d l') := InducedCategory.hom_ext hs
  have e' := (mapLinear D.functor X Y).map_smul ((s : ℤ) : K)
    (ObjectProperty.homMk (chainClass K d l'))
  exact (congrArg (· ∈ reachedChains K d _ _ _ m) ((congrArg D.functor.map e).trans e')).mpr
    (Submodule.smul_mem _ _ h)

theorem openGlue {r : CellList Y.obj.boundary Z.obj.boundary} (hl : l.IsNodal) (hr : r.IsNodal)
    (h : HasReachedValue D X Y m l) (h' : HasReachedValue D Y Z m' r) :
    HasReachedValue D X Z (m' + m) (openGlue l r) := by
  have e : (ObjectProperty.homMk (chainClass K d (CellList.openGlue l r)) : X ⟶ Z) =
      ObjectProperty.homMk (chainClass K d l) ≫ ObjectProperty.homMk (chainClass K d r) :=
    InducedCategory.hom_ext ((glueChain_chainClass hl hr).trans
      (glueSum_eq_chainClass K d Y.property l r)).symm
  exact (congrArg (D.functor.map · ∈ reachedChains K d _ _ _ _) e).mpr (functor_map_comp_mem h h')

theorem reindex (e : BoundaryIso X.obj.boundary X'.obj.boundary)
    (f : BoundaryIso Y.obj.boundary Y'.obj.boundary) (hl : l.IsNodal)
    (h : HasReachedValue D X Y m l) : HasReachedValue D X' Y' m (l.reindex e f) := by
  have e' : (ObjectProperty.homMk (chainClass K d (l.reindex e f)) : X' ⟶ Y') =
      relabelHom e.symm ≫ ObjectProperty.homMk (chainClass K d l) ≫ relabelHom f := by
    have hl' := hl.reindex (.refl X.obj.boundary) f
    refine InducedCategory.hom_ext (.symm ((congrArg (glueChain K d _ _ _ _)
      ((glueChain_chainClass hl (isNodal_relabelling_iso f)).trans
        (glueSum_relabelling_iso_right f hl))).trans
      ((glueChain_chainClass (isNodal_relabelling_iso e.symm) hl').trans
        ((glueSum_relabelling_iso_left e.symm hl').trans ?_))))
    rw [reindex_reindex, BoundaryIso.symm_symm_eq, BoundaryIso.refl_trans, BoundaryIso.trans_refl]
    rfl
  have h' := functor_map_comp_mem (functor_map_relabelHom_mem_reachedChains D e.symm)
    (functor_map_comp_mem h (functor_map_relabelHom_mem_reachedChains D f))
  rw [zero_add, add_zero] at h'
  exact (congrArg (D.functor.map · ∈ reachedChains K d _ _ _ _) e').mpr h'

/-- A cell followed by a disc with outgoing boundaries. -/
theorem mergeDisc {a c : List (L × L)} {g : Disc L}
    {l : CellList (openBoundary a) (openBoundary (c ++ g.source))} (hg : g.target ≠ [])
    (hl : l.IsNodal) (h : HasReachedValue (Universal.contraction L K d).discSystem
      (openObject a) (openObject (c ++ g.source)) m l) :
    HasReachedValue (Universal.contraction L K d).discSystem (openObject a)
      (openObject (c ++ g.target)) (1 - g.target.length + m) (ChainFactorization.mergeDisc c g l) :=
  have hc := g.isNodal_cellBeside c
  have h' : HasReachedValue (Universal.contraction L K d).discSystem (openObject (c ++ g.source))
      (openObject (c ++ g.target)) (1 - g.target.length) (g.cellBeside c) :=
    functor_map_discHom_mem (disc_mem_reachedChains hg) c
  have h2 := HasReachedValue.openGlue (X := openObject a) (Y := openObject (c ++ g.source))
    (Z := openObject (c ++ g.target)) hl hc h h'
  have h3 : UpToSign K d _ _ := (upToSign_mergeDisc hl).symm (hl.openGlue rfl hc)
  of_upToSign (X := openObject a) (Y := openObject (c ++ g.target)) h3 h2

end HasReachedValue

section Annulus

variable (b : L)

variable (K d) in
theorem annuli_capInterval : annuli (α := circleBoundary L) (γ := capInterval b) K d b
    (.sumEmpty (Fin 1) (Fin 0)) = closeInterval K d b :=
  chainClass_map_mapSlots (K := K) (d := d) (Equiv.swap 0 1) (annulusCell b)

/-- The annulus with an interval on each boundary circle. -/
abbrev annulusRims : CellList (capInterval b) (capInterval b) :=
  openCircles b (.sumEmpty (Fin 1) (Fin 0)) (capCell b)

variable (K d) in
theorem closeInterval_openCircle :
    closeInterval K d b ≫ openCircle K d b = chainClass K d (annulusRims b) := by
  have h := glueChain_annuli (K := K) (d := d) (α := circleBoundary L) (γ := capInterval b) rfl
    (.sumEmpty (Fin 1) (Fin 0)) b (fun _ => ⟨rfl, rfl⟩) (fun k => k.elim0) (isNodal_capCell b)
  rw [annuli_capInterval] at h
  exact h

omit [CharZero K] in
/-- This annulus, made of two discs and two strips. -/
theorem upToSign_annulusRims {l : CellList (capInterval b) (capInterval b)} (hl : l.IsNodal)
    (e : l = [disc [(3, some b), (7, some b), (11, some b)], openOut (0 : Fin 1) 11,
      disc [(6, some b), (14, some b), (22, some b)], edge 7 22, disc [(12, some b), (28, some b)],
      edge 3 12, edge 14 28, disc [(0, some b), (16, some b)], edge 6 16, openIn (0 : Fin 1) 0]) :
    UpToSign K d l (annulusRims b) := by
  let pre : CellList (capInterval b) (capInterval b) := [openIn (0 : Fin 1) 6, edge 3 14]
  have h₁ : UpToSign K d l [disc [(12, some b), (28, some b)], edge 14 28, edge 3 12,
      disc [(3, some b), (7, some b), (11, some b)], openOut (0 : Fin 1) 11,
      disc [(6, some b), (14, some b), (22, some b)], edge 7 22, disc [(0, some b), (16, some b)],
      edge 6 16, openIn (0 : Fin 1) 0] := by
    subst e
    exact .of_table hl [] [4, 6, 5, 0, 1, 2, 3, 7, 8, 9] (by simp) (by decide) rfl (by cbv)
  have h₂ := h₁.trans (.absorb h₁.1 (.refl _) (.inr rfl) (.inl rfl) (by simp [CellItem.ends]))
  have h₃ := h₂.trans (.of_table (K := K) (d := d) (l' := [disc [(0, some b), (16, some b)],
      edge 6 16, openIn (0 : Fin 1) 0, edge 3 14, disc [(3, some b), (7, some b), (11, some b)],
      openOut (0 : Fin 1) 11, disc [(6, some b), (14, some b), (22, some b)], edge 7 22])
    h₂.1 [] [5, 6, 7, 0, 1, 2, 3, 4] (by simp) (by decide) rfl (by cbv))
  have h₄ := h₃.trans (.absorb h₃.1 (.refl _) (.inr rfl) (.inl rfl) (by simp [CellItem.ends]))
  have h₅ := h₄.trans (.of_rotate (pre := pre) h₄.1)
  have h₆ := h₅.trans (.of_rotate (pre := pre) h₅.1)
  exact h₆.trans (.of_table (l' := annulusRims b) h₆.1
    [(11, 0), (3, 1), (7, 2), (6, 3), (14, 4), (22, 5)] [2, 4, 1, 5, 0, 3]
    (show ∀ a ∈ [11, 3, 7, 6, 14, 22], ∀ b ∈ [11, 3, 7, 6, 14, 22], _ by decide) (by decide) rfl
    (by cbv))

/-- Exchanging the first two of three intervals. -/
def swapFirst : BoundaryIso (openBoundary [(b, b), (b, b), (b, b)])
    (openBoundary [(b, b), (b, b), (b, b)]) where
  closed := Equiv.refl _
  intervals := Equiv.swap (0 : Fin 3) (1 : Fin 3)
  src_eq (i : Fin 3) := by fin_cases i <;> rfl
  tgt_eq (i : Fin 3) := by fin_cases i <;> rfl

/-- One interval. -/
def capIso : BoundaryIso (openBoundary [(b, b)]) (capInterval b) where
  closed := Equiv.refl _
  intervals := Equiv.refl _
  src_eq (i : Fin 1) := by fin_cases i; rfl
  tgt_eq (i : Fin 1) := by fin_cases i; rfl

theorem hasReachedValue_annulusRims : HasReachedValue (Universal.contraction L K d).discSystem
    (openObj K d ⟨capInterval b, rfl⟩) (openObj K d ⟨capInterval b, rfl⟩) (-1) (annulusRims b) := by
  let g : Disc L := .mult [b, b, b] (by simp)
  let c : List (L × L) := [(b, b)]
  have n₀ := isNodal_relabelling_refl (openBoundary c)
  have h₀ : HasReachedValue (Universal.contraction L K d).discSystem (openObject c) (openObject c) 0
      (relabelling _ _ (.refl _) (.refl _)) :=
    functor_map_relabelHom_mem_reachedChains _ (.refl _)
  have h₁ := h₀.mergeDisc (c := c) (g := .copairing b b) (by simp [Disc.target]) n₀
  have n₁ := (upToSign_mergeDisc (K := K) (d := d) (c := c) (g := .copairing b b) n₀).1
  have h₂ := h₁.reindex (X' := openObject c) (Y' := openObject (c ++ g.source)) (.refl _)
    (swapFirst b) n₁
  have n₂ := n₁.reindex (.refl (openBoundary c)) (swapFirst b)
  have h₃ := h₂.mergeDisc (c := c) (g := g) (by simp [g, Disc.target]) n₂
  have n₃ := (upToSign_mergeDisc (K := K) (d := d) (c := c) (g := g) n₂).1
  have h₄ := h₃.mergeDisc (c := []) (g := g) (by simp [g, Disc.target]) n₃
  have n₄ := (upToSign_mergeDisc (K := K) (d := d) (c := []) (g := g) n₃).1
  have h₅ := h₄.reindex (X' := openObj K d ⟨capInterval b, rfl⟩)
    (Y' := openObj K d ⟨capInterval b, rfl⟩) (capIso b) (capIso b) n₄
  have n₅ := n₄.reindex (capIso b) (capIso b)
  have h₆ := HasReachedValue.of_upToSign ((upToSign_annulusRims b n₅ rfl).symm n₅) h₅
  exact h₆

end Annulus

end FurtherNotions.OpenClosedModuli
