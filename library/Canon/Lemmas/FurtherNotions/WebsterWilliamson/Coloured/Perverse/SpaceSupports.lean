import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Perverse.Subvarieties
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Perverse.WordPieces
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Weights.PieceSupports
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# The pieces on the variety, with support in arbitrary closed subvarieties

A piece of the weight filtration of a coloured diagram is a complex on the quotient of a variety by
a group. On the variety it has the degrees of a perverse complex, for all closed subvarieties and
not only for those that the group preserves.

The sections with support in a closed subvariety `Z` are computed in two steps, with the smallest
closed subvariety `Z'` that contains `Z` and that the group preserves. On an open part of `Z'` the
sections with support in `Z'` are made of constant sheaves, by finite sums and direct summands. For
these, the second step raises the degrees by twice the codimension of `Z` in `Z'`.

## Main definitions

* `FurtherNotions.WebsterWilliamson.kernelOf H`: the objects that all functors of a family send to zero.
* `FurtherNotions.WebsterWilliamson.pulledPart F ℓ hφ V U'`: the second step.
* `FurtherNotions.WebsterWilliamson.raisedDegrees F ℓ hφ V U' m`: the complexes such that the second
  step raises the degrees of all truncations by `m`.

## Main results

* `FurtherNotions.WebsterWilliamson.raisedDegrees_constantTwist`: the constant sheaves.
* `FurtherNotions.WebsterWilliamson.exists_isGE_localSupport_levelImage`: the pieces.
* `FurtherNotions.WebsterWilliamson.exists_isZero_closedCohomology_wordPiece`: the pieces, with extended
  scalars.
* `FurtherNotions.WebsterWilliamson.hasPerverseDegrees_inverseImage_wordPiece`: the pieces are perverse
  on the variety.
-/

open CategoryTheory DerivedCategory Functor Limits WebsterWilliamson QuotientStack Charts
open Triangulated _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]

/-- The objects that every functor of a family sends to zero. -/
def kernelOf {ι : Type*} (H : ι → C ⥤ D) : ObjectProperty C := fun X ↦ ∀ i, IsZero ((H i).obj X)

variable {ι : Type*} (H : ι → C ⥤ D) [∀ i, (H i).Additive]

instance : (kernelOf H).IsStableUnderRetracts where
  of_retract r h i := by
    rw [IsZero.iff_id_eq_zero, ← (H i).map_id, ← r.retract, (H i).map_comp,
      (h i).eq_of_tgt ((H i).map r.i) 0, zero_comp]

instance [HasFiniteProducts C] : (kernelOf H).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := ⟨by
    rintro X ⟨p⟩ i
    have : PreservesFiniteProducts (H i) := inferInstance
    rw [IsZero.iff_id_eq_zero]
    exact (isLimitOfPreserves (H i) p.isLimit).hom_ext fun j ↦ (p.prop_diag_obj j i).eq_of_tgt _ _⟩

end

section
variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] {φ : Map T S} (hφ : φ.IsSmooth)

variable (F ℓ) in
/-- The inverse image commutes with the restriction to open substacks. -/
def restrictionMapIso (V : OpenPart S) :
    openRestriction F ℤ_[ℓ] V ⋙ inverseImage (hφ.openMap V) ℤ_[ℓ] ≅
      inverseImage hφ ℤ_[ℓ] ⋙ openRestriction F ℤ_[ℓ] (openPreimage φ V) :=
  isoWhiskerRight (openRestrictionIso F ℤ_[ℓ] V) (inverseImage (hφ.openMap V) ℤ_[ℓ]) ≪≫
    compositeIso F ℓ V.isSmooth_inclusion (hφ.openMap V)
      (hφ.comp (openPreimage φ V).isSmooth_inclusion) rfl ≪≫
    (compositeIso F ℓ hφ (openPreimage φ V).isSmooth_inclusion _ rfl).symm ≪≫
    isoWhiskerLeft (inverseImage hφ ℤ_[ℓ]) (openRestrictionIso F ℤ_[ℓ] (openPreimage φ V)).symm

variable (F ℓ) in
/-- The sections with support in the complement of `U'` of the inverse image of a complex on an open
substack `V`. -/
def pulledPart (V : OpenPart S) (U' : OpenPart T) :
    Plus (WeilSheaf (Weil.openSubstack V) F ℤ_[ℓ]) ⥤
      Plus (WeilSheaf (Weil.openSubstack (openPreimage φ V)) F ℤ_[ℓ]) :=
  (inverseImage (hφ.openMap V) ℤ_[ℓ]).mapDerivedPlus ⋙
    closedPart F ℤ_[ℓ] ((openPreimage φ V).restrict U') true

instance (V : OpenPart S) (U' : OpenPart T) : (pulledPart F ℓ hφ V U').Additive := by
  have : (closedPart F ℤ_[ℓ] ((openPreimage φ V).restrict U') true).Additive :=
    inferInstanceAs (rightDerivedFunctorPlus _).Additive
  exact inferInstanceAs (_ ⋙ _).Additive

/-- The sections with support of an inverse image may be taken in two steps. -/
theorem nonempty_pulledPart_localSupport_iso {U V : OpenPart S} {U' : OpenPart T}
    (h : (openPreimage φ U).1 ≤ U'.1) (X : Plus (WeilSheaf S F ℤ_[ℓ])) :
    Nonempty ((pulledPart F ℓ hφ V U').obj ((localSupport F ℓ U V).obj X) ≅
      (localSupport F ℓ U' (openPreimage φ V)).obj
        ((inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.obj X)) := by
  obtain ⟨e₁⟩ := nonempty_closedPart_union_iso (F := F) (R := ℤ_[ℓ]) h le_rfl
    (fun L _ _ x hx ↦ ⟨U', .inl rfl, hx⟩) ((inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.obj X)
  obtain ⟨e₂⟩ := nonempty_closedPart_inverseImage_iso F hφ ℤ_[ℓ] U
  obtain ⟨e₃⟩ := nonempty_closedPart_openRestriction_iso F ℤ_[ℓ] (openPreimage φ V) U'
  let e₄ := derivedSquare (restrictionMapIso F ℓ hφ V)
  exact ⟨(closedPart F ℤ_[ℓ] _ true).mapIso (e₄.app _) ≪≫ e₃.symm.app _ ≪≫
    (openRestriction F ℤ_[ℓ] _).mapDerivedPlus.mapIso
      ((closedPart F ℤ_[ℓ] U' true).mapIso (e₂.app X) ≪≫ e₁.symm)⟩

variable (F ℓ) in
/-- The complexes on `V` such that the sections with support in the complement of `U'` of their
truncations lie in degrees that are larger by `m`. -/
def raisedDegrees (V : OpenPart S) (U' : OpenPart T) (m : ℤ) :
    ObjectProperty (Plus (WeilSheaf (Weil.openSubstack V) F ℤ_[ℓ])) :=
  kernelOf fun n : ℤ ↦ Plus.TStructure.t.truncGE n ⋙ pulledPart F ℓ hφ V U' ⋙
    Plus.TStructure.t.truncLT (n + m)

variable {hφ} in
/-- A complex in a single degree has raised degrees, if its sections with support do. -/
theorem raisedDegrees_of_isGE {V : OpenPart S} {U' : OpenPart T} {m n : ℤ}
    {X : Plus (WeilSheaf (Weil.openSubstack V) F ℤ_[ℓ])} (h₁ : X.IsGE n) (h₂ : X.IsLE n)
    (h : ((pulledPart F ℓ hφ V U').obj X).IsGE (n + m)) : raisedDegrees F ℓ hφ V U' m X := by
  intro i
  by_cases hi : i ≤ n
  · have := Plus.TStructure.t.isGE_of_ge X i n hi
    have := Plus.TStructure.t.isGE_of_ge ((pulledPart F ℓ hφ V U').obj X) (i + m) (n + m) (by lia)
    exact (Plus.TStructure.t.isZero_truncLT_obj_of_isGE (i + m)
      ((pulledPart F ℓ hφ V U').obj X)).of_iso
        ((pulledPart F ℓ hφ V U' ⋙ Plus.TStructure.t.truncLT (i + m)).mapIso
          (asIso ((Plus.TStructure.t.truncGEπ i).app X))).symm
  · have := Plus.TStructure.t.isLE_of_le X n (i - 1) (by lia)
    exact (pulledPart F ℓ hφ V U' ⋙ Plus.TStructure.t.truncLT (i + m)).map_isZero
      (Plus.TStructure.t.isZero_truncGE_obj_of_isLE (i - 1) i (by lia) X)

instance (V : OpenPart S) (U' : OpenPart T) (m : ℤ) :
    (raisedDegrees F ℓ hφ V U' m).IsStableUnderRetracts :=
  inferInstanceAs (kernelOf _).IsStableUnderRetracts

instance (V : OpenPart S) (U' : OpenPart T) (m : ℤ) :
    (raisedDegrees F ℓ hφ V U' m).IsClosedUnderFiniteProducts :=
  inferInstanceAs (kernelOf _).IsClosedUnderFiniteProducts

/-- The sections with support of a complex with raised degrees. -/
theorem raisedDegrees.isGE {V : OpenPart S} {U' : OpenPart T} {m : ℤ}
    {X : Plus (WeilSheaf (Weil.openSubstack V) F ℤ_[ℓ])} (h : raisedDegrees F ℓ hφ V U' m X) {n : ℤ}
    (hX : X.IsGE n) : ((pulledPart F ℓ hφ V U').obj X).IsGE (n + m) := by
  refine (Plus.TStructure.t.isGE_iff_isZero_truncLT_obj (n + m) _).2 ((h n).of_iso ?_)
  exact (pulledPart F ℓ hφ V U' ⋙ Plus.TStructure.t.truncLT (n + m)).mapIso
    (asIso ((Plus.TStructure.t.truncGEπ n).app X))

end

section Constants

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {N : ℕ}
  {W : Web N} [Fintype W.Vertex] [Finite W.Edge]

omit [Finite W.Edge] in
/-- **Semi-purity** for the twists of the constant sheaf on the space of a web. -/
theorem isGE_localSupport_constantTwist {U V : OpenPart (W.stack k).spaceStack} {n : ℕ}
    (h : ∀ (L : Type) [Field L] [Algebra k L] (f : blockSubgroup.CoordinateRing W.vertex k →ₐ[k] L),
      mapPoint (S := (W.stack k).spaceStack) f (W.universalPoint k) ∉ U.1 L →
        Algebra.trdeg k f.range + n ≤ Nat.card (blockSubgroup.Place W.vertex)) (b : ℤ) :
    ((localSupport F ℓ U V).obj (constantTwist F ℓ (W.stack k).spaceStack b)).IsGE
      (2 * n - 2 * b) := by
  refine isGE_openRestriction_iff.2 fun j hj ↦ ?_
  obtain ⟨e⟩ := nonempty_closedCohomology_shift_iso (U := U) (V := V) true
    ((Plus.singleFunctor _ 0).obj (constantSheaf (S := (W.stack k).spaceStack) F ℓ ∅ b))
      (rfl : 2 * b + j = _)
  refine IsZero.of_iso ?_ e
  exact isZero_closedCohomology_of_trdeg_add_le (T := (W.stack k).spaceStack)
    (q := (isUnit_natCard k ℓ).unit) rfl ((isUnit_natCard k ℓ).unit ^ (-b))
      (x := W.universalPoint k) (fun _ _ _ ↦ W.existsUnique_mapPoint)
        (fun L _ _ f _ hf ↦ h L f hf) (by lia)

omit [Fintype W.Vertex] [Finite W.Edge] [IsAlgClosed F] in
/-- The restriction of a constant sheaf to a closed substack lies in a single degree. -/
theorem exists_restriction_constantTwist_iso (U V : OpenPart (W.stack k)) (c : ℤ) :
    ∃ Y, Nonempty ((openRestriction F ℤ_[ℓ] V).mapDerivedPlus.obj ((closedPart F ℤ_[ℓ] U false).obj
      (constantTwist F ℓ _ c)) ≅ ((Plus.singleFunctor _ 0).obj Y)⟦2 * c⟧) := by
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F ℤ_[ℓ] U false
  obtain ⟨e⟩ := nonempty_closedPart_single_iso (isOpenQuotient_toClosedPart
    (Charts.openSubstack_of_hom F U) (constantSheaf (S := W.stack k) F ℓ ∅ c))
  exact ⟨_, ⟨(openRestriction F ℤ_[ℓ] V).mapDerivedPlus.mapIso
    (((closedPart F ℤ_[ℓ] U false).commShiftIso (2 * c)).app _ ≪≫ (shiftFunctor _ (2 * c)).mapIso e)
      ≪≫ openRestrictionSingleIso _ (2 * c)⟩⟩

/-- The sections of the constant sheaves with support in a closed substack have raised degrees, if
they are constant on an open part. -/
theorem raisedDegrees_constantTwist {U V : OpenPart (W.stack k)}
    {U' : OpenPart (W.stack k).spaceStack} (hU : (openPreimage (W.stack k).fromSpace U).1 ≤ U'.1)
    {r n : ℕ} (hr : ∀ b c : ℤ, c + r = b → Nonempty ((localSupport F ℓ U V).obj
      (constantTwist F ℓ _ b) ≅ (openRestriction F ℤ_[ℓ] V).mapDerivedPlus.obj
          ((closedPart F ℤ_[ℓ] U false).obj (constantTwist F ℓ _ c))))
    (hn : ∀ (L : Type) [Field L] [Algebra k L]
      (f : blockSubgroup.CoordinateRing W.vertex k →ₐ[k] L),
        mapPoint (S := (W.stack k).spaceStack) f (W.universalPoint k) ∉ U'.1 L →
          Algebra.trdeg k f.range + n ≤ Nat.card (blockSubgroup.Place W.vertex)) (b : ℤ) :
    raisedDegrees F ℓ (W.stack k).isSmooth_fromSpace V U' (2 * (n - r))
      ((localSupport F ℓ U V).obj (constantTwist F ℓ _ b)) := by
  obtain ⟨e⟩ := hr b (b - r) (sub_add_cancel b _)
  obtain ⟨Y, ⟨i⟩⟩ := exists_restriction_constantTwist_iso (F := F) (ℓ := ℓ) U V (b - r)
  obtain ⟨e'⟩ := nonempty_pulledPart_localSupport_iso (W.stack k).isSmooth_fromSpace (V := V) hU
    (constantTwist F ℓ (W.stack k) b)
  let i' := (localSupport F ℓ U' (openPreimage (W.stack k).fromSpace V)).mapIso
    (twistIso (constantIso F (W.stack k).isSmooth_fromSpace ℓ) b)
  have h₁ := Plus.TStructure.t.isGE_shift ((Plus.singleFunctor _ 0).obj Y) 0 (2 * (b - r))
    (2 * r - 2 * b) (by lia)
  have h₂ := Plus.TStructure.t.isLE_shift ((Plus.singleFunctor _ 0).obj Y) 0 (2 * (b - r))
    (2 * r - 2 * b) (by lia)
  have h₃ := isGE_localSupport_constantTwist (F := F) (ℓ := ℓ)
    (V := openPreimage (W.stack k).fromSpace V) hn b
  refine raisedDegrees_of_isGE (n := 2 * r - 2 * b) (Plus.TStructure.t.isGE_of_iso (e ≪≫ i).symm _)
    (Plus.TStructure.t.isLE_of_iso (e ≪≫ i).symm _) ?_
  rw [show (2 * r - 2 * b + 2 * (n - r) : ℤ) = 2 * n - 2 * b by ring]
  exact Plus.TStructure.t.isGE_of_iso (e' ≪≫ i').symm _

end Constants

section

variable {k : Type} [CommRing k] {S T : QuotientStack k} {φ : Map T S} {U : OpenPart T}
  {V : OpenPart S}

/-- The smallest closed substack over which an irreducible closed substack lies is irreducible. -/
theorem isIrreducibleComplement_of_forall_le_iff (hU : Adic.IsIrreducibleComplement U)
    (h : ∀ W : OpenPart S, (openPreimage φ W).1 ≤ U.1 ↔ W.1 ≤ V.1) :
    Adic.IsIrreducibleComplement V := by
  have hle := (h V).2 le_rfl
  refine ⟨fun h' ↦ hU.1 (top_le_iff.1 (le_trans (fun A _ _ x _ ↦ ?_) hle)), fun W W' h' ↦ ?_⟩
  · exact (congrArg (fun P ↦ φ.onPoints x ∈ P A) h').mpr trivial
  · rw [← h, ← h]
    exact hU.2 _ _ (le_trans (fun A _ _ x hx ↦ h' A _ _ hx) hle)

end

section Levels

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {N : ℕ}
  {W : Web N} [Fintype W.Vertex] [Finite W.Edge] {ι : Type} [Fintype ι] {m : ι → ℕ}
  {κ : ∀ t, W.Corner (m t)} (hκ : Function.Injective fun t ↦ W.right (κ t).vertex)
  (hs : ∀ t i j, W.edge (W.right (κ t).vertex) ((κ t).col i) =
    W.edge (W.right (κ t).vertex) ((κ t).col j)) (σ : ι → ℤˣ) {A : ι → ℕ} (hA : ∀ t, A t ≤ m t)

include hs hA in
/-- Let the sections of a piece with support in closed substacks lie in degrees at least `e - d` for
the dimension `d`. Then this holds for all closed subvarieties of the space. -/
theorem exists_isGE_localSupport_levelImage {e : ℤ} (h : ∀ (U : OpenPart (W.stack k)) (d : ℕ),
      Adic.IsIrreducibleComplement U → Adic.IsComplementDim U d → ∃ V : OpenPart (W.stack k),
        ¬ V.1 ≤ U.1 ∧ ((localSupport F ℓ U V).obj (levelImage k F ℓ hκ σ A)).IsGE (e - d))
    {U : OpenPart (W.stack k).spaceStack} {d : ℕ} (hU : Adic.IsIrreducibleComplement U)
    (hd : Adic.IsComplementDim U d) : ∃ V : OpenPart (W.stack k).spaceStack, ¬ V.1 ≤ U.1 ∧
      ((localSupport F ℓ U V).obj ((inverseImage (W.stack k).isSmooth_fromSpace
        ℤ_[ℓ]).mapDerivedPlus.obj (levelImage k F ℓ hκ σ A))).IsGE (e - d) := by
  obtain ⟨U₀, hU₀⟩ := exists_openPreimage_le_iff (W.stack k).fromSpace U
  have hle : (openPreimage (W.stack k).fromSpace U₀).1 ≤ U.1 := (hU₀ U₀).2 le_rfl
  have hirr := isIrreducibleComplement_of_forall_le_iff hU hU₀
  obtain ⟨d₀, hd₀⟩ := exists_isComplementDim (fun _ _ _ ↦ W.existsUnique_mapPoint) hirr.1
  have hdd : d ≤ d₀ := hd.le (U := openPreimage (W.stack k).fromSpace U₀) hd₀ hle
  obtain ⟨V₁, hV₁, h₁⟩ := h U₀ d₀ hirr hd₀
  obtain ⟨V₂, a, hV₂, ha⟩ := exists_rank_eq (fun t ↦ (κ t).map k) hirr.1
  obtain ⟨V₃, hV₃₁, hV₃₂, hV₃⟩ := exists_le_of_isIrreducibleComplement hirr hV₁ hV₂
  obtain ⟨V, r, hV, hVU, hr, H⟩ := exists_localSupport_constantTwist_iso F ℓ hV₃
  obtain ⟨b, ⟨i⟩⟩ := exists_levelImage_iso (F := F) (ℓ := ℓ) (k := k) hκ σ hA
  have hr := hr d₀ hirr hd₀
  have hX : ((localSupport F ℓ U₀ V).obj (levelImage k F ℓ hκ σ A)).IsGE (e - d₀) :=
    isGE_openRestriction_iff.2 fun j hj ↦ isZero_sheafRestriction_of_le (hV.trans hV₃₁)
      (isGE_openRestriction_iff.1 h₁ j hj)
  have hP := prop_levelSupport_of_constantTwist hκ hA hs
    (fun L _ _ x hx ↦ ha L x (hV₃₂ _ _ _ (hV _ _ _ hx)))
    (raisedDegrees F ℓ (W.stack k).isSmooth_fromSpace V U
      (2 * ((Nat.card (blockSubgroup.Place W.vertex) - d : ℕ) - r)))
    (raisedDegrees_constantTwist hle H fun L _ _ f hf ↦ by
      have := trdeg_range_le (S := (W.stack k).spaceStack) (fun _ _ _ ↦ W.existsUnique_mapPoint)
        hd hf
      refine (add_le_add_left this _).trans ?_
      exact_mod_cast (Nat.add_sub_of_le (hdd.trans (by lia))).le) b
  obtain ⟨e'⟩ := nonempty_pulledPart_localSupport_iso (W.stack k).isSmooth_fromSpace (V := V) hle
    (levelImage k F ℓ hκ σ A)
  refine ⟨openPreimage (W.stack k).fromSpace V, fun h' ↦ hVU ((hU₀ V).1 h'), ?_⟩
  let c : ℤ := e - d₀ + 2 * ((Nat.card (blockSubgroup.Place W.vertex) - d : ℕ) - r)
  have h₂ := raisedDegrees.isGE _
    (ObjectProperty.prop_of_iso _ ((localSupport F ℓ U₀ V).mapIso i).symm hP) hX
  have := Plus.TStructure.t.isGE_of_iso e' c
  exact Plus.TStructure.t.isGE_of_ge _ (e - d) c (by lia)

end Levels

/-- An exact functor preserves lower bounds of the degrees. -/
theorem isGE_mapDerivedPlus {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] {X : Plus A} {n : ℤ} (h : X.IsGE n) :
    (G.mapDerivedPlus.obj X).IsGE n := by
  rw [← Plus.isGE_ι_obj_iff, isGE_iff]
  exact fun j hj ↦ (G.map_isZero (Plus.isZero_homology_of_isGE X n j hj)).of_iso
    ((G.mapDerivedPlusHomologyIso j).app X)

section Word

variable {n : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k]
  {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ}
  [Fact ℓ.Prime] [NeZero (ℓ : k)] {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
  [Module.Projective ℤ_[ℓ] O] [HasFrobeniusForm ℤ_[ℓ] O]

/-- The sections of a piece of a coloured diagram with support in an irreducible closed subvariety
of the space. The group need not preserve the subvariety. -/
theorem exists_isZero_closedCohomology_wordPiece (I : Levels μ w)
    {U : OpenPart ((colouredWeb μ w).stack k).spaceStack} {d : ℕ}
    (hU : Adic.IsIrreducibleComplement U) (hd : Adic.IsComplementDim U d) :
    ∃ V : OpenPart ((colouredWeb μ w).stack k).spaceStack, ¬ V.1 ≤ U.1 ∧
      ∀ j < (Nat.card (blockSubgroup.Place (colouredWeb μ w).vertex) - I.degree : ℤ) - d,
        IsZero ((closedCohomology F O U V true j).obj
          ((inverseImage ((colouredWeb μ w).stack k).isSmooth_fromSpace O).mapDerivedPlus.obj
            (wordPiece k F ℓ O I))) := by
  obtain ⟨s, hs, ⟨e⟩⟩ := nonempty_levelImage_iso (k := k) (F := F) (ℓ := ℓ) (σ := letterSign w)
    (injective_letterCorner μ w) (le_letterSize I)
  rw [hs] at e
  obtain ⟨V, hV, h⟩ := exists_isGE_localSupport_levelImage (F := F) (ℓ := ℓ)
    (injective_letterCorner μ w) (letterCorner_edge_col μ w) (letterSign w) (le_letterSize I)
    (e := Nat.card (blockSubgroup.Place (colouredWeb μ w).vertex) - I.degree) (fun U d hU hd ↦ by
      obtain ⟨V, a, hV, ha⟩ := exists_rank_eq (fun t ↦ (letterCorner μ w t).map k) hU.1
      refine ⟨V, hV, isGE_openRestriction_iff.2 fun j hj ↦ ?_⟩
      rw [← sum_letterSign] at hj
      exact isZero_closedCohomology_of_isComplementDim (injective_letterCorner μ w)
        (letterCorner_edge_col μ w) (le_letterSize I) (q := (isUnit_natCard k ℓ).unit) rfl e hU hd
          hV ha hj) hU hd
  refine ⟨V, hV, isGE_openRestriction_iff.1 ?_⟩
  obtain ⟨i⟩ := nonempty_openRestriction_scalarExtension_iso F ℤ_[ℓ] O U V true
  let S := (colouredWeb μ w).stack k
  let i' : scalarExtension S F ℤ_[ℓ] O ⋙ inverseImage S.isSmooth_fromSpace O ≅
    inverseImage S.isSmooth_fromSpace ℤ_[ℓ] ⋙ scalarExtension S.spaceStack F ℤ_[ℓ] O := Iso.refl _
  have h' := isGE_mapDerivedPlus (scalarExtension (Weil.openSubstack V) F ℤ_[ℓ] O) h
  exact Plus.TStructure.t.isGE_of_iso (X := (scalarExtension (Weil.openSubstack V) F ℤ_[ℓ]
    O).mapDerivedPlus.obj ((localSupport F ℓ U V).obj _)) (i.app _ ≪≫ (closedPart F O U true ⋙
      (openRestriction F O V).mapDerivedPlus).mapIso ((derivedSquare i').symm.app _)) _

/-- **The pieces of a coloured diagram are perverse on the variety** up to shifts: the conditions
hold for all irreducible closed subvarieties, and not only for those that the group preserves. -/
theorem hasPerverseDegrees_inverseImage_wordPiece {I : Levels μ w}
    (h : HasRankBases ℓ (fun t ↦ (letterCorner μ w t).map k) (fun t ↦ I t)
      (-∑ t, ((I t : ℕ) * ((I t : ℕ) - letterSign w t) : ℤ)) (wordPiece k F ℓ O I)) :
    HasPerverseDegrees ℓ ((Weil.inverseImage F ((colouredWeb μ w).stack k).isSmooth_fromSpace
      O).mapDerivedPlus.obj (((toSystem _ F O).mapDerivedPlus.obj (wordPiece k F ℓ O I))⟦
        (Nat.card (blockSubgroup.Place (colouredWeb μ w).vertex) - I.degree : ℤ)⟧)) :=
  hasPerverseDegrees_inverseImage_fromSpace
    (fun _ hU ↦ exists_isComplementDim (fun _ _ _ ↦ (colouredWeb μ w).existsUnique_mapPoint) hU.1)
      (hasPerverseDegrees_wordPiece h) fun _ _ ↦ exists_isZero_closedCohomology_wordPiece I

end Word

end FurtherNotions.WebsterWilliamson
