import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Adic.Scalars
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.LevelSections
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.WordMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.Ranks
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.GenericPurity
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Weights.LevelSupports
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Weights.PieceWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.ScalarWeights

/-!
# The sections of the pieces with support are pure

On an open part of every closed substack, the sections of a piece of the weight filtration of a
coloured diagram with support in it are a direct summand of a finite sum of constant sheaves. For
the constant sheaves this is purity, and the pieces are made of them by finite sums and direct
summands. So the weights of these sections are known, and they are uniform.

## Main definition

* `FurtherNotions.WebsterWilliamson.summandProperty Φ Θ P`: the objects whose images are direct summands
  of the images of objects with a property.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_localSupport_constantTwist_iso`: the constant sheaves.
* `FurtherNotions.WebsterWilliamson.exists_levelImage_iso`: the pieces are direct images of sections
  with support.
* `FurtherNotions.WebsterWilliamson.hasPureSupports_wordPiece`: the sections of the pieces with support.
-/

open CategoryTheory DerivedCategory Functor Limits Abelian WebsterWilliamson QuotientStack Web
open _root_.StatementNotions.EtaleCohomology _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open Charts

section Summands

/-- Finite sums of direct summands. -/
def biproductRetract {C : Type*} [Category* C] [HasZeroMorphisms C] {ι : Type*} {X Y : ι → C}
    [HasBiproduct X] [HasBiproduct Y] (r : ∀ i, Retract (X i) (Y i)) : Retract (⨁ X) (⨁ Y) where
  i := biproduct.map fun i ↦ (r i).i
  r := biproduct.map fun i ↦ (r i).r

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] (Φ : A ⥤ C) (Θ : B ⥤ C)
  (P : ObjectProperty B)

/-- The objects whose images are direct summands of the images of the objects in `P`. -/
def summandProperty : ObjectProperty A :=
  fun X ↦ ∃ Y, P Y ∧ Nonempty (Retract (Φ.obj X) (Θ.obj Y))

instance : (summandProperty Φ Θ P).IsStableUnderRetracts where
  of_retract r := fun ⟨Y, hY, ⟨s⟩⟩ ↦ ⟨Y, hY, ⟨(r.map Φ).trans s⟩⟩

variable [Preadditive A] [Preadditive B] [Preadditive C] [HasFiniteBiproducts A]
  [HasFiniteBiproducts B] [Φ.Additive] [Θ.Additive]

/-- Finite sums of direct summands of images. -/
theorem isClosedUnderFiniteProducts_summandProperty
    (hP : ∀ {ι : Type} [Finite ι] {X : ι → B}, (∀ i, P (X i)) → P (⨁ X)) :
    (summandProperty Φ Θ P).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := ⟨by
    rintro X ⟨p⟩
    choose Y hY r using fun j ↦ p.prop_diag_obj (.mk j)
    have e : X ≅ ⨁ fun j ↦ p.diag.obj (.mk j) := p.isLimit.conePointUniqueUpToIso
      ((IsLimit.postcomposeHomEquiv Discrete.natIsoFunctor.symm _).2 (biproduct.isLimit _))
    exact ⟨⨁ Y, hP hY, ⟨((Retract.ofIso (Φ.mapIso e ≪≫ Φ.mapBiproduct _)).trans
      (biproductRetract fun j ↦ (r j).some)).trans (Retract.ofIso (Θ.mapBiproduct Y).symm)⟩⟩⟩

end Summands

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  {ℓ : ℕ} [Fact ℓ.Prime]

section Scalars

variable (F) [Algebra.IsAlgebraic k F] (A O : Type) [CommRing A] [CommRing O] [Algebra A O]
  [Module.Finite A O] [Module.Projective A O] [HasFrobeniusForm A O]

/-- The extension of scalars commutes with the restrictions to locally closed substacks. -/
theorem nonempty_openRestriction_scalarExtension_iso (U V : OpenPart S) (b : Bool) :
    Nonempty ((closedPart F A U b ⋙ (openRestriction F A V).mapDerivedPlus) ⋙
        (scalarExtension (Weil.openSubstack V) F A O).mapDerivedPlus ≅
      (scalarExtension S F A O).mapDerivedPlus ⋙ closedPart F O U b ⋙
        (openRestriction F O V).mapDerivedPlus) := by
  obtain ⟨e⟩ := nonempty_closedPart_scalarExtension_iso F A O U b
  have i : openRestriction F A V ⋙ scalarExtension (Weil.openSubstack V) F A O ≅
    scalarExtension S F A O ⋙ openRestriction F O V := Iso.refl _
  exact ⟨compSquare e (derivedSquare i)⟩

end Scalars

/-- Functors that commute with shifts. -/
theorem nonempty_shift_iso {C D E : Type*} [Category* C] [Category* D] [Category* E] [HasShift C ℤ]
    [HasShift D ℤ] [HasShift E ℤ] (A B : C ⥤ D) (G : D ⥤ E) [A.CommShift ℤ] [B.CommShift ℤ]
    [G.CommShift ℤ] {X Y : C} {a b c : ℤ} (h : a + b = c)
    (e : G.obj (A.obj X) ≅ G.obj ((B.obj Y)⟦a⟧)) :
    Nonempty ((A ⋙ G).obj (X⟦b⟧) ≅ G.obj (B.obj (Y⟦c⟧))) :=
  ⟨((A ⋙ G).commShiftIso b).app X ≪≫ (shiftFunctor E b).mapIso (e ≪≫ (G.commShiftIso a).app _) ≪≫
    (shiftFunctorAdd' E a b c h).symm.app _ ≪≫ ((B ⋙ G).commShiftIso c).symm.app Y⟩

variable [NeZero (ℓ : k)] {N : ℕ} {W : Web N}

section Purity

variable [Algebra.IsAlgebraic k F] [IsAlgClosed F] [Finite W.Vertex] [Finite W.Edge]
  {U V : OpenPart (W.stack k)}

variable (F ℓ) in
/-- On an open part of every closed substack, the sections of the constant sheaves with support in
it are the restrictions of constant sheaves. -/
theorem exists_localSupport_constantTwist_iso (h : ¬ V.1 ≤ U.1) :
    ∃ (V' : OpenPart (W.stack k)) (r : ℕ), V'.1 ≤ V.1 ∧ ¬ V'.1 ≤ U.1 ∧
      (∀ d, Adic.IsIrreducibleComplement U → Adic.IsComplementDim U d →
        d + r ≤ Nat.card (blockSubgroup.Place W.vertex)) ∧ ∀ b c : ℤ, c + r = b →
      Nonempty ((localSupport F ℓ U V').obj (constantTwist F ℓ _ b) ≅
        (openRestriction F ℤ_[ℓ] V').mapDerivedPlus.obj
          ((closedPart F ℤ_[ℓ] U false).obj (constantTwist F ℓ _ c))) := by
  let q : ℤ_[ℓ]ˣ := (isUnit_natCard k ℓ).unit
  obtain ⟨V', r, h₁, h₂, h₃, H⟩ := exists_openRestriction_closedPart_iso h F (ℓ := ℓ) (q := q) rfl
  refine ⟨V', r, h₁, h₂, h₃, fun b c hb ↦ ?_⟩
  obtain ⟨e⟩ := H (q ^ (-b))
  have hq : q ^ r * q ^ (-b) = q ^ (-c) := by
    rw [← zpow_natCast, ← zpow_add, ← hb, neg_add_rev, add_neg_cancel_left]
  have hO (b : ℤ) : locallyConstantSheaf F (adicQuotients ℓ ℤ_[ℓ]) (scalarAut _ (q ^ (-b))) ∅ =
    constantSheaf (S := W.stack k) F ℓ ∅ b := rfl
  rw [hq, hO, hO] at e
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F ℤ_[ℓ] U true
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F ℤ_[ℓ] U false
  exact nonempty_shift_iso (closedPart F ℤ_[ℓ] U true) (closedPart F ℤ_[ℓ] U false)
    (openRestriction F ℤ_[ℓ] V').mapDerivedPlus (by lia) e

end Purity

section Entries

variable {V : Web N} {E E' : V.Vertex → Set (Fin N × Fin N)} {k : Type} [CommRing k]

/-- The zeros of no entries are the whole stack. -/
theorem notMem_nonzeroPart (h : ∀ a, E a = ∅) (hE : V.IsBlockUnion E) {L : Type} [CommRing L]
    [Nontrivial L] [Algebra k L] (x : (V.stack k).Points L) : x ∉ (nonzeroPart hE k).1 L :=
  fun hx ↦ bot_ne_top (α := Ideal L) <| .trans (.symm <| Ideal.span_eq_bot.2 <| by
    rintro _ ⟨a, p, hp, _⟩
    exact (h a ▸ hp).elim) hx

theorem nonzeroPart_eq (h : E = E') (hE : V.IsBlockUnion E) (hE' : V.IsBlockUnion E') :
    nonzeroPart hE k = nonzeroPart hE' k := by
  subst h
  rfl

end Entries

section Levels

variable {W : Web N} {ι : Type} {m : ι → ℕ} {κ : ∀ t, W.Corner (m t)}
  (hκ : Function.Injective fun t ↦ W.right (κ t).vertex) (A : ι → ℕ) {k : Type} [CommRing k]

/-- If all letters have the sign `-1`, then the open part of this sign is the one where the first
columns of the square blocks do not vanish. -/
theorem levelOpen_neg_one :
    levelOpen k hκ (-1) A (-1) = nonzeroPart (isBlockUnion_kernelEntries A hκ) k := by
  have h : (kernelEntries κ ({t | (-1 : ι → ℤˣ) t = -1}.indicator A) : W.Vertex → _) =
      kernelEntries κ A := by
    rw [show {t | (-1 : ι → ℤˣ) t = -1} = Set.univ by simp, Set.indicator_univ]
  exact nonzeroPart_eq (V := kernelWeb κ A) h (isBlockUnion_kernelEntries_of_eq_or A hκ
    fun t ↦ Set.indicator_eq_zero_or_self {t | (-1 : ι → ℤˣ) t = -1} A t) _

/-- If all letters have the sign `-1`, then the open part of the other sign has no points. -/
theorem notMem_levelOpen_neg_one {L : Type} [CommRing L] [Nontrivial L] [Algebra k L]
    (x : ((kernelWeb κ A).stack k).Points L) : x ∉ (levelOpen k hκ (-1) A 1).1 L := by
  have h (a : W.Vertex) : kernelEntries κ ({t | (-1 : ι → ℤˣ) t = 1}.indicator A) a = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨t, _, _, j, hj, _⟩ ↦ by simp at hj
  exact notMem_nonzeroPart (V := kernelWeb κ A) h (isBlockUnion_kernelEntries_of_eq_or A hκ
    fun t ↦ Set.indicator_eq_zero_or_self {t | (-1 : ι → ℤˣ) t = 1} A t) x

end Levels

section Pieces

variable {ι : Type} {m : ι → ℕ} {κ : ∀ t, W.Corner (m t)}
  (hκ : Function.Injective fun t ↦ W.right (κ t).vertex) [Algebra.IsAlgebraic k F]

omit [NeZero (ℓ : k)] in
/-- If all letters have the sign `-1`, then the sections are those with support where the first
columns of the square blocks vanish. -/
theorem nonempty_sections_neg_one_iso (A : ι → ℕ) :
    Nonempty ((kernelOver k hκ (-1) A).sections F ℓ ≅
      closedPart F ℤ_[ℓ] (nonzeroPart (isBlockUnion_kernelEntries A hκ) k) true) := by
  obtain ⟨e⟩ := nonempty_closedPart_iso_id F ℤ_[ℓ] (U := levelOpen k hκ (-1) A 1)
    (fun _ _ _ ↦ notMem_levelOpen_neg_one hκ A) false
  rw [← levelOpen_neg_one hκ]
  exact ⟨isoWhiskerRight e _ ≪≫ leftUnitor _⟩

variable [IsAlgClosed F] [Fintype ι] [Finite W.Vertex] [Finite W.Edge] {A : ι → ℕ}

/-- The pieces of the weight filtration are direct images of sections with support. -/
theorem exists_levelImage_iso (σ : ι → ℤˣ) (hA : ∀ t, A t ≤ m t) :
    ∃ b : ℤ, Nonempty (levelImage k F ℓ hκ σ A ≅ levelSupport F ℓ hκ A b) := by
  obtain ⟨e₁⟩ := nonempty_sections_constantTwist_iso (k := k) (F := F) (ℓ := ℓ) hκ (σ := σ) hA
    (isBlockUnion_kernelEntries A hκ) (fun _ ↦ rfl) rfl rfl (sub_add_cancel (levelTwist m σ A) _)
  obtain ⟨e₂⟩ := nonempty_sections_constantTwist_iso (k := k) (F := F) (ℓ := ℓ) hκ (σ := -1) hA
    (isBlockUnion_kernelEntries A hκ) (fun _ ↦ rfl) rfl rfl rfl
  obtain ⟨e₃⟩ := nonempty_sections_neg_one_iso (F := F) (ℓ := ℓ) (k := k) hκ A
  exact ⟨_, ⟨(inverseImage (F := F) (W.isSmooth_fromRefined (kernelColumns κ A) k)
    ℤ_[ℓ]).rightAdjoint.rightDerivedFunctorPlus.mapIso (e₁ ≪≫ e₂.symm ≪≫ e₃.app _)⟩⟩

end Pieces

variable [IsAlgClosure k F] (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))
  [FiniteDimensional ℚ_[ℓ] E]

variable (S F) in
/-- The twists of the constant sheaf are pure. -/
theorem pureComplex_constantTwist (b : ℤ) : pureComplex S F E 0
    ((scalarExtension S F ℤ_[ℓ] (IntegerRing E)).mapDerivedPlus.obj (constantTwist F ℓ S b)) := by
  obtain ⟨β⟩ := nonempty_adicQuotients_iso ℓ ℤ_[ℓ] (IntegerRing E)
  let i : constantSheaf (S := S) F ℓ ∅ b ≅ locallyConstantSheaf F (adicQuotients ℓ ℤ_[ℓ])
    (scalarAut _ ((isUnit_natCard k ℓ).unit ^ (-b))) ∅ := Iso.refl _
  let e := shiftIso (A := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
    (scalarExtension S F ℤ_[ℓ] (IntegerRing E)) (2 * b)
      ((scalarExtension S F ℤ_[ℓ] (IntegerRing E)).mapIso i ≪≫
        scalarExtensionLocallyConstantIso β ∅ ((isUnit_natCard k ℓ).unit ^ (-b)))
  have h := pureComplex_constant (S := S) (F := F) (E := E) (v := 0) (d := 2 * b)
    (u := Units.map (algebraMap ℤ_[ℓ] (IntegerRing E)).toMonoidHom
      ((isUnit_natCard k ℓ).unit ^ (-b))) (by
        have hq : algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E)))
            (algebraMap ℤ_[ℓ] (IntegerRing E) (Nat.card k)) = Nat.card k := by simp
        rw [map_zpow, algebraMap_units_zpow]
        exact hq ▸ (isWeilNumber_zpow_iff _).2 (by ring))
  exact ⟨ObjectProperty.prop_of_iso _ e.symm h.1, fun j ↦ (h.2 j).of_iso
    (((toSystem S F _).mapDerivedPlus ⋙ Plus.homologyFunctor _ j).mapIso e)⟩

/-- The sections of the pieces with support in closed substacks are pure. -/
theorem hasPureSupports_levelImage [Finite W.Vertex] [Finite W.Edge] {ι : Type} [Fintype ι]
    {m : ι → ℕ} {κ : ∀ t, W.Corner (m t)} (hκ : Function.Injective fun t ↦ W.right (κ t).vertex)
    (hs : ∀ t i j, W.edge (W.right (κ t).vertex) ((κ t).col i) =
      W.edge (W.right (κ t).vertex) ((κ t).col j)) (σ : ι → ℤˣ) {A : ι → ℕ} (hA : ∀ t, A t ≤ m t) :
    HasPureSupports 0 ((scalarExtension (W.stack k) F ℤ_[ℓ] (IntegerRing E)).mapDerivedPlus.obj
      (levelImage k F ℓ hκ σ A)) := fun U hU ↦ by
  have := IsAlgClosure.isAlgClosed (K := F) k
  obtain ⟨V₀, r, hV₀, hr⟩ := exists_rank_eq (fun t ↦ (κ t).map k) hU
  obtain ⟨V, s, hV, hVU, -, H⟩ := exists_localSupport_constantTwist_iso F ℓ hV₀
  obtain ⟨b, ⟨i⟩⟩ := exists_levelImage_iso (F := F) (ℓ := ℓ) (k := k) hκ σ hA
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F (IntegerRing E) U false
  obtain ⟨i₁⟩ := nonempty_openRestriction_scalarExtension_iso F ℤ_[ℓ] (IntegerRing E) U V true
  obtain ⟨i₂⟩ := nonempty_openRestriction_scalarExtension_iso F ℤ_[ℓ] (IntegerRing E) U V false
  let T := (scalarExtension (Weil.openSubstack V) F ℤ_[ℓ] (IntegerRing E)).mapDerivedPlus
  let C := closedPart F (IntegerRing E) U false ⋙ (openRestriction F _ V).mapDerivedPlus
  let P := summandProperty T C (pureComplex (W.stack k) F E 0)
  have : P.IsClosedUnderFiniteProducts :=
    isClosedUnderFiniteProducts_summandProperty T C _ pureComplex_biproduct
  obtain ⟨X, hX, ⟨f⟩⟩ := prop_levelSupport_of_constantTwist hκ hA hs
    (fun L _ _ x hx ↦ hr L x (hV _ _ _ hx)) P (fun b ↦ by
      obtain ⟨e⟩ := H b (b - s) (sub_add_cancel b _)
      exact ⟨_, pureComplex_constantTwist _ F E (b - s), ⟨.ofIso (T.mapIso e ≪≫ i₂.app _)⟩⟩) b
  exact ⟨V, hVU, X, hX, ⟨(Retract.ofIso (i₁.symm.app _ ≪≫
    T.mapIso ((localSupport F ℓ U V).mapIso i))).trans f⟩⟩

/-- **The sections of the pieces of the weight filtration with support in closed substacks** are
pure. -/
theorem hasPureSupports_wordPiece [Module.Projective ℤ_[ℓ] (IntegerRing E)]
    [HasFrobeniusForm ℤ_[ℓ] (IntegerRing E)] {n : ℕ} {μ : Fin n → ℕ}
    {w : List (Fin (n - 1) × Bool)} (I : Levels μ w) :
    HasPureSupports 0 (wordPiece k F ℓ (IntegerRing E) I) :=
  hasPureSupports_levelImage E (injective_letterCorner μ w) (letterCorner_edge_col μ w) _
    fun t ↦ (I t).is_le.trans (min_le_right _ _)

end FurtherNotions.WebsterWilliamson
