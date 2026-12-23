import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ChernMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ClosedMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.ClosedQuotient
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.NormalCoordinates

/-!
# Classes on common zeros as maps of degree zero

Let `V` be the open part of a quotient stack where some functions have no common zero. The constant
sheaf on their common zeros is the restriction of the constant sheaf to the closed part off `V`. So
a class on the common zeros is a map from this restriction. Classes of normal coordinates are
examples.

## Main definitions

* `FurtherNotions.WebsterWilliamson.closedTwistIso`: the restriction of a constant sheaf.
* `FurtherNotions.WebsterWilliamson.locusMap`: the map of a class on the common zeros.
* `FurtherNotions.WebsterWilliamson.thomMap`: the map of the Thom class of coordinates.

## Main results

* `FurtherNotions.WebsterWilliamson.toClosed_comp_locusMap`,
  `FurtherNotions.WebsterWilliamson.toClosed_comp_thomMap`: the restrictions to the whole stack.
* `FurtherNotions.WebsterWilliamson.map_locusMap`, `FurtherNotions.WebsterWilliamson.map_thomMap`: inverse
  images.
-/

open CategoryTheory DerivedCategory Functor Limits Abelian WebsterWilliamson QuotientStack
open StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

universe w w'

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section Reflection

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] {O O' : ℤ → A} {b : ℤ}
  {C : Plus A ⥤ Plus A} (η : 𝟭 (Plus A) ⟶ C) (s : O b ⟶ O' b) (h₁ : IsIso (C.map (twistHom s)))
  (h₂ : IsIso (η.app (twist O' b)))

/-- The value of a functor `C` at the source of a map that `C` inverts, if a map from the identity
to `C` is an isomorphism at the target. -/
def reflectionIso : C.obj (twist O b) ≅ twist O' b :=
  asIso (C.map (twistHom s)) ≪≫ (asIso (η.app (twist O' b))).symm

theorem app_comp_reflectionIso_hom :
    η.app (twist O b) ≫ (reflectionIso η s h₁ h₂).hom = twistHom s := by
  simp [reflectionIso, ← η.naturality_assoc]

end Reflection

theorem map_twistExt_extMap {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasExt.{w} A] [HasExt.{w'} B] [HasDerivedCategory A] [HasDerivedCategory B] (R : Type*)
    [CommRing R] [Linear R A] [Linear R B] {U : A ⥤ B} [U.Additive] [U.Linear R]
    [PreservesFiniteLimits U] [PreservesFiniteColimits U] {O P : ℤ → A} {O' P' : ℤ → B}
    (e : ∀ b, U.obj (O b) ≅ O' b) (f : ∀ b, U.obj (P b) ≅ P' b) {b b' : ℤ} {d : ℕ}
    (x : Ext (O b) (P b') d) (h : 2 * b + d = 2 * b') :
    U.mapDerivedPlus.map (twistExt x h) ≫ (twistIso f b').hom =
      (twistIso e b).hom ≫ twistExt (extMap R U (e b) (f b') d x) h :=
  map_twistExt e (by simp [extMap_apply]) h

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {V : OpenPart S}

section Quotient

variable {R : Type} [CommRing R] {X Y : Charts.WeilSheaf S F R} {s : X ⟶ Y}
  (hs : IsOpenQuotient (Charts.openSubstack_of_hom F V) s) (d : ℤ)

include hs

/-- The quotient by the sections that vanish off an open part has the same restriction to the closed
part. -/
theorem isIso_cokernel_map :
    IsIso ((cokernel (Charts.extensionByZeroAdjunction F R V).counit).map s) := by
  let π := cokernel.π (Charts.extensionByZeroAdjunction F R V).counit
  have hX : IsOpenQuotient (Charts.openSubstack_of_hom F V) (π.app X) :=
    isOpenQuotient_cokernel_π V X
  have := hX.epi
  have hY : IsOpenQuotient (Charts.openSubstack_of_hom F V) (s ≫ π.app Y) :=
    hs.comp (isOpenQuotient_cokernel_π V Y) le_rfl le_rfl fun q hq ↦
      ⟨⊤, (etaleTopology S F).top_mem q, fun _ f _ ↦ .inl (Charts.openSubstack_of_hom F V f hq)⟩
  obtain ⟨e, he⟩ := hX.exists_iso hY
  have h : (cokernel (Charts.extensionByZeroAdjunction F R V).counit).map s = e.hom :=
    (cancel_epi (π.app X)).1 ((π.naturality s).symm.trans he.symm)
  exact h ▸ e.isIso_hom

theorem isIso_closedPart_map :
    IsIso ((Charts.closedPart F R V false).map
      ((shiftFunctor _ d).map ((Plus.singleFunctor _ 0).map s))) := by
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R V false
  have : IsIso ((Charts.closedPart F R V false).map ((Plus.singleFunctor _ 0).map s)) :=
    isIso_map_single (Charts.extensionByZeroAdjunction F R V) (Charts.restrictionAdjunction F R V)
      (isIso_cokernel_map hs)
  exact (NatIso.isIso_map_iff ((Charts.closedPart F R V false).commShiftIso d) _).2
    (inferInstanceAs (IsIso ((shiftFunctor _ d).map ((Charts.closedPart F R V false).map _))))

/-- The quotient by the sections that vanish off an open part lies on the closed part. -/
theorem isIso_toClosed_app :
    IsIso ((toClosed F R V).app (((Plus.singleFunctor _ 0).obj Y)⟦d⟧)) := by
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R V false
  obtain ⟨e⟩ := nonempty_closedPart_single_iso hs
  let i := ((Charts.closedPart F R V false).commShiftIso d).app ((Plus.singleFunctor _ 0).obj X) ≪≫
    (shiftFunctor _ d).mapIso e
  have h := (isLocalisation_extension (Charts.extensionByZeroAdjunction F R V)
    (Charts.restrictionAdjunction F R V)).isIso_right (((Plus.singleFunctor _ 0).obj X)⟦d⟧)
  exact (NatTrans.isIso_app_iff_of_iso (toClosed F R V) i).1 h

end Quotient

variable {Z : Set (SemiInvariant S)}
  (hV : ∀ p : Chart S F, p.point ∈ V.1 p.ring ↔ p.locusIdeal Z = ⊤) {ℓ : ℕ} [Fact ℓ.Prime]
  [NeZero (ℓ : k)]

include hV in
/-- The constant sheaf on the common zeros of some functions is a quotient. -/
theorem isOpenQuotient_constantRestriction (b : ℤ) :
    IsOpenQuotient (Charts.openSubstack_of_hom F V)
      (constantRestriction F ℓ (Set.empty_subset Z) b) := by
  refine isOpenQuotient_locallyConstantRestriction _ _ _ (fun q Q hq hQ ↦ ?_) fun q Q hQ ↦ ?_
  · exact Q.2.ne_top (top_le_iff.1 (((hV q).1 hq).ge.trans ((q.mem_locus_iff Z).1 hQ)))
  · obtain ⟨c, hc, hcQ⟩ : ∃ c ∈ Z, c.value q.point ∉ Q.asIdeal := by simpa [Chart.locus] using hQ
    refine ⟨q.away c, q.awayMap c, (hV _).2 (Ideal.eq_top_of_isUnit_mem _
      ((q.away c).value_mem_locusIdeal hc) (q.openSubstack_away c)), q.isEtale_awayMap c, ?_⟩
    exact (PrimeSpectrum.localization_away_comap_range (Localization.Away (c.value q.point))
      (c.value q.point)).ge hcQ

/-- The restriction of a constant sheaf to the common zeros of some functions. -/
def closedTwistIso (b : ℤ) : (Charts.closedPart F ℤ_[ℓ] V false).obj (constantTwist F ℓ S b) ≅
    twist (Charts.constantSheaf F ℓ Z) b :=
  reflectionIso (toClosed F ℤ_[ℓ] V) (constantRestriction F ℓ (Set.empty_subset Z) b)
    (isIso_closedPart_map (isOpenQuotient_constantRestriction hV b) (2 * b))
    (isIso_toClosed_app (isOpenQuotient_constantRestriction hV b) (2 * b))

theorem toClosed_comp_closedTwistIso (b : ℤ) :
    (toClosed F ℤ_[ℓ] V).app (constantTwist F ℓ S b) ≫ (closedTwistIso hV b).hom =
      twistHom (constantRestriction F ℓ (Set.empty_subset Z) b) :=
  app_comp_reflectionIso_hom ..

section InverseImage

variable {T : QuotientStack k} {φ : Map T S} (hφ : φ.IsSmooth) {V' : OpenPart T}
  {Z' : Set (SemiInvariant T)} (hV' : ∀ p : Chart T F, p.point ∈ V'.1 p.ring ↔ p.locusIdeal Z' = ⊤)
  (hZ : φ.IsPreimage Z Z') (hφV : ∀ (A : Type) [CommRing A] [Algebra k A] (x : T.Points A),
    φ.onPoints x ∈ V.1 A → x ∈ V'.1 A)

/-- The inverse image of the projection from a constant sheaf to its restriction. -/
theorem map_constantRestriction (b : ℤ) :
    (inverseImage hφ ℤ_[ℓ]).map (constantRestriction F ℓ (Set.empty_subset Z) b) ≫
        (locusIso F ℓ @hφ hZ b).hom =
      (constantIso F @hφ ℓ b).hom ≫ constantRestriction F ℓ (Set.empty_subset Z') b :=
  rfl

/-- The inverse image of the restriction of a constant sheaf to common zeros. -/
theorem map_closedTwistIso (b : ℤ) :
    (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map (closedTwistIso hV b).hom ≫
        (twistIso (locusIso F ℓ @hφ hZ) b).hom =
      mapClosed hφ hφV (twistIso (constantIso F @hφ ℓ) b).hom ≫ (closedTwistIso hV' b).hom := by
  refine (Iso.comp_inv_eq _).1 (eq_mapClosed hφ hφV ?_)
  have h₁ := toClosed_comp_closedTwistIso (F := F) (ℓ := ℓ) hV b
  have h₂ := toClosed_comp_closedTwistIso (F := F) (ℓ := ℓ) hV' b
  have h₃ := map_twistHom (constantIso F @hφ ℓ) (f := locusIso F ℓ @hφ hZ)
    (map_constantRestriction hφ hZ b)
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) ((Functor.map_comp _ _ _).symm.trans
      (congrArg (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map h₁))).trans h₃)))).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Iso.comp_inv_eq _).2 h₂.symm))

end InverseImage

variable [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]

section Classes

variable {b b' : ℤ} {d : ℕ} (x : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
  (Charts.constantSheaf F ℓ Z b) (Charts.constantSheaf F ℓ ∅ b') d) (h : 2 * b + d = 2 * b')

/-- A class on the common zeros of some functions, as a map of degree zero. -/
def locusMap :
    (Charts.closedPart F ℤ_[ℓ] V false).obj (constantTwist F ℓ S b) ⟶ constantTwist F ℓ S b' :=
  (closedTwistIso hV b).hom ≫ twistExt (A := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) x h

/-- The restriction of a class to the whole stack. -/
theorem toClosed_comp_locusMap :
    (toClosed F ℤ_[ℓ] V).app (constantTwist F ℓ S b) ≫ locusMap hV x h =
      twistExt (A := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
        ((Ext.mk₀ (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
          (constantRestriction F ℓ (Set.empty_subset Z) b)).comp x (zero_add d)) h :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((toClosed_comp_closedTwistIso hV b).trans
    (twistExt_mk₀ (A := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) _
      (add_zero _)).symm)).trans
        (twistExt_comp (A := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) _ _ _ _ _))

variable {T : QuotientStack k} {φ : Map T S} (hφ : φ.IsSmooth) {V' : OpenPart T}
  {Z' : Set (SemiInvariant T)} (hV' : ∀ p : Chart T F, p.point ∈ V'.1 p.ring ↔ p.locusIdeal Z' = ⊤)
  (hZ : φ.IsPreimage Z Z') (hφV : ∀ (A : Type) [CommRing A] [Algebra k A] (x : T.Points A),
    φ.onPoints x ∈ V.1 A → x ∈ V'.1 A)

/-- The inverse image of a class. -/
theorem map_locusMap :
    (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map (locusMap hV x h) ≫
        (twistIso (constantIso F @hφ ℓ) b').hom =
      mapClosed hφ hφV (twistIso (constantIso F @hφ ℓ) b).hom ≫
        locusMap hV' (locusTwistMap @hφ hZ (.empty φ) b b' d x) h := by
  have h₁ := map_twistExt_extMap (A := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
    (B := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) ℤ_[ℓ] (U := inverseImage hφ ℤ_[ℓ])
    (locusIso F ℓ @hφ hZ) (locusIso F ℓ @hφ (.empty φ)) x h
  have h₂ := map_closedTwistIso hV hφ hV' hZ hφV (F := F) (ℓ := ℓ) b
  exact (congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) h₁).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h₂).trans (Category.assoc _ _ _)))))

end Classes

section Thom

variable [IsAlgClosed F] (c : ChernClasses.{w} k F ℓ) {U : OpenPart S} {m : ℕ}
  (D : U.Coordinates m) (hD : ∀ p : Chart S F, p.point ∈ V.1 p.ring ↔ p.locusIdeal D.zeros = ⊤)
  {b b' : ℤ} (h : b + m = b')

/-- The Thom class of coordinates, as a map of degree zero from the restriction to their zeros. -/
def thomMap : (Charts.closedPart F ℤ_[ℓ] V false).obj (constantTwist F ℓ S b) ⟶
    constantTwist F ℓ S b' :=
  locusMap hD (c.zerosClass D h) (by push_cast; lia)

/-- The restriction of the Thom class to the whole stack is the Euler class. -/
theorem toClosed_comp_thomMap :
    (toClosed F ℤ_[ℓ] V).app (constantTwist F ℓ S b) ≫ thomMap c D hD h =
      twistExt (A := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
        (c.euler (D.inflate ∘ D.weight) h) (by push_cast; lia) :=
  (toClosed_comp_locusMap _ _ _).trans (congrArg
    (twistExt (A := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) · _) (c.comp_zerosClass D h))

variable {S' : QuotientStack k} {U' : OpenPart S'} (D' : U'.Coordinates m) {φ : Map S' S}
  (hφ : φ.IsSmooth) {β : Map D'.base D.base} (hβ : β.IsSmooth)
  (hw : ∀ i, (D.weight i).pullback β = D'.weight i)
  (hφD : (lineSum.map β hw).comp D'.map = D.map.comp φ) {V' : OpenPart S'}
  (hD' : ∀ p : Chart S' F, p.point ∈ V'.1 p.ring ↔ p.locusIdeal D'.zeros = ⊤)
  (hφV : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S'.Points A),
    φ.onPoints x ∈ V.1 A → x ∈ V'.1 A)

include hβ hφD in
/-- The inverse image of the Thom class. -/
theorem map_thomMap :
    (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map (thomMap c D hD h) ≫
        (twistIso (constantIso F @hφ ℓ) b').hom =
      mapClosed hφ hφV (twistIso (constantIso F @hφ ℓ) b).hom ≫ thomMap c D' hD' h := by
  refine (map_locusMap hD _ _ hφ hD' (ChernClasses.isPreimage_zeros D D' hw hφD) hφV).trans ?_
  rw [c.locusTwistMap_zerosClass D D' hφ hβ hw hφD]
  rfl

end Thom

end FurtherNotions.WebsterWilliamson
