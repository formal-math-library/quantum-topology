import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ChernMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.SupportLifts
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.TwistedSections
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.DescentMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.Purity
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Thom.Endomorphisms
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Thom.GerbeGroup
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Thom.ThomMultiples

/-!
# Purity for the zero section of a sum of line bundles

The Thom class of the zero section of a sum of line bundles is a map from the constant sheaf on the
zero section to a constant sheaf. It is an isomorphism on the sections with support in the zero
section: there is some isomorphism, and it is a multiple of the Thom class.

## Main results

* `FurtherNotions.WebsterWilliamson.isIso_closedPart_map_twistExt`
-/

open CategoryTheory DerivedCategory Limits Abelian WebsterWilliamson QuotientStack
open StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open lineSum

section Generic

variable {A : Type*} [Category* A] [Abelian A] [HasExt.{w} A] [HasDerivedCategory A]
  {Γ : Plus A ⥤ Plus A} (τ : Γ ⟶ 𝟭 (Plus A)) {O P : ℤ → A} {b b' : ℤ} {n : ℕ}

/-- An isomorphism of a shifted member of a family with the value of `Γ` at a member of another
family gives an extension that `Γ` inverts. -/
theorem exists_isIso_map_twistExt [Γ.CommShift ℤ] (h₁ : ∀ X, IsIso (τ.app (Γ.obj X)))
    (h₂ : ∀ X, IsIso (Γ.map (τ.app X))) {G : A ⥤ Plus A} (hG : G = Plus.singleFunctor A 0) {d : ℤ}
    (e : Γ.obj (G.obj (O b')) ≅ (G.obj (P b))⟦d⟧) (h : 2 * b + (2 * n : ℕ) = 2 * b')
    (hd : d + 2 * n = 0) : ∃ y : Ext (P b) (O b') (2 * n),
      IsIso (τ.app (twist P b)) ∧ IsIso (Γ.map (twistExt y h)) := by
  subst hG
  let w : twist P b ≅ Γ.obj (twist O b') :=
    (shiftFunctorAdd' _ d (2 * b') (2 * b) (by push_cast at h; lia)).app _ ≪≫
      (shiftFunctor _ (2 * b')).mapIso e.symm ≪≫ (Γ.commShiftIso (2 * b')).symm.app _
  obtain ⟨y, hy⟩ := (bijective_extShift h).2 (w.hom ≫ τ.app (twist O b'))
  refine ⟨y, (NatTrans.isIso_app_iff_of_iso _ w).2 (h₁ _), ?_⟩
  have h₃ : Γ.map (twistExt y h) = Γ.map w.hom ≫ Γ.map (τ.app (twist O b')) :=
    (congrArg Γ.map hy).trans (Γ.map_comp _ _)
  have := h₂ (twist O b')
  rw [h₃]
  infer_instance

/-- If `Γ` inverts a multiple of an extension, then it inverts the extension. -/
theorem isIso_map_twistExt (hP : ∀ f g : P b ⟶ P b, f ≫ g = g ≫ f)
    (h : 2 * b + (2 * n : ℕ) = 2 * b') {x y : Ext (P b) (O b') (2 * n)}
    (hτ : IsIso (τ.app (twist P b))) (hy : IsIso (Γ.map (twistExt y h))) (v : P b ⟶ P b)
    (hv : (Ext.mk₀ v).comp x (zero_add _) = y) : IsIso (Γ.map (twistExt x h)) := by
  subst hv
  have h₁ : twistHom v ≫ twistExt x h = twistExt ((Ext.mk₀ v).comp x (zero_add _)) h := by
    rw [← twistExt_mk₀ v (add_zero _)]
    exact twistExt_comp _ _ _ _ _
  rw [← h₁] at hy
  refine isIso_map_of_isIso_map_comp τ (fun f g ↦ ?_) (twistHom v) (twistExt x h)
  obtain ⟨f, rfl⟩ := (bijective_shift_single _ _ (2 * b)).2 f
  obtain ⟨g, rfl⟩ := (bijective_shift_single _ _ (2 * b)).2 g
  have h₃ := congrArg (Plus.singleFunctor _ 0 ⋙ shiftFunctor _ (2 * b)).map (hP f g)
  rwa [Functor.map_comp, Functor.map_comp] at h₃

end Generic

/-- The values of inverse images of functions. -/
theorem image_value_range_pullback {k : Type} [CommRing k] {S T : QuotientStack k} (φ : Map T S)
    {ι : Type*} (c : ι → SemiInvariant S) {A : Type} [CommRing A] [Algebra k A] (x : T.Points A) :
    (fun c : SemiInvariant S ↦ c.value (φ.onPoints x)) '' Set.range c =
      (fun c : SemiInvariant T ↦ c.value x) '' Set.range fun i ↦ (c i).pullback φ := by
  rw [← Set.range_comp, ← Set.range_comp]
  rfl

/-- The inverse images of functions describe the inverse image of their common zeros. -/
theorem isPreimage_range_pullback {k : Type} [CommRing k] {S T : QuotientStack k} (φ : Map T S)
    {ι : Type*} (c : ι → SemiInvariant S) :
    φ.IsPreimage (Set.range c) (∅ ∪ Set.range fun i ↦ (c i).pullback φ) :=
  fun A _ _ x I ↦ by
    rw [Set.empty_union, Set.forall_mem_range, Set.forall_mem_range]
    rfl

variable {k : Type} [Field k] {S : QuotientStack k} {n : ℕ} (χ : Fin n → Character S)

/-- The coordinates of a sum of line bundles have free values, if the points of the base lift along
ideals of square zero. -/
theorem haveFreeValues_coordinate
    (hS : ∀ (A : Type) [CommRing A] [Algebra k A] (I : Ideal A), I ^ 2 = ⊥ →
      Function.Surjective (mapPoint (S := S) (Ideal.Quotient.mkₐ k I)))
    (V : OpenPart (lineSum χ).spaceStack) :
    HaveFreeValues V ∅ fun i ↦ (coordinate χ i).pullback (lineSum χ).fromSpace := by
  intro A _ _ I hI x _ _ v hv
  obtain ⟨y, hy⟩ := hS A I hI (x : (lineSum χ).Points (A ⧸ I)).1
  exact ⟨(point χ y v : (lineSum χ).Points A), Prod.ext hy (funext hv), fun _ h ↦ h.elim,
    fun _ ↦ rfl⟩

variable [Fintype k] {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] [IsAlgClosed F]
  {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (hE : (lineSum χ).fromSpace.IsConnectedCover F)
  (hS : ∀ (A : Type) [CommRing A] [Algebra k A] (I : Ideal A), I ^ 2 = ⊥ →
      Function.Surjective (mapPoint (S := S) (Ideal.Quotient.mkₐ k I)))
  {V : OpenPart (lineSum χ)} (hV : ∀ (A : Type) [CommRing A] [Algebra k A]
    (x : (lineSum χ).Points A), x ∈ V.1 A ↔
      Ideal.span ((fun c : SemiInvariant (lineSum χ) ↦ c.value x) '' Set.range (coordinate χ)) = ⊤)

include hE hS hV

/-- The constant sheaf on the zero section has its support there, and some class on the zero section
is an isomorphism on the sections with this support. -/
theorem exists_isIso_closedPart_map {b b' : ℤ} (h : b + n = b')
    (h' : 2 * b + (2 * n : ℕ) = 2 * b') :
    ∃ y : Ext (C := Sheaf (etaleTopology (lineSum χ) F) (ModuleCat.{0} ℤ_[ℓ]))
      (Charts.constantSheaf F ℓ (Set.range (coordinate χ)) b) (Charts.constantSheaf F ℓ ∅ b')
      (2 * n),
      IsIso ((fromSupport F ℤ_[ℓ] V).app
        (twist (A := Sheaf (etaleTopology (lineSum χ) F) (ModuleCat.{0} ℤ_[ℓ]))
          (Charts.constantSheaf F ℓ (Set.range (coordinate χ))) b)) ∧
        IsIso ((Charts.closedPart F ℤ_[ℓ] V true).map
          (twistExt (A := Sheaf (etaleTopology (lineSum χ) F) (ModuleCat.{0} ℤ_[ℓ]))
            (O := Charts.constantSheaf F ℓ (Set.range (coordinate χ)))
            (O' := Charts.constantSheaf F ℓ ∅) y h')) := by
  let q : ℤ_[ℓ]ˣ := (isUnit_natCard k ℓ).unit
  let c (i : Fin n) := (coordinate χ i).pullback (lineSum χ).fromSpace
  have h₁ : (lineSum χ).fromSpace.IsComplement V (Set.range c) := by
    exact fun A _ _ x ↦ (hV A _).trans (.of_eq (congrArg (Ideal.span · = ⊤)
      (image_value_range_pullback (lineSum χ).fromSpace (coordinate χ) x)))
  have h₂ : (lineSum χ).fromSpace.IsPreimage (Set.range (coordinate χ)) (∅ ∪ Set.range c) :=
    isPreimage_range_pullback _ _
  have h₃ : q ^ Nat.card (Fin n) * q ^ (-b') = q ^ (-b) := by
    rw [← zpow_natCast, ← zpow_add, Nat.card_fin, ← h, neg_add_rev, add_neg_cancel_left]
  obtain ⟨e⟩ := nonempty_closedPart_iso_shift (F := F) (ℓ := ℓ) (O := ℤ_[ℓ]) hE (Z := ∅) (c := c)
    (haveFreeValues_coordinate χ hS) h₁ (U := V) (by rwa [Set.empty_union]) (q := q) rfl (q ^ (-b'))
    (L := Charts.constantSheaf F ℓ ∅ b')
    (B := Charts.constantSheaf F ℓ (Set.range (coordinate χ)) b)
    (constantIso F hE.isSmooth ℓ b') (h₃ ▸ locusIso F ℓ hE.isSmooth h₂ b)
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F ℤ_[ℓ] V true
  exact exists_isIso_map_twistExt (A := Sheaf (etaleTopology (lineSum χ) F) (ModuleCat.{0} ℤ_[ℓ]))
    (fromSupport F ℤ_[ℓ] V)
    (fun X ↦ isIso_fromSupport_app ((isLocalisation_fromSupport F ℤ_[ℓ] V).2.2 X))
    (fun X ↦ isIso_closedPart_map_fromSupport le_rfl X)
    (G := Plus.singleFunctor (Charts.WeilSheaf (lineSum χ) F ℤ_[ℓ]) 0)
    (congrArg (fun s : SingleFunctors _ _ ℤ ↦ s.functor 0)
      (rfl : Plus.singleFunctors (Charts.WeilSheaf (lineSum χ) F ℤ_[ℓ]) =
        Plus.singleFunctors (Sheaf (etaleTopology (lineSum χ) F) (ModuleCat.{0} ℤ_[ℓ]))))
    (O := Charts.constantSheaf F ℓ ∅) (P := Charts.constantSheaf F ℓ (Set.range (coordinate χ)))
    e h' (by rw [Nat.card_fin]; ring)

/-- The Thom class of the zero section is an isomorphism on the sections with support there, if the
products with the Chern classes are injective. -/
theorem isIso_closedPart_map_twistExt (C : ChernClasses.{w} k F ℓ) {b b' : ℤ}
    (hχ : ∀ (i : Fin n) {a a' : ℤ} (ha : a + 1 = a') {m : ℕ}
      (y : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (Charts.constantSheaf F ℓ ∅ b)
        (Charts.constantSheaf F ℓ ∅ a) m), y.comp (C.chern (χ i) ha) rfl = 0 → y = 0)
    (h : b + n = b') {τ : Ext (C := Sheaf (etaleTopology (lineSum χ) F) (ModuleCat.{0} ℤ_[ℓ]))
      (Charts.constantSheaf F ℓ (Set.range (coordinate χ)) b) (Charts.constantSheaf F ℓ ∅ b')
      (2 * n)}
    (hτ : (Ext.mk₀ (C := Sheaf (etaleTopology (lineSum χ) F) (ModuleCat.{0} ℤ_[ℓ]))
      (constantRestriction F ℓ (Set.empty_subset _) b)).comp τ (zero_add _) =
      C.euler (fun i ↦ (χ i).pullback (projection χ)) h)
    (h' : 2 * b + (2 * n : ℕ) = 2 * b') :
    IsIso ((Charts.closedPart F ℤ_[ℓ] V true).map
      (twistExt (A := Sheaf (etaleTopology (lineSum χ) F) (ModuleCat.{0} ℤ_[ℓ]))
        (O := Charts.constantSheaf F ℓ (Set.range (coordinate χ)))
        (O' := Charts.constantSheaf F ℓ ∅) τ h')) := by
  obtain ⟨y, hK, hy⟩ := exists_isIso_closedPart_map.{w} (ℓ := ℓ) χ hE hS hV h h'
  obtain ⟨v, hv⟩ := exists_mk₀_comp_eq C hχ h hτ y
  exact isIso_map_twistExt (A := Sheaf (etaleTopology (lineSum χ) F) (ModuleCat.{0} ℤ_[ℓ]))
    (fromSupport F ℤ_[ℓ] V) comp_comm_constantSheaf h' hK hy v hv

end FurtherNotions.WebsterWilliamson
