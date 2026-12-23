import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.FlagPairs
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.PulledShifts
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.PulledSystems
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.RestrictedActions

/-!
# Products of differences after a restriction to a chart

Let all strands of a web be decomposed into lines. The product of the differences of the Chern
classes of the lines and other maps, for all pairs of lines in the same strand, determines the maps
from a torsion complex to the constant sheaf. This remains true if the complex is restricted to a
chart, extended by zero, and for maps to all shifts of the constant sheaf.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_chain_comp_eq_zero`: functors that are compatible with the
  products with Chern classes.
* `FurtherNotions.WebsterWilliamson.eq_zero_of_restriction_comp`: the maps from a restriction.
-/

open CategoryTheory DerivedCategory Limits Opposite WebsterWilliamson QuotientStack Web
open StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open Charts

section Functors

variable {C D : Type*} [Category* C] [Category* D] (H : C ⥤ D)

/-- A functor respects commuting maps. -/
theorem map_comp_eq_map_comp {X Y Y' Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z}
    (h : f ≫ g = f' ≫ g') : H.map f ≫ H.map g = H.map f' ≫ H.map g' := by
  rw [← H.map_comp, h, H.map_comp]

/-- A faithful functor detects zero. -/
theorem eq_zero_of_map_comp [HasZeroMorphisms C] [HasZeroMorphisms D] [H.Faithful]
    [H.PreservesZeroMorphisms] {X Y : C} {x : X ⟶ Y} {Z : D} (κ : H.obj Y ≅ Z)
    (h : H.map x ≫ κ.hom = 0) : x = 0 :=
  H.map_injective (((cancel_mono κ.hom).1 (h.trans zero_comp.symm)).trans (H.map_zero _ _).symm)

end Functors

section Chains

variable {C D : Type*} [Category* C] [Category* D] {A : ℕ → C} {B : ℕ → D} {H : C ⥤ D}
  {w : ∀ n, H.obj (A n) ⟶ B n}

/-- A functor with compatible maps respects composites. -/
theorem map_chain_comp {m : ℕ} {g : Fin m → ∀ n, A n ⟶ A (n + 1)}
    {g' : Fin m → ∀ n, B n ⟶ B (n + 1)} (h : ∀ i n, H.map (g i n) ≫ w (n + 1) = w n ≫ g' i n) :
    H.map (chain g) ≫ w m = w 0 ≫ chain g' := by
  induction m with
  | zero => simp [chain]
  | succ m ih =>
    rw [chain, chain, H.map_comp, Category.assoc, h, ← Category.assoc,
      ih (g := g ∘ Fin.castSucc) (g' := g' ∘ Fin.castSucc) fun i n ↦ h i.castSucc n, Category.assoc]

end Chains

section Transport

variable {C D : Type*} [Category* C] [Category* D] {U : C ⥤ D} {E : C ⥤ C} {E' : D ⥤ D}
  {θ : ∀ K, E'.obj (U.obj K) ⟶ U.obj (E.obj K)} [∀ K, IsIso (θ K)]
  (hθ : ∀ {K L : C} (f : K ⟶ L), E'.map (U.map f) ≫ θ L = θ K ≫ U.map (E.map f)) {K : ℕ → C}
  {ι : Type*} {a : ι → ∀ n, U.obj (K n) ⟶ U.obj (K (n + 1))}
  {a' : ι → ∀ n, U.obj (E.obj (K n)) ⟶ U.obj (E.obj (K (n + 1)))}
  (ha : ∀ s n, E'.map (a s n) ≫ θ (K (n + 1)) = θ (K n) ≫ a' s n) {e : ι → ∀ n, K n ⟶ K (n + 1)}

include hθ ha

omit [∀ K, IsIso (θ K)] ha in
/-- A composite that is zero, after a functor. -/
theorem map_comp_map_eq_zero [HasZeroMorphisms D] [E'.PreservesZeroMorphisms] {M : D} {K L : C}
    {c : M ⟶ U.obj K} {x : K ⟶ L} (h : c ≫ U.map x = 0) {L' : C} (y : E.obj L ⟶ L') :
    E'.map c ≫ θ K ≫ U.map (E.map x ≫ y) = 0 := by
  rw [U.map_comp, ← reassoc_of% hθ, ← Functor.map_comp_assoc, h, Functor.map_zero, zero_comp]

/-- Maps that commute, after a functor. -/
theorem comp_map_eq_of_map (h : ∀ s t n, a s n ≫ U.map (e t (n + 1)) = U.map (e t n) ≫ a s (n + 1))
    (s t : ι) (n : ℕ) :
    a' s n ≫ U.map (E.map (e t (n + 1))) = U.map (E.map (e t n)) ≫ a' s (n + 1) := by
  refine (cancel_epi (θ (K n))).1 ?_
  rw [← reassoc_of% ha, ← hθ, ← reassoc_of% hθ, ← ha, ← E'.map_comp_assoc, ← E'.map_comp_assoc, h]

/-- A composite of differences that is zero, after a functor. -/
theorem chain_comp_map_eq_zero [Preadditive D] [E'.Additive] {m : ℕ} {p : Fin m → ι × ι} {M : D}
    {v : U.obj (K 0) ⟶ M} {u : M ⟶ U.obj (K m)}
    (h : v ≫ u = chain fun i n ↦ a (p i).1 n - U.map (e (p i).2 n)) {L : C} {x : E.obj (K m) ⟶ L}
    (hx : E'.map u ≫ θ (K m) ≫ U.map x = 0) :
    chain (fun i n ↦ a' (p i).1 n - U.map (E.map (e (p i).2 n))) ≫ U.map x = 0 := by
  refine (cancel_epi (θ (K 0))).1 ?_
  have h₁ := map_chain_comp (H := E') (A := fun n ↦ U.obj (K n)) (w := fun n ↦ θ (K n))
    (g := fun i n ↦ a (p i).1 n - U.map (e (p i).2 n))
    (g' := fun i n ↦ a' (p i).1 n - U.map (E.map (e (p i).2 n))) fun i n ↦ by
      rw [E'.map_sub, Preadditive.sub_comp, ha, hθ, Preadditive.comp_sub]
  rw [← reassoc_of% h₁, ← h, E'.map_comp, Category.assoc, hx, comp_zero, comp_zero]

end Transport

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  (J : UnitsResolution.{0, 0} k)

/-- Products of differences of products with Chern classes and other maps, after a functor that is
compatible with the products. -/
theorem exists_chain_comp_eq_zero {S T : QuotientStack k} {φ : Map T S} (hφ : φ.IsSmooth)
    {E : Plus (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) ⥤
      Plus (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))}
    {E' : Plus (Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) ⥤
      Plus (Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ]))} [E'.Additive]
    (θ : ∀ L, E'.obj ((inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.obj L) ⟶
      (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.obj (E.obj L)) [∀ L, IsIso (θ L)]
    (hθ : ∀ {K L} (f : K ⟶ L), E'.map ((inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map f) ≫ θ L =
      θ K ≫ (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map (E.map f))
    {K : ℕ → Plus (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))}
    (hK : ∀ n, IsLevelTorsion ℓ (K n)) (hK' : ∀ n, IsLevelTorsion ℓ (E.obj (K n)))
    (τ : ∀ n, (tateShift F S ℓ).obj (K n) ≅ K (n + 1))
    (hE : ∀ n, ∃ σ : (tateShift F S ℓ).obj (E.obj (K n)) ≅ E.obj (K (n + 1)), ∀ χ : Character T,
      E'.map (pulledAction hφ J (hK n) (τ n) χ) ≫ θ (K (n + 1)) =
        θ (K n) ≫ pulledAction hφ J (hK' n) σ χ) {ι : Type*} {η : ι → Character T}
    {e : ι → ∀ n, K n ⟶ K (n + 1)}
    (ha : ∀ s t n, pulledAction hφ J (hK n) (τ n) (η s) ≫
        (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map (e t (n + 1)) =
      (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map (e t n) ≫
        pulledAction hφ J (hK (n + 1)) (τ (n + 1)) (η s)) {m : ℕ} {p : Fin m → ι × ι} {M}
    {v : (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.obj (K 0) ⟶ M}
    {u : M ⟶ (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.obj (K m)}
    (h : v ≫ u = chain fun i n ↦ pulledAction hφ J (hK n) (τ n) (η (p i).1) -
      (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map (e (p i).2 n)) {L} {x : E.obj (K m) ⟶ L}
    (hx : E'.map u ≫ θ (K m) ≫ (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map x = 0) :
    ∃ τ' : ∀ n, (tateShift F S ℓ).obj (E.obj (K n)) ≅ E.obj (K (n + 1)),
      (∀ s t n, pulledAction hφ J (hK' n) (τ' n) (η s) ≫
          (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map (E.map (e t (n + 1))) =
        (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map (E.map (e t n)) ≫
          pulledAction hφ J (hK' (n + 1)) (τ' (n + 1)) (η s)) ∧
      chain (fun i n ↦ pulledAction hφ J (hK' n) (τ' n) (η (p i).1) -
        (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map (E.map (e (p i).2 n))) ≫
          (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map x = 0 := by
  choose τ' hτ using hE
  let U := (inverseImage (F := F) hφ ℤ_[ℓ]).mapDerivedPlus
  let a (s : ι) (n : ℕ) := pulledAction hφ J (hK n) (τ n) (η s)
  let a' (s : ι) (n : ℕ) := pulledAction hφ J (hK' n) (τ' n) (η s)
  exact ⟨τ', comp_map_eq_of_map (U := U) (θ := θ) (a := a) (a' := a') hθ (fun s n ↦ hτ n (η s)) ha,
    chain_comp_map_eq_zero (U := U) (θ := θ) (a := a) (a' := a') hθ (fun s n ↦ hτ n (η s)) h hx⟩

/-- The member of index zero of a family of objects has no shift. -/
theorem nonempty_shift_iso_twist {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    {O : ℤ → A} {M : A} (hM : M = O 0) {b : ℤ} (hb : b = 0) (j : ℤ) :
    Nonempty (((Plus.singleFunctor A 0).obj M)⟦j⟧⟦-j⟧ ≅ twist O b) := by
  subst hb hM
  exact ⟨(shiftFunctorCompIsoId _ j (-j) (add_neg_cancel j)).app _ ≪≫
    ((shiftFunctorZero' _ (2 * 0) (mul_zero 2)).app _).symm⟩

variable {N : ℕ} {W : Web N} [Finite W.Vertex] [Finite W.Edge] {ρ : W.Edge → Fin N → ℕ}

/-- Let a factorisation of the product of all differences be given, for torsion complexes on the
stack of a web. Its second factor determines the maps from the restriction of the last complex to a
chart, extended by zero, to the shifts of the constant sheaf. -/
theorem eq_zero_of_restriction_comp
    (hρ : ∀ x i j, W.edge x i = W.edge x j → ρ x i = ρ x j → i = j)
    (hφ : (W.fromFlags.map k).IsSmooth)
    {K : ℕ → Plus (Sheaf (etaleTopology (W.stack k) F) (ModuleCat.{0} ℤ_[ℓ]))}
    (hK : ∀ n, IsLevelTorsion ℓ (K n)) (τ : ∀ n, (tateShift F (W.stack k) ℓ).obj (K n) ≅ K (n + 1))
    {e : W.Edge × Fin N → ∀ n, K n ⟶ K (n + 1)}
    (he : ∀ s t n, e s n ≫ e t (n + 1) = e t n ≫ e s (n + 1))
    (ha : ∀ (s t : W.Edge × Fin N) n,
      pulledAction hφ J (hK n) (τ n) (flagCharacter k W s.1 s.2) ≫
          (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map (e t (n + 1)) =
        (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map (e t n) ≫
          pulledAction hφ J (hK (n + 1)) (τ (n + 1)) (flagCharacter k W s.1 s.2)) {r : ℕ}
    (σ : Fin r ≃ LowerEntry ρ)
    {M : Plus (Sheaf (etaleTopology (W.flags.stack k) F) (ModuleCat.{0} ℤ_[ℓ]))}
    {v : (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.obj (K 0) ⟶ M}
    {u : M ⟶ (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.obj (K r)}
    (hvu : v ≫ u = chain fun i n ↦
      pulledAction hφ J (hK n) (τ n) (flagCharacter k W (σ i).1.1 (σ i).1.2.1) -
        (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map (e ((σ i).1.1, (σ i).1.2.2) n))
    (X : Chart (W.stack k) F) {j : ℤ} {x : ((derivedRestriction _ ℤ_[ℓ]).obj X).obj (K r) ⟶
      ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ ℤ_[ℓ]) 1 ∅))⟦j⟧}
    (hx : ((derivedFamily (pulledRestriction (etaleTopology (W.flags.stack k) F) ℤ_[ℓ]
        (chartMap hφ))).obj X).map u ≫ ((derivedImageIso F ℤ_[ℓ] hφ).hom.app (K r)).app X ≫
          (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map x = 0) : x = 0 := by
  have (S : QuotientStack k) : HasExt.{1} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) :=
    HasExt.standard _
  obtain ⟨c, hc⟩ := exists_chernClasses_chernAction (F := F) ℓ J
  let U := (inverseImage (F := F) hφ ℤ_[ℓ]).mapDerivedPlus
  let E := (derivedRestriction (etaleTopology (W.stack k) F) ℤ_[ℓ]).obj X
  let E' := (derivedFamily (pulledRestriction (etaleTopology (W.flags.stack k) F) ℤ_[ℓ]
    (chartMap hφ))).obj X
  let θ (L) : E'.obj (U.obj L) ⟶ U.obj (E.obj L) := ((derivedImageIso F ℤ_[ℓ] hφ).hom.app L).app X
  have hθ {K L : Plus (Sheaf (etaleTopology (W.stack k) F) (ModuleCat.{0} ℤ_[ℓ]))} (f : K ⟶ L) :
      E'.map (U.map f) ≫ θ L = θ K ≫ U.map (E.map f) :=
    congrArg (fun q ↦ q.app X) ((derivedImageIso F ℤ_[ℓ] hφ).hom.naturality f)
  have : E'.Additive := inferInstanceAs ((pulledRestriction (etaleTopology (W.flags.stack k) F)
    ℤ_[ℓ] (chartMap hφ)).obj X).mapDerivedPlus.Additive
  have : ∀ L, IsIso (θ L) := fun L ↦
    inferInstanceAs (IsIso (((derivedImageIso F ℤ_[ℓ] hφ).hom.app L).app X))
  have hK₁ (n : ℕ) : IsLevelTorsion ℓ (E.obj (K n)) :=
    have (Y : (Chart (W.stack k) F)ᵒᵖ) : Module.Flat ℤ_[ℓ]
        ((yoneda.obj X ⋙ ModuleCat.free ℤ_[ℓ]).obj Y) :=
      inferInstanceAs (Module.Flat ℤ_[ℓ] (_ →₀ ℤ_[ℓ]))
    (hK n).sheafTensor (yoneda.obj X ⋙ ModuleCat.free ℤ_[ℓ])
  have hE (n : ℕ) : ∃ σ : (tateShift F (W.stack k) ℓ).obj (E.obj (K n)) ≅ E.obj (K (n + 1)),
      ∀ χ, E'.map (pulledAction hφ J (hK n) (τ n) χ) ≫ θ (K (n + 1)) =
        θ (K n) ≫ pulledAction hφ J (hK₁ n) σ χ :=
    exists_map_pulledAction @hφ J (hK n) (τ n) X (hK₁ n)
  obtain ⟨τ₁, ha₁, h₁⟩ := exists_chain_comp_eq_zero J @hφ (E := E) (E' := E') θ hθ hK hK₁ τ hE
    (η := fun s : W.Edge × Fin N ↦ flagCharacter k W s.1 s.2) ha
    (p := fun i ↦ (((σ i).1.1, (σ i).1.2.1), ((σ i).1.1, (σ i).1.2.2))) hvu hx
  let b (n : ℕ) : ℤ := n - r
  have hb (n : ℕ) : b n + 1 = b (n + 1) := by
    push_cast [b]
    ring
  have hΛ : locallyConstantSheaf (S := W.stack k) F (adicQuotients ℓ ℤ_[ℓ]) 1 ∅ =
      constantSheaf F ℓ ∅ 0 := congrArg (locallyConstantSheaf F _ · ∅) (by simp)
  obtain ⟨κ⟩ := @nonempty_shift_iso_twist _ _ sheafIsAbelian _ _ _ hΛ _ (sub_self (r : ℤ)) j
  let y : (E.obj (K r))⟦-j⟧ ⟶ constantTwist F ℓ (W.stack k) (b r) := x⟦-j⟧' ≫ κ.hom
  let θ₂ (L) : (U.obj L)⟦-j⟧ ⟶ U.obj (L⟦-j⟧) := (U.commShiftIso (-j)).inv.app L
  have hθ₂ {K L : Plus (Sheaf (etaleTopology (W.stack k) F) (ModuleCat.{0} ℤ_[ℓ]))} (f : K ⟶ L) :
      (U.map f)⟦-j⟧' ≫ θ₂ L = θ₂ K ≫ U.map ((shiftFunctor _ (-j)).map f) :=
    (U.commShiftIso (-j)).inv.naturality f
  have : ∀ L, IsIso (θ₂ L) := fun L ↦ inferInstanceAs (IsIso ((U.commShiftIso (-j)).inv.app L))
  have hK₂ (n : ℕ) : IsLevelTorsion ℓ ((E.obj (K n))⟦-j⟧) := (hK₁ n).shift (-j)
  have hs (n : ℕ) : ∃ σ : (tateShift F (W.stack k) ℓ).obj ((E.obj (K n))⟦-j⟧) ≅
      (E.obj (K (n + 1)))⟦-j⟧, ∀ χ,
        (pulledAction hφ J (hK₁ n) (τ₁ n) χ)⟦-j⟧' ≫ θ₂ (E.obj (K (n + 1))) =
          θ₂ (E.obj (K n)) ≫ pulledAction hφ J (hK₂ n) σ χ :=
    exists_shift_pulledAction @hφ J (hK₁ n) (τ₁ n) (-j) (hK₂ n)
  obtain ⟨τ₂, ha₂, h₂⟩ := exists_chain_comp_eq_zero J @hφ (E := shiftFunctor _ (-j))
    (E' := shiftFunctor _ (-j)) θ₂ hθ₂ (K := fun n ↦ E.obj (K n)) hK₁ hK₂ τ₁ hs
    (η := fun s : W.Edge × Fin N ↦ flagCharacter k W s.1 s.2) (e := fun s n ↦ E.map (e s n)) ha₁
    (p := fun i ↦ (((σ i).1.1, (σ i).1.2.1), ((σ i).1.1, (σ i).1.2.2))) (v := 𝟙 _)
    (Category.id_comp _) (x := y) (map_comp_map_eq_zero (U := U) (θ := θ₂) hθ₂ h₁ κ.hom)
  obtain ⟨x', hx₁, hx₂, hx₃⟩ := exists_pulledAction_system @hφ J hc hK₂ τ₂ hb y
  have he' (s t : W.Edge × Fin N) (n : ℕ) : (E.map (e s n))⟦-j⟧' ≫ (E.map (e t (n + 1)))⟦-j⟧' =
      (E.map (e t n))⟦-j⟧' ≫ (E.map (e s (n + 1)))⟦-j⟧' :=
    map_comp_eq_map_comp (shiftFunctor _ (-j)) (map_comp_eq_map_comp E (he s t n))
  have h₃ := eq_zero_of_chain_comp c hρ @hφ
    (e := fun s n ↦ (shiftFunctor _ (-j)).map (E.map (e s n))) he' ha₂ hb (x := x')
    (fun s n ↦ hx₃ (flagCharacter k W s.1 s.2) n) σ (by
      rw [hx₁]
      exact h₂)
  exact eq_zero_of_map_comp (shiftFunctor _ (-j)) κ (hx₂ h₃)

end FurtherNotions.WebsterWilliamson
