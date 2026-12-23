/-
The two re-bracketing functors of a triple relative Deligne–Kelly tensor product of finitely
cocomplete categories.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.AssociatorExistsKelly.Generation
import Canon.Lemmas.TensorCat.Dual.LeftBracketingExistence
import Canon.Lemmas.TensorCat.Dual.RightBracketingExistence

/-!
# Re-bracketing functors of relative Deligne–Kelly products

Let `bP : M × N → P`, `bQ : N × K → Q` be relative Deligne–Kelly products and `bY : M × Q → Y`,
`bX : P × K → X` balanced functors into categories with finite colimits. The functors
`(m, n) ↦ m ⊠ (n ⊠ x)` and `(n, x) ↦ (m ⊠ n) ⊠ x` extend along `bP` and `bQ`, and the extensions
are balanced.

* `HigherFusion.exists_isRightBracketing_of_kelly`: the functor `(m ⊠ n, x) ↦ m ⊠ (n ⊠ x)`.
* `HigherFusion.exists_isLeftBracketing_of_kelly`: the functor `(m, n ⊠ x) ↦ (m ⊠ n) ⊠ x`.
-/

namespace HigherFusion

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

open TensorCat (BalancedFunctor BimoduleCategory IsRightExactLinear IsRelativeDeligneKellyProduct
  RightBracketingLift LeftBracketingLift IsRightBracketing IsLeftBracketing)

open PrTensorLemmas (μᵣ_naturality_fst)

universe u

variable {k : Type u} [Field k]
variable {A B C D : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Category.{u} B]
  [MonoidalCategory B] [Category.{u} C] [MonoidalCategory C] [Category.{u} D]
  [MonoidalCategory D]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N] [BimoduleCategory B C N]
variable {K : Type (u + 1)} [Category.{u} K] [Preadditive K] [Linear k K]
  [MonoidalLeftAction C K] [MonoidalRightAction D K] [BimoduleCategory C D K]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P] [BimoduleCategory A C P]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
  [MonoidalLeftAction B Q] [MonoidalRightAction D Q] [BimoduleCategory B D Q]
section Right

variable {Y : Type (u + 1)} [Category.{u} Y] [Preadditive Y] [Linear k Y]
  [HasFiniteColimits Y]
variable {bP : BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (bP.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
  {bQ : BalancedFunctor k C N K Q}
  [∀ x : K, Functor.LeftLinear (bQ.functor.flip.obj x) B]
  [∀ n : N, Functor.RightLinear (bQ.functor.obj n) D]
  {bY : BalancedFunctor k B M Q Y}

omit [MonoidalRightAction C P] [∀ m : M, Functor.RightLinear (bP.functor.obj m) C] in
/-- The functors `(m, n) ↦ bY (m, bQ (n, x))` extend along a relative Deligne–Kelly product
`bP` to a family of right exact linear functors, functorial in `x`. -/
theorem nonempty_rightBracketingLift_of_kelly (hP : IsRelativeDeligneKellyProduct k bP)
    (hbQ : bQ.IsBimoduleBalanced B D) : Nonempty (RightBracketingLift bP bQ bY) := by
  obtain ⟨G, hG, φ, h₁, h₂, h₃, h₄⟩ :=
    exists_functor_parameter_of_kelly hP (BalancedFunctor.nestRight bY hbQ)
  exact ⟨{ G := G
           φ := φ
           isRightExactLinear := hG
           φ_naturality_left := h₁
           φ_naturality_middle := h₂
           φ_naturality_right := h₃
           φ_balancing := h₄ }⟩

section Balancing

variable {S : RightBracketingLift bP bQ bY}
  (hP : IsRelativeDeligneKellyProduct k bP)
  (hPr : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P).obj c))

include hP hPr

/-- The balancing over `C` of the extension: natural isomorphisms with the values at the
objects `bP (m, n)` that the right lineator of `bP` and the balancing of `bQ` prescribe. -/
theorem exists_rightBalancing (hbP : bP.IsBimoduleBalanced A C)
    (hbQ : bQ.IsBimoduleBalanced B D) (γ : C) (x : K) :
    ∃ ι : ∀ p : P, (S.G.obj x).obj (p ⊙ᵣ γ) ≅ (S.G.obj (γ ⊙ₗ x)).obj p,
      (∀ {p p' : P} (f : p ⟶ p'),
        (S.G.obj x).map (f ⊵ᵣ γ) ≫ (ι p').hom = (ι p).hom ≫ (S.G.obj (γ ⊙ₗ x)).map f) ∧
      ∀ (m : M) (n : N), (ι ((bP.functor.obj m).obj n)).hom = (S.balGen γ x m n).hom := by
  obtain ⟨φ, hφ⟩ := exists_natIso_of_kelly hP ((hPr γ).comp (S.isRightExactLinear x))
    (S.isRightExactLinear (γ ⊙ₗ x)) (S.balGen γ x)
      (fun m _ _ g => S.balGen_naturality_right γ x m g)
    (fun f n => S.balGen_naturality_left hbP γ x f n)
    (fun m β n => S.balGen_balancing hbP hbQ γ x m β n)
  exact ⟨fun p => φ.app p, fun f => φ.hom.naturality f, hφ⟩

variable (ι : ∀ (γ : C) (x : K) (p : P),
    (S.G.obj x).obj (p ⊙ᵣ γ) ≅ (S.G.obj (γ ⊙ₗ x)).obj p)
  (hnat : ∀ (γ : C) (x : K) {p p' : P} (f : p ⟶ p'),
    (S.G.obj x).map (f ⊵ᵣ γ) ≫ (ι γ x p').hom = (ι γ x p).hom ≫ (S.G.obj (γ ⊙ₗ x)).map f)
  (hι : ∀ (γ : C) (x : K) (m : M) (n : N),
    (ι γ x ((bP.functor.obj m).obj n)).hom = (S.balGen γ x m n).hom)

include hnat hι

omit [BimoduleCategory B C N] in
/-- The balancing is natural in the object of `K`. -/
theorem rightBalancing_naturality_right (γ : C) {x x' : K} (h : x ⟶ x') (p : P) :
    (S.G.map h).app (p ⊙ᵣ γ) ≫ (ι γ x' p).hom =
      (ι γ x p).hom ≫ (S.G.map (γ ⊴ₗ h)).app p := by
  refine eq_of_naturality_of_kelly hP ((hPr γ).comp (S.isRightExactLinear x))
    (S.isRightExactLinear (γ ⊙ₗ x'))
    (f := fun p => (S.G.map h).app (p ⊙ᵣ γ) ≫ (ι γ x' p).hom)
    (g := fun p => (ι γ x p).hom ≫ (S.G.map (γ ⊴ₗ h)).app p)
    (fun {p p'} f => ?_) (fun {p p'} f => ?_) (fun m n => ?_) p
  · change (S.G.obj x).map (f ⊵ᵣ γ) ≫ (S.G.map h).app (p' ⊙ᵣ γ) ≫ (ι γ x' p').hom =
      ((S.G.map h).app (p ⊙ᵣ γ) ≫ (ι γ x' p).hom) ≫ (S.G.obj (γ ⊙ₗ x')).map f
    rw [reassoc_of% ((S.G.map h).naturality (f ⊵ᵣ γ)), hnat, Category.assoc]
  · change (S.G.obj x).map (f ⊵ᵣ γ) ≫ (ι γ x p').hom ≫ (S.G.map (γ ⊴ₗ h)).app p' =
      ((ι γ x p).hom ≫ (S.G.map (γ ⊴ₗ h)).app p) ≫ (S.G.obj (γ ⊙ₗ x')).map f
    rw [reassoc_of% (hnat γ x f), (S.G.map (γ ⊴ₗ h)).naturality f, Category.assoc]
  change (S.G.map h).app ((bP.functor.obj m).obj n ⊙ᵣ γ) ≫
      (ι γ x' ((bP.functor.obj m).obj n)).hom =
    (ι γ x ((bP.functor.obj m).obj n)).hom ≫
      (S.G.map (γ ⊴ₗ h)).app ((bP.functor.obj m).obj n)
  have h1 := (S.G.map h).naturality (μᵣ (bP.functor.obj m) n γ)
  have h2 := S.φ_naturality_left h m (n ⊙ᵣ γ)
  have h3 := congrArg (bY.functor.obj m).map (bQ.balancing_naturality_right n γ h)
  have h4 := S.φ_inv_naturality_left (γ ⊴ₗ h) m n
  simp only [Functor.map_comp] at h3
  rw [hι, hι, RightBracketingLift.balGen_hom, RightBracketingLift.balGen_hom]
  simp only [Category.assoc]
  rw [← reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, h4]

omit [BimoduleCategory B C N] in
/-- The balancing is natural in the object of `C`. -/
theorem rightBalancing_naturality_middle {γ γ' : C} (g : γ ⟶ γ') (x : K) (p : P) :
    (S.G.obj x).map (p ⊴ᵣ g) ≫ (ι γ' x p).hom =
      (ι γ x p).hom ≫ (S.G.map (g ⊵ₗ x)).app p := by
  refine eq_of_naturality_of_kelly hP ((hPr γ).comp (S.isRightExactLinear x))
    (S.isRightExactLinear (γ' ⊙ₗ x))
    (f := fun p => (S.G.obj x).map (p ⊴ᵣ g) ≫ (ι γ' x p).hom)
    (g := fun p => (ι γ x p).hom ≫ (S.G.map (g ⊵ₗ x)).app p)
    (fun {p p'} f => ?_) (fun {p p'} f => ?_) (fun m n => ?_) p
  · have h1 := congrArg (S.G.obj x).map (MonoidalRightAction.action_exchange f g)
    simp only [Functor.map_comp] at h1
    change (S.G.obj x).map (f ⊵ᵣ γ) ≫ (S.G.obj x).map (p' ⊴ᵣ g) ≫ (ι γ' x p').hom =
      ((S.G.obj x).map (p ⊴ᵣ g) ≫ (ι γ' x p).hom) ≫ (S.G.obj (γ' ⊙ₗ x)).map f
    rw [← reassoc_of% h1, hnat, Category.assoc]
  · change (S.G.obj x).map (f ⊵ᵣ γ) ≫ (ι γ x p').hom ≫ (S.G.map (g ⊵ₗ x)).app p' =
      ((ι γ x p).hom ≫ (S.G.map (g ⊵ₗ x)).app p) ≫ (S.G.obj (γ' ⊙ₗ x)).map f
    rw [reassoc_of% (hnat γ x f), (S.G.map (g ⊵ₗ x)).naturality f, Category.assoc]
  change (S.G.obj x).map ((bP.functor.obj m).obj n ⊴ᵣ g) ≫
      (ι γ' x ((bP.functor.obj m).obj n)).hom =
    (ι γ x ((bP.functor.obj m).obj n)).hom ≫
      (S.G.map (g ⊵ₗ x)).app ((bP.functor.obj m).obj n)
  have h1 := congrArg (S.G.obj x).map (μᵣ_naturality_right (bP.functor.obj m) n g)
  have h2 := S.φ_naturality_right x m (n ⊴ᵣ g)
  have h3 := congrArg (bY.functor.obj m).map (bQ.balancing_naturality_middle n g x)
  have h4 := S.φ_inv_naturality_left (g ⊵ₗ x) m n
  simp only [Functor.map_comp] at h1 h3
  rw [hι, hι, RightBracketingLift.balGen_hom, RightBracketingLift.balGen_hom]
  simp only [Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, h4]

omit [BimoduleCategory B C N] in
/-- The balancing satisfies the pentagon. -/
theorem rightBalancing_pentagon (γ γ' : C) (x : K) (p : P) :
    (S.G.obj x).map (αᵣ p γ γ').hom ≫ (ι γ' x (p ⊙ᵣ γ)).hom ≫ (ι γ (γ' ⊙ₗ x) p).hom =
      (ι (γ ⊗ γ') x p).hom ≫ (S.G.map (αₗ γ γ' x).hom).app p := by
  refine eq_of_naturality_of_kelly hP ((hPr (γ ⊗ γ')).comp (S.isRightExactLinear x))
    (S.isRightExactLinear (γ ⊙ₗ γ' ⊙ₗ x))
    (f := fun p => (S.G.obj x).map (αᵣ p γ γ').hom ≫ (ι γ' x (p ⊙ᵣ γ)).hom ≫
      (ι γ (γ' ⊙ₗ x) p).hom)
    (g := fun p => (ι (γ ⊗ γ') x p).hom ≫ (S.G.map (αₗ γ γ' x).hom).app p)
    (fun {p p'} f => ?_) (fun {p p'} f => ?_) (fun m n => ?_) p
  · have h1 : f ⊵ᵣ (γ ⊗ γ') ≫ (αᵣ p' γ γ').hom = (αᵣ p γ γ').hom ≫ (f ⊵ᵣ γ) ⊵ᵣ γ' := by
      rw [MonoidalRightAction.actionHomLeft_tensor, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    have h2 := congrArg (S.G.obj x).map h1
    simp only [Functor.map_comp] at h2
    change (S.G.obj x).map (f ⊵ᵣ (γ ⊗ γ')) ≫ (S.G.obj x).map (αᵣ p' γ γ').hom ≫
        (ι γ' x (p' ⊙ᵣ γ)).hom ≫ (ι γ (γ' ⊙ₗ x) p').hom =
      ((S.G.obj x).map (αᵣ p γ γ').hom ≫ (ι γ' x (p ⊙ᵣ γ)).hom ≫ (ι γ (γ' ⊙ₗ x) p).hom) ≫
        (S.G.obj (γ ⊙ₗ γ' ⊙ₗ x)).map f
    rw [reassoc_of% h2, reassoc_of% (hnat γ' x (f ⊵ᵣ γ)), hnat γ (γ' ⊙ₗ x) f]
    simp only [Category.assoc]
  · change (S.G.obj x).map (f ⊵ᵣ (γ ⊗ γ')) ≫ (ι (γ ⊗ γ') x p').hom ≫
        (S.G.map (αₗ γ γ' x).hom).app p' =
      ((ι (γ ⊗ γ') x p).hom ≫ (S.G.map (αₗ γ γ' x).hom).app p) ≫
        (S.G.obj (γ ⊙ₗ γ' ⊙ₗ x)).map f
    rw [reassoc_of% (hnat (γ ⊗ γ') x f), (S.G.map (αₗ γ γ' x).hom).naturality f, Category.assoc]
  change (S.G.obj x).map (αᵣ ((bP.functor.obj m).obj n) γ γ').hom ≫
      (ι γ' x ((bP.functor.obj m).obj n ⊙ᵣ γ)).hom ≫
        (ι γ (γ' ⊙ₗ x) ((bP.functor.obj m).obj n)).hom =
    (ι (γ ⊗ γ') x ((bP.functor.obj m).obj n)).hom ≫
      (S.G.map (αₗ γ γ' x).hom).app ((bP.functor.obj m).obj n)
  -- the balancing at `bP (m, n) ⊙ᵣ γ`, through the lineator of `bP`
  have e1 : (ι γ' x ((bP.functor.obj m).obj n ⊙ᵣ γ)).hom =
      (S.G.obj x).map (μᵣ (bP.functor.obj m) n γ ⊵ᵣ γ') ≫ (S.balGen γ' x m (n ⊙ᵣ γ)).hom ≫
        (S.G.obj (γ' ⊙ₗ x)).map (δᵣ (bP.functor.obj m) n γ) := by
    have h := hnat γ' x (μᵣ (bP.functor.obj m) n γ)
    rw [hι] at h
    rw [reassoc_of% h, ← Functor.map_comp, Functor.RightLinear.μᵣ_comp_δᵣ,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have h1 := congrArg (S.G.obj x).map (μᵣ_associativity (bP.functor.obj m) n γ γ')
  have h2 := S.φ_naturality_right x m (αᵣ n γ γ').hom
  have h3 := congrArg (bY.functor.obj m).map (bQ.pentagon n γ γ' x)
  have h4 := S.φ_inv_naturality_left (αₗ γ γ' x).hom m n
  have h5 : (S.G.obj (γ' ⊙ₗ x)).map (δᵣ (bP.functor.obj m) n γ) ≫
      (S.G.obj (γ' ⊙ₗ x)).map (μᵣ (bP.functor.obj m) n γ) = 𝟙 _ := by
    rw [← Functor.map_comp, Functor.RightLinear.δᵣ_comp_μᵣ, CategoryTheory.Functor.map_id]
  simp only [Functor.map_comp] at h1 h3
  rw [e1, hι, hι, RightBracketingLift.balGen_hom, RightBracketingLift.balGen_hom,
    RightBracketingLift.balGen_hom]
  simp only [Category.assoc]
  rw [reassoc_of% h5, Iso.inv_hom_id_assoc, ← reassoc_of% h1, reassoc_of% h2,
    reassoc_of% h3, h4]

omit [BimoduleCategory B C N] in
/-- The balancing satisfies the triangle. -/
theorem rightBalancing_triangle (x : K) (p : P) :
    (ι (𝟙_ C) x p).hom ≫ (S.G.map (λₗ[C] x).hom).app p =
      (S.G.obj x).map (ρᵣ p).hom := by
  refine eq_of_naturality_of_kelly hP ((hPr (𝟙_ C)).comp (S.isRightExactLinear x))
    (S.isRightExactLinear x)
    (f := fun p => (ι (𝟙_ C) x p).hom ≫ (S.G.map (λₗ[C] x).hom).app p)
    (g := fun p => (S.G.obj x).map (ρᵣ p).hom)
    (fun {p p'} f => ?_) (fun {p p'} f => ?_) (fun m n => ?_) p
  · change (S.G.obj x).map (f ⊵ᵣ 𝟙_ C) ≫ (ι (𝟙_ C) x p').hom ≫
        (S.G.map (λₗ[C] x).hom).app p' =
      ((ι (𝟙_ C) x p).hom ≫ (S.G.map (λₗ[C] x).hom).app p) ≫ (S.G.obj x).map f
    rw [reassoc_of% (hnat (𝟙_ C) x f), (S.G.map (λₗ[C] x).hom).naturality f, Category.assoc]
  · change (S.G.obj x).map (f ⊵ᵣ 𝟙_ C) ≫ (S.G.obj x).map (ρᵣ p').hom =
      (S.G.obj x).map (ρᵣ p).hom ≫ (S.G.obj x).map f
    rw [← Functor.map_comp, ← Functor.map_comp,
      MonoidalRightAction.actionUnitIso_hom_naturality]
  change (ι (𝟙_ C) x ((bP.functor.obj m).obj n)).hom ≫
      (S.G.map (λₗ[C] x).hom).app ((bP.functor.obj m).obj n) =
    (S.G.obj x).map (ρᵣ ((bP.functor.obj m).obj n)).hom
  have h1 := congrArg (S.G.obj x).map (μᵣ_unitality (C := C) (bP.functor.obj m) n)
  have h2 := S.φ_naturality_right x m (ρᵣ[C] n).hom
  have h3 := congrArg (bY.functor.obj m).map (bQ.triangle n x)
  have h4 := S.φ_inv_naturality_left (λₗ[C] x).hom m n
  simp only [Functor.map_comp] at h1 h3
  rw [hι, RightBracketingLift.balGen_hom, h1]
  simp only [Category.assoc]
  rw [← h4, reassoc_of% h3, ← reassoc_of% h2, Iso.hom_inv_id, Category.comp_id]

end Balancing

/-- Existence of the re-bracketing functor for finitely cocomplete categories. Let
`bP : M × N → P` be a relative Deligne–Kelly product and `bQ : N × K → Q`, `bY : M × Q → Y`
balanced functors, `bP` and `bQ` of bimodule categories, with `Y` finitely cocomplete and the
right action on `P` right exact linear. Then a `C`-balanced functor `R : P × K → Y` has values
`m ⊠ (n ⊠ x)` at the objects `(m ⊠ n, x)`. -/
theorem exists_isRightBracketing_of_kelly (hP : IsRelativeDeligneKellyProduct k bP)
    (hPr : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P).obj c))
    (hbP : bP.IsBimoduleBalanced A C) (hbQ : bQ.IsBimoduleBalanced B D) :
    ∃ (R : BalancedFunctor k C P K Y)
      (ψ : ∀ (m : M) (n : N) (x : K), (R.functor.obj ((bP.functor.obj m).obj n)).obj x ≅
        (bY.functor.obj m).obj ((bQ.functor.obj n).obj x)),
      IsRightBracketing bP bQ bY R ψ := by
  obtain ⟨S⟩ := nonempty_rightBracketingLift_of_kelly (bY := bY) hP hbQ
  choose ι hnat hι using exists_rightBalancing (S := S) hP hPr hbP hbQ
  have hflip : ∀ p : P, IsRightExactLinear k (S.G.flip.obj p) := fun p =>
    isRightExactLinear_flip_obj_of_kelly hP S.G S.isRightExactLinear (fun m n =>
      TensorCat.IsRightExactLinear.of_iso
        (NatIso.ofComponents (fun x => (S.φ x m n).symm)
          (fun h => S.φ_inv_naturality_left h m n))
        ((bQ.isRightExactBilinear.1 n).comp (bY.isRightExactBilinear.1 m))) p
  let R : BalancedFunctor k C P K Y :=
    { functor := S.G.flip
      isRightExactBilinear := ⟨hflip, S.isRightExactLinear⟩
      balancing := fun p γ x => ι γ x p
      balancing_naturality := fun {p p' γ γ' x x'} f g h => by
        have h1 := rightBalancing_naturality_right hP hPr ι hnat hι γ' h p'
        have h2 := rightBalancing_naturality_middle hP hPr ι hnat hι g x p'
        have h3 := hnat γ x f
        change (S.G.obj x).map (f ⊙ᵣₘ g) ≫ (S.G.map h).app (p' ⊙ᵣ γ') ≫ (ι γ' x' p').hom =
          (ι γ x p).hom ≫ (S.G.obj (γ ⊙ₗ x)).map f ≫ (S.G.map (g ⊙ₗₘ h)).app p'
        rw [MonoidalRightAction.actionHom_def, MonoidalLeftAction.actionHom_def,
          Functor.map_comp, Functor.map_comp, NatTrans.comp_app, Category.assoc, h1,
          reassoc_of% h2, reassoc_of% h3]
      pentagon := fun p γ γ' x => rightBalancing_pentagon hP hPr ι hnat hι γ γ' x p
      triangle := fun p x => rightBalancing_triangle hP hPr ι hnat hι x p }
  refine ⟨R, fun m n x => S.φ x m n, fun f n x => S.φ_naturality_middle x f n,
    fun m _ _ g x => S.φ_naturality_right x m g, fun m n _ _ h => S.φ_naturality_left h m n,
    fun m β n x => ?_, fun m n γ x => ?_⟩
  · have h1 := S.φ_balancing x m β n
    change (S.G.obj x).map (bP.balancing m β n).hom ≫ (S.φ x m (β ⊙ₗ n)).hom ≫
        (bY.functor.obj m).map (δₗ (bQ.functor.flip.obj x) β n) =
      (S.φ x (m ⊙ᵣ β) n).hom ≫ (bY.balancing m β ((bQ.functor.obj n).obj x)).hom
    have h2 : (bY.functor.obj m).map (μₗ (bQ.functor.flip.obj x) β n) ≫
        (bY.functor.obj m).map (δₗ (bQ.functor.flip.obj x) β n) = 𝟙 _ := by
      rw [← Functor.map_comp, Functor.LeftLinear.μₗ_comp_δₗ, CategoryTheory.Functor.map_id]
    rw [reassoc_of% h1, h2]
    exact congrArg (fun t => (S.φ x (m ⊙ᵣ β) n).hom ≫ t) (Category.comp_id _)
  · have h1 : (S.G.obj x).map (δᵣ (bP.functor.obj m) n γ) ≫
        (S.G.obj x).map (μᵣ (bP.functor.obj m) n γ) = 𝟙 _ := by
      rw [← Functor.map_comp, Functor.RightLinear.δᵣ_comp_μᵣ, CategoryTheory.Functor.map_id]
    change (S.G.obj x).map (δᵣ (bP.functor.obj m) n γ) ≫
        (ι γ x ((bP.functor.obj m).obj n)).hom ≫ (S.φ (γ ⊙ₗ x) m n).hom =
      (S.φ x m (n ⊙ᵣ γ)).hom ≫ (bY.functor.obj m).map (bQ.balancing n γ x).hom
    rw [hι, RightBracketingLift.balGen_hom]
    simp only [Category.assoc]
    rw [reassoc_of% h1, Iso.inv_hom_id, Category.comp_id]

end Right

section Left

variable {X : Type (u + 1)} [Category.{u} X] [Preadditive X] [Linear k X]
  [HasFiniteColimits X]
variable {bP : BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (bP.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
  {bX : BalancedFunctor k C P K X}
  {bQ : BalancedFunctor k C N K Q}
  [∀ x : K, Functor.LeftLinear (bQ.functor.flip.obj x) B]
  [∀ n : N, Functor.RightLinear (bQ.functor.obj n) D]

omit [BimoduleCategory B C N] [MonoidalLeftAction B Q]
  [∀ x : K, Functor.LeftLinear (bQ.functor.flip.obj x) B] in
/-- The functors `(n, x) ↦ bX (bP (m, n), x)` extend along a relative Deligne–Kelly product
`bQ` to a family of right exact linear functors, functorial in `m`. -/
theorem nonempty_leftBracketingLift_of_kelly (hQ : IsRelativeDeligneKellyProduct k bQ)
    (h : ∀ {m m' : M} (f : m ⟶ m') (n : N) (c : C),
      (bP.functor.map f).app (n ⊙ᵣ c) ≫ δᵣ (bP.functor.obj m') n c =
        δᵣ (bP.functor.obj m) n c ≫ (bP.functor.map f).app n ⊵ᵣ c) :
    Nonempty (LeftBracketingLift bP bX bQ) := by
  obtain ⟨G, hG, φ, h₁, h₂, h₃, h₄⟩ :=
    exists_functor_parameter_of_kelly hQ (bP.nestLeft bX h)
  exact ⟨⟨G, φ, hG, fun f n x => h₁ f n x, fun m _ _ g x => h₂ m g x,
    fun m n _ _ g => h₃ m n g, fun m n γ x => h₄ m n γ x⟩⟩

section Balancing

variable {S : LeftBracketingLift bP bX bQ}
  (hQ : IsRelativeDeligneKellyProduct k bQ)
  (hQl : ∀ β : B, IsRightExactLinear k ((MonoidalLeftAction.curriedAction B Q).obj β))

include hQ hQl

/-- The balancing over `B` of the extension: natural isomorphisms with the values at the
objects `bQ (n, x)` that the balancing of `bP` and the left lineator of `bQ` prescribe. -/
theorem exists_leftBalancing (hbP : bP.IsBimoduleBalanced A C)
    (hbQ : bQ.IsBimoduleBalanced B D) (m : M) (β : B) :
    ∃ ι : ∀ q : Q, (S.G.obj (m ⊙ᵣ β)).obj q ≅ (S.G.obj m).obj (β ⊙ₗ q),
      (∀ {q q' : Q} (g : q ⟶ q'),
        (S.G.obj (m ⊙ᵣ β)).map g ≫ (ι q').hom = (ι q).hom ≫ (S.G.obj m).map (β ⊴ₗ g)) ∧
      ∀ (n : N) (x : K), (ι ((bQ.functor.obj n).obj x)).hom =
        (S.φ (m ⊙ᵣ β) n x).hom ≫ (bX.functor.map (bP.balancing m β n).hom).app x ≫
          (S.φ m (β ⊙ₗ n) x).inv ≫ (S.G.obj m).map (δₗ (bQ.functor.flip.obj x) β n) := by
  let θ : ∀ (n : N) (x : K), (S.G.obj (m ⊙ᵣ β)).obj ((bQ.functor.obj n).obj x) ≅
      (S.G.obj m).obj (β ⊙ₗ (bQ.functor.obj n).obj x) := fun n x =>
    S.φ (m ⊙ᵣ β) n x ≪≫ (bX.functor.mapIso (bP.balancing m β n)).app x ≪≫
      (S.φ m (β ⊙ₗ n) x).symm ≪≫
        (S.G.obj m).mapIso (Functor.LeftLinear.μₗIso (bQ.functor.flip.obj x) β n).symm
  refine Exists.elim (exists_natIso_of_kelly hQ (S.isRightExactLinear (m ⊙ᵣ β))
    ((hQl β).comp (S.isRightExactLinear m)) θ (fun n {x x'} g => ?_) (fun {n n'} g x => ?_)
    (fun n γ x => ?_)) fun φ hφ => ⟨fun q => φ.app q, fun g => φ.hom.naturality g, hφ⟩
  · change (S.G.obj (m ⊙ᵣ β)).map ((bQ.functor.obj n).map g) ≫ (S.φ (m ⊙ᵣ β) n x').hom ≫
        (bX.functor.map (bP.balancing m β n).hom).app x' ≫ (S.φ m (β ⊙ₗ n) x').inv ≫
          (S.G.obj m).map (δₗ (bQ.functor.flip.obj x') β n) =
      ((S.φ (m ⊙ᵣ β) n x).hom ≫ (bX.functor.map (bP.balancing m β n).hom).app x ≫
        (S.φ m (β ⊙ₗ n) x).inv ≫ (S.G.obj m).map (δₗ (bQ.functor.flip.obj x) β n)) ≫
          (S.G.obj m).map (β ⊴ₗ (bQ.functor.obj n).map g)
    rw [S.φ_naturality_right_assoc, (bX.functor.map (bP.balancing m β n).hom).naturality_assoc,
      S.φ_inv_naturality_right_assoc]
    simp only [Category.assoc, ← Functor.map_comp]
    rw [hbQ.1 β n g]
  · change (S.G.obj (m ⊙ᵣ β)).map ((bQ.functor.map g).app x) ≫ (S.φ (m ⊙ᵣ β) n' x).hom ≫
        (bX.functor.map (bP.balancing m β n').hom).app x ≫ (S.φ m (β ⊙ₗ n') x).inv ≫
          (S.G.obj m).map (δₗ (bQ.functor.flip.obj x) β n') =
      ((S.φ (m ⊙ᵣ β) n x).hom ≫ (bX.functor.map (bP.balancing m β n).hom).app x ≫
        (S.φ m (β ⊙ₗ n) x).inv ≫ (S.G.obj m).map (δₗ (bQ.functor.flip.obj x) β n)) ≫
          (S.G.obj m).map (β ⊴ₗ (bQ.functor.map g).app x)
    have h1 : (bQ.functor.map (β ⊴ₗ g)).app x ≫ δₗ (bQ.functor.flip.obj x) β n' =
        δₗ (bQ.functor.flip.obj x) β n ≫ β ⊴ₗ (bQ.functor.map g).app x :=
      δₗ_naturality_right (bQ.functor.flip.obj x) β g
    rw [S.φ_naturality_middle_assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
      bP.balancing_naturality_right, Functor.map_comp, NatTrans.comp_app_assoc,
      S.φ_inv_naturality_middle_assoc]
    simp only [Category.assoc, ← Functor.map_comp]
    rw [h1]
  · change (S.G.obj (m ⊙ᵣ β)).map (bQ.balancing n γ x).hom ≫ (S.φ (m ⊙ᵣ β) n (γ ⊙ₗ x)).hom ≫
        (bX.functor.map (bP.balancing m β n).hom).app (γ ⊙ₗ x) ≫
          (S.φ m (β ⊙ₗ n) (γ ⊙ₗ x)).inv ≫
            (S.G.obj m).map (δₗ (bQ.functor.flip.obj (γ ⊙ₗ x)) β n) =
      ((S.φ (m ⊙ᵣ β) (n ⊙ᵣ γ) x).hom ≫
        (bX.functor.map (bP.balancing m β (n ⊙ᵣ γ)).hom).app x ≫
          (S.φ m (β ⊙ₗ (n ⊙ᵣ γ)) x).inv ≫
            (S.G.obj m).map (δₗ (bQ.functor.flip.obj x) β (n ⊙ᵣ γ))) ≫
        (S.G.obj m).map (β ⊴ₗ (bQ.balancing n γ x).hom)
    have h1 := bX.balancing_naturality_left (bP.balancing m β n).hom γ x
    have h2 : (bX.functor.map (δᵣ (bP.functor.obj (m ⊙ᵣ β)) n γ)).app x ≫
        (bX.functor.map ((bP.balancing m β n).hom ⊵ᵣ γ)).app x =
        (bX.functor.map (bP.balancing m β (n ⊙ᵣ γ)).hom).app x ≫
          (bX.functor.map
            ((bP.functor.obj m).map (BimoduleCategory.middleAssocIso β n γ).inv)).app x ≫
            (bX.functor.map (δᵣ (bP.functor.obj m) (β ⊙ₗ n) γ)).app x := by
      simp only [← NatTrans.comp_app, ← Functor.map_comp]
      rw [hbP.2.2.2.2 m β n γ]
    have h3 : (bQ.functor.map (BimoduleCategory.middleAssocIso β n γ).inv).app x ≫
        (bQ.balancing (β ⊙ₗ n) γ x).hom ≫ δₗ (bQ.functor.flip.obj (γ ⊙ₗ x)) β n =
        δₗ (bQ.functor.flip.obj x) β (n ⊙ᵣ γ) ≫ β ⊴ₗ (bQ.balancing n γ x).hom := by
      rw [hbQ.2.2.2.1 β n γ x, ← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
    rw [S.φ_balancing_assoc, ← reassoc_of% h1, reassoc_of% h2, S.φ_inv_balancing_assoc,
      S.φ_inv_naturality_middle_assoc]
    simp only [Category.assoc, ← Functor.map_comp]
    rw [h3]

variable (ι : ∀ (m : M) (β : B) (q : Q), (S.G.obj (m ⊙ᵣ β)).obj q ≅ (S.G.obj m).obj (β ⊙ₗ q))
  (hnat : ∀ (m : M) (β : B) {q q' : Q} (g : q ⟶ q'),
    (S.G.obj (m ⊙ᵣ β)).map g ≫ (ι m β q').hom = (ι m β q).hom ≫ (S.G.obj m).map (β ⊴ₗ g))
  (hι : ∀ (m : M) (β : B) (n : N) (x : K), (ι m β ((bQ.functor.obj n).obj x)).hom =
    (S.φ (m ⊙ᵣ β) n x).hom ≫ (bX.functor.map (bP.balancing m β n).hom).app x ≫
      (S.φ m (β ⊙ₗ n) x).inv ≫ (S.G.obj m).map (δₗ (bQ.functor.flip.obj x) β n))

include hnat hι

omit [BimoduleCategory B C N] in
/-- The balancing is natural in the objects of `M` and of `B`. -/
theorem leftBalancing_naturality {m m' : M} {β β' : B} (f : m ⟶ m') (g : β ⟶ β') (q : Q) :
    (S.G.map (f ⊙ᵣₘ g)).app q ≫ (ι m' β' q).hom =
      (ι m β q).hom ≫ (S.G.map f).app (β ⊙ₗ q) ≫ (S.G.obj m').map (g ⊵ₗ q) := by
  refine eq_of_naturality_of_kelly hQ (S.isRightExactLinear (m ⊙ᵣ β))
    ((hQl β').comp (S.isRightExactLinear m'))
    (f := fun q => (S.G.map (f ⊙ᵣₘ g)).app q ≫ (ι m' β' q).hom)
    (g := fun q => (ι m β q).hom ≫ (S.G.map f).app (β ⊙ₗ q) ≫ (S.G.obj m').map (g ⊵ₗ q))
    (fun {q q'} v => ?_) (fun {q q'} v => ?_) (fun n x => ?_) q
  · change (S.G.obj (m ⊙ᵣ β)).map v ≫ (S.G.map (f ⊙ᵣₘ g)).app q' ≫ (ι m' β' q').hom =
      ((S.G.map (f ⊙ᵣₘ g)).app q ≫ (ι m' β' q).hom) ≫ (S.G.obj m').map (β' ⊴ₗ v)
    rw [(S.G.map (f ⊙ᵣₘ g)).naturality_assoc, hnat, Category.assoc]
  · change (S.G.obj (m ⊙ᵣ β)).map v ≫ (ι m β q').hom ≫ (S.G.map f).app (β ⊙ₗ q') ≫
        (S.G.obj m').map (g ⊵ₗ q') =
      ((ι m β q).hom ≫ (S.G.map f).app (β ⊙ₗ q) ≫ (S.G.obj m').map (g ⊵ₗ q)) ≫
        (S.G.obj m').map (β' ⊴ₗ v)
    rw [reassoc_of% (hnat m β v), (S.G.map f).naturality_assoc]
    simp only [Category.assoc, ← Functor.map_comp]
    rw [MonoidalLeftAction.action_exchange g v]
  change (S.G.map (f ⊙ᵣₘ g)).app ((bQ.functor.obj n).obj x) ≫
      (ι m' β' ((bQ.functor.obj n).obj x)).hom =
    (ι m β ((bQ.functor.obj n).obj x)).hom ≫
      (S.G.map f).app (β ⊙ₗ (bQ.functor.obj n).obj x) ≫
        (S.G.obj m').map (g ⊵ₗ (bQ.functor.obj n).obj x)
  rw [hι, hι]
  have h1 : (bX.functor.map ((bP.functor.map (f ⊙ᵣₘ g)).app n)).app x ≫
      (bX.functor.map (bP.balancing m' β' n).hom).app x =
      (bX.functor.map (bP.balancing m β n).hom).app x ≫
        (bX.functor.map ((bP.functor.map f).app (β ⊙ₗ n))).app x ≫
          (bX.functor.map ((bP.functor.obj m').map (g ⊵ₗ n))).app x := by
    have h := bP.balancing_naturality f g (𝟙 n)
    rw [CategoryTheory.Functor.map_id, Category.id_comp, MonoidalLeftAction.actionHom_def,
      MonoidalLeftAction.actionHomRight_id, Category.comp_id] at h
    simp only [← NatTrans.comp_app, ← Functor.map_comp]
    rw [h]
  have h2 : (bQ.functor.map (g ⊵ₗ n)).app x ≫ δₗ (bQ.functor.flip.obj x) β' n =
      δₗ (bQ.functor.flip.obj x) β n ≫ g ⊵ₗ (bQ.functor.obj n).obj x :=
    δₗ_naturality_left (bQ.functor.flip.obj x) g n
  have h3 : (S.G.obj m).map (δₗ (bQ.functor.flip.obj x) β n) ≫
      (S.G.map f).app (β ⊙ₗ (bQ.functor.obj n).obj x) =
      (S.G.map f).app ((bQ.functor.obj (β ⊙ₗ n)).obj x) ≫
        (S.G.obj m').map (δₗ (bQ.functor.flip.obj x) β n) :=
    (S.G.map f).naturality (δₗ (bQ.functor.flip.obj x) β n)
  rw [S.φ_naturality_left_assoc, reassoc_of% h1, S.φ_inv_naturality_middle_assoc,
    S.φ_inv_naturality_left_assoc]
  simp only [Category.assoc]
  rw [reassoc_of% h3, ← Functor.map_comp, ← Functor.map_comp, h2]

omit [BimoduleCategory B C N] in
/-- The balancing satisfies the pentagon. -/
theorem leftBalancing_pentagon (m : M) (β β' : B) (q : Q) :
    (S.G.map (αᵣ m β β').hom).app q ≫ (ι (m ⊙ᵣ β) β' q).hom ≫ (ι m β (β' ⊙ₗ q)).hom =
      (ι m (β ⊗ β') q).hom ≫ (S.G.obj m).map (αₗ β β' q).hom := by
  refine eq_of_naturality_of_kelly hQ (S.isRightExactLinear (m ⊙ᵣ (β ⊗ β')))
    ((hQl β').comp ((hQl β).comp (S.isRightExactLinear m)))
    (f := fun q => (S.G.map (αᵣ m β β').hom).app q ≫ (ι (m ⊙ᵣ β) β' q).hom ≫
      (ι m β (β' ⊙ₗ q)).hom)
    (g := fun q => (ι m (β ⊗ β') q).hom ≫ (S.G.obj m).map (αₗ β β' q).hom)
    (fun {q q'} v => ?_) (fun {q q'} v => ?_) (fun n x => ?_) q
  · change (S.G.obj (m ⊙ᵣ (β ⊗ β'))).map v ≫ (S.G.map (αᵣ m β β').hom).app q' ≫
        (ι (m ⊙ᵣ β) β' q').hom ≫ (ι m β (β' ⊙ₗ q')).hom =
      ((S.G.map (αᵣ m β β').hom).app q ≫ (ι (m ⊙ᵣ β) β' q).hom ≫
        (ι m β (β' ⊙ₗ q)).hom) ≫ (S.G.obj m).map (β ⊴ₗ β' ⊴ₗ v)
    rw [(S.G.map (αᵣ m β β').hom).naturality_assoc, reassoc_of% (hnat (m ⊙ᵣ β) β' v),
      hnat m β (β' ⊴ₗ v)]
    simp only [Category.assoc]
  · change (S.G.obj (m ⊙ᵣ (β ⊗ β'))).map v ≫ (ι m (β ⊗ β') q').hom ≫
        (S.G.obj m).map (αₗ β β' q').hom =
      ((ι m (β ⊗ β') q).hom ≫ (S.G.obj m).map (αₗ β β' q).hom) ≫
        (S.G.obj m).map (β ⊴ₗ β' ⊴ₗ v)
    have h1 : (β ⊗ β') ⊴ₗ v ≫ (αₗ β β' q').hom = (αₗ β β' q).hom ≫ β ⊴ₗ β' ⊴ₗ v := by
      rw [MonoidalLeftAction.tensor_actionHomRight]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [reassoc_of% (hnat m (β ⊗ β') v), Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp, h1]
  change (S.G.map (αᵣ m β β').hom).app ((bQ.functor.obj n).obj x) ≫
      (ι (m ⊙ᵣ β) β' ((bQ.functor.obj n).obj x)).hom ≫
        (ι m β (β' ⊙ₗ (bQ.functor.obj n).obj x)).hom =
    (ι m (β ⊗ β') ((bQ.functor.obj n).obj x)).hom ≫
      (S.G.obj m).map (αₗ β β' ((bQ.functor.obj n).obj x)).hom
  have hn : (S.G.obj (m ⊙ᵣ β)).map (δₗ (bQ.functor.flip.obj x) β' n) ≫
      (ι m β (β' ⊙ₗ (bQ.functor.obj n).obj x)).hom =
      (ι m β ((bQ.functor.obj (β' ⊙ₗ n)).obj x)).hom ≫
        (S.G.obj m).map (β ⊴ₗ δₗ (bQ.functor.flip.obj x) β' n) :=
    hnat m β (δₗ (bQ.functor.flip.obj x) β' n)
  have hp : (bX.functor.map ((bP.functor.map (αᵣ m β β').hom).app n)).app x ≫
      (bX.functor.map (bP.balancing (m ⊙ᵣ β) β' n).hom).app x ≫
        (bX.functor.map (bP.balancing m β (β' ⊙ₗ n)).hom).app x =
      (bX.functor.map (bP.balancing m (β ⊗ β') n).hom).app x ≫
        (bX.functor.map ((bP.functor.obj m).map (αₗ β β' n).hom)).app x := by
    simp only [← NatTrans.comp_app, ← Functor.map_comp]
    rw [bP.pentagon]
  have ha : (bQ.functor.map (αₗ β β' n).hom).app x ≫
      δₗ (bQ.functor.flip.obj x) β (β' ⊙ₗ n) ≫ β ⊴ₗ δₗ (bQ.functor.flip.obj x) β' n =
      δₗ (bQ.functor.flip.obj x) (β ⊗ β') n ≫ (αₗ β β' ((bQ.functor.obj n).obj x)).hom :=
    (δₗ_associativity (bQ.functor.flip.obj x) β β' n).symm
  rw [hι, hι]
  simp only [Category.assoc]
  rw [hn, hι]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [S.φ_naturality_left_assoc, reassoc_of% hp, S.φ_inv_naturality_middle_assoc]
  simp only [← Functor.map_comp]
  rw [ha]

omit hQl [BimoduleCategory B C N] in
/-- The balancing satisfies the triangle. -/
theorem leftBalancing_triangle (m : M) (q : Q) :
    (ι m (𝟙_ B) q).hom ≫ (S.G.obj m).map (λₗ q).hom = (S.G.map (ρᵣ m).hom).app q := by
  refine eq_of_naturality_of_kelly hQ (S.isRightExactLinear (m ⊙ᵣ 𝟙_ B)) (S.isRightExactLinear m)
    (f := fun q => (ι m (𝟙_ B) q).hom ≫ (S.G.obj m).map (λₗ q).hom)
    (g := fun q => (S.G.map (ρᵣ m).hom).app q)
    (fun {q q'} v => ?_) (fun {q q'} v => (S.G.map (ρᵣ m).hom).naturality v) (fun n x => ?_) q
  · rw [reassoc_of% (hnat m (𝟙_ B) v), Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp, MonoidalLeftAction.actionUnitIso_hom_naturality]
  have hu : δₗ (bQ.functor.flip.obj x) (𝟙_ B) n ≫ (λₗ ((bQ.functor.obj n).obj x)).hom =
      (bQ.functor.map (λₗ n).hom).app x :=
    δₗ_unitality_hom (bQ.functor.flip.obj x) n
  have ht : (bX.functor.map (bP.balancing m (𝟙_ B) n).hom).app x ≫
      (bX.functor.map ((bP.functor.obj m).map (λₗ n).hom)).app x =
      (bX.functor.map ((bP.functor.map (ρᵣ m).hom).app n)).app x := by
    rw [← NatTrans.comp_app, ← Functor.map_comp, bP.triangle]
  rw [hι]
  simp only [Category.assoc, ← Functor.map_comp]
  rw [hu, ← S.φ_inv_naturality_middle, reassoc_of% ht, ← S.φ_naturality_left_assoc,
    Iso.hom_inv_id, Category.comp_id]

end Balancing

/-- Existence of the inverse re-bracketing functor for finitely cocomplete categories. Let
`bQ : N × K → Q` be a relative Deligne–Kelly product and `bP : M × N → P`, `bX : P × K → X`
balanced functors, `bP` and `bQ` of bimodule categories, with `X` finitely cocomplete and the
left action on `Q` right exact linear. Then a `B`-balanced functor `R : M × Q → X` has values
`(m ⊠ n) ⊠ x` at the objects `(m, n ⊠ x)`. -/
theorem exists_isLeftBracketing_of_kelly (hQ : IsRelativeDeligneKellyProduct k bQ)
    (hQl : ∀ β : B, IsRightExactLinear k ((MonoidalLeftAction.curriedAction B Q).obj β))
    (hbP : bP.IsBimoduleBalanced A C) (hbQ : bQ.IsBimoduleBalanced B D) :
    ∃ (R : BalancedFunctor k B M Q X)
      (ψ : ∀ (m : M) (n : N) (x : K), (R.functor.obj m).obj ((bQ.functor.obj n).obj x) ≅
        (bX.functor.obj ((bP.functor.obj m).obj n)).obj x),
      IsLeftBracketing bP bX bQ R ψ := by
  obtain ⟨S⟩ := nonempty_leftBracketingLift_of_kelly (bP := bP) (bX := bX) hQ
    (fun f n c => hbP.2.1 f n c)
  choose ι hnat hι using exists_leftBalancing (S := S) hQ hQl hbP hbQ
  have hflip : ∀ q : Q, IsRightExactLinear k (S.G.flip.obj q) := fun q =>
    isRightExactLinear_flip_obj_of_kelly hQ S.G S.isRightExactLinear (fun n x =>
      TensorCat.IsRightExactLinear.of_iso
        (NatIso.ofComponents (fun m => (S.φ m n x).symm)
          (fun f => S.φ_inv_naturality_left f n x))
        ((bP.isRightExactBilinear.2 n).comp (bX.isRightExactBilinear.2 x))) q
  let R : BalancedFunctor k B M Q X :=
    { functor := S.G
      isRightExactBilinear := ⟨S.isRightExactLinear, hflip⟩
      balancing := fun m β q => ι m β q
      balancing_naturality := fun {m m' β β' q q'} f g h => by
        rw [hnat m' β' h, ← Category.assoc, leftBalancing_naturality hQ hQl ι hnat hι,
          MonoidalLeftAction.actionHom_def, Functor.map_comp]
        simp only [Category.assoc]
      pentagon := fun m β β' q => leftBalancing_pentagon hQ hQl ι hnat hι m β β' q
      triangle := fun m q => leftBalancing_triangle hQ ι hnat hι m q }
  refine ⟨R, S.φ, S.φ_naturality_left, S.φ_naturality_middle, S.φ_naturality_right,
    fun m β n x => ?_, S.φ_balancing⟩
  change (ι m β ((bQ.functor.obj n).obj x)).hom ≫
      (S.G.obj m).map (μₗ (bQ.functor.flip.obj x) β n) ≫ (S.φ m (β ⊙ₗ n) x).hom =
    (S.φ (m ⊙ᵣ β) n x).hom ≫ (bX.functor.map (bP.balancing m β n).hom).app x
  have h1 : (S.G.obj m).map (δₗ (bQ.functor.flip.obj x) β n) ≫
      (S.G.obj m).map (μₗ (bQ.functor.flip.obj x) β n) = 𝟙 _ := by
    rw [← Functor.map_comp, Functor.LeftLinear.δₗ_comp_μₗ, CategoryTheory.Functor.map_id]
  rw [hι]
  simp only [Category.assoc]
  rw [reassoc_of% h1, Iso.inv_hom_id, Category.comp_id]

end Left

end HigherFusion
