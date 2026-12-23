import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.WeakEquivalence
import Mathlib.CategoryTheory.Elements

/-!
# Evaluation of homotopy coherent natural transformations

A homotopy coherent natural transformation `F ⟶ G` is natural only up to the paths that its
components on chains of length one provide. This file shows that evaluation is strictly natural
along a morphism `d ⟶ d'` as soon as the value `G(d')` has only constant paths, for instance when
it is a discrete simplicial set, and it proves the homotopy coherent form of the Yoneda lemma:
for a diagram `F` of discrete simplicial sets that is corepresented by an object `c`, evaluation
at the universal element is a weak homotopy equivalence from the simplicial set of homotopy
coherent natural transformations `F ⟶ G` to `G(c)`.

The homotopy inverse sends a simplex `g` of `G(c)` to the strict transformation
`(p, t) ↦ G(f_p)(g)`, where `f_p : c ⟶ d` is the arrow classifying the element `p` of `F(d)`.
The homotopy from a coherent transformation `φ` to the image of its value is
`(p, t, s) ↦ φ(c ⟶ d₀ ⟶ ⋯ ⟶ dₙ)(e, cone(t, s))` on a chain `d₀ ⟶ ⋯ ⟶ dₙ`, where `e` is the
universal element, the chain is extended by `f_p` and `cone : Δ[n] × Δ[1] ⟶ Δ[n + 1]` contracts
the last face of the simplex onto the vertex `0`.

## Main definitions

* `HigherCat.UniversalElement P c`: a universal element of `P : D ⥤ Type u` at `c`, with the
  arrows classifying the elements of `P`.
* `HigherCat.simplexCone n`: the contraction `Δ[n] ⊗ Δ[1] ⟶ Δ[n + 1]`.

## Main results

* `HigherCat.CoherentFamily.IsCoherent.evalAt_map`, `HigherCat.coherentNat.evalAt_map`: strict
  naturality of evaluation into a value with only constant paths.
* `HigherCat.UniversalElement.isWeakEquivalence_evalAt`: the coherent Yoneda lemma.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u v w

namespace HigherCat

variable {D : Type} [SmallCategory D]

/-- In a simplicial set with only constant paths, the restrictions of a map from a cylinder to
any two ends agree. -/
theorem HasConstantPaths.lift_const_comp_eq {Z K : SSet.{u}} (hZ : HasConstantPaths Z)
    (Φ : Δ[1] ⊗ K ⟶ Z) (c c' : (Δ[1] : SSet.{u}) _⦋0⦌) :
    lift (SSet.const c) (𝟙 K) ≫ Φ = lift (SSet.const c') (𝟙 K) ≫ Φ := by
  conv_lhs => rw [hZ.eq_snd_comp Φ c']
  rw [← Category.assoc, lift_snd, Category.id_comp]

/-- Moving a map of the first factor across a pairing with a constant map. -/
theorem lift_const_whiskerRight {K A A' B C : SSet.{u}} (x : A _⦋0⦌) (L : K ⟶ B) (f : A ⟶ A')
    (ψ : A' ⊗ B ⟶ C) :
    lift (SSet.const (f.app _ x)) L ≫ ψ = lift (SSet.const x) L ≫ (f ▷ B ≫ ψ) := by
  rw [← Category.assoc, lift_whiskerRight, SSet.const_comp]

/-- Moving a map of the second factor across a pairing with a constant map. -/
theorem lift_const_whiskerLeft {K A B B' C : SSet.{u}} (x : A _⦋0⦌) (L : K ⟶ B) (t : B ⟶ B')
    (ψ : A ⊗ B' ⟶ C) :
    lift (SSet.const x) L ≫ (A ◁ t ≫ ψ) = lift (SSet.const x) (L ≫ t) ≫ ψ := by
  rw [← Category.assoc, lift_whiskerLeft]

/-- Splitting off the constant first coordinate of a pairing. -/
theorem lift_const_lift {K A B C : SSet.{u}} (x : A _⦋0⦌) (L : K ⟶ B) (ψ : A ⊗ B ⟶ C) :
    lift (SSet.const x) L ≫ ψ = L ≫ (lift (SSet.const x) (𝟙 B) ≫ ψ) := by
  rw [← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- For a coherent family with values in a diagram `G` whose value at `d'` has only constant
paths, evaluation is strictly natural along a morphism `g : d ⟶ d'`. -/
theorem CoherentFamily.IsCoherent.evalAt_map {F G : D ⥤ SSet.{u}} {K : SSet.{u}}
    {φ : CoherentFamily F G K} (h : φ.IsCoherent) {d d' : D} (g : d ⟶ d')
    (hG : HasConstantPaths (G.obj d')) (x : F.obj d _⦋0⦌) :
    φ.evalAt d' ((F.map g).app _ x) = φ.evalAt d x ≫ G.map g := by
  have h1 := h 0 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (ComposableArrows.mk₁ g)
  have h0 := h 0 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (ComposableArrows.mk₁ g)
  let L : K ⟶ Δ[0] ⊗ K := lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)
  let Φ : Δ[1] ⊗ K ⟶ G.obj d' :=
    lift (SSet.const x) (𝟙 (Δ[1] ⊗ K)) ≫ φ 1 (ComposableArrows.mk₁ g)
  have hid : φ 0 (ComposableArrows.mk₀ d') ≫ G.map (𝟙 d') = φ 0 (ComposableArrows.mk₀ d') :=
    (congrArg (fun t => φ 0 (ComposableArrows.mk₀ d') ≫ t) (G.map_id d')).trans
      (Category.comp_id _)
  have hid' : F.map (𝟙 d) ▷ (Δ[0] ⊗ K) ≫ φ 0 (ComposableArrows.mk₀ d) ≫ G.map g =
      φ 0 (ComposableArrows.mk₀ d) ≫ G.map g :=
    (congrArg (fun t => t ▷ (Δ[0] ⊗ K) ≫ φ 0 (ComposableArrows.mk₀ d) ≫ G.map g)
      (F.map_id d)).trans ((congrArg (fun t => t ≫ φ 0 (ComposableArrows.mk₀ d) ≫ G.map g)
        (MonoidalCategory.id_whiskerRight _ _)).trans (Category.id_comp _))
  have r : ∀ θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌, lift (SSet.const x) L ≫
      (F.obj d ◁ (SSet.stdSimplex.map θ ▷ K) ≫ φ 1 (ComposableArrows.mk₁ g)) =
      lift (SSet.const ((SSet.stdSimplex.map θ).app _
        (SSet.stdSimplex.obj₀Equiv.symm 0))) (𝟙 K) ≫ Φ := by
    intro θ
    refine (lift_const_whiskerLeft x L _ _).trans ((lift_const_lift x _ _).trans ?_)
    congr 1
  have e1 : φ.evalAt d' ((F.map g).app _ x) = lift (SSet.const ((SSet.stdSimplex.map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).app _ (SSet.stdSimplex.obj₀Equiv.symm 0))) (𝟙 K) ≫ Φ :=
    (lift_const_whiskerRight x L (F.map g) (φ 0 (ComposableArrows.mk₀ d'))).trans
      ((congrArg (fun t => lift (SSet.const x) L ≫ (F.map g ▷ (Δ[0] ⊗ K) ≫ t)) hid.symm).trans
        ((congrArg (fun t => lift (SSet.const x) L ≫ t) h1).trans (r _)))
  have e0 : φ.evalAt d x ≫ G.map g = lift (SSet.const ((SSet.stdSimplex.map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).app _ (SSet.stdSimplex.obj₀Equiv.symm 0))) (𝟙 K) ≫ Φ :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun t => lift (SSet.const x) L ≫ t) hid'.symm).trans
        ((congrArg (fun t => lift (SSet.const x) L ≫ t) h0).trans (r _)))
  rw [e1, e0]
  exact hG.lift_const_comp_eq Φ _ _

/-- Evaluation of homotopy coherent natural transformations with values in a diagram `G` is
strictly natural along a morphism `g : d ⟶ d'` when `G(d')` has only constant paths. -/
theorem coherentNat.evalAt_map {F G : D ⥤ SSet.{u}} {d d' : D} (g : d ⟶ d')
    (hG : HasConstantPaths (G.obj d')) (x : F.obj d _⦋0⦌) :
    coherentNat.evalAt (G := G) d' ((F.map g).app _ x) = coherentNat.evalAt d x ≫ G.map g := by
  ext Δ φ
  change SSet.yonedaEquiv (φ.1.evalAt d' _) =
    (G.map g).app _ (SSet.yonedaEquiv (φ.1.evalAt d x))
  rw [φ.2.evalAt_map g hG x]
  exact SSet.yonedaEquiv_comp _ _

/-! ### Maps out of the product with a discrete simplicial set -/

/-- The map out of the product of a discrete simplicial set with `A` given by a family of maps
out of `A`, one for each element of the type. -/
def discreteDesc {S : Type u} {A Y : SSet.{u}} (g : S → (A ⟶ Y)) : discrete.obj S ⊗ A ⟶ Y where
  app m := ↾fun p => (g p.1).app m p.2
  naturality m m' f := by
    ext p
    exact NatTrans.naturality_apply (g p.1) f p.2

/-- The restriction of the map given by a family to the copy of `A` at the element `p` is the
member of the family at `p`. -/
theorem lift_const_discreteDesc {S : Type u} {A Y : SSet.{u}} (g : S → (A ⟶ Y)) (p : S) :
    lift (SSet.const (X := A) (Y := discrete.obj S) p) (𝟙 A) ≫ discreteDesc g = g p := by
  ext m a
  rfl

/-- Two maps out of the product of a discrete simplicial set with `A` agree when their
restrictions to the copies of `A` at all elements agree. -/
theorem discrete_tensor_hom_ext {S : Type u} {A Y : SSet.{u}} {ψ ψ' : discrete.obj S ⊗ A ⟶ Y}
    (h : ∀ p : S, lift (SSet.const (X := A) (Y := discrete.obj S) p) (𝟙 A) ≫ ψ =
      lift (SSet.const p) (𝟙 A) ≫ ψ') : ψ = ψ' := by
  ext m ⟨p, a⟩
  exact congrFun (congrArg (fun t => (t.app m : A.obj m → Y.obj m)) (h p)) a

/-- The map `Δ[m] ⟶ Y` of a simplex in the image of a constant map is constant. -/
theorem yonedaEquiv_symm_const_app {X Y : SSet.{u}} (y : Y _⦋0⦌) (Δ : SimplexCategoryᵒᵖ)
    (x : X.obj Δ) : SSet.yonedaEquiv.symm ((SSet.const (X := X) y).app Δ x) = SSet.const y := by
  change SSet.yonedaEquiv.symm (Y.map (Δ.unop.const _ 0).op y) = _
  rw [← SSet.yonedaEquiv_symm_naturality_left, SSet.yonedaEquiv_symm_zero, SSet.comp_const]

/-! ### The cone contraction of the simplices -/

/-- The cone contraction `Δ[n] ⊗ Δ[1] ⟶ Δ[n + 1]`: a pair of a simplex `t` of `Δ[n]` and a
simplex `s` of `Δ[1]` goes to the simplex of `Δ[n + 1]` that is the vertex `0` where `s` is `0`
and the shift `t + 1` of `t` where `s` is `1`. At the end `0` of the interval it is constant at
the vertex `0`, and at the end `1` it is the face opposite to the vertex `0`. -/
def simplexCone (n : ℕ) : (Δ[n] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[n + 1] where
  app m := ↾fun x => SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i => if (SSet.stdSimplex.objEquiv x.2).toOrderHom i = 0 then 0
      else ((SSet.stdSimplex.objEquiv x.1).toOrderHom i).succ, by
      intro i j h
      have h2 := (SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone h
      have h1 := (SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone h
      dsimp only
      split_ifs with hi hj hj
      · exact le_rfl
      · exact Fin.zero_le _
      · rw [hj] at h2
        exact absurd (le_antisymm h2 (Fin.zero_le _)) hi
      · exact Fin.succ_le_succ_iff.2 h1⟩)
  naturality m m' θ := by
    ext x
    rfl

/-- The function `Fin (k + 2) → Fin (n + 2)` that fixes `0` and is the shift of `θ` by one on
the other elements. -/
def shiftHomFun {k n : ℕ} (θ : Fin (k + 1) → Fin (n + 1)) : Fin (k + 1 + 1) → Fin (n + 1 + 1)
  | ⟨0, _⟩ => 0
  | ⟨i + 1, hi⟩ => (θ ⟨i, Nat.lt_of_succ_lt_succ hi⟩).succ

/-- The shift of a monotone function is monotone. -/
theorem shiftHomFun_monotone {k n : ℕ} {θ : Fin (k + 1) → Fin (n + 1)} (hθ : Monotone θ) :
    Monotone (shiftHomFun θ) := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩ h
  cases i with
  | zero => exact Fin.zero_le _
  | succ i =>
    cases j with
    | zero => exact absurd h (by simp)
    | succ j =>
      exact Fin.succ_le_succ_iff.2 (hθ (by simpa [Fin.le_def] using h))

/-- The simplicial operator `⦋k + 1⦌ ⟶ ⦋n + 1⦌` that fixes `0` and is the shift of
`θ : ⦋k⦌ ⟶ ⦋n⦌` by one on the other elements. -/
def shiftHom {k n : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) : ⦋k + 1⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.Hom.mk ⟨shiftHomFun θ.toOrderHom, shiftHomFun_monotone θ.toOrderHom.monotone⟩

/-- The cone contraction is natural in the simplex: a simplicial operator `θ` on the base of the
cone corresponds to its shift on the cone. -/
theorem whiskerRight_simplexCone {k n : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) :
    (SSet.stdSimplex.map θ ▷ (Δ[1] : SSet.{u})) ≫ simplexCone n =
      simplexCone k ≫ SSet.stdSimplex.map (shiftHom θ) := by
  ext m x
  induction m using Opposite.rec with | _ m => ?_
  induction m using SimplexCategory.rec with | _ m => ?_
  ext i
  change ((if (SSet.stdSimplex.objEquiv x.2).toOrderHom i = 0 then (0 : Fin (n + 1 + 1))
      else (θ.toOrderHom ((SSet.stdSimplex.objEquiv x.1).toOrderHom i)).succ :
        Fin (n + 1 + 1)) : ℕ) =
    (shiftHomFun θ.toOrderHom (if (SSet.stdSimplex.objEquiv x.2).toOrderHom i = 0 then 0
      else ((SSet.stdSimplex.objEquiv x.1).toOrderHom i).succ) : Fin (n + 1 + 1))
  split_ifs with h
  · rfl
  · rfl

/-- At the end `0` of the interval the cone contraction is constant at the vertex `0`. -/
theorem whiskerLeft_const_zero_simplexCone (n : ℕ) (K : SSet.{u}) :
    (Δ[n] ◁ (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : K ⟶ Δ[1])) ≫ simplexCone n =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) := by
  ext m x
  induction m using Opposite.rec with | _ m => ?_
  induction m using SimplexCategory.rec with | _ m => ?_
  ext i
  rfl

/-- At the end `1` of the interval the cone contraction is the face opposite to the
vertex `0`. -/
theorem whiskerLeft_const_one_simplexCone (n : ℕ) (K : SSet.{u}) :
    (Δ[n] ◁ (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : K ⟶ Δ[1])) ≫ simplexCone n =
      fst _ _ ≫ SSet.stdSimplex.map (SimplexCategory.δ 0) := by
  ext m x
  induction m using Opposite.rec with | _ m => ?_
  induction m using SimplexCategory.rec with | _ m => ?_
  ext i
  rfl

/-- The cone contraction along a map `u : K ⟶ Δ[1]` of a parameter object, keeping the
parameter: the map `(t, κ) ↦ (cone (t, u κ), κ)`. -/
def simplexConeLift (n : ℕ) {K : SSet.{u}} (u : K ⟶ Δ[1]) : Δ[n] ⊗ K ⟶ Δ[n + 1] ⊗ K :=
  lift ((Δ[n] ◁ u) ≫ simplexCone n) (snd Δ[n] K)

/-- The parametrised cone contraction is natural in the simplex. -/
theorem whiskerRight_simplexConeLift {k n : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) {K : SSet.{u}} (u : K ⟶ Δ[1]) :
    (SSet.stdSimplex.map θ ▷ K) ≫ simplexConeLift n u =
      simplexConeLift k u ≫ (SSet.stdSimplex.map (shiftHom θ) ▷ K) := by
  rw [simplexConeLift, simplexConeLift, comp_lift, lift_whiskerRight, whiskerRight_snd,
    ← whisker_exchange_assoc, whiskerRight_simplexCone, Category.assoc]

/-- The parametrised cone contraction is natural in the parameter object. -/
theorem whiskerLeft_simplexConeLift (n : ℕ) {K K' : SSet.{u}} (κ : K' ⟶ K) (u : K ⟶ Δ[1]) :
    (Δ[n] ◁ κ) ≫ simplexConeLift n u = simplexConeLift n (κ ≫ u) ≫ (Δ[n + 1] ◁ κ) := by
  rw [simplexConeLift, simplexConeLift, comp_lift, lift_whiskerLeft, whiskerLeft_snd,
    ← MonoidalCategory.whiskerLeft_comp_assoc]

/-- Along the constant map at the end `0` of the interval, the parametrised cone contraction
factors through the vertex `0` of `Δ[n + 1]`. -/
theorem simplexConeLift_const_zero (n : ℕ) (K : SSet.{u}) :
    simplexConeLift n (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : K ⟶ Δ[1]) =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (snd Δ[n] K) ≫
        (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) ▷ K) := by
  rw [simplexConeLift, whiskerLeft_const_zero_simplexCone, lift_whiskerRight, SSet.const_comp]
  rfl

/-- Along the constant map at the end `1` of the interval, the parametrised cone contraction
is the face opposite to the vertex `0`. -/
theorem simplexConeLift_const_one (n : ℕ) (K : SSet.{u}) :
    simplexConeLift n (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : K ⟶ Δ[1]) =
      SSet.stdSimplex.map (SimplexCategory.δ 0) ▷ K := by
  rw [simplexConeLift, whiskerLeft_const_one_simplexCone]
  apply CartesianMonoidalCategory.hom_ext <;> simp

/-! ### Chains with a new first arrow -/

/-- In the chain `X ⟶ d₀ ⟶ ⋯ ⟶ dₙ` obtained by putting `f : X ⟶ d₀` in front of a chain `σ`,
the arrow from `X` to `d_j` is `f` followed by the arrow `d₀ ⟶ d_j` of `σ`. -/
theorem precomp_map_zero_succ {n : ℕ} (σ : ComposableArrows D n) {X : D} (f : X ⟶ σ.left)
    (j : ℕ) (hj : j + 1 < n + 1 + 1) :
    ComposableArrows.Precomp.map σ f 0 ⟨j + 1, hj⟩ (Fin.zero_le _) = f ≫ σ.map' 0 j := by
  cases j with
  | zero =>
    change f = f ≫ σ.map (𝟙 _)
    rw [σ.map_id, Category.comp_id]
  | succ j => rfl

/-- Restricting the chain `X ⟶ d₀ ⟶ ⋯ ⟶ dₙ` along the shift of a simplicial operator `θ`
gives the restriction of the chain `d₀ ⟶ ⋯ ⟶ dₙ` along `θ`, with the composite arrow
`X ⟶ d₀ ⟶ d_{θ 0}` in front. -/
theorem nerve_map_shiftHom_precomp {k n : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) (σ : ComposableArrows D n) {X : D}
    (f : X ⟶ σ.left) :
    (nerve D).map (shiftHom θ).op (σ.precomp f) =
      ((nerve D).map θ.op σ).precomp (f ≫ σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))) := by
  refine ComposableArrows.ext_succ rfl rfl ?_
  refine (precomp_map_zero_succ σ f (θ.toOrderHom 0).val
    (Nat.succ_lt_succ (θ.toOrderHom 0).isLt)).trans ?_
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The arrows `d₀ ⟶ d_i ⟶ d_j ⟶ dₙ` of a chain compose to its total arrow. -/
theorem map_comp_map_comp_map {n : ℕ} (σ : ComposableArrows D n) {i j : Fin (n + 1)}
    (hi : 0 ≤ i) (hij : i ≤ j) (hj : j ≤ Fin.last n) :
    σ.map (homOfLE hi) ≫ σ.map (homOfLE hij) ≫ σ.map (homOfLE hj) = σ.hom := by
  rw [← σ.map_comp, ← σ.map_comp]
  rfl

/-- The coherence identity of a coherent family, with the restricted chain replaced by an equal
chain `τ` and the two arrows by their transports. -/
theorem CoherentFamily.IsCoherent.eq_of_eq {F G : D ⥤ SSet.{u}} {K : SSet.{u}}
    {φ : CoherentFamily F G K} (h : φ.IsCoherent)
    {k n : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) (σ : ComposableArrows D n) {τ : ComposableArrows D k}
    (e : (nerve D).map θ.op σ = τ) (a : σ.left ⟶ τ.left) (b : τ.right ⟶ σ.right)
    (ha : a = σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))) ≫
      eqToHom (congrArg ComposableArrows.left e))
    (hb : b = eqToHom (congrArg ComposableArrows.right e.symm) ≫
      σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k))))) :
    F.map a ▷ (Δ[k] ⊗ K) ≫ φ k τ ≫ G.map b =
      F.obj σ.left ◁ (SSet.stdSimplex.map θ ▷ K) ≫ φ n σ := by
  subst e
  have ha' : a = σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))) := ha.trans (Category.comp_id _)
  have hb' : b = σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k)))) :=
    hb.trans (Category.id_comp _)
  subst ha' hb'
  exact h k n θ σ

/-- A family out of a diagram of discrete simplicial sets is coherent as soon as the coherence
identities hold on the copies of the simplices at every element `p` of the diagram. -/
theorem CoherentFamily.isCoherent_of_fibres {P : D ⥤ Type u} {G : D ⥤ SSet.{u}} {K : SSet.{u}}
    {φ : CoherentFamily (P ⋙ discrete) G K}
    (h : ∀ (k n : ℕ) (θ : ⦋k⦌ ⟶ ⦋n⦌) (σ : ComposableArrows D n) (p : P.obj σ.left),
      (lift (SSet.const (Y := discrete.obj (P.obj (σ.obj (θ.toOrderHom 0))))
          (P.map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))) p)) (𝟙 (Δ[k] ⊗ K)) ≫
        φ k ((nerve D).map θ.op σ)) ≫
          G.map (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k))))) =
        (SSet.stdSimplex.map θ ▷ K) ≫
          lift (SSet.const (Y := discrete.obj (P.obj σ.left)) p) (𝟙 (Δ[n] ⊗ K)) ≫ φ n σ) :
    φ.IsCoherent := by
  intro k n θ σ
  refine discrete_tensor_hom_ext fun p => ?_
  have hL := lift_const_whiskerRight (K := Δ[k] ⊗ K) (A := discrete.obj (P.obj σ.left))
    (A' := discrete.obj (P.obj (σ.obj (θ.toOrderHom 0)))) p (𝟙 (Δ[k] ⊗ K))
    ((P ⋙ discrete).map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))))
    (φ k ((nerve D).map θ.op σ) ≫
      G.map (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k))))))
  have hR := (lift_const_whiskerLeft (K := Δ[k] ⊗ K) (A := discrete.obj (P.obj σ.left)) p
    (𝟙 (Δ[k] ⊗ K)) (SSet.stdSimplex.map θ ▷ K) (φ n σ)).trans
      (lift_const_lift (A := discrete.obj (P.obj σ.left)) p
        (𝟙 (Δ[k] ⊗ K) ≫ SSet.stdSimplex.map θ ▷ K) (φ n σ))
  refine hL.symm.trans (Eq.trans ?_ hR.symm)
  refine (Category.assoc _ _ _).symm.trans ((h k n θ σ p).trans ?_)
  rw [Category.id_comp]

/-! ### Universal elements and the coherent Yoneda lemma -/

/-- A universal element of a functor `P : C ⥤ Type u` on a category of any size at an object `c`:
an element `elt` of `P(c)` such that every element `p` of every `P(d)` is the image of `elt` under
exactly one arrow `c ⟶ d`, the arrow `arrow p`. -/
structure UniversalElement {C : Type w} [Category.{v} C] (P : C ⥤ Type u) (c : C) where
  /-- The universal element. -/
  elt : P.obj c
  /-- The arrow out of `c` that classifies an element of `P`. -/
  arrow : ∀ {d : C}, P.obj d → (c ⟶ d)
  /-- The classifying arrow of `p` carries the universal element to `p`. -/
  map_arrow : ∀ {d : C} (p : P.obj d), P.map (arrow p) elt = p
  /-- An arrow out of `c` classifies the image of the universal element. -/
  arrow_map : ∀ {d : C} (f : c ⟶ d), arrow (P.map f elt) = f

namespace UniversalElement

section

variable {C : Type w} [Category.{v} C] {P : C ⥤ Type u} {c : C} (w : UniversalElement P c)

/-- A universal element is an initial object of Mathlib's category of elements. -/
def isInitial : Limits.IsInitial (P.elementsMk c w.elt) :=
  Limits.IsInitial.ofUniqueHom
    (fun Y => CategoryOfElements.homMk (P.elementsMk c w.elt) Y (w.arrow Y.2) (w.map_arrow Y.2))
    fun _ m => Subtype.ext ((congrArg w.arrow m.2.symm).trans (w.arrow_map m.1)).symm

/-- The classifying arrow of the image of an element under `a` is the classifying arrow of the
element followed by `a`. -/
theorem arrow_map_apply {d d' : C} (a : d ⟶ d') (p : P.obj d) :
    w.arrow (P.map a p) = w.arrow p ≫ a := by
  have h : P.map a p = P.map (w.arrow p ≫ a) w.elt := by
    rw [P.map_comp]
    exact congrArg (P.map a) (w.map_arrow p).symm
  rw [h, w.arrow_map]

/-- The universal element is classified by the identity. -/
theorem arrow_elt : w.arrow w.elt = 𝟙 c := by
  have h : w.elt = P.map (𝟙 c) w.elt := by
    rw [P.map_id]
    rfl
  conv_lhs => rw [h]
  exact w.arrow_map _

end

variable {P : D ⥤ Type u} {c : D} (w : UniversalElement P c) {G : D ⥤ SSet.{u}} {K : SSet.{u}}

/-- The strict family with a given value at the universal element: for a map `g : K ⟶ G(c)`,
the family that sends an element `p` of `P(d₀)` and a chain `d₀ ⟶ ⋯ ⟶ dₙ` to `g` followed by
the image under `G` of the arrow `c ⟶ d₀ ⟶ dₙ`, where `c ⟶ d₀` classifies `p`. -/
def sect (g : K ⟶ G.obj c) : CoherentFamily (P ⋙ discrete) G K :=
  fun _ σ => discreteDesc fun p => snd _ _ ≫ g ≫ G.map (w.arrow p ≫ σ.hom)

/-- The restriction of the strict family of `g` to the copy of the simplex at `p`. -/
theorem lift_const_sect (g : K ⟶ G.obj c) (n : ℕ) (σ : ComposableArrows D n)
    (p : P.obj σ.left) :
    lift (SSet.const (Y := discrete.obj (P.obj σ.left)) p) (𝟙 (Δ[n] ⊗ K)) ≫ w.sect g n σ =
      snd Δ[n] K ≫ g ≫ G.map (w.arrow p ≫ σ.hom) :=
  lift_const_discreteDesc _ p

/-- The strict family of a map `g : K ⟶ G(c)` is coherent. -/
theorem sect_isCoherent (g : K ⟶ G.obj c) : (w.sect g).IsCoherent := by
  refine CoherentFamily.isCoherent_of_fibres fun k n θ σ p => ?_
  refine (congrArg (· ≫ G.map _) (w.lift_const_sect g k ((nerve D).map θ.op σ) _)).trans
    (Eq.trans ?_ (congrArg (_ ≫ ·) (w.lift_const_sect g n σ p)).symm)
  have e : (w.arrow (P.map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))) p) ≫
      ((nerve D).map θ.op σ).hom) ≫
        σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k)))) = w.arrow p ≫ σ.hom :=
    (congrArg (fun t => (t ≫ ((nerve D).map θ.op σ).hom) ≫
      σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k))))) (w.arrow_map_apply _ p)).trans
      ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
        (congrArg (w.arrow p ≫ ·) (map_comp_map_comp_map σ (Fin.zero_le _)
          (θ.toOrderHom.monotone (Fin.zero_le (Fin.last k))) (Fin.le_last _)))))
  simp only [Category.assoc, whiskerRight_snd_assoc]
  exact congrArg (fun t => snd Δ[k] K ≫ g ≫ t) ((G.map_comp _ _).symm.trans (congrArg G.map e))

/-- The strict family is natural in the parameter object. -/
theorem sect_comap {K' : SSet.{u}} (κ : K' ⟶ K) (g : K ⟶ G.obj c) :
    (w.sect g).comap κ = w.sect (G := G) (κ ≫ g) := by
  funext n σ
  refine discrete_tensor_hom_ext fun p => ?_
  refine (lift_const_whiskerLeft (A := discrete.obj (P.obj σ.left)) p (𝟙 (Δ[n] ⊗ K'))
    (Δ[n] ◁ κ) (w.sect g n σ)).trans ?_
  refine (lift_const_lift (A := discrete.obj (P.obj σ.left)) p _ _).trans ?_
  refine (congrArg (_ ≫ ·) (w.lift_const_sect g n σ p)).trans ?_
  refine Eq.trans ?_ (w.lift_const_sect (κ ≫ g) n σ p).symm
  rw [Category.id_comp, whiskerLeft_snd_assoc, Category.assoc]

/-- The value of the strict family of `g` at the universal element is `g`. -/
theorem evalAt_sect (g : K ⟶ G.obj c) : (w.sect g).evalAt c w.elt = g := by
  refine (lift_const_lift (A := discrete.obj (P.obj c)) w.elt _ _).trans ?_
  refine (congrArg (_ ≫ ·) (w.lift_const_sect g 0 (ComposableArrows.mk₀ c) w.elt)).trans ?_
  have e : w.arrow w.elt ≫ (ComposableArrows.mk₀ c).hom = 𝟙 c :=
    (Category.comp_id _).trans w.arrow_elt
  rw [lift_snd_assoc]
  exact (Category.id_comp _).trans ((congrArg (fun t => g ≫ G.map t) e).trans
    ((congrArg (g ≫ ·) (G.map_id c)).trans (Category.comp_id g)))

/-- The contraction of a family `φ` onto its value at the universal element, along a map
`u : K ⟶ Δ[1]`: an element `p` of `P(d₀)` and a chain `d₀ ⟶ ⋯ ⟶ dₙ` go to the map of `φ` on
the chain `c ⟶ d₀ ⟶ ⋯ ⟶ dₙ`, whose first arrow classifies `p`, at the universal element and
on the cone contraction of the simplex along `u`. -/
def contract (φ : CoherentFamily (P ⋙ discrete) G K) (u : K ⟶ Δ[1]) :
    CoherentFamily (P ⋙ discrete) G K :=
  fun n σ => discreteDesc fun p =>
    lift (SSet.const (Y := discrete.obj (P.obj c)) w.elt) (simplexConeLift n u) ≫
      φ (n + 1) (σ.precomp (w.arrow p))

/-- The restriction of the contraction of `φ` to the copy of the simplex at `p`. -/
theorem lift_const_contract (φ : CoherentFamily (P ⋙ discrete) G K) (u : K ⟶ Δ[1]) (n : ℕ)
    (σ : ComposableArrows D n) (p : P.obj σ.left) :
    lift (SSet.const (Y := discrete.obj (P.obj σ.left)) p) (𝟙 (Δ[n] ⊗ K)) ≫
        w.contract φ u n σ =
      lift (SSet.const (Y := discrete.obj (P.obj c)) w.elt) (simplexConeLift n u) ≫
        φ (n + 1) (σ.precomp (w.arrow p)) :=
  lift_const_discreteDesc (Y := G.obj σ.right) _ p

/-- The contraction of a coherent family is coherent. -/
theorem contract_isCoherent {φ : CoherentFamily (P ⋙ discrete) G K} (h : φ.IsCoherent)
    (u : K ⟶ Δ[1]) : (w.contract φ u).IsCoherent := by
  refine CoherentFamily.isCoherent_of_fibres fun k n θ σ p => ?_
  refine (congrArg (· ≫ G.map _) (w.lift_const_contract φ u k ((nerve D).map θ.op σ) _)).trans
    (Eq.trans ?_ (congrArg (_ ≫ ·) (w.lift_const_contract φ u n σ p)).symm)
  have key := h.eq_of_eq (shiftHom θ) (σ.precomp (w.arrow p))
    (nerve_map_shiftHom_precomp θ σ (w.arrow p)) (𝟙 c)
    (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k)))))
    (Category.comp_id (𝟙 c)).symm (Category.id_comp _).symm
  have e4 : lift (SSet.const (Y := discrete.obj (P.obj c)) w.elt) (simplexConeLift k u) ≫
      (discrete.obj (P.obj c) ◁ (SSet.stdSimplex.map (shiftHom θ) ▷ K)) =
      (SSet.stdSimplex.map θ ▷ K) ≫
        lift (SSet.const (Y := discrete.obj (P.obj c)) w.elt) (simplexConeLift n u) := by
    rw [lift_whiskerLeft, comp_lift, SSet.comp_const, whiskerRight_simplexConeLift]
  have e5 : (P ⋙ discrete).map (𝟙 c) ▷ (Δ[k + 1] ⊗ K) = 𝟙 _ := by
    rw [CategoryTheory.Functor.map_id, MonoidalCategory.id_whiskerRight]
  have r1 := congrArg (fun f => (lift (SSet.const (Y := discrete.obj (P.obj c)) w.elt)
      (simplexConeLift k u) ≫
        φ (k + 1) (ComposableArrows.precomp (n := k) ((nerve D).map θ.op σ) f)) ≫
          G.map (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k))))))
    (w.arrow_map_apply (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))) p)
  have r2 := congrArg (fun t => lift (SSet.const (Y := discrete.obj (P.obj c)) w.elt)
      (simplexConeLift k u) ≫ t) (key.symm.trans ((congrArg (· ≫ φ (k + 1)
        (ComposableArrows.precomp (n := k) ((nerve D).map θ.op σ) (w.arrow p ≫ σ.map (homOfLE
          (Fin.zero_le (θ.toOrderHom 0))))) ≫ G.map (σ.map (homOfLE (Fin.le_last (θ.toOrderHom
            (Fin.last k)))))) e5).trans (Category.id_comp _)))
  have r3 := congrArg (· ≫ φ (n + 1) (σ.precomp (w.arrow p))) e4
  exact r1.trans ((Category.assoc _ _ _).trans (r2.symm.trans ((Category.assoc _ _ _).symm.trans
    (r3.trans (Category.assoc _ _ _)))))

/-- The contraction is natural in the parameter object. -/
theorem contract_comap {K' : SSet.{u}} (κ : K' ⟶ K) (φ : CoherentFamily (P ⋙ discrete) G K)
    (u : K ⟶ Δ[1]) : (w.contract φ u).comap κ = w.contract (φ.comap κ) (κ ≫ u) := by
  funext n σ
  refine discrete_tensor_hom_ext fun p => ?_
  refine (lift_const_whiskerLeft (A := discrete.obj (P.obj σ.left)) p (𝟙 (Δ[n] ⊗ K'))
    (Δ[n] ◁ κ) (w.contract φ u n σ)).trans ?_
  refine (lift_const_lift (A := discrete.obj (P.obj σ.left)) p _ _).trans ?_
  refine (congrArg (_ ≫ ·) (w.lift_const_contract φ u n σ p)).trans ?_
  refine Eq.trans ?_ (w.lift_const_contract (φ.comap κ) (κ ≫ u) n σ p).symm
  have e : lift (SSet.const (Y := discrete.obj (P.obj c)) w.elt) (simplexConeLift n (κ ≫ u)) ≫
      (discrete.obj (P.obj c) ◁ (Δ[n + 1] ◁ κ)) =
      (𝟙 (Δ[n] ⊗ K') ≫ Δ[n] ◁ κ) ≫
        lift (SSet.const (Y := discrete.obj (P.obj c)) w.elt) (simplexConeLift n u) := by
    rw [Category.id_comp, lift_whiskerLeft, comp_lift, SSet.comp_const,
      whiskerLeft_simplexConeLift]
  exact ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ φ (n + 1) (σ.precomp (w.arrow p))) e.symm)).trans (Category.assoc _ _ _)

/-- At the end `0` of the interval, the contraction of a coherent family is the strict family
of its value at the universal element. -/
theorem contract_const_zero {φ : CoherentFamily (P ⋙ discrete) G K} (h : φ.IsCoherent) :
    w.contract φ (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) =
      w.sect (φ.evalAt c w.elt) := by
  funext n σ
  refine discrete_tensor_hom_ext fun p => ?_
  refine (w.lift_const_contract φ _ n σ p).trans ?_
  refine Eq.trans ?_ (w.lift_const_sect _ n σ p).symm
  have key := h.eq_of_eq (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) (σ.precomp (w.arrow p))
    (τ := ComposableArrows.mk₀ c) (ComposableArrows.ext₀ rfl) (𝟙 c) (w.arrow p ≫ σ.hom)
    (Category.comp_id (𝟙 c)).symm
    ((Category.id_comp _).trans (precomp_map_zero_succ σ (w.arrow p) n (Nat.lt_succ_self _))).symm
  have e1 : lift (SSet.const (Y := discrete.obj (P.obj c)) w.elt)
      (simplexConeLift n (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : K ⟶ Δ[1])) =
      lift (SSet.const (Y := discrete.obj (P.obj c)) w.elt)
        (lift (SSet.const (Y := Δ[0]) (SSet.stdSimplex.obj₀Equiv.symm 0)) (snd Δ[n] K)) ≫
        (discrete.obj (P.obj c) ◁
          (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) ▷ K)) := by
    rw [simplexConeLift_const_zero, lift_whiskerLeft]
  have e5 : (P ⋙ discrete).map (𝟙 c) ▷ (Δ[0] ⊗ K) = 𝟙 _ := by
    rw [CategoryTheory.Functor.map_id, MonoidalCategory.id_whiskerRight]
  have e6 : snd Δ[n] K ≫ lift (SSet.const (Y := discrete.obj (P.obj c)) w.elt)
      (lift (SSet.const (Y := Δ[0]) (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)) =
      lift (SSet.const (Y := discrete.obj (P.obj c)) w.elt)
        (lift (SSet.const (Y := Δ[0]) (SSet.stdSimplex.obj₀Equiv.symm 0)) (snd Δ[n] K)) := by
    rw [comp_lift, SSet.comp_const, comp_lift, SSet.comp_const, Category.comp_id]
  have r1 := congrArg (· ≫ φ (n + 1) (σ.precomp (w.arrow p))) e1
  have r2 := congrArg (fun t => lift (SSet.const (Y := discrete.obj (P.obj c)) w.elt)
      (lift (SSet.const (Y := Δ[0]) (SSet.stdSimplex.obj₀Equiv.symm 0)) (snd Δ[n] K)) ≫ t)
    (key.symm.trans ((congrArg (· ≫ φ 0 (ComposableArrows.mk₀ c) ≫
      G.map (w.arrow p ≫ σ.hom)) e5).trans (Category.id_comp _)))
  have r3 := (congrArg (snd Δ[n] K ≫ ·) (Category.assoc (lift (SSet.const
      (Y := discrete.obj (P.obj c)) w.elt) (lift (SSet.const (Y := Δ[0])
        (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 K))) (φ 0 (ComposableArrows.mk₀ c))
          (G.map (w.arrow p ≫ σ.hom)))).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ φ 0 (ComposableArrows.mk₀ c) ≫
      G.map (w.arrow p ≫ σ.hom)) e6))
  exact r1.trans ((Category.assoc _ _ _).trans (r2.trans r3.symm))

/-- At the end `1` of the interval, the contraction of a coherent family is the family. -/
theorem contract_const_one {φ : CoherentFamily (P ⋙ discrete) G K} (h : φ.IsCoherent) :
    w.contract φ (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) = φ := by
  funext n σ
  refine discrete_tensor_hom_ext fun p => ?_
  refine (w.lift_const_contract φ _ n σ p).trans ?_
  have key := h.eq_of_eq (SimplexCategory.δ (0 : Fin (n + 2))) (σ.precomp (w.arrow p))
    (τ := σ) rfl (w.arrow p) (𝟙 _) (Category.comp_id _).symm
    ((Category.id_comp _).trans (σ.map_id _)).symm
  have e1 : lift (SSet.const (Y := discrete.obj (P.obj c)) w.elt)
      (simplexConeLift n (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : K ⟶ Δ[1])) =
      lift (SSet.const (Y := discrete.obj (P.obj c)) w.elt) (𝟙 (Δ[n] ⊗ K)) ≫
        (discrete.obj (P.obj c) ◁ (SSet.stdSimplex.map (SimplexCategory.δ 0) ▷ K)) := by
    rw [simplexConeLift_const_one, lift_whiskerLeft, Category.id_comp]
  have r1 := congrArg (· ≫ φ (n + 1) (σ.precomp (w.arrow p))) e1
  have r2 := congrArg (fun t => lift (SSet.const (Y := discrete.obj (P.obj c)) w.elt)
      (𝟙 (Δ[n] ⊗ K)) ≫ t) key.symm
  have r3 := lift_const_whiskerRight (K := Δ[n] ⊗ K) (A := discrete.obj (P.obj c))
    (A' := discrete.obj (P.obj σ.left)) w.elt (𝟙 (Δ[n] ⊗ K)) ((P ⋙ discrete).map (w.arrow p))
    (φ n σ ≫ G.map (𝟙 σ.right))
  have r4 : lift (SSet.const (Y := discrete.obj (P.obj σ.left)) (P.map (w.arrow p) w.elt))
      (𝟙 (Δ[n] ⊗ K)) ≫ φ n σ ≫ G.map (𝟙 σ.right) =
      lift (SSet.const (Y := discrete.obj (P.obj σ.left)) p) (𝟙 (Δ[n] ⊗ K)) ≫ φ n σ := by
    rw [w.map_arrow p, G.map_id, Category.comp_id]
  exact r1.trans ((Category.assoc _ _ _).trans (r2.trans (r3.symm.trans r4)))

/-- The section of evaluation at the universal element: a simplex of `G(c)` goes to its strict
family. -/
def coherentNatSection (G : D ⥤ SSet.{u}) : G.obj c ⟶ coherentNat (P ⋙ discrete) G where
  app Δ := ↾fun y => ⟨w.sect (SSet.yonedaEquiv.symm y), w.sect_isCoherent _⟩
  naturality Δ Δ' f := by
    refine ConcreteCategory.hom_ext _ _ fun y => Subtype.ext ?_
    change w.sect (SSet.yonedaEquiv.symm ((G.obj c).map f y)) =
      (w.sect (SSet.yonedaEquiv.symm y)).comap (SSet.stdSimplex.map f.unop)
    rw [w.sect_comap, SSet.yonedaEquiv_symm_naturality_left]
    rfl

/-- The contraction of the simplicial set of homotopy coherent natural transformations onto
the image of the section, as a map from the cylinder. -/
def coherentNatContraction (G : D ⥤ SSet.{u}) :
    coherentNat (P ⋙ discrete) G ⊗ Δ[1] ⟶ coherentNat (P ⋙ discrete) G where
  app Δ := ↾fun x =>
    ⟨w.contract x.1.1 (SSet.yonedaEquiv.symm x.2), w.contract_isCoherent x.1.2 _⟩
  naturality Δ Δ' f := by
    refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
    change w.contract (x.1.1.comap (SSet.stdSimplex.map f.unop))
        (SSet.yonedaEquiv.symm ((Δ[1] : SSet.{u}).map f x.2)) =
      (w.contract x.1.1 (SSet.yonedaEquiv.symm x.2)).comap (SSet.stdSimplex.map f.unop)
    rw [w.contract_comap, SSet.yonedaEquiv_symm_naturality_left]
    rfl

/-- The section followed by evaluation at the universal element is the identity. -/
theorem coherentNatSection_evalAt (G : D ⥤ SSet.{u}) :
    w.coherentNatSection G ≫ coherentNat.evalAt c w.elt = 𝟙 (G.obj c) := by
  ext Δ y
  change SSet.yonedaEquiv ((w.sect (SSet.yonedaEquiv.symm y)).evalAt c w.elt) = y
  rw [w.evalAt_sect, Equiv.apply_symm_apply]

/-- **Coherent Yoneda lemma**: for a functor `P : D ⥤ Type u` with a universal element at `c`
and a diagram `G` of simplicial sets, evaluation at the universal element is a weak homotopy
equivalence from the simplicial set of homotopy coherent natural transformations out of the
diagram of discrete simplicial sets of `P` to `G(c)`. It has a section, and the composite of
evaluation and the section is homotopic to the identity. -/
theorem isWeakEquivalence_evalAt (G : D ⥤ SSet.{u}) :
    IsWeakEquivalence (coherentNat.evalAt (F := P ⋙ discrete) (G := G) c w.elt) := by
  refine isWeakEquivalence_of_homotopyInverse _ (w.coherentNatSection G) ?_ ?_
  · refine HomotopyClass.mk_eq_of_homotopy ?_
    exact
      { h := w.coherentNatContraction G
        h₀ := by
          ext Δ φ
          refine Subtype.ext ?_
          change w.contract φ.1 (SSet.yonedaEquiv.symm
              ((SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)).app Δ φ)) =
            w.sect (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (φ.1.evalAt c w.elt)))
          rw [yonedaEquiv_symm_const_app, w.contract_const_zero φ.2, Equiv.symm_apply_apply]
        h₁ := by
          ext Δ φ
          refine Subtype.ext ?_
          change w.contract φ.1 (SSet.yonedaEquiv.symm
              ((SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)).app Δ φ)) = φ.1
          rw [yonedaEquiv_symm_const_app, w.contract_const_one φ.2]
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx }
  · rw [w.coherentNatSection_evalAt]

end UniversalElement

end HigherCat
