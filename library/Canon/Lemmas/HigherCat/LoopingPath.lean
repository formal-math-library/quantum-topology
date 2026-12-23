import Canon.HigherCat.LoopGamma
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.HomSpaceKan
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.HigherCat.PathHom

/-!
# Loopings at base objects in the same path component

A levelwise weak homotopy equivalence of multi-simplicial spaces with Kan levels induces levelwise
weak homotopy equivalences of spaces of arrows and of iterated loopings. Applied to the two end
point evaluations of the diagram of paths in a functor `A` out of Segal's category `Γ`, this
shows that the loopings of `A` at two objects of `A⟨0⟩` in the same path component are joined by
a span of levelwise weak homotopy equivalences: the looping does not depend on the base object.

## Main definitions and results

* `HigherCat.isWeakEquivalence_iteratedLoopingMap_app`: iterated loopings of levelwise weak
  equivalences.
* `HigherCat.pathGamma A`: the functor out of `Γ` of the paths in the levels of `A`.
* `HigherCat.exists_loopGamma_span`: loopings at two objects in the same path component.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra SSet.modelCategoryQuillen Limits

namespace HigherCat

open NUpleSimplicialSpace

/-! ### Evaluation of paths -/

/-- The inclusion of the constant paths is a weak homotopy equivalence. -/
theorem isWeakEquivalence_pathSpace_const (K : SSet.{u}) :
    IsWeakEquivalence (pathSpace.const K) :=
  IsWeakEquivalence.of_comp_right (isWeakEquivalence_pathSpace_ev_zero K)
    (by rw [pathSpace.const_ev]; exact isWeakEquivalence_id K)

/-- Evaluation of paths at either end point is a weak homotopy equivalence. -/
theorem isWeakEquivalence_pathSpace_ev (K : SSet.{u}) (i : Fin 2) :
    IsWeakEquivalence (pathSpace.ev K i) :=
  IsWeakEquivalence.of_comp_left (isWeakEquivalence_pathSpace_const K)
    (by rw [pathSpace.const_ev]; exact isWeakEquivalence_id K)

/-- The path space of a Kan complex is a Kan complex. -/
theorem kanComplex_pathSpace (K : SSet.{u}) [SSet.KanComplex K] :
    SSet.KanComplex (pathSpace K) := by
  have : SSet.KanComplex (K ⊗ K) := kanComplex_tensor K K
  have : Fibration (lift (pathSpace.ev K 0) (pathSpace.ev K 1)) := fibration_lift_pathSpace_ev K
  exact isFibrant_of_fibration (lift (pathSpace.ev K 0) (pathSpace.ev K 1))

/-! ### Loopings of levelwise weak equivalences -/

/-- A levelwise weak homotopy equivalence of (n+1)-uple simplicial spaces with Kan levels induces
levelwise weak homotopy equivalences of the spaces of arrows. -/
theorem isWeakEquivalence_homSpaceMapOfEq_app {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)}
    (f : X ⟶ Y) {x x' : X.Obj} {y y' : Y.Obj} (hx : objMap f x = y) (hx' : objMap f x' = y')
    (kX : ∀ M, SSet.KanComplex (X.obj M)) (kY : ∀ M, SSet.KanComplex (Y.obj M))
    (h : ∀ M, IsWeakEquivalence (f.app M)) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((homSpaceMapOfEq f hx hx').app K) := by
  have : SSet.KanComplex ((X.curry _⦋1⦌).obj K) := kX _
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj K) := kX _
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj K) :=
    kanComplex_tensor ((X.curry _⦋0⦌).obj K) ((X.curry _⦋0⦌).obj K)
  have : SSet.KanComplex (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
      (Δ[0] : SSet.{u})).obj K) := kanComplex_stdSimplex_zero
  have : SSet.KanComplex ((Y.curry _⦋1⦌).obj K) := kY _
  have : SSet.KanComplex ((Y.curry _⦋0⦌).obj K) := kY _
  have : SSet.KanComplex ((Y.curry _⦋0⦌ ⊗ Y.curry _⦋0⦌).obj K) :=
    kanComplex_tensor ((Y.curry _⦋0⦌).obj K) ((Y.curry _⦋0⦌).obj K)
  have h₁ : IsWeakEquivalence (((curryMap f).app (op ⦋1⦌)).app K) :=
    h (op ((consFunctor n).obj (⦋1⦌, K.unop)))
  have h₀ : IsWeakEquivalence (((curryMap f).app (op ⦋0⦌)).app K) :=
    h (op ((consFunctor n).obj (⦋0⦌, K.unop)))
  have h₂ : IsWeakEquivalence
      (((curryMap f).app (op ⦋0⦌) ⊗ₘ (curryMap f).app (op ⦋0⦌)).app K) :=
    isWeakEquivalence_tensorHom_of_kanComplex h₀ h₀
  have h₃ : IsWeakEquivalence (NatTrans.app
      (𝟙 ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj (Δ[0] : SSet.{u}))) K) :=
    isWeakEquivalence_id _
  dsimp only [homSpaceMapOfEq, hoPullbackFunctor.map]
  exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence h₁ h₃ h₂ _ _

/-- A levelwise weak homotopy equivalence of (n+k)-uple simplicial spaces with Kan levels induces
levelwise weak homotopy equivalences of the `k`-fold iterated loopings. -/
theorem isWeakEquivalence_iteratedLoopingMap_app :
    ∀ (k : ℕ) {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + k)} (f : X ⟶ Y) {x : X.Obj}
      {y : Y.Obj} (hx : objMap f x = y),
      (∀ M, SSet.KanComplex (X.obj M)) → (∀ M, SSet.KanComplex (Y.obj M)) →
      (∀ M, IsWeakEquivalence (f.app M)) →
      ∀ K : (Fin n → SimplexCategory)ᵒᵖ, IsWeakEquivalence ((iteratedLoopingMap k f hx).app K)
  | 0, _, _, _, _, _, _, _, _, _, h, K => h K
  | k + 1, _, _, _, f, x, y, hx, kX, kY, h, K =>
      isWeakEquivalence_iteratedLoopingMap_app k (homSpaceMapOfEq f hx hx)
        (objMap_homSpaceMapOfEq_idHom f hx)
        (fun M => kanComplex_homSpace_obj kX x x M) (fun M => kanComplex_homSpace_obj kY y y M)
        (fun M => isWeakEquivalence_homSpaceMapOfEq_app f hx hx kX kY h M) K

/-! ### The diagram of paths -/

variable {N : ℕ}

/-- The functor out of Segal's category `Γ` of the paths in the levels of a functor `A` from
`Γ` to N-uple simplicial spaces: every level of every value of `A` is replaced by its path
space. -/
noncomputable def pathGamma (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} N) :
    SegalGamma ⥤ NUpleSimplicialSpace.{u} N :=
  A ⋙ (Functor.whiskeringRight _ _ _).obj (ihom Δ[1])

/-- Evaluation of paths at the end point `i`, as a map from the functor of paths in `A`
to `A`. -/
noncomputable def pathGamma.ev (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} N) (i : Fin 2) :
    pathGamma A ⟶ A where
  app m :=
    { app := fun M => pathSpace.ev ((A.obj m).obj M) i
      naturality := fun _ _ φ => pathSpace.map_ev ((A.obj m).map φ) i }
  naturality _ _ f := by
    ext M : 2
    exact pathSpace.map_ev ((A.map f).app M) i

/-- Loopings at base objects in the same path component. Let `A` be a functor from Segal's
category `Γ` to (n+k)-uple simplicial spaces with Kan levels, and let `e`, `e'` be two objects
of `A⟨0⟩` in the same path component of the space of objects. Then the `k`-fold loopings of `A`
at `e` and at `e'` are joined by a span of maps of functors out of `Γ` that are weak homotopy
equivalences in every level of every value: the middle term is the looping of the functor of
paths in `A` at a path from `e` to `e'`. -/
theorem exists_loopGamma_span {n : ℕ} (k : ℕ) (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k))
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M)) {e e' : (A.obj (0 : ℕ)).Obj}
    (h : SSet.π₀.mk e = SSet.π₀.mk e') :
    ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (p : B ⟶ loopGamma k A e)
      (q : B ⟶ loopGamma k A e'),
      (∀ m K, IsWeakEquivalence ((p.app m).app K)) ∧
        ∀ m K, IsWeakEquivalence ((q.app m).app K) := by
  have := kA (0 : ℕ) (op (zeroIndex (n + k)))
  obtain ⟨c, h₀, h₁⟩ :=
    (pathSpace.exists_hom_iff_nonempty_edge e e').2 (nonempty_edge_of_π₀_mk_eq _ h)
  have hc : ∀ z : (A.obj (0 : ℕ)).Obj,
      (SSet.const z : (Δ[0] : SSet.{u}) ⟶ _).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) =
        z := fun z => by
    have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
    change ((A.obj (0 : ℕ)).obj (op (zeroIndex (n + k)))).map
      (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op z = z
    rw [hid]
    simp
  let γ : ((pathGamma A).obj (0 : ℕ)).Obj := c.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)
  have e₀ : (((pathGamma.ev A 0).app (0 : ℕ)).app (op fun _ : Fin (n + k) => ⦋0⦌)).app (op ⦋0⦌)
      γ = e :=
    (congrArg (fun φ : Δ[0] ⟶ (A.obj (0 : ℕ)).obj (op (zeroIndex (n + k))) =>
      φ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) h₀).trans (hc e)
  have e₁ : (((pathGamma.ev A 1).app (0 : ℕ)).app (op fun _ : Fin (n + k) => ⦋0⦌)).app (op ⦋0⦌)
      γ = e' :=
    (congrArg (fun φ : Δ[0] ⟶ (A.obj (0 : ℕ)).obj (op (zeroIndex (n + k))) =>
      φ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) h₁).trans (hc e')
  have kP : ∀ (m : SegalGamma) M, SSet.KanComplex (((pathGamma A).obj m).obj M) := fun m M => by
    have := kA m M
    exact kanComplex_pathSpace _
  refine ⟨loopGamma k (pathGamma A) γ, loopGammaMap k (pathGamma.ev A 0) e₀,
    loopGammaMap k (pathGamma.ev A 1) e₁, fun m K => ?_, fun m K => ?_⟩
  · exact isWeakEquivalence_iteratedLoopingMap_app k ((pathGamma.ev A 0).app m)
      (objMap_app_gammaBase_of_eq (pathGamma.ev A 0) e₀ m) (kP m) (kA m)
      (fun M => isWeakEquivalence_pathSpace_ev ((A.obj m).obj M) 0) K
  · exact isWeakEquivalence_iteratedLoopingMap_app k ((pathGamma.ev A 1).app m)
      (objMap_app_gammaBase_of_eq (pathGamma.ev A 1) e₁ m) (kP m) (kA m)
      (fun M => isWeakEquivalence_pathSpace_ev ((A.obj m).obj M) 1) K

/-- In a symmetric monoidal fold Segal space `A` all objects of `A⟨0⟩` lie in one path component
of the space of objects: that space is weakly contractible. -/
theorem IsSymmetricMonoidal.π₀_mk_obj_zero_eq {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} N}
    (hA : IsSymmetricMonoidal A) (e e' : (A.obj (0 : ℕ)).Obj) :
    SSet.π₀.mk e = SSet.π₀.mk e' := by
  have h := hA.2 0 (op (zeroIndex N))
  have : IsIso (SSet.stdSimplex.isTerminalObj₀.from
      (∏ᶜ fun _ : Fin 0 => (A.obj (1 : ℕ)).obj (op (zeroIndex N)))) :=
    ⟨Limits.Pi.lift fun i => i.elim0, Limits.Pi.hom_ext _ _ fun i => i.elim0,
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have h' := (h.comp (isWeakEquivalence_of_isIso
    (SSet.stdSimplex.isTerminalObj₀.from _))).bijective_mapπ₀
  have := subsingleton_π₀_stdSimplex_zero.{u}
  exact h'.injective (Subsingleton.elim _ _)

end HigherCat
