import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.HigherCat.CoherentYoneda
import Canon.Lemmas.HigherCat.CoherentDiscrete
import Canon.Lemmas.HigherCat.GammaMonoid

/-!
# Symmetric monoidal functors between commutative monoids

The `Γ`-object of a commutative monoid `M` is the symmetric monoidal category whose objects are
the elements of `M`, with only identity morphisms. This file shows that the objects of the
n-uple simplicial space of symmetric monoidal functors between two such `Γ`-objects are the
homomorphisms of monoids.

## Main statements

* `HigherCat.CoherentFamily.ext_of_evalAt_of_eq_discrete`: a coherent family with values in a
  diagram of discrete simplicial sets is determined by its values at the vertices of the source.
* `HigherCat.gammaConst.evalAt_apply`: every value of a symmetric monoidal functor between the
  `Γ`-objects of two commutative monoids is given by its values at the objects.
* `HigherCat.gammaConst.functorValue_add`, `HigherCat.gammaConst.functorValue_zero`: the values
  at the objects form an additive map.
* `HigherCat.gammaConst.functorEquiv`: symmetric monoidal functors from `M` to `N` correspond to
  the homomorphisms of monoids from `M` to `N`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

section Ext

variable {D : Type} [SmallCategory D]

/-- Two maps from a product `X ⊗ Δ[m] ⊗ K` to a discrete simplicial set are equal as soon as
they agree on the slices `{x} ⊗ {c} ⊗ K`, for the vertices `x` of `X` and one vertex `c` of the
simplex. -/
theorem hom_ext_of_eq_discrete {X K Z : SSet.{u}} {S : Type u} (hZ : Z = discrete.obj S)
    {m : ℕ} (c : (Δ[m] : SSet.{u}) _⦋0⦌) {a b : X ⊗ Δ[m] ⊗ K ⟶ Z}
    (h : ∀ x : X _⦋0⦌,
      lift (SSet.const c) (𝟙 K) ≫ (lift (SSet.const x) (𝟙 (Δ[m] ⊗ K)) ≫ a) =
        lift (SSet.const c) (𝟙 K) ≫ (lift (SSet.const x) (𝟙 (Δ[m] ⊗ K)) ≫ b)) : a = b := by
  subst hZ
  apply discrete_hom_ext
  rintro ⟨x, t, s⟩
  have ea := discrete_tensor_left_eq (lift (SSet.const x) (𝟙 (Δ[m] ⊗ K)) ≫ a) c
  have eb := discrete_tensor_left_eq (lift (SSet.const x) (𝟙 (Δ[m] ⊗ K)) ≫ b) c
  have e := congrArg (fun f : Δ[m] ⊗ K ⟶ discrete.obj S => f.app (op ⦋0⦌) (t, s))
    (ea.trans ((congrArg (fun g => snd Δ[m] K ≫ g) (h x)).trans eb.symm))
  have hx : X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x := by
    rw [SimplexCategory.const_eq_id]
    simp
  have ha : (lift (SSet.const x) (𝟙 (Δ[m] ⊗ K)) ≫ a).app (op ⦋0⦌) (t, s) =
      a.app (op ⦋0⦌) (x, t, s) :=
    congrArg (fun y => a.app (op ⦋0⦌) (y, t, s)) hx
  have hb : (lift (SSet.const x) (𝟙 (Δ[m] ⊗ K)) ≫ b).app (op ⦋0⦌) (t, s) =
      b.app (op ⦋0⦌) (x, t, s) :=
    congrArg (fun y => b.app (op ⦋0⦌) (y, t, s)) hx
  exact ha.symm.trans (e.trans hb)

/-- A coherent family with values in a diagram of discrete simplicial sets is determined by its
values: two coherent families with the same value at every vertex of the source are equal. -/
theorem CoherentFamily.ext_of_evalAt_of_eq_discrete {F G : D ⥤ SSet.{u}} {K : SSet.{u}}
    {V : D → Type u} (hV : ∀ d, G.obj d = discrete.obj (V d)) {φ ψ : CoherentFamily F G K}
    (hφ : φ.IsCoherent) (hψ : ψ.IsCoherent)
    (h : ∀ (d : D) (x : F.obj d _⦋0⦌), φ.evalAt d x = ψ.evalAt d x) : φ = ψ := by
  funext m σ
  refine hom_ext_of_eq_discrete (hV σ.right)
    ((SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m))).app _
      (SSet.stdSimplex.obj₀Equiv.symm 0)) fun x => ?_
  exact (hφ.lift_const_last σ x).trans ((h σ.right _).trans (hψ.lift_const_last σ x).symm)

end Ext

section Monoid

variable {n : ℕ} {M N : Type u} [AddCommMonoid M] [AddCommMonoid N]

/-- The value at an element `a` of `M` of a symmetric monoidal functor between the `Γ`-objects of
two commutative monoids `M` and `N`, an element of `N`. -/
def gammaConst.functorValue
    (Z : (symmMonoidalFun ((gammaConst n).obj (AddCommMonCat.of M))
      ((gammaConst n).obj (AddCommMonCat.of N))).Obj) (a : M) : N :=
  gammaConst.toElement ((symmMonoidalFun.evalObj ((gammaConst n).obj (AddCommMonCat.of N))
    (gammaConst.ofElement n (op (zeroIndex n)) a)).app (op ⦋0⦌) Z)

/-- The sets of cells of the walking cell of the multi-index `(0, …, 0)` have one element. -/
theorem NUpleSimplicialSpace.subsingleton_cellSet_zeroIndex (n : ℕ)
    (l : (Fin n → SimplexCategory)ᵒᵖ) :
    Subsingleton (((NUpleSimplicialSpace.cellSet n).obj (zeroIndex n)).obj l) :=
  ⟨fun a b => by
    induction a using Quot.ind with | _ f
    induction b using Quot.ind with | _ g
    exact congrArg (Quot.mk _) (funext fun i => SimplexCategory.isTerminalZero.hom_ext _ _)⟩

/-- Every value of a symmetric monoidal functor `Z` between the `Γ`-objects of two commutative
monoids is given by its values at the objects: at a vertex of the level `(⟨j⟩, k)` of the source,
a `j`-tuple `a` of elements of `M` with a cell of the walking cell, the value of `Z` is the
`j`-tuple of the values of `Z` at the objects `a β`. -/
theorem gammaConst.evalAt_apply (Z : (symmMonoidalFun ((gammaConst n).obj (AddCommMonCat.of M))
      ((gammaConst n).obj (AddCommMonCat.of N))).Obj) (j : ℕ) (k : (Fin n → SimplexCategory)ᵒᵖ)
    (x : ((Functor.uncurry.obj ((gammaConst n).obj (AddCommMonCat.of M)) ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n))).obj
          ((j, k) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)) _⦋0⦌) (β : Fin j) :
    ((coherentNat.evalAt (G := Functor.uncurry.obj ((gammaConst n).obj (AddCommMonCat.of N)))
      ((j, k) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) x).app (op ⦋0⦌) Z : Fin j → N) β =
      gammaConst.functorValue Z ((x.1 : Fin j → M) β) := by
  obtain ⟨a, c⟩ := x
  -- along the Segal morphism
  have h1 := congrArg (fun t => t.app (op ⦋0⦌) Z) (coherentNat.evalAt_map
    (F := Functor.uncurry.obj ((gammaConst n).obj (AddCommMonCat.of M)) ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n)))
    (G := Functor.uncurry.obj ((gammaConst n).obj (AddCommMonCat.of N)))
    (d := ((j, k) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ))
    (d' := (((1 : ℕ), k) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ))
    ((SegalGamma.segalMorphism j β, 𝟙 k) :
      ((j, k) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) ⟶ ((1 : ℕ), k))
    (hasConstantPaths_discrete _) (a, c))
  -- along the map to the multi-index zero
  have h2 := congrArg (fun t => t.app (op ⦋0⦌) Z) (coherentNat.evalAt_map
    (F := Functor.uncurry.obj ((gammaConst n).obj (AddCommMonCat.of M)) ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n)))
    (G := Functor.uncurry.obj ((gammaConst n).obj (AddCommMonCat.of N)))
    (d := (((1 : ℕ), op (zeroIndex n)) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ))
    (d' := (((1 : ℕ), k) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ))
    ((𝟙 _, (toZero k.unop).op) :
      (((1 : ℕ), op (zeroIndex n)) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) ⟶ ((1 : ℕ), k))
    (hasConstantPaths_discrete _)
    (gammaConst.ofElement n (op (zeroIndex n)) (a β),
      ULift.up (Quot.mk _ (toZero (zeroIndex n)))))
  have e1 : ((Functor.uncurry.obj ((gammaConst n).obj (AddCommMonCat.of M)) ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n))).map
      ((SegalGamma.segalMorphism j β, 𝟙 k) :
        ((j, k) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) ⟶ ((1 : ℕ), k))).app (op ⦋0⦌) (a, c) =
      (gammaConst.ofElement n k (a β), c) := by
    refine Prod.ext ?_ ?_
    · show (((Functor.uncurry.obj ((gammaConst n).obj (AddCommMonCat.of M))).map
        ((SegalGamma.segalMorphism j β, 𝟙 k) :
          ((j, k) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) ⟶ ((1 : ℕ), k))).app (op ⦋0⦌) a) = _
      simp only [Functor.uncurry_obj_map, CategoryTheory.Functor.map_id, Category.comp_id]
      exact gammaConst_map_segalMorphism j β a k _
    · show ((((NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n)).map (𝟙 k)).app (op ⦋0⦌) c) = c
      rw [CategoryTheory.Functor.map_id]
      rfl
  have e2 : ((Functor.uncurry.obj ((gammaConst n).obj (AddCommMonCat.of M)) ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n))).map
      ((𝟙 _, (toZero k.unop).op) :
        (((1 : ℕ), op (zeroIndex n)) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) ⟶
          ((1 : ℕ), k))).app (op ⦋0⦌)
        (gammaConst.ofElement n (op (zeroIndex n)) (a β),
          ULift.up (Quot.mk _ (toZero (zeroIndex n)))) =
      (gammaConst.ofElement n k (a β), c) := by
    refine Prod.ext ?_ ?_
    · show (((Functor.uncurry.obj ((gammaConst n).obj (AddCommMonCat.of M))).map
        ((𝟙 _, (toZero k.unop).op) :
          (((1 : ℕ), op (zeroIndex n)) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) ⟶
            ((1 : ℕ), k))).app (op ⦋0⦌) (gammaConst.ofElement n (op (zeroIndex n)) (a β))) = _
      simp only [Functor.uncurry_obj_map]
      erw [CategoryTheory.Functor.map_id]
      rfl
    · exact ULift.ext _ _ ((NUpleSimplicialSpace.subsingleton_cellSet_zeroIndex n k).elim _ _)
  have e3 : ∀ v : Fin j → N,
      ((Functor.uncurry.obj ((gammaConst n).obj (AddCommMonCat.of N))).map
        ((SegalGamma.segalMorphism j β, 𝟙 k) :
          ((j, k) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) ⟶ ((1 : ℕ), k))).app (op ⦋0⦌) v =
        fun _ => v β := by
    intro v
    simp only [Functor.uncurry_obj_map, CategoryTheory.Functor.map_id, Category.comp_id]
    exact gammaConst_map_segalMorphism j β v k _
  have e4 : ∀ v : Fin 1 → N,
      ((Functor.uncurry.obj ((gammaConst n).obj (AddCommMonCat.of N))).map
        ((𝟙 _, (toZero k.unop).op) :
          (((1 : ℕ), op (zeroIndex n)) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) ⟶
            ((1 : ℕ), k))).app (op ⦋0⦌) v = v := by
    intro v
    simp only [Functor.uncurry_obj_map]
    erw [CategoryTheory.Functor.map_id]
    rfl
  rw [e1] at h1
  rw [e2] at h2
  have h3 : (coherentNat.evalAt (G := Functor.uncurry.obj ((gammaConst n).obj (AddCommMonCat.of N)))
      (((1 : ℕ), k) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
      (gammaConst.ofElement n k (a β), c)).app (op ⦋0⦌) Z =
      fun _ => ((coherentNat.evalAt (G := Functor.uncurry.obj ((gammaConst n).obj (AddCommMonCat.of N)))
        ((j, k) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (a, c)).app (op ⦋0⦌) Z : Fin j → N) β :=
    h1.trans (e3 _)
  have h4 := h2.trans (e4 _)
  have h5 := congrFun (h3.symm.trans h4) 0
  refine h5.trans ?_
  unfold gammaConst.functorValue gammaConst.toElement
  rw [symmMonoidalFun.evalObj_eq]
  rfl


/-- A symmetric monoidal functor between the `Γ`-objects of two commutative monoids is determined
by its values at the objects. -/
theorem gammaConst.functorValue_injective :
    Function.Injective (gammaConst.functorValue (n := n) (M := M) (N := N)) := by
  intro Z Z' h
  refine Subtype.ext (CoherentFamily.ext_of_evalAt_of_eq_discrete
    (V := fun d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ => Fin (show ℕ from d.1) → N)
    (fun d => rfl) Z.2 Z'.2 fun d x => ?_)
  obtain ⟨j, k⟩ := d
  apply SSet.yonedaEquiv.injective
  funext β
  exact (gammaConst.evalAt_apply Z j k x β).trans
    ((congrFun h _).trans (gammaConst.evalAt_apply Z' j k x β).symm)

/-- The values at the objects of a symmetric monoidal functor between the `Γ`-objects of two
commutative monoids are additive. -/
theorem gammaConst.functorValue_add
    (Z : (symmMonoidalFun ((gammaConst n).obj (AddCommMonCat.of M))
      ((gammaConst n).obj (AddCommMonCat.of N))).Obj) (a b : M) :
    gammaConst.functorValue Z (a + b) =
      gammaConst.functorValue Z a + gammaConst.functorValue Z b := by
  have h := congrArg (fun t => t.app (op ⦋0⦌) Z) (coherentNat.evalAt_map
    (F := Functor.uncurry.obj ((gammaConst n).obj (AddCommMonCat.of M)) ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n)))
    (G := Functor.uncurry.obj ((gammaConst n).obj (AddCommMonCat.of N)))
    (d := (((2 : ℕ), op (zeroIndex n)) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ))
    (d' := (((1 : ℕ), op (zeroIndex n)) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ))
    ((SegalGamma.fold, 𝟙 _) :
      (((2 : ℕ), op (zeroIndex n)) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) ⟶
        ((1 : ℕ), op (zeroIndex n)))
    (hasConstantPaths_discrete _)
    ((![a, b] : Fin 2 → M), ULift.up (Quot.mk _ (toZero (zeroIndex n)))))
  have e1 : ((Functor.uncurry.obj ((gammaConst n).obj (AddCommMonCat.of M)) ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n))).map
      ((SegalGamma.fold, 𝟙 _) :
        (((2 : ℕ), op (zeroIndex n)) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) ⟶
          ((1 : ℕ), op (zeroIndex n)))).app (op ⦋0⦌)
        ((![a, b] : Fin 2 → M), ULift.up (Quot.mk _ (toZero (zeroIndex n)))) =
      (gammaConst.ofElement n (op (zeroIndex n)) (a + b),
        ULift.up (Quot.mk _ (toZero (zeroIndex n)))) := by
    refine Prod.ext ?_ ?_
    · show (((Functor.uncurry.obj ((gammaConst n).obj (AddCommMonCat.of M))).map
        ((SegalGamma.fold, 𝟙 _) :
          (((2 : ℕ), op (zeroIndex n)) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) ⟶
            ((1 : ℕ), op (zeroIndex n)))).app (op ⦋0⦌) (![a, b] : Fin 2 → M)) = _
      simp only [Functor.uncurry_obj_map, CategoryTheory.Functor.map_id, Category.comp_id]
      exact gammaConst_map_fold _ _ _
    · exact ULift.ext _ _
        ((NUpleSimplicialSpace.subsingleton_cellSet_zeroIndex n (op (zeroIndex n))).elim _ _)
  have e3 : ∀ v : Fin 2 → N,
      ((Functor.uncurry.obj ((gammaConst n).obj (AddCommMonCat.of N))).map
        ((SegalGamma.fold, 𝟙 _) :
          (((2 : ℕ), op (zeroIndex n)) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) ⟶
            ((1 : ℕ), op (zeroIndex n)))).app (op ⦋0⦌) v = fun _ => v 0 + v 1 := by
    intro v
    simp only [Functor.uncurry_obj_map, CategoryTheory.Functor.map_id, Category.comp_id]
    exact gammaConst_map_fold v _ _
  rw [e1] at h
  have h' := congrFun (h.trans (e3 _)) 0
  exact (gammaConst.evalAt_apply Z 1 (op (zeroIndex n))
      (gammaConst.ofElement n (op (zeroIndex n)) (a + b),
        ULift.up (Quot.mk _ (toZero (zeroIndex n)))) 0).symm.trans
    (h'.trans (congrArg₂ (· + ·)
      (gammaConst.evalAt_apply Z 2 (op (zeroIndex n))
        ((![a, b] : Fin 2 → M), ULift.up (Quot.mk _ (toZero (zeroIndex n)))) 0)
      (gammaConst.evalAt_apply Z 2 (op (zeroIndex n))
        ((![a, b] : Fin 2 → M), ULift.up (Quot.mk _ (toZero (zeroIndex n)))) 1)))

/-- A symmetric monoidal functor between the `Γ`-objects of two commutative monoids has the
value `0` at `0`. -/
theorem gammaConst.functorValue_zero
    (Z : (symmMonoidalFun ((gammaConst n).obj (AddCommMonCat.of M))
      ((gammaConst n).obj (AddCommMonCat.of N))).Obj) :
    gammaConst.functorValue Z 0 = 0 := by
  have h := congrArg (fun t => t.app (op ⦋0⦌) Z) (coherentNat.evalAt_map
    (F := Functor.uncurry.obj ((gammaConst n).obj (AddCommMonCat.of M)) ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n)))
    (G := Functor.uncurry.obj ((gammaConst n).obj (AddCommMonCat.of N)))
    (d := (((0 : ℕ), op (zeroIndex n)) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ))
    (d' := (((1 : ℕ), op (zeroIndex n)) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ))
    ((SegalGamma.fromZero, 𝟙 _) :
      (((0 : ℕ), op (zeroIndex n)) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) ⟶
        ((1 : ℕ), op (zeroIndex n)))
    (hasConstantPaths_discrete _)
    ((Fin.elim0 : Fin 0 → M), ULift.up (Quot.mk _ (toZero (zeroIndex n)))))
  have e1 : ((Functor.uncurry.obj ((gammaConst n).obj (AddCommMonCat.of M)) ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n))).map
      ((SegalGamma.fromZero, 𝟙 _) :
        (((0 : ℕ), op (zeroIndex n)) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) ⟶
          ((1 : ℕ), op (zeroIndex n)))).app (op ⦋0⦌)
        ((Fin.elim0 : Fin 0 → M), ULift.up (Quot.mk _ (toZero (zeroIndex n)))) =
      (gammaConst.ofElement n (op (zeroIndex n)) (0 : M),
        ULift.up (Quot.mk _ (toZero (zeroIndex n)))) := by
    refine Prod.ext ?_ ?_
    · show (((Functor.uncurry.obj ((gammaConst n).obj (AddCommMonCat.of M))).map
        ((SegalGamma.fromZero, 𝟙 _) :
          (((0 : ℕ), op (zeroIndex n)) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) ⟶
            ((1 : ℕ), op (zeroIndex n)))).app (op ⦋0⦌) (Fin.elim0 : Fin 0 → M)) = _
      simp only [Functor.uncurry_obj_map, CategoryTheory.Functor.map_id, Category.comp_id]
      exact gammaConst_map_fromZero _ _ _
    · exact ULift.ext _ _
        ((NUpleSimplicialSpace.subsingleton_cellSet_zeroIndex n (op (zeroIndex n))).elim _ _)
  have e3 : ∀ v : Fin 0 → N,
      ((Functor.uncurry.obj ((gammaConst n).obj (AddCommMonCat.of N))).map
        ((SegalGamma.fromZero, 𝟙 _) :
          (((0 : ℕ), op (zeroIndex n)) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) ⟶
            ((1 : ℕ), op (zeroIndex n)))).app (op ⦋0⦌) v = fun _ => 0 := by
    intro v
    simp only [Functor.uncurry_obj_map, CategoryTheory.Functor.map_id, Category.comp_id]
    exact gammaConst_map_fromZero v _ _
  rw [e1] at h
  have h' := congrFun (h.trans (e3 _)) 0
  exact (gammaConst.evalAt_apply Z 1 (op (zeroIndex n))
      (gammaConst.ofElement n (op (zeroIndex n)) (0 : M),
        ULift.up (Quot.mk _ (toZero (zeroIndex n)))) 0).symm.trans h'

/-- The homomorphism of monoids given by the values at the objects of a symmetric monoidal
functor between the `Γ`-objects of two commutative monoids. -/
def gammaConst.functorHom
    (Z : (symmMonoidalFun ((gammaConst n).obj (AddCommMonCat.of M))
      ((gammaConst n).obj (AddCommMonCat.of N))).Obj) : M →+ N where
  toFun := gammaConst.functorValue Z
  map_zero' := gammaConst.functorValue_zero Z
  map_add' := gammaConst.functorValue_add Z

/-- The symmetric monoidal functor given by a homomorphism of monoids `f` has the values of
`f`. -/
theorem gammaConst.functorHom_ofNatTrans (f : M →+ N) :
    gammaConst.functorHom (n := n)
      (symmMonoidalFun.ofNatTrans ((gammaConst n).map (AddCommMonCat.ofHom f))) = f := by
  ext a
  have e : (symmMonoidalFun.evalObj ((gammaConst n).obj (AddCommMonCat.of N))
      (gammaConst.ofElement n (op (zeroIndex n)) a)).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans ((gammaConst n).map (AddCommMonCat.ofHom f))) =
      gammaConst.ofElement n (op (zeroIndex n)) (f a) := by
    rw [symmMonoidalFun.evalObj_eq]
    exact coherentNat.evalAt_ofNatTrans _ _ _
  exact congrArg gammaConst.toElement e

/-- The symmetric monoidal functors between the `Γ`-objects of two commutative monoids `M` and
`N`, which are symmetric monoidal categories with only identity morphisms, are the homomorphisms
of monoids from `M` to `N`: a functor corresponds to its values at the objects. -/
noncomputable def gammaConst.functorEquiv :
    (symmMonoidalFun ((gammaConst n).obj (AddCommMonCat.of M))
      ((gammaConst n).obj (AddCommMonCat.of N))).Obj ≃ (M →+ N) :=
  Equiv.ofBijective gammaConst.functorHom
    ⟨fun _ _ h => gammaConst.functorValue_injective
        (funext fun a => congrArg (fun g : M →+ N => g a) h),
      fun f => ⟨_, gammaConst.functorHom_ofNatTrans f⟩⟩

end Monoid


end HigherCat
