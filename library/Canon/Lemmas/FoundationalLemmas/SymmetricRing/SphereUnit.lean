import Canon.Lemmas.FoundationalLemmas.SymmetricRing.Iterate

/-!
# Bimorphisms out of a pair whose second entry is the sphere spectrum

A bimorphism `(X, S) → Z` is the same as a morphism `X → Z`: the bimorphism of `f` is
`(x, v) ↦ σ^q(f x, v)`, and the morphism of a bimorphism is its restriction to the non-base point
of `S⁰`.  This is the unit law of the smash product.  Both bilinearity laws are used.

## Main definitions

* `FoundationalLemmas.SymmetricRing.bimorphismSphereEquiv`: the bijection.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
  SSet.SymmetricSpectrum SSet.OpenCube

namespace FoundationalLemmas.SymmetricRing

variable {X Z : SSet.SymmetricSpectrum.{u}}

/-- Bimorphisms with the same components are equal. -/
theorem bimorphism_ext {Y : SSet.SymmetricSpectrum.{u}} {b c : Bimorphism X Y Z}
    (h : ∀ p q j (x : (X.X p).obj j) (y : (Y.X q).obj j),
      (b.b p q (p + q) rfl).app j ⟨x, y⟩ = (c.b p q (p + q) rfl).app j ⟨x, y⟩) : b = c := by
  obtain ⟨b, _, _, _, _, _⟩ := b
  obtain ⟨c, _, _, _, _, _⟩ := c
  congr 1
  funext p q k hk
  subst hk
  exact NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ => h p q j x y)

/-- A morphism commutes with the structure maps, read on simplices. -/
theorem hom_σ_apply (f : X ⟶ Z) (n : ℕ) (j : SimplexCategoryᵒᵖ) (x : (X.X n).obj j)
    (t : (Δ[1] : SSet.{u}).obj j) :
    (f.app (n + 1)).app j ((X.σ n).app j ⟨x, t⟩) = (Z.σ n).app j ⟨(f.app n).app j x, t⟩ :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (f.σ n) j) ⟨x, t⟩

/-- The sphere action at any tuple, normalized, is the iterated structure map. -/
theorem sphereAction_normalize (p q : ℕ) (j : SimplexCategoryᵒᵖ) (z : (Z.X p).obj j)
    (v : Fin q → (Δ[1] : SSet.{u}).obj j) :
    (sphereAction Z p q).app j ⟨z, normalize v⟩ = iterStructureMap Z.σ p j q z v := by
  by_cases h : ∀ i, CubeInterior j (v i)
  · rw [show normalize v = Option.some ⟨v, h⟩ from dif_pos h]
    rfl
  · rw [show normalize v = none from dif_neg h]
    exact (iter_of_not_interior Z p j q z v h).symm

/-- A permutation permutes the coordinates of a non-base simplex of the sphere. -/
theorem sphere_act_some {n : ℕ} {j : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin n))
    (v : OpenCube.{u} n j) :
    (sphereSpectrum.{u}.act n γ).hom.app j (some v) =
      some ⟨fun i => v.1 (γ.symm i), fun _ => v.2 _⟩ :=
  (dif_pos fun _ => v.2 _ : normalize (fun i => v.1 (γ.symm i)) = _)

/-- Transport along an equality of levels preserves basepoints. -/
theorem eqToHom_app_basePt {a b : ℕ} (h : a = b) (j : SimplexCategoryᵒᵖ) :
    (eqToHom (congrArg Z.X h)).app j (basePt Z a j) = basePt Z b j := by
  subst h
  rfl

/-- The coordinates `(t, v)` permuted by the shuffle `χ_{1,q}` are `(v, t)`. -/
theorem cons_blockShuffleTo_symm {α : Type u} (q : ℕ) (t : α) (v : Fin q → α) (j : Fin (q + 1)) :
    (Fin.cons t v : Fin (q + 1) → α)
        ((Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q)).symm j) =
      (Fin.snoc v t : Fin (q + 1) → α) j := by
  obtain ⟨i, rfl⟩ := (Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q)).surjective j
  rw [Equiv.symm_apply_apply]
  induction i using Fin.cases with
  | zero =>
    rw [show Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q) 0 = Fin.last q from
      Fin.ext (by rw [blockShuffleTo_val]; simp), Fin.snoc_last, Fin.cons_zero]
  | succ i =>
    rw [show Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q) i.succ = i.castSucc from
      Fin.ext (by rw [blockShuffleTo_val]; simp), Fin.snoc_castSucc, Fin.cons_succ]

/-- The bimorphism `(x, v) ↦ σ^q(f x, v)` of a morphism `f : X → Z`. -/
noncomputable def ofHom (f : X ⟶ Z) : Bimorphism X sphereSpectrum.{u} Z where
  b p q _ h := (f.app p ▷ _) ≫ sphereAction Z p q ≫ eqToHom (congrArg Z.X h)
  base_left p q k h := by
    subst h
    refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨x, o⟩ => ?_)
    have e : (f.app p).app j (basePt X p j) = basePt Z p j :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (f.base p) j) PUnit.unit
    change (sphereAction Z p q).app j ⟨(f.app p).app j (basePt X p j), o⟩ = basePt Z (p + q) j
    rw [e]
    cases o with
    | none => rfl
    | some v => exact iter_basePt Z p j q v.1
  base_right p q k h := by
    subst h
    exact NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  equivariant p q k h γ τ := by
    subst h
    rw [permCongr_finCongr_rfl]
    refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨x, o⟩ => ?_)
    change (sphereAction Z p q).app j ⟨(f.app p).app j ((X.act p γ).hom.app j x),
        (sphereSpectrum.{u}.act q τ).hom.app j o⟩ =
      (Z.act (p + q) (Equiv.Perm.blockSum p q (γ, τ))).hom.app j
        ((sphereAction Z p q).app j ⟨(f.app p).app j x, o⟩)
    rw [show (f.app p).app j ((X.act p γ).hom.app j x) =
      (Z.act p γ).hom.app j ((f.app p).app j x) from
        ConcreteCategory.congr_hom (NatTrans.congr_app (f.act p γ) j) x]
    cases o with
    | none =>
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Z.act_base (p + q) _) j)
        PUnit.unit).symm
    | some v =>
      rw [sphere_act_some]
      exact Z.equivariant p q γ τ j _ v.1
  σ_right p q := by
    refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨x, o, t⟩ => ?_)
    change (sphereAction Z p (q + 1)).app j
        ⟨(f.app p).app j x, (sphereLevelσ.{u} q).app j ⟨o, t⟩⟩ =
      (Z.σ (p + q)).app j ⟨(sphereAction Z p q).app j ⟨(f.app p).app j x, o⟩, t⟩
    cases o with
    | none => exact (σ_basePt Z (p + q) j t).symm
    | some v => exact (sphereAction_normalize p (q + 1) j _ _).trans (iter_snoc Z p q j _ v.1 t)
  σ_left p q := by
    refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨⟨x, o⟩, t⟩ => ?_)
    change (Z.σ (p + q)).app j ⟨(sphereAction Z p q).app j ⟨(f.app p).app j x, o⟩, t⟩ =
      (Z.act (p + q + 1) (Equiv.Perm.blockSum p (q + 1)
          (1, Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q)))).hom.app j
        ((eqToHom (congrArg Z.X (Nat.add_right_comm p 1 q))).app j
          ((sphereAction Z (p + 1) q).app j
            ⟨(f.app (p + 1)).app j ((X.σ p).app j ⟨x, t⟩), o⟩))
    cases o with
    | none =>
      rw [sphereAction_none, sphereAction_none, σ_basePt,
        eqToHom_app_basePt (Nat.add_right_comm p 1 q)]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Z.act_base (p + q + 1) _) j)
        PUnit.unit).symm
    | some v =>
      rw [sphereAction_some, sphereAction_some, hom_σ_apply]
      have e := Z.equivariant p (q + 1) 1
        (Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q)) j ((f.app p).app j x)
        (Fin.cons t v.1)
      have e1 : (Z.act p 1).hom.app j ((f.app p).app j x) = (f.app p).app j x := by
        rw [map_one]; rfl
      rw [e1, funext (cons_blockShuffleTo_symm q t v.1), iter_snoc,
        iter_cons Z p j _ t q v.1] at e
      exact e

/-- The morphism `x ↦ b_{p,0}(x, ⋆)` of a bimorphism `b : (X, S) → Z`. -/
noncomputable def toHom (b : Bimorphism X sphereSpectrum.{u} Z) : X ⟶ Z where
  app p := lift (𝟙 _) (toUnit _ ≫ sphereLevelι₀.{u}) ≫ b.b p 0 p rfl
  base p := by
    refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun _ => ?_)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (b.base_left p 0 p rfl) j)
      ⟨PUnit.unit, (sphereLevelι₀.{u}).app j PUnit.unit⟩
  act p γ := by
    refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun x => ?_)
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app (b.equivariant p 0 p rfl γ 1) j)
      ⟨x, (sphereLevelι₀.{u}).app j PUnit.unit⟩
    have h : (finCongr (rfl : p + 0 = p)).permCongr (Equiv.Perm.blockSum p 0 (γ, 1)) = γ :=
      Equiv.ext fun i => Fin.ext ((blockSum_val p 0 γ 1 i).trans (dif_pos i.isLt))
    rw [h, map_one] at e
    exact e
  σ p := by
    refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => ?_)
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app (b.σ_left p 0) j)
      ⟨⟨x, (sphereLevelι₀.{u}).app j PUnit.unit⟩, t⟩
    rw [blockShuffleTo_zero_right, blockSum_one_one, map_one] at e
    exact e.symm

/-- The morphism of a bimorphism, read on simplices. -/
theorem toHom_app (b : Bimorphism X sphereSpectrum.{u} Z) (p : ℕ) (j : SimplexCategoryᵒᵖ)
    (x : (X.X p).obj j) :
    ((toHom b).app p).app j x =
      (b.b p 0 p rfl).app j ⟨x, some ⟨Fin.elim0, fun i => i.elim0⟩⟩ :=
  rfl

/-- A bimorphism out of `(X, S)` is `(x, v) ↦ σ^q(f x, v)` for its morphism `f`. -/
theorem app_eq_iter (b : Bimorphism X sphereSpectrum.{u} Z) (p : ℕ) (j : SimplexCategoryᵒᵖ)
    (x : (X.X p).obj j) : ∀ (q : ℕ) (v : OpenCube.{u} q j),
      (b.b p q (p + q) rfl).app j ⟨x, some v⟩ =
        iterStructureMap Z.σ p j q (((toHom b).app p).app j x) v.1 := by
  intro q
  induction q with
  | zero =>
    intro v
    rw [show v = ⟨Fin.elim0, fun i => i.elim0⟩ from Subtype.ext (funext fun i => i.elim0)]
    rfl
  | succ q ih =>
    intro v
    have h : ∀ i, CubeInterior j (Fin.init v.1 i) := fun i => v.2 i.castSucc
    have es : (sphereSpectrum.{u}.σ q).app j ⟨some ⟨Fin.init v.1, h⟩, v.1 (Fin.last q)⟩ =
        some v := by
      change normalize (Fin.snoc (α := fun _ => _) (Fin.init v.1) (v.1 (Fin.last q))) = _
      rw [Fin.snoc_init_self]
      exact dif_pos v.2
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app (b.σ_right p q) j)
      ⟨x, some ⟨Fin.init v.1, h⟩, v.1 (Fin.last q)⟩
    refine ((congrArg (fun o => (b.b p (q + 1) (p + q + 1) rfl).app j ⟨x, o⟩) es).symm.trans
      e).trans ?_
    exact congrArg (fun z => (Z.σ (p + q)).app j ⟨z, v.1 (Fin.last q)⟩) (ih ⟨_, h⟩)

/-- Bimorphisms `(X, S) → Z` are the same as morphisms `X → Z`: the sphere spectrum is a unit
for the smash product. -/
noncomputable def bimorphismSphereEquiv :
    Bimorphism X sphereSpectrum.{u} Z ≃ (X ⟶ Z) where
  toFun := toHom
  invFun := ofHom
  left_inv b := bimorphism_ext fun p q j x o => by
    cases o with
    | none =>
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (b.base_right p q _ rfl) j)
        ⟨x, PUnit.unit⟩).symm
    | some v => exact (app_eq_iter b p j x q v).symm
  right_inv f := SSet.SymmetricSpectrum.Hom.ext (funext fun p =>
    NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun _ => rfl))

/-- A bimorphism `(S, S) → S` that is not trivial at `(0, 0)` is not trivial at `(1, 0)`: so the
family that is concatenation in the bidegrees `(0, q)` and trivial in the others, although it
commutes with the structure maps in the second entry, is no bimorphism. -/
theorem app_one_zero_ne_base (b : Bimorphism sphereSpectrum.{u} sphereSpectrum.{u}
      sphereSpectrum.{u}) (j : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{u}).obj j)
    (ht : CubeInterior j t)
    (h : (b.b 0 0 0 rfl).app j
        ⟨some ⟨Fin.elim0, fun i => i.elim0⟩, some ⟨Fin.elim0, fun i => i.elim0⟩⟩ ≠ none) :
    (b.b 1 0 1 rfl).app j ⟨some ⟨fun _ => t, fun _ => ht⟩,
      some ⟨Fin.elim0, fun i => i.elim0⟩⟩ ≠ none := by
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 h
  have e := hom_σ_apply (toHom b) 0 j (some ⟨Fin.elim0, fun i => i.elim0⟩) t
  simp only [toHom_app] at e
  erw [hw] at e
  have e2 : (sphereSpectrum.{u}.σ 0).app j ⟨some ⟨Fin.elim0, fun i => i.elim0⟩, t⟩ =
      some ⟨fun _ => t, fun _ => ht⟩ := by
    change normalize (Fin.snoc (α := fun _ => _) Fin.elim0 t) = _
    rw [show Fin.snoc (α := fun _ => _) Fin.elim0 t = fun _ : Fin 1 => t from
      funext fun i => by rw [show i = Fin.last 0 from Fin.ext (by have := i.isLt; simp),
          Fin.snoc_last]]
    exact dif_pos fun _ => ht
  intro h0
  rw [e2, h0] at e
  change none = normalize (Fin.snoc (α := fun _ => _) w.1 t) at e
  rw [show w.1 = Fin.elim0 from funext fun i => i.elim0,
    show Fin.snoc (α := fun _ => _) Fin.elim0 t = fun _ : Fin 1 => t from
      funext fun i => by rw [show i = Fin.last 0 from Fin.ext (by have := i.isLt; simp),
          Fin.snoc_last]] at e
  exact Option.some_ne_none _ ((dif_pos fun _ => ht).symm.trans e.symm)

end FoundationalLemmas.SymmetricRing
