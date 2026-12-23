import Canon.Lemmas.FoundationalLemmas.SymmetricRing.SphereUnit

/-!
# The symmetry of bimorphisms

A bimorphism `b : (X, Y) → Z` gives one `(Y, X) → Z`, namely `(y, x) ↦ χ_{p,q} b_{p,q}(x, y)`,
and doing this twice gives `b` back.

## Main definitions

* `FoundationalLemmas.SymmetricRing.bimorphismSymm`: the bijection.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
  SSet.SymmetricSpectrum SSet.OpenCube Equiv Equiv.Perm

namespace FoundationalLemmas.SymmetricRing

/-- The permutation of the second bilinearity law, read in `Σ_{k+1}` for `k = p + q`. -/
theorem leftLaw_val (p q k : ℕ) (h : p + q = k) (i : Fin (k + 1)) :
    ((finCongr (congrArg (· + 1) h)).permCongr
        (blockSum p (q + 1) (1, blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q))) i : ℕ) =
      if (i : ℕ) < p then (i : ℕ) else if (i : ℕ) = p then p + q else (i : ℕ) - 1 := by
  subst h
  simp only [Equiv.permCongr_apply, finCongr_symm, finCongr_apply, Fin.val_cast, blockSum_val,
    Perm.one_apply, blockShuffleTo_val]
  split_ifs <;> omega

/-- `(χ_{p,q} × 1) (1 × χ_{1,q}) = χ_{p+1,q}`. -/
theorem shuffle_succ_left (p q k : ℕ) (h : p + q = k) :
    blockSum k 1 (blockShuffleTo p q k h, 1) *
        (finCongr (congrArg (· + 1) h)).permCongr
          (blockSum p (q + 1) (1, blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q))) =
      blockShuffleTo (p + 1) q (k + 1) (by omega) := by
  refine Equiv.ext fun i => Fin.ext ?_
  simp only [Perm.mul_apply, blockSum_val, Perm.one_apply, blockShuffleTo_val,
    leftLaw_val p q k h]
  have := i.isLt
  split_ifs <;> omega

/-- `(1 × χ_{1,p}) χ_{p,q+1} = χ_{p,q} × 1`. -/
theorem leftLaw_shuffle (p q : ℕ) :
    blockSum q (p + 1) (1, blockShuffleTo 1 p (p + 1) (Nat.add_comm 1 p)) *
        blockShuffleTo p (q + 1) (q + p + 1) (by omega) =
      blockSum (q + p) 1 (blockShuffleTo p q (q + p) (Nat.add_comm p q), 1) := by
  refine Equiv.ext fun i => Fin.ext ?_
  simp only [Perm.mul_apply, blockSum_val, Perm.one_apply, blockShuffleTo_val]
  have hb := i.isLt
  have := blockShuffleTo_val p (q + 1) (q + p + 1) (by omega) i
  split_ifs <;> simp_all <;> omega

/-- `(τ × γ) χ_{p,q} = χ_{p,q} (γ × τ)` in `Σ_k`. -/
theorem blockSum_swap_mul_to (p q k : ℕ) (h : q + p = k) (γ : Perm (Fin p)) (τ : Perm (Fin q)) :
    (finCongr h).permCongr (blockSum q p (τ, γ)) *
        blockShuffleTo p q k ((Nat.add_comm p q).trans h) =
      blockShuffleTo p q k ((Nat.add_comm p q).trans h) *
        (finCongr ((Nat.add_comm p q).trans h)).permCongr (blockSum p q (γ, τ)) := by
  obtain rfl : p + q = k := (Nat.add_comm p q).trans h
  exact (blockSum_swap_mul p q γ τ).trans (congrArg (_ * ·) (permCongr_finCongr_rfl _ _).symm)

variable {X Y Z : SSet.SymmetricSpectrum.{u}}

/-- The action of a product, read on simplices. -/
theorem act_mul_apply (Z : SSet.SymmetricSpectrum.{u}) (n : ℕ) (γ δ : Perm (Fin n))
    (j : SimplexCategoryᵒᵖ) (z : (Z.X n).obj j) :
    (Z.act n (γ * δ)).hom.app j z = (Z.act n γ).hom.app j ((Z.act n δ).hom.app j z) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Iso.hom (map_mul (Z.act n) γ δ)) j) z

/-- The structure map is equivariant for `Σ_k ≅ Σ_k × Σ_1`. -/
theorem σ_act_apply (Z : SSet.SymmetricSpectrum.{u}) (k : ℕ) (γ : Perm (Fin k))
    (j : SimplexCategoryᵒᵖ) (z : (Z.X k).obj j) (t : (Δ[1] : SSet.{u}).obj j) :
    (Z.σ k).app j ⟨(Z.act k γ).hom.app j z, t⟩ =
      (Z.act (k + 1) (blockSum k 1 (γ, 1))).hom.app j ((Z.σ k).app j ⟨z, t⟩) :=
  Z.equivariant k 1 γ 1 j z fun _ => t

/-- The first bilinearity law in the level `k = p + q`, read on simplices. -/
theorem σ_right_apply (b : Bimorphism X Y Z) (p q k : ℕ) (h : p + q = k) (j : SimplexCategoryᵒᵖ)
    (x : (X.X p).obj j) (y : (Y.X q).obj j) (t : (Δ[1] : SSet.{u}).obj j) :
    (b.b p (q + 1) (k + 1) (by omega)).app j ⟨x, (Y.σ q).app j ⟨y, t⟩⟩ =
      (Z.σ k).app j ⟨(b.b p q k h).app j ⟨x, y⟩, t⟩ := by
  subst h
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (b.σ_right p q) j) ⟨x, y, t⟩

/-- The second bilinearity law in the level `k = p + q`, read on simplices. -/
theorem σ_left_apply (b : Bimorphism X Y Z) (p q k : ℕ) (h : p + q = k) (j : SimplexCategoryᵒᵖ)
    (x : (X.X p).obj j) (y : (Y.X q).obj j) (t : (Δ[1] : SSet.{u}).obj j) :
    (Z.σ k).app j ⟨(b.b p q k h).app j ⟨x, y⟩, t⟩ =
      (Z.act (k + 1) ((finCongr (congrArg (· + 1) h)).permCongr
          (blockSum p (q + 1) (1, blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q))))).hom.app j
        ((b.b (p + 1) q (k + 1) (by omega)).app j ⟨(X.σ p).app j ⟨x, t⟩, y⟩) := by
  subst h
  rw [permCongr_finCongr_rfl]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (b.σ_left p q) j) ⟨⟨x, y⟩, t⟩

/-- The bimorphism `(y, x) ↦ χ_{p,q} b_{p,q}(x, y)`. -/
noncomputable def swap (b : Bimorphism X Y Z) : Bimorphism Y X Z where
  b q p k h := CartesianMonoidalCategory.lift (snd _ _) (fst _ _) ≫
    b.b p q k ((Nat.add_comm p q).trans h) ≫
      (Z.act k (blockShuffleTo p q k ((Nat.add_comm p q).trans h))).hom
  base_left q p k h := by
    refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨_, x⟩ => ?_)
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app
      (b.base_right p q k ((Nat.add_comm p q).trans h)) j) ⟨x, PUnit.unit⟩
    refine (congrArg (fun z => (Z.act k _).hom.app j z) e).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (Z.act_base k _) j) PUnit.unit
  base_right q p k h := by
    refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨y, _⟩ => ?_)
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app
      (b.base_left p q k ((Nat.add_comm p q).trans h)) j) ⟨PUnit.unit, y⟩
    refine (congrArg (fun z => (Z.act k _).hom.app j z) e).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (Z.act_base k _) j) PUnit.unit
  equivariant q p k h τ γ := by
    refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨y, x⟩ => ?_)
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app
      (b.equivariant p q k ((Nat.add_comm p q).trans h) γ τ) j) ⟨x, y⟩
    refine (congrArg (fun z => (Z.act k _).hom.app j z) e).trans ?_
    exact (act_mul_apply Z k _ _ j _).symm.trans ((congrArg (fun ρ => (Z.act k ρ).hom.app j _)
      (blockSum_swap_mul_to p q k h γ τ).symm).trans (act_mul_apply Z k _ _ j _))
  σ_right q p := by
    refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨y, x, t⟩ => ?_)
    refine Eq.trans ?_ (((congrArg (fun z => (Z.act _ _).hom.app j z)
      (σ_left_apply b p q (q + p) (Nat.add_comm p q) j x y t)).symm.trans
        (σ_act_apply Z (q + p) _ j _ t).symm))
    exact (congrArg (fun ρ => (Z.act (q + p + 1) ρ).hom.app j _)
      (shuffle_succ_left p q (q + p) (Nat.add_comm p q)).symm).trans (act_mul_apply Z _ _ _ j _)
  σ_left q p := by
    refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨⟨y, x⟩, t⟩ => ?_)
    refine (σ_act_apply Z (q + p) _ j _ t).trans ((congrArg (fun z => (Z.act _ _).hom.app j z)
      (σ_right_apply b p q (q + p) (Nat.add_comm p q) j x y t).symm).trans ?_)
    exact (congrArg (fun ρ => (Z.act (q + p + 1) ρ).hom.app j _) (leftLaw_shuffle p q).symm).trans
      (act_mul_apply Z _ _ _ j _)

/-- Swapping the entries twice gives the bimorphism back. -/
theorem swap_swap (b : Bimorphism X Y Z) : swap (swap b) = b := bimorphism_ext fun p q j x y => by
  refine (act_mul_apply Z (p + q) _ _ j _).symm.trans ?_
  rw [blockShuffleTo_mul_blockShuffleTo p q (p + q) rfl, map_one]
  rfl

/-- The symmetry of bimorphisms is a bijection. -/
noncomputable def bimorphismSymm : Bimorphism X Y Z ≃ Bimorphism Y X Z :=
  ⟨swap, swap, swap_swap, swap_swap⟩

end FoundationalLemmas.SymmetricRing
