/-
The braiding of the representations of the h-adic quantum group.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Canon.Lemmas.FurtherTheory.HadicRep.Basic

/-!
# The braiding of the representations of the h-adic quantum group

A braiding of the weight representations of finite rank extends to all representations of the h-adic
quantum group.

## Main definitions

* `FurtherTheory.HadicRep.swap M N`: the braiding, as a linear map.
* `FurtherTheory.HadicRep.braidedCategory`: the representations as a braided category.

## Main results

* `FurtherTheory.HadicRep.swap_map`: on the images of weight representations the braiding is theirs.
* `FurtherTheory.HadicRep.braidedCategory_ext`: a braiding is determined by its values on the
  representations of finite rank.
-/

open PowerSeries CategoryTheory MonoidalCategory TensorProduct QuantumGroup

noncomputable section

namespace FurtherTheory

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

namespace HadicRep

section Braiding

variable [BraidedCategory (HadicWeightRep Λ B α)]

theorem exists_swap (M N : HadicRep Λ B α) :
    ∃ T : M.M ⊗[ℂ⟦X⟧] N.M →ₗ[ℂ⟦X⟧] N.M ⊗[ℂ⟦X⟧] M.M, ∀ (U V : HadicWeightRep Λ B α)
      (u : U.M →ₗ[ℂ⟦X⟧] M.M) (v : V.M →ₗ[ℂ⟦X⟧] N.M), IsEquivariant M.op U u →
        IsEquivariant N.op V v → ∀ x y, T (u x ⊗ₜ v y) =
          TensorProduct.map v u ((β_ U V).hom.hom (x ⊗ₜ[ℂ⟦X⟧] y)) := by
  refine M.isHadicRep.exists_desc₂ N.isHadicRep
    (fun U V u v => TensorProduct.map v u ∘ₗ (β_ U V).hom.hom) fun U V U' V' h h' u v x y => ?_
  have e : (β_ U' V').hom.hom (h.hom x ⊗ₜ[ℂ⟦X⟧] h'.hom y) =
      TensorProduct.map h'.hom h.hom ((β_ U V).hom.hom (x ⊗ₜ[ℂ⟦X⟧] y)) :=
    congrArg (fun f : U ⊗ V ⟶ V' ⊗ U' => f.hom (x ⊗ₜ[ℂ⟦X⟧] y))
      (BraidedCategory.braiding_naturality h h')
  refine Eq.trans ?_ (congrArg (TensorProduct.map v u) e).symm
  exact LinearMap.congr_fun (TensorProduct.map_comp v u h'.hom h.hom) _

theorem exists_unswap (M N : HadicRep Λ B α) :
    ∃ T : N.M ⊗[ℂ⟦X⟧] M.M →ₗ[ℂ⟦X⟧] M.M ⊗[ℂ⟦X⟧] N.M, ∀ (V U : HadicWeightRep Λ B α)
      (v : V.M →ₗ[ℂ⟦X⟧] N.M) (u : U.M →ₗ[ℂ⟦X⟧] M.M), IsEquivariant N.op V v →
        IsEquivariant M.op U u → ∀ y x, T (v y ⊗ₜ u x) =
          TensorProduct.map u v ((β_ U V).inv.hom (y ⊗ₜ[ℂ⟦X⟧] x)) := by
  refine N.isHadicRep.exists_desc₂ M.isHadicRep
    (fun V U v u => TensorProduct.map u v ∘ₗ (β_ U V).inv.hom) fun V U V' U' h h' v u y x => ?_
  have e : (β_ U' V').inv.hom (h.hom y ⊗ₜ[ℂ⟦X⟧] h'.hom x) =
      TensorProduct.map h'.hom h.hom ((β_ U V).inv.hom (y ⊗ₜ[ℂ⟦X⟧] x)) :=
    congrArg (fun f : V ⊗ U ⟶ U' ⊗ V' => f.hom (y ⊗ₜ[ℂ⟦X⟧] x))
      (BraidedCategory.braiding_inv_naturality h h')
  refine Eq.trans ?_ (congrArg (TensorProduct.map u v) e).symm
  exact LinearMap.congr_fun (TensorProduct.map_comp u v h'.hom h.hom) _

/-- The braiding of two representations, as a linear map. -/
def swap (M N : HadicRep Λ B α) : M.M ⊗[ℂ⟦X⟧] N.M →ₗ[ℂ⟦X⟧] N.M ⊗[ℂ⟦X⟧] M.M :=
  (exists_swap M N).choose

/-- The inverse braiding, as a linear map. -/
def unswap (M N : HadicRep Λ B α) : N.M ⊗[ℂ⟦X⟧] M.M →ₗ[ℂ⟦X⟧] M.M ⊗[ℂ⟦X⟧] N.M :=
  (exists_unswap M N).choose

section

variable {M N : HadicRep Λ B α} {U V : HadicWeightRep Λ B α} {u : U.M →ₗ[ℂ⟦X⟧] M.M}
  {v : V.M →ₗ[ℂ⟦X⟧] N.M}

/-- On the images of weight representations the braiding is theirs. -/
theorem swap_map (hu : IsEquivariant M.op U u) (hv : IsEquivariant N.op V v)
    (z : U.M ⊗[ℂ⟦X⟧] V.M) : swap M N (TensorProduct.map u v z) =
      TensorProduct.map v u ((β_ U V).hom.hom z) :=
  LinearMap.congr_fun (f := swap M N ∘ₗ TensorProduct.map u v)
    (g := TensorProduct.map v u ∘ₗ (β_ U V).hom.hom)
    (TensorProduct.ext' fun x y => (exists_swap M N).choose_spec U V u v hu hv x y) z

theorem unswap_map (hu : IsEquivariant M.op U u) (hv : IsEquivariant N.op V v)
    (z : V.M ⊗[ℂ⟦X⟧] U.M) : unswap M N (TensorProduct.map v u z) =
      TensorProduct.map u v ((β_ U V).inv.hom z) :=
  LinearMap.congr_fun (f := unswap M N ∘ₗ TensorProduct.map v u)
    (g := TensorProduct.map u v ∘ₗ (β_ U V).inv.hom)
    (TensorProduct.ext' fun x y => (exists_unswap M N).choose_spec V U v u hv hu x y) z

end

theorem swap_unswap (M N : HadicRep Λ B α) : swap M N ∘ₗ unswap M N = LinearMap.id :=
  N.isHadicRep.hom_ext₂ M.isHadicRep fun V U v u hv hu y x => by
    have e : (β_ U V).hom.hom ((β_ U V).inv.hom (y ⊗ₜ[ℂ⟦X⟧] x)) = y ⊗ₜ[ℂ⟦X⟧] x :=
      congrArg (fun f : V ⊗ U ⟶ V ⊗ U => f.hom (y ⊗ₜ[ℂ⟦X⟧] x)) (β_ U V).inv_hom_id
    exact (congrArg (swap M N) (unswap_map hu hv (y ⊗ₜ x))).trans
      ((swap_map hu hv _).trans (congrArg (TensorProduct.map v u) e))

theorem unswap_swap (M N : HadicRep Λ B α) : unswap M N ∘ₗ swap M N = LinearMap.id :=
  M.isHadicRep.hom_ext₂ N.isHadicRep fun U V u v hu hv x y => by
    have e : (β_ U V).inv.hom ((β_ U V).hom.hom (x ⊗ₜ[ℂ⟦X⟧] y)) = x ⊗ₜ[ℂ⟦X⟧] y :=
      congrArg (fun f : U ⊗ V ⟶ U ⊗ V => f.hom (x ⊗ₜ[ℂ⟦X⟧] y)) (β_ U V).hom_inv_id
    exact (congrArg (unswap M N) (swap_map hu hv (x ⊗ₜ y))).trans
      ((unswap_map hu hv _).trans (congrArg (TensorProduct.map u v) e))

/-- The braiding commutes with the generators. -/
theorem swap_comp_tensorOp (M N : HadicRep Λ B α) (g : 𝔥 ⊕ ι ⊕ ι) :
    swap M N ∘ₗ tensorOp M N g 0 1 = tensorOp N M g 0 1 ∘ₗ swap M N :=
  M.isHadicRep.hom_ext₂ N.isHadicRep fun U V u v hu hv x y => by
    have e : (β_ U V).hom.hom (generatorOp (U.tensorObj V) g (x ⊗ₜ y)) =
        generatorOp (V.tensorObj U) g ((β_ U V).hom.hom (x ⊗ₜ y)) := by
      rw [← generatorMatrix_zero_one, ← generatorMatrix_zero_one]
      exact LinearMap.congr_fun (intertwines_hom (β_ U V).hom g 0 1) _
    exact (congrArg (swap M N) ((isEquivariant_map hu hv).apply g (x ⊗ₜ y)).symm).trans
      ((swap_map hu hv _).trans ((congrArg (TensorProduct.map v u) e).trans
        (((isEquivariant_map hv hu).apply g _).trans
          (congrArg (tensorOp N M g 0 1) (swap_map hu hv (x ⊗ₜ y)).symm))))

/-- The braiding of two representations. -/
def braidingIso (M N : HadicRep Λ B α) : M ⊗ N ≅ N ⊗ M :=
  isoOfLinearEquiv (LinearEquiv.ofLinearMap (swap M N) (unswap M N) (swap_unswap M N)
    (unswap_swap M N)) (swap_comp_tensorOp M N)

theorem swap_naturality {M M' N N' : HadicRep Λ B α} (f : M ⟶ M') (f' : N ⟶ N') :
    swap M' N' ∘ₗ TensorProduct.map f.hom f'.hom =
      TensorProduct.map f'.hom f.hom ∘ₗ swap M N :=
  M.isHadicRep.hom_ext₂ N.isHadicRep fun _ _ u v hu hv x y =>
    (swap_map (f.isEquivariant_comp hu) (f'.isEquivariant_comp hv) (x ⊗ₜ y)).trans
      ((LinearMap.congr_fun (TensorProduct.map_comp f'.hom f.hom v u) _).trans
        (congrArg (TensorProduct.map f'.hom f.hom) (swap_map hu hv (x ⊗ₜ y)).symm))

section Hexagon

variable {M N P : HadicRep Λ B α} {U V W : HadicWeightRep Λ B α} {u : U.M →ₗ[ℂ⟦X⟧] M.M}
  {v : V.M →ₗ[ℂ⟦X⟧] N.M} {w : W.M →ₗ[ℂ⟦X⟧] P.M}

/-- The braiding of the last two factors, on the images of weight representations. -/
theorem swap_last_map (hu : IsEquivariant M.op U u) (hw : IsEquivariant P.op W w)
    (ζ : V.M ⊗[ℂ⟦X⟧] (U.M ⊗[ℂ⟦X⟧] W.M)) :
    TensorProduct.map LinearMap.id (swap M P) (TensorProduct.map v (TensorProduct.map u w) ζ) =
      TensorProduct.map v (TensorProduct.map w u)
        (TensorProduct.map LinearMap.id (β_ U W).hom.hom ζ) := by
  refine LinearMap.congr_fun (f := TensorProduct.map LinearMap.id (swap M P) ∘ₗ
    TensorProduct.map v (TensorProduct.map u w))
    (g := TensorProduct.map v (TensorProduct.map w u) ∘ₗ
        TensorProduct.map LinearMap.id (β_ U W).hom.hom) (TensorProduct.ext' fun y ξ => ?_) ζ
  exact congrArg (v y ⊗ₜ[ℂ⟦X⟧] ·) (swap_map hu hw ξ)

/-- The braiding of the first two factors, on the images of weight representations. -/
theorem swap_first_map (hu : IsEquivariant M.op U u) (hw : IsEquivariant P.op W w)
    (ζ : (U.M ⊗[ℂ⟦X⟧] W.M) ⊗[ℂ⟦X⟧] V.M) :
    TensorProduct.map (swap M P) LinearMap.id (TensorProduct.map (TensorProduct.map u w) v ζ) =
      TensorProduct.map (TensorProduct.map w u) v
        (TensorProduct.map (β_ U W).hom.hom LinearMap.id ζ) := by
  refine LinearMap.congr_fun (f := TensorProduct.map (swap M P) LinearMap.id ∘ₗ
    TensorProduct.map (TensorProduct.map u w) v)
    (g := TensorProduct.map (TensorProduct.map w u) v ∘ₗ
        TensorProduct.map (β_ U W).hom.hom LinearMap.id) (TensorProduct.ext' fun ξ y => ?_) ζ
  exact congrArg (· ⊗ₜ[ℂ⟦X⟧] v y) (swap_map hu hw ξ)

end Hexagon

instance braidedCategory : BraidedCategory (HadicRep Λ B α) where
  braiding := braidingIso
  braiding_naturality_right M _ _ f := Hom.ext (swap_naturality (𝟙 M) f)
  braiding_naturality_left f P := Hom.ext (swap_naturality f (𝟙 P))
  hexagon_forward M N P := Hom.ext <| TensorProduct.ext_threefold fun m n p => by
    obtain ⟨U, u, x, hu, rfl⟩ := M.isHadicRep.exists_apply_eq m
    obtain ⟨V, v, y, hv, rfl⟩ := N.isHadicRep.exists_apply_eq n
    obtain ⟨W, w, z, hw, rfl⟩ := P.isHadicRep.exists_apply_eq p
    have e := congrArg (fun f : (U ⊗ V) ⊗ W ⟶ V ⊗ W ⊗ U => f.hom ((x ⊗ₜ[ℂ⟦X⟧] y) ⊗ₜ[ℂ⟦X⟧] z))
      (BraidedCategory.hexagon_forward U V W)
    have h₁ : TensorProduct.assoc ℂ⟦X⟧ N.M P.M M.M (swap M (tensor N P)
        (u x ⊗ₜ (v y ⊗ₜ w z))) = TensorProduct.map v (TensorProduct.map w u)
          (TensorProduct.assoc ℂ⟦X⟧ V.M W.M U.M
            ((β_ U (V ⊗ W)).hom.hom (x ⊗ₜ[ℂ⟦X⟧] (y ⊗ₜ[ℂ⟦X⟧] z)))) :=
      (congrArg (TensorProduct.assoc ℂ⟦X⟧ N.M P.M M.M) (swap_map (N := tensor N P) hu
        (isEquivariant_map hv hw) (x ⊗ₜ (y ⊗ₜ z)))).trans
          (LinearMap.congr_fun (TensorProduct.map_map_comp_assoc_eq v w u) _).symm
    have h₂ : TensorProduct.map LinearMap.id (swap M P) (TensorProduct.assoc ℂ⟦X⟧ N.M M.M P.M
        (swap M N (u x ⊗ₜ v y) ⊗ₜ w z)) = TensorProduct.map v (TensorProduct.map w u)
          (TensorProduct.map LinearMap.id (β_ U W).hom.hom (TensorProduct.assoc ℂ⟦X⟧ V.M U.M W.M
            ((β_ U V).hom.hom (x ⊗ₜ[ℂ⟦X⟧] y) ⊗ₜ[ℂ⟦X⟧] z))) := by
      refine Eq.trans (congrArg (TensorProduct.map LinearMap.id (swap M P)) ?_)
        (swap_last_map hu hw _)
      exact (congrArg (fun ξ => TensorProduct.assoc ℂ⟦X⟧ N.M M.M P.M (ξ ⊗ₜ w z))
        (swap_map hu hv (x ⊗ₜ y))).trans (TensorProduct.map_map_assoc v u w
          ((β_ U V).hom.hom (x ⊗ₜ[ℂ⟦X⟧] y) ⊗ₜ[ℂ⟦X⟧] z)).symm
    exact h₁.trans ((congrArg (TensorProduct.map v (TensorProduct.map w u)) e).trans h₂.symm)
  hexagon_reverse M N P := Hom.ext <| TensorProduct.ext <| LinearMap.ext fun m =>
    TensorProduct.ext' fun n p => by
    obtain ⟨U, u, x, hu, rfl⟩ := M.isHadicRep.exists_apply_eq m
    obtain ⟨V, v, y, hv, rfl⟩ := N.isHadicRep.exists_apply_eq n
    obtain ⟨W, w, z, hw, rfl⟩ := P.isHadicRep.exists_apply_eq p
    have e := congrArg (fun f : U ⊗ V ⊗ W ⟶ (W ⊗ U) ⊗ V => f.hom (x ⊗ₜ[ℂ⟦X⟧] (y ⊗ₜ[ℂ⟦X⟧] z)))
      (BraidedCategory.hexagon_reverse U V W)
    have h₁ : (TensorProduct.assoc ℂ⟦X⟧ P.M M.M N.M).symm (swap (tensor M N) P
        ((u x ⊗ₜ v y) ⊗ₜ w z)) = TensorProduct.map (TensorProduct.map w u) v
          ((TensorProduct.assoc ℂ⟦X⟧ W.M U.M V.M).symm
            ((β_ (U ⊗ V) W).hom.hom ((x ⊗ₜ[ℂ⟦X⟧] y) ⊗ₜ[ℂ⟦X⟧] z))) :=
      (congrArg (TensorProduct.assoc ℂ⟦X⟧ P.M M.M N.M).symm (swap_map (M := tensor M N)
        (isEquivariant_map hu hv) hw ((x ⊗ₜ y) ⊗ₜ z))).trans
          (TensorProduct.map_map_assoc_symm w u v _).symm
    have h₂ : TensorProduct.map (swap M P) LinearMap.id ((TensorProduct.assoc ℂ⟦X⟧ M.M P.M N.M).symm
        (u x ⊗ₜ swap N P (v y ⊗ₜ w z))) = TensorProduct.map (TensorProduct.map w u) v
          (TensorProduct.map (β_ U W).hom.hom LinearMap.id
            ((TensorProduct.assoc ℂ⟦X⟧ U.M W.M V.M).symm
              (x ⊗ₜ[ℂ⟦X⟧] (β_ V W).hom.hom (y ⊗ₜ[ℂ⟦X⟧] z)))) := by
      refine Eq.trans (congrArg (TensorProduct.map (swap M P) LinearMap.id) ?_)
        (swap_first_map hu hw _)
      exact (congrArg (fun ξ => (TensorProduct.assoc ℂ⟦X⟧ M.M P.M N.M).symm (u x ⊗ₜ ξ))
        (swap_map hv hw (y ⊗ₜ z))).trans (TensorProduct.map_map_assoc_symm u w v
          (x ⊗ₜ[ℂ⟦X⟧] (β_ V W).hom.hom (y ⊗ₜ[ℂ⟦X⟧] z))).symm
    exact h₁.trans ((congrArg (TensorProduct.map (TensorProduct.map w u) v) e).trans h₂.symm)

/-- On representations of finite rank the braiding is theirs. -/
theorem braiding_ofRep (M N : HadicWeightRep Λ B α) :
    (β_ (ofRep M) (ofRep N)).hom.hom = (β_ M N).hom.hom :=
  TensorProduct.ext' fun x y =>
    (swap_map (M := ofRep M) (N := ofRep N) (u := LinearMap.id) (v := LinearMap.id)
      (fun _ => rfl) (fun _ => rfl) (x ⊗ₜ y)).trans
        (LinearMap.congr_fun TensorProduct.map_id ((β_ M N).hom.hom (x ⊗ₜ[ℂ⟦X⟧] y)))

end Braiding

section Ext

variable {M N : HadicRep Λ B α} {U V : HadicWeightRep Λ B α} {u : U.M →ₗ[ℂ⟦X⟧] M.M}
  {v : V.M →ₗ[ℂ⟦X⟧] N.M}

/-- On the images of weight representations, every braiding of the representations is that of the
weight representations. -/
theorem braiding_map (b : BraidedCategory (HadicRep Λ B α)) (hu : IsEquivariant M.op U u)
    (hv : IsEquivariant N.op V v) (x : U.M) (y : V.M) :
    (b.braiding M N).hom.hom (u x ⊗ₜ[ℂ⟦X⟧] v y) =
      TensorProduct.map v u ((b.braiding (ofRep U) (ofRep V)).hom.hom (x ⊗ₜ[ℂ⟦X⟧] y)) :=
  congrArg (fun f : ofRep U ⊗ ofRep V ⟶ N ⊗ M => f.hom (x ⊗ₜ[ℂ⟦X⟧] y))
    (b.braiding_naturality (ofEquivariant hu) (ofEquivariant hv))

/-- A braiding of the representations is determined by its values on those of finite rank. -/
theorem braidedCategory_ext {b b' : BraidedCategory (HadicRep Λ B α)}
    (h : ∀ M N : HadicWeightRep Λ B α, (b.braiding (ofRep M) (ofRep N)).hom.hom =
      (b'.braiding (ofRep M) (ofRep N)).hom.hom) : b = b' := by
  have e : b.braiding = b'.braiding := funext fun M => funext fun N => Iso.ext <| Hom.ext <|
    M.isHadicRep.hom_ext₂ N.isHadicRep fun U V u v hu hv x y => (braiding_map b hu hv x y).trans <|
      (congrArg (TensorProduct.map v u) (LinearMap.congr_fun (h U V) (x ⊗ₜ[ℂ⟦X⟧] y))).trans
        (braiding_map b' hu hv x y).symm
  cases b
  cases b'
  congr

end Ext

end HadicRep

end FurtherTheory
