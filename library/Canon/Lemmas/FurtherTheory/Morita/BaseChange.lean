/-
Extension of scalars between Morita bicategories, as a homomorphism of bicategories.
-/
import Canon.Lemmas.FurtherTheory.Morita.BaseChangeBimodule
import Canon.Lemmas.Morita.Based

/-!
# Extension of scalars between Morita bicategories

Let `K` be a commutative algebra over a commutative ring `k`. Extension of scalars
`A ↦ K ⊗ A`, `M ↦ K ⊗ M` is a homomorphism of bicategories from the Morita bicategory of `k` to
that of `K`.

## Main definitions

* `FurtherTheory.MoritaBaseChange.functor k K`: this homomorphism.
-/

universe u

open CategoryTheory Bicategory MulOpposite
open scoped TensorProduct

namespace FurtherTheory.MoritaBaseChange

open Morita Morita.Alg2 Morita.Bimodule

variable {k : Type u} [CommRing k] (K : Type u) [CommRing K] [Algebra k K]
  {A B C D : Alg2.{u} k}

/-- The `K`-algebra `K ⊗ A`. -/
abbrev obj (A : Alg2.{u} k) : Alg2.{u} K :=
  of K (K ⊗[k] A.carrier)

/-- The bimodule `K ⊗ M`. -/
abbrev map (M : A ⟶ B) : obj K A ⟶ obj K B :=
  BimoduleCat.of (bimodule K M.str)

/-- The map `K ⊗ f` of bimodules. -/
def map₂ {M N : A ⟶ B} (f : M ⟶ N) : map K M ⟶ map K N :=
  BimoduleCat.Hom.mk' ((BimoduleCat.Hom.toLinearMap f).baseChange K) (baseChange_isHom K f.2)

/-- The extension of the identity bimodule is the identity bimodule. -/
def mapId (A : Alg2.{u} k) : map K (𝟙 A) ≅ 𝟙 (obj K A) :=
  BimoduleCat.isoMk (LinearEquiv.refl K (K ⊗[k] A.carrier)) (regular_isHom K)

/-- Extension of scalars commutes with the relative tensor product. -/
def mapComp (M : A ⟶ B) (N : B ⟶ C) : map K (M ≫ N) ≅ map K M ≫ map K N :=
  BimoduleCat.isoMk (tensorEquiv K M.str N.str).symm (tensorEquiv_isHom K M.str N.str).symm

/-- The extension of a map of bimodules at a pure tensor. -/
@[simp]
theorem map₂_tmul {M N : A ⟶ B} (f : M ⟶ N) (r : K) (m : M.carrier) :
    map₂ K f (r ⊗ₜ[k] m) = r ⊗ₜ[k] f m :=
  rfl

/-- The comparison of composites at a pure tensor. -/
@[simp]
theorem mapComp_hom_tmul (M : A ⟶ B) (N : B ⟶ C) (r : K) (m : M.carrier) (n : N.carrier) :
    (mapComp K M N).hom (r ⊗ₜ[k] tmul M.str N.str m n) =
      r • tmul (map K M).str (map K N).str ((1 : K) ⊗ₜ[k] m) ((1 : K) ⊗ₜ[k] n) :=
  rfl

/-- Two 2-cells out of `K ⊗ M` that agree at the elements `1 ⊗ m` are equal. -/
theorem ext_map {M : A ⟶ B} {R : obj K A ⟶ obj K B} {η θ : map K M ⟶ R}
    (h : ∀ m : M.carrier, η ((1 : K) ⊗ₜ[k] m) = θ ((1 : K) ⊗ₜ[k] m)) : η = θ :=
  hom₂_ext (ext_one_tmul K h)

/-- Two 2-cells out of `K ⊗ (M ⊗_B N)` that agree at the elements `1 ⊗ (m ⊗ n)` are equal. -/
theorem ext_map₂ {M : A ⟶ B} {N : B ⟶ C} {R : obj K A ⟶ obj K C} {η θ : map K (M ≫ N) ⟶ R}
    (h : ∀ m n, η ((1 : K) ⊗ₜ[k] tmul M.str N.str m n) = θ ((1 : K) ⊗ₜ[k] tmul M.str N.str m n)) :
    η = θ :=
  hom₂_ext (ext_one_tensor K M.str N.str h)

/-- Two 2-cells out of `K ⊗ ((M ⊗_B N) ⊗_C P)` that agree at the elements `1 ⊗ ((m ⊗ n) ⊗ p)` are
equal. -/
theorem ext_map₃ {M : A ⟶ B} {N : B ⟶ C} {P : C ⟶ D} {R : obj K A ⟶ obj K D}
    {η θ : map K ((M ≫ N) ≫ P) ⟶ R}
    (h : ∀ m n p, η ((1 : K) ⊗ₜ[k] tmul (M ≫ N).str P.str (tmul M.str N.str m n) p) =
      θ ((1 : K) ⊗ₜ[k] tmul (M ≫ N).str P.str (tmul M.str N.str m n) p)) : η = θ := by
  refine ext_map₂ K fun z p => ?_
  induction z using Tensor.induction_on with
  | zero =>
    have e : (1 : K) ⊗ₜ[k] tmul (M ≫ N).str P.str 0 p = 0 := by
      rw [_root_.map_zero, LinearMap.zero_apply, TensorProduct.tmul_zero]
    rw [e]
    exact (LinearMap.map_zero (BimoduleCat.Hom.toLinearMap η)).trans
      (LinearMap.map_zero (BimoduleCat.Hom.toLinearMap θ)).symm
  | add z w hz hw =>
    have e : (1 : K) ⊗ₜ[k] tmul (M ≫ N).str P.str (z + w) p =
        (1 : K) ⊗ₜ[k] tmul (M ≫ N).str P.str z p + (1 : K) ⊗ₜ[k] tmul (M ≫ N).str P.str w p := by
      rw [_root_.map_add, LinearMap.add_apply, TensorProduct.tmul_add]
    rw [e]
    exact (LinearMap.map_add (BimoduleCat.Hom.toLinearMap η) _ _).trans
      ((congrArg₂ (· + ·) hz hw).trans
        (LinearMap.map_add (BimoduleCat.Hom.toLinearMap θ) _ _).symm)
  | tmul m n => exact h m n p

/-! ### Marked elements -/

open Based (base)

instance basedMap (M : A ⟶ B) [Based M] : Based (map K M) :=
  ⟨(1 : K) ⊗ₜ[k] (base : M.carrier)⟩

instance cyclicMap (M : A ⟶ B) [Based M] [Cyclic M] : Cyclic (map K M) := by
  refine ⟨fun (p : K ⊗[k] M.carrier) => ?_⟩
  induction p using TensorProduct.induction_on with
  | zero => exact ⟨0, (LinearMap.congr_fun (_root_.map_zero (map K M).str.lsmul) _)⟩
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨a + b, LinearMap.congr_fun (_root_.map_add (map K M).str.lsmul a b) _⟩
  | tmul r m =>
    obtain ⟨a, rfl⟩ := Cyclic.exists_lsmul (f := M) m
    exact ⟨r ⊗ₜ[k] a, congrArg (fun q : K => q ⊗ₜ[k] M.str.lsmul a base) (mul_one r)⟩

instance preservesMap₂ {M N : A ⟶ B} [Based M] [Based N] (f : M ⟶ N) [Preserves f] :
    Preserves (map₂ K f) :=
  ⟨congrArg (fun n : N.carrier => (1 : K) ⊗ₜ[k] n) (Preserves.map_base (η := f))⟩

instance preservesMapId (A : Alg2.{u} k) : Preserves (mapId K A).hom :=
  ⟨rfl⟩

instance preservesMapComp (M : A ⟶ B) (N : B ⟶ C) [Based M] [Based N] :
    Preserves (mapComp K M N).hom :=
  ⟨one_smul K (tmul (map K M).str (map K N).str ((1 : K) ⊗ₜ[k] (base : M.carrier))
    ((1 : K) ⊗ₜ[k] (base : N.carrier)))⟩

/-- Extension of scalars `A ↦ K ⊗ A`, `M ↦ K ⊗ M`, as a homomorphism of bicategories between
Morita bicategories. -/
def functor (k K : Type u) [CommRing k] [CommRing K] [Algebra k K] : Alg2.{u} k ⥤ᵖ Alg2.{u} K where
  obj := obj K
  map := map K
  map₂ := map₂ K
  mapId := mapId K
  mapComp := mapComp K
  map₂_id M := ext_map K fun m => rfl
  map₂_comp f g := ext_map K fun m => rfl
  map₂_whisker_left M N P f := ext_map₂ K fun m n => by
    let : Based M := ⟨m⟩
    let : Based N := ⟨n⟩
    let : Based P := ⟨f n⟩
    have : Preserves f := ⟨rfl⟩
    exact (Preserves.map_base (η := map₂ K (M ◁ f))).trans (Preserves.map_base
      (η := (mapComp K M N).hom ≫ map K M ◁ map₂ K f ≫ (mapComp K M P).inv)).symm
  map₂_whisker_right {_ _ _ M N} f P := ext_map₂ K fun m n => by
    let : Based M := ⟨m⟩
    let : Based N := ⟨f m⟩
    let : Based P := ⟨n⟩
    have : Preserves f := ⟨rfl⟩
    exact (Preserves.map_base (η := map₂ K (f ▷ P))).trans (Preserves.map_base
      (η := (mapComp K M P).hom ≫ map₂ K f ▷ map K P ≫ (mapComp K N P).inv)).symm
  map₂_associator M N P := ext_map₃ K fun m n p => by
    let : Based M := ⟨m⟩
    let : Based N := ⟨n⟩
    let : Based P := ⟨p⟩
    exact (Preserves.map_base (η := map₂ K (α_ M N P).hom)).trans (Preserves.map_base
      (η := (mapComp K (M ≫ N) P).hom ≫ (mapComp K M N).hom ▷ map K P ≫
        (α_ (map K M) (map K N) (map K P)).hom ≫ map K M ◁ (mapComp K N P).inv ≫
          (mapComp K M (N ≫ P)).inv)).symm
  map₂_left_unitor {A _} M := ext_map₂ K fun (a : A.carrier) m => by
    have e : tmul (𝟙 A : A ⟶ A).str M.str a m =
        tmul (𝟙 A : A ⟶ A).str M.str (1 : A.carrier) (M.str.lsmul a m) := by
      rw [← tmul_rsmul]
      exact congrArg (fun x : A.carrier => tmul (𝟙 A : A ⟶ A).str M.str x m) (one_mul a).symm
    rw [e]
    let : Based M := ⟨M.str.lsmul a m⟩
    exact (Preserves.map_base (η := map₂ K (λ_ M).hom)).trans (Preserves.map_base
      (η := (mapComp K (𝟙 A) M).hom ≫ (mapId K A).hom ▷ map K M ≫ (λ_ (map K M)).hom)).symm
  map₂_right_unitor {_ B} M := ext_map₂ K fun m (b : B.carrier) => by
    have e : tmul M.str (𝟙 B : B ⟶ B).str m b =
        tmul M.str (𝟙 B : B ⟶ B).str (M.str.rsmul (op b) m) (1 : B.carrier) := by
      rw [tmul_rsmul]
      exact congrArg (tmul M.str (𝟙 B : B ⟶ B).str m) (mul_one b).symm
    rw [e]
    let : Based M := ⟨M.str.rsmul (op b) m⟩
    exact (Preserves.map_base (η := map₂ K (ρ_ M).hom)).trans (Preserves.map_base
      (η := (mapComp K M (𝟙 B)).hom ≫ map K M ◁ (mapId K B).hom ≫ (ρ_ (map K M)).hom)).symm

end FurtherTheory.MoritaBaseChange
