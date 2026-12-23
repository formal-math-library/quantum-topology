import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Formal series of linear maps

A sequence `f : ℕ → (V →ₗ[k] W)` stands for the series `∑ fₙ ℏⁿ`, that is for a
`k[[ℏ]]`-linear map from `V[[ℏ]]` to `W[[ℏ]]`.  This file gives the composition of such series
(the Cauchy product), constant series, the tensor product with an identity map, and the link
with `PowerSeries (Module.End k V)`.
-/

open Finset
open scoped TensorProduct

namespace FormalHom

variable {k : Type*} [CommRing k]
variable {V W Z Y : Type*}
variable [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
variable [AddCommGroup Z] [Module k Z] [AddCommGroup Y] [Module k Y]

theorem sum_comp {ι : Type*} (s : Finset ι) (g : ι → (W →ₗ[k] Z)) (f : V →ₗ[k] W) :
    (∑ i ∈ s, g i) ∘ₗ f = ∑ i ∈ s, g i ∘ₗ f := by
  ext v
  simp

theorem comp_sum {ι : Type*} (s : Finset ι) (g : W →ₗ[k] Z) (f : ι → (V →ₗ[k] W)) :
    g ∘ₗ (∑ i ∈ s, f i) = ∑ i ∈ s, g ∘ₗ f i := by
  ext v
  simp

/-- Composition of formal series of linear maps: the Cauchy product
`(g ∘ f)ₙ = ∑_{i + j = n} gᵢ ∘ fⱼ`. -/
def comp (g : ℕ → (W →ₗ[k] Z)) (f : ℕ → (V →ₗ[k] W)) : ℕ → (V →ₗ[k] Z) :=
  fun n => ∑ p ∈ antidiagonal n, g p.1 ∘ₗ f p.2

/-- The constant series of a linear map: `f` in degree `0` and `0` in positive degrees. -/
def const (f : V →ₗ[k] W) : ℕ → (V →ₗ[k] W) :=
  fun n => if n = 0 then f else 0

/-- The sequence of coefficients of a power series of endomorphisms. -/
noncomputable def ofSeries (a : PowerSeries (Module.End k V)) : ℕ → (V →ₗ[k] V) :=
  fun n => PowerSeries.coeff n a

theorem comp_apply (g : ℕ → (W →ₗ[k] Z)) (f : ℕ → (V →ₗ[k] W)) (n : ℕ) :
    comp g f n = ∑ p ∈ antidiagonal n, g p.1 ∘ₗ f p.2 := rfl

theorem ofSeries_apply (a : PowerSeries (Module.End k V)) (n : ℕ) :
    ofSeries a n = PowerSeries.coeff n a := rfl

@[simp] theorem const_zero (f : V →ₗ[k] W) : const f 0 = f := rfl

@[simp] theorem const_succ (f : V →ₗ[k] W) (n : ℕ) : const f (n + 1) = 0 := rfl

theorem const_of_ne (f : V →ₗ[k] W) {n : ℕ} (h : n ≠ 0) : const f n = 0 := if_neg h

/-- Composition of formal series of linear maps is associative. -/
theorem comp_assoc (h : ℕ → (Z →ₗ[k] Y)) (g : ℕ → (W →ₗ[k] Z)) (f : ℕ → (V →ₗ[k] W)) :
    comp (comp h g) f = comp h (comp g f) := by
  funext n
  simp only [comp_apply, sum_comp, comp_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_nbij' (fun x => ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩)
    (fun x => ⟨(x.1.1 + x.2.1, x.2.2), (x.1.1, x.2.1)⟩)
  · rintro ⟨⟨i, j⟩, ⟨a, b⟩⟩ hx
    rw [mem_sigma, mem_antidiagonal, mem_antidiagonal] at hx
    rw [mem_sigma, mem_antidiagonal, mem_antidiagonal]
    dsimp only at hx ⊢
    omega
  · rintro ⟨⟨i, j⟩, ⟨a, b⟩⟩ hx
    rw [mem_sigma, mem_antidiagonal, mem_antidiagonal] at hx
    rw [mem_sigma, mem_antidiagonal, mem_antidiagonal]
    dsimp only at hx ⊢
    omega
  · rintro ⟨⟨i, j⟩, ⟨a, b⟩⟩ hx
    rw [mem_sigma, mem_antidiagonal, mem_antidiagonal] at hx
    dsimp only at hx ⊢
    obtain ⟨h1, h2⟩ := hx
    subst h2
    rfl
  · rintro ⟨⟨i, j⟩, ⟨a, b⟩⟩ hx
    rw [mem_sigma, mem_antidiagonal, mem_antidiagonal] at hx
    dsimp only at hx ⊢
    obtain ⟨h1, h2⟩ := hx
    subst h2
    rfl
  · rintro ⟨⟨i, j⟩, ⟨a, b⟩⟩ hx
    exact LinearMap.comp_assoc _ _ _

/-- Composing with a constant series on the left acts on each coefficient. -/
theorem const_comp (g : W →ₗ[k] Z) (f : ℕ → (V →ₗ[k] W)) :
    comp (const g) f = fun n => g ∘ₗ f n := by
  funext n
  rw [comp_apply, Finset.sum_eq_single (0, n)]
  · simp
  · rintro ⟨a, b⟩ hab hne
    have ha : a ≠ 0 := by
      rintro rfl
      simp only [mem_antidiagonal, zero_add] at hab
      exact hne (by rw [hab])
    simp [const_of_ne g ha]
  · intro h
    simp at h

/-- Composing with a constant series on the right acts on each coefficient. -/
theorem comp_const (g : ℕ → (W →ₗ[k] Z)) (f : V →ₗ[k] W) :
    comp g (const f) = fun n => g n ∘ₗ f := by
  funext n
  rw [comp_apply, Finset.sum_eq_single (n, 0)]
  · simp
  · rintro ⟨a, b⟩ hab hne
    have hb : b ≠ 0 := by
      rintro rfl
      simp only [mem_antidiagonal, add_zero] at hab
      exact hne (by rw [hab])
    simp [const_of_ne f hb]
  · intro h
    simp at h

@[simp] theorem const_id_comp (f : ℕ → (V →ₗ[k] W)) : comp (const LinearMap.id) f = f := by
  rw [const_comp]
  rfl

@[simp] theorem comp_const_id (f : ℕ → (V →ₗ[k] W)) : comp f (const LinearMap.id) = f := by
  rw [comp_const]
  rfl

theorem const_comp_const (g : W →ₗ[k] Z) (f : V →ₗ[k] W) :
    comp (const g) (const f) = const (g ∘ₗ f) := by
  rw [const_comp]
  funext n
  rcases n with _ | n <;> simp

theorem comp_add (g : ℕ → (W →ₗ[k] Z)) (f f' : ℕ → (V →ₗ[k] W)) :
    comp g (f + f') = comp g f + comp g f' := by
  funext n
  simp [comp_apply, LinearMap.comp_add, Finset.sum_add_distrib]

theorem add_comp (g g' : ℕ → (W →ₗ[k] Z)) (f : ℕ → (V →ₗ[k] W)) :
    comp (g + g') f = comp g f + comp g' f := by
  funext n
  simp [comp_apply, LinearMap.add_comp, Finset.sum_add_distrib]

theorem ofSeries_mul (a b : PowerSeries (Module.End k V)) :
    ofSeries (a * b) = comp (ofSeries a) (ofSeries b) := by
  funext n
  simp [ofSeries, comp_apply, PowerSeries.coeff_mul, Module.End.mul_eq_comp]

theorem ofSeries_one : ofSeries (1 : PowerSeries (Module.End k V)) = const LinearMap.id := by
  funext n
  rcases n with _ | n <;> simp [ofSeries, PowerSeries.coeff_one, Module.End.one_eq_id]

theorem ofSeries_add (a b : PowerSeries (Module.End k V)) :
    ofSeries (a + b) = ofSeries a + ofSeries b := by
  funext n
  simp [ofSeries]

theorem ofSeries_zero : ofSeries (0 : PowerSeries (Module.End k V)) = 0 := by
  funext n
  simp [ofSeries]

theorem ofSeries_injective :
    Function.Injective (ofSeries : PowerSeries (Module.End k V) → ℕ → (V →ₗ[k] V)) := by
  intro a b h
  ext1 n
  exact congrFun h n

theorem comp_zero (g : ℕ → (W →ₗ[k] Z)) : comp g (0 : ℕ → (V →ₗ[k] W)) = 0 := by
  funext n
  simp [comp_apply]

theorem zero_comp (f : ℕ → (V →ₗ[k] W)) : comp (0 : ℕ → (W →ₗ[k] Z)) f = 0 := by
  funext n
  simp [comp_apply]

theorem comp_neg (g : ℕ → (W →ₗ[k] Z)) (f : ℕ → (V →ₗ[k] W)) : comp g (-f) = -comp g f := by
  funext n
  simp [comp_apply, LinearMap.comp_neg]

theorem neg_comp (g : ℕ → (W →ₗ[k] Z)) (f : ℕ → (V →ₗ[k] W)) : comp (-g) f = -comp g f := by
  funext n
  simp [comp_apply, LinearMap.neg_comp]

/-- A series of scalars commutes with every series of endomorphisms. -/
theorem commute_map_algebraMap (s : PowerSeries k) (a : PowerSeries (Module.End k V)) :
    Commute (PowerSeries.map (algebraMap k (Module.End k V)) s) a := by
  ext1 n
  simp only [PowerSeries.coeff_mul, PowerSeries.coeff_map]
  rw [← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.sum_congr rfl fun p _ => Algebra.commutes _ _

/-- A series of scalars passes through every series of linear maps. -/
theorem comp_ofSeries_map_algebraMap (g : ℕ → (V →ₗ[k] W)) (s : PowerSeries k) :
    comp g (ofSeries (PowerSeries.map (algebraMap k (Module.End k V)) s)) =
      comp (ofSeries (PowerSeries.map (algebraMap k (Module.End k W)) s)) g := by
  funext n
  rw [comp_apply, comp_apply, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => ?_
  ext v
  simp [ofSeries_apply, PowerSeries.coeff_map, Module.algebraMap_end_apply]

/-- Tensoring a formal series of linear maps with the identity of `Y` on the right. -/
def rTensor (Y : Type*) [AddCommGroup Y] [Module k Y] (f : ℕ → (V →ₗ[k] W)) :
    ℕ → (V ⊗[k] Y →ₗ[k] W ⊗[k] Y) :=
  fun n => (f n).rTensor Y

/-- Tensoring a formal series of linear maps with the identity of `Y` on the left. -/
def lTensor (Y : Type*) [AddCommGroup Y] [Module k Y] (f : ℕ → (V →ₗ[k] W)) :
    ℕ → (Y ⊗[k] V →ₗ[k] Y ⊗[k] W) :=
  fun n => (f n).lTensor Y

theorem rTensor_comp (g : ℕ → (W →ₗ[k] Z)) (f : ℕ → (V →ₗ[k] W)) :
    rTensor Y (comp g f) = comp (rTensor Y g) (rTensor Y f) := by
  funext n
  simp only [rTensor, comp_apply, ← LinearMap.rTensor_comp]
  exact map_sum (LinearMap.rTensorHom Y) _ _

theorem lTensor_comp (g : ℕ → (W →ₗ[k] Z)) (f : ℕ → (V →ₗ[k] W)) :
    lTensor Y (comp g f) = comp (lTensor Y g) (lTensor Y f) := by
  funext n
  simp only [lTensor, comp_apply, ← LinearMap.lTensor_comp]
  exact map_sum (LinearMap.lTensorHom Y) _ _

theorem rTensor_const (f : V →ₗ[k] W) : rTensor Y (const f) = const (f.rTensor Y) := by
  funext n
  rcases n with _ | n <;> simp [rTensor]

theorem lTensor_const (f : V →ₗ[k] W) : lTensor Y (const f) = const (f.lTensor Y) := by
  funext n
  rcases n with _ | n <;> simp [lTensor]

theorem rTensor_ofSeries (a : PowerSeries (Module.End k V)) :
    rTensor Y (ofSeries a) =
      ofSeries (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k V Y) a) := by
  funext n
  simp only [rTensor, ofSeries, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map]
  rfl

theorem lTensor_ofSeries (a : PowerSeries (Module.End k V)) :
    lTensor Y (ofSeries a) =
      ofSeries (PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k V Y) a) := by
  funext n
  simp only [lTensor, ofSeries, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map]
  rfl

/-- A series tensored with an identity on the right commutes with a series tensored with an
identity on the left. -/
theorem rTensor_comp_lTensor (f : ℕ → (V →ₗ[k] W)) (g : ℕ → (Z →ₗ[k] Y)) :
    comp (rTensor Y f) (lTensor V g) = comp (lTensor W g) (rTensor Z f) := by
  funext n
  rw [comp_apply, comp_apply, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [rTensor, lTensor, Prod.fst_swap, Prod.snd_swap]
  ext v z
  simp

/-- A series of endomorphisms acting on the first factor of a tensor product commutes with a
series of endomorphisms acting on the second factor. -/
theorem commute_mapAlgHom_rTensor_lTensor (a : PowerSeries (Module.End k V))
    (b : PowerSeries (Module.End k W)) :
    Commute (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k V W) a)
      (PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k W V) b) := by
  apply ofSeries_injective
  rw [ofSeries_mul, ofSeries_mul, ← rTensor_ofSeries, ← lTensor_ofSeries]
  exact rTensor_comp_lTensor (ofSeries a) (ofSeries b)

/-- A two-sided inverse of a series intertwining two series of endomorphisms intertwines them
in the other direction. -/
theorem comp_eq_comp_of_inverse {f : ℕ → (V →ₗ[k] W)} {f' : ℕ → (W →ₗ[k] V)}
    {a : ℕ → (V →ₗ[k] V)} {b : ℕ → (W →ₗ[k] W)} (h : comp f a = comp b f)
    (h₁ : comp f' f = const LinearMap.id) (h₂ : comp f f' = const LinearMap.id) :
    comp f' b = comp a f' := by
  calc comp f' b = comp f' (comp b (comp f f')) := by rw [h₂, comp_const_id]
    _ = comp f' (comp (comp f a) f') := by rw [← comp_assoc b f f', h]
    _ = comp (comp f' f) (comp a f') := by rw [comp_assoc f a f', ← comp_assoc f' f (comp a f')]
    _ = comp a f' := by rw [h₁, const_id_comp]

/-- If `f` intertwines `r₁` and `r₂`, and `A` commutes with `r₂`, then `A ∘ f` intertwines
`r₁` and `r₂`. -/
theorem ofSeries_comp_intertwines {f : ℕ → (V →ₗ[k] W)} {A r₂ : PowerSeries (Module.End k W)}
    {r₁ : ℕ → (V →ₗ[k] V)} (h₁ : comp f r₁ = comp (ofSeries r₂) f) (h₂ : A * r₂ = r₂ * A) :
    comp (comp (ofSeries A) f) r₁ = comp (ofSeries r₂) (comp (ofSeries A) f) := by
  rw [comp_assoc, h₁, ← comp_assoc, ← comp_assoc, ← ofSeries_mul, ← ofSeries_mul, h₂]

/-- If `f` intertwines `r₁` and `r₂`, and `E` commutes with `r₁`, then `f ∘ E` intertwines
`r₁` and `r₂`. -/
theorem comp_ofSeries_intertwines {f : ℕ → (V →ₗ[k] W)} {E r₁ : PowerSeries (Module.End k V)}
    {r₂ : ℕ → (W →ₗ[k] W)} (h₁ : comp f (ofSeries r₁) = comp r₂ f) (h₂ : E * r₁ = r₁ * E) :
    comp (comp f (ofSeries E)) (ofSeries r₁) = comp r₂ (comp f (ofSeries E)) := by
  rw [comp_assoc, ← ofSeries_mul, h₂, ofSeries_mul, ← comp_assoc, h₁, comp_assoc]

section Intertwine

variable {V' : Type*} [AddCommGroup V'] [Module k V']

/-- If `f` intertwines `a` and `a'`, then `f ⊗ id` intertwines `a ⊗ 1 + 1 ⊗ b` and
`a' ⊗ 1 + 1 ⊗ b`. -/
theorem rTensor_intertwines {a : PowerSeries (Module.End k V)}
    {a' : PowerSeries (Module.End k V')} (b : PowerSeries (Module.End k W))
    {f : ℕ → (V →ₗ[k] V')} (hf : comp f (ofSeries a) = comp (ofSeries a') f) :
    comp (rTensor W f) (ofSeries (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k V W) a +
        PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k W V) b)) =
      comp (ofSeries (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k V' W) a' +
        PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k W V') b)) (rTensor W f) := by
  rw [ofSeries_add, ofSeries_add, comp_add, add_comp, ← rTensor_ofSeries, ← rTensor_ofSeries,
    ← lTensor_ofSeries, ← lTensor_ofSeries, ← rTensor_comp, ← rTensor_comp, hf,
    rTensor_comp_lTensor]

/-- If `f` intertwines `b` and `b'`, then `id ⊗ f` intertwines `a ⊗ 1 + 1 ⊗ b` and
`a ⊗ 1 + 1 ⊗ b'`. -/
theorem lTensor_intertwines (a : PowerSeries (Module.End k W))
    {b : PowerSeries (Module.End k V)} {b' : PowerSeries (Module.End k V')}
    {f : ℕ → (V →ₗ[k] V')} (hf : comp f (ofSeries b) = comp (ofSeries b') f) :
    comp (lTensor W f) (ofSeries (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k W V) a +
        PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k V W) b)) =
      comp (ofSeries (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k W V') a +
        PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k V' W) b')) (lTensor W f) := by
  rw [ofSeries_add, ofSeries_add, comp_add, add_comp, ← rTensor_ofSeries, ← rTensor_ofSeries,
    ← lTensor_ofSeries, ← lTensor_ofSeries, ← lTensor_comp, ← lTensor_comp, hf,
    rTensor_comp_lTensor]

theorem coeff_mapAlgHom_rTensor (a : PowerSeries (Module.End k V)) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k V W) a) =
      (PowerSeries.coeff n a).rTensor W := by
  rw [PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map]
  rfl

theorem coeff_mapAlgHom_lTensor (a : PowerSeries (Module.End k V)) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k V W) a) =
      (PowerSeries.coeff n a).lTensor W := by
  rw [PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map]
  rfl

/-- The reassociation of a triple tensor product intertwines the two ways of letting three
series act factor by factor. -/
theorem assoc_intertwines (a : PowerSeries (Module.End k V)) (b : PowerSeries (Module.End k W))
    (c : PowerSeries (Module.End k Z)) :
    comp (const (TensorProduct.assoc k V W Z).toLinearMap)
        (ofSeries (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k (V ⊗[k] W) Z)
          (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k V W) a +
            PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k W V) b) +
          PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k Z (V ⊗[k] W)) c)) =
      comp (ofSeries (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k V (W ⊗[k] Z)) a +
          PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k (W ⊗[k] Z) V)
            (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k W Z) b +
              PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k Z W) c)))
        (const (TensorProduct.assoc k V W Z).toLinearMap) := by
  rw [const_comp, comp_const]
  funext n
  simp only [ofSeries, map_add, coeff_mapAlgHom_rTensor, coeff_mapAlgHom_lTensor]
  apply TensorProduct.ext_threefold
  intro v w z
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearEquiv.coe_coe,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul, map_add]
  abel

/-- The exchange of the two factors intertwines `a ⊗ 1 + 1 ⊗ b` and `b ⊗ 1 + 1 ⊗ a`. -/
theorem comm_intertwines (a : PowerSeries (Module.End k V)) (b : PowerSeries (Module.End k W)) :
    comp (const (TensorProduct.comm k V W).toLinearMap)
        (ofSeries (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k V W) a +
          PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k W V) b)) =
      comp (ofSeries (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k W V) b +
          PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k V W) a))
        (const (TensorProduct.comm k V W).toLinearMap) := by
  rw [const_comp, comp_const]
  funext n
  simp only [ofSeries, map_add, coeff_mapAlgHom_rTensor, coeff_mapAlgHom_lTensor]
  apply TensorProduct.ext'
  intro v w
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearEquiv.coe_coe,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.comm_tmul, map_add]
  abel

/-- The identification of `k ⊗ V` with `V` intertwines `0 ⊗ 1 + 1 ⊗ a` and `a`. -/
theorem lid_intertwines (a : PowerSeries (Module.End k V)) :
    comp (const (TensorProduct.lid k V).toLinearMap)
        (ofSeries (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k k V) 0 +
          PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k V k) a)) =
      comp (ofSeries a) (const (TensorProduct.lid k V).toLinearMap) := by
  rw [const_comp, comp_const]
  funext n
  simp only [ofSeries, map_zero, zero_add, coeff_mapAlgHom_lTensor]
  apply TensorProduct.ext'
  intro c v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.lTensor_tmul,
    TensorProduct.lid_tmul, map_smul]

/-- The identification of `V ⊗ k` with `V` intertwines `a ⊗ 1 + 1 ⊗ 0` and `a`. -/
theorem rid_intertwines (a : PowerSeries (Module.End k V)) :
    comp (const (TensorProduct.rid k V).toLinearMap)
        (ofSeries (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k V k) a +
          PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k k V) 0)) =
      comp (ofSeries a) (const (TensorProduct.rid k V).toLinearMap) := by
  rw [const_comp, comp_const]
  funext n
  simp only [ofSeries, map_zero, add_zero, coeff_mapAlgHom_rTensor]
  apply TensorProduct.ext'
  intro v c
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_tmul,
    TensorProduct.rid_tmul, map_smul]

end Intertwine

section Coherence

variable {V' : Type*} [AddCommGroup V'] [Module k V']

/-- A constant series passes through a series of linear maps when it does so degree by
degree. -/
theorem const_comp_eq_comp_const {A : W →ₗ[k] Z} {B : V →ₗ[k] Y} {F : ℕ → (V →ₗ[k] W)}
    {G : ℕ → (Y →ₗ[k] Z)} (h : ∀ n, A ∘ₗ F n = G n ∘ₗ B) :
    comp (const A) F = comp G (const B) := by
  rw [const_comp, comp_const]
  exact funext h

theorem rTensor_const_id : rTensor Y (const (LinearMap.id : V →ₗ[k] V)) = const LinearMap.id := by
  rw [rTensor_const, LinearMap.rTensor_id]

theorem lTensor_const_id : lTensor Y (const (LinearMap.id : V →ₗ[k] V)) = const LinearMap.id := by
  rw [lTensor_const, LinearMap.lTensor_id]

/-- The reassociation is natural in the first factor. -/
theorem assoc_rTensor_rTensor (f : ℕ → (V →ₗ[k] V')) :
    comp (const (TensorProduct.assoc k V' W Z).toLinearMap) (rTensor Z (rTensor W f)) =
      comp (rTensor (W ⊗[k] Z) f) (const (TensorProduct.assoc k V W Z).toLinearMap) :=
  const_comp_eq_comp_const fun n => by
    apply TensorProduct.ext_threefold
    intro v w z
    simp [rTensor]

/-- The reassociation is natural in the second factor. -/
theorem assoc_rTensor_lTensor (f : ℕ → (W →ₗ[k] V')) :
    comp (const (TensorProduct.assoc k V V' Z).toLinearMap) (rTensor Z (lTensor V f)) =
      comp (lTensor V (rTensor Z f)) (const (TensorProduct.assoc k V W Z).toLinearMap) :=
  const_comp_eq_comp_const fun n => by
    apply TensorProduct.ext_threefold
    intro v w z
    simp [rTensor, lTensor]

/-- The reassociation is natural in the third factor. -/
theorem assoc_lTensor (f : ℕ → (Z →ₗ[k] V')) :
    comp (const (TensorProduct.assoc k V W V').toLinearMap) (lTensor (V ⊗[k] W) f) =
      comp (lTensor V (lTensor W f)) (const (TensorProduct.assoc k V W Z).toLinearMap) :=
  const_comp_eq_comp_const fun n => by
    apply TensorProduct.ext_threefold
    intro v w z
    simp [lTensor]

/-- The left unit identification is natural. -/
theorem lid_lTensor (f : ℕ → (V →ₗ[k] W)) :
    comp (const (TensorProduct.lid k W).toLinearMap) (lTensor k f) =
      comp f (const (TensorProduct.lid k V).toLinearMap) :=
  const_comp_eq_comp_const fun n => by
    ext v
    simp [lTensor]

/-- The right unit identification is natural. -/
theorem rid_rTensor (f : ℕ → (V →ₗ[k] W)) :
    comp (const (TensorProduct.rid k W).toLinearMap) (rTensor k f) =
      comp f (const (TensorProduct.rid k V).toLinearMap) :=
  const_comp_eq_comp_const fun n => by
    ext v
    simp [rTensor]

/-- The exchange of factors is natural in the first factor. -/
theorem comm_rTensor (f : ℕ → (V →ₗ[k] V')) :
    comp (const (TensorProduct.comm k V' W).toLinearMap) (rTensor W f) =
      comp (lTensor W f) (const (TensorProduct.comm k V W).toLinearMap) :=
  const_comp_eq_comp_const fun n => by
    ext v w
    simp [rTensor, lTensor]

/-- The exchange of factors is natural in the second factor. -/
theorem comm_lTensor (f : ℕ → (W →ₗ[k] V')) :
    comp (const (TensorProduct.comm k V V').toLinearMap) (lTensor V f) =
      comp (rTensor V f) (const (TensorProduct.comm k V W).toLinearMap) :=
  const_comp_eq_comp_const fun n => by
    ext v w
    simp [rTensor, lTensor]

set_option maxSynthPendingDepth 3 in
/-- The pentagon identity for the constant series of the reassociations. -/
theorem pentagon_const :
    comp (const (TensorProduct.assoc k V W (Z ⊗[k] Y)).toLinearMap)
        (const (TensorProduct.assoc k (V ⊗[k] W) Z Y).toLinearMap) =
      comp (comp (lTensor V (const (TensorProduct.assoc k W Z Y).toLinearMap))
        (const (TensorProduct.assoc k V (W ⊗[k] Z) Y).toLinearMap))
        (rTensor Y (const (TensorProduct.assoc k V W Z).toLinearMap)) := by
  rw [rTensor_const, lTensor_const, const_comp_const, const_comp_const, const_comp_const]
  congr 1
  apply TensorProduct.ext_fourfold
  intro v w z y
  simp

/-- The triangle identity for the constant series of the reassociation and the unit
identifications. -/
theorem triangle_const :
    comp (lTensor V (const (TensorProduct.lid k W).toLinearMap))
        (const (TensorProduct.assoc k V k W).toLinearMap) =
      rTensor W (const (TensorProduct.rid k V).toLinearMap) := by
  rw [rTensor_const, lTensor_const, const_comp_const]
  congr 1
  apply TensorProduct.ext_threefold
  intro v c w
  simp [TensorProduct.smul_tmul]

/-- The first hexagon identity for the constant series of the reassociations and the exchanges
of factors. -/
theorem hexagon_forward_const :
    comp (comp (const (TensorProduct.assoc k W Z V).toLinearMap)
        (const (TensorProduct.comm k V (W ⊗[k] Z)).toLinearMap))
        (const (TensorProduct.assoc k V W Z).toLinearMap) =
      comp (comp (lTensor W (const (TensorProduct.comm k V Z).toLinearMap))
        (const (TensorProduct.assoc k W V Z).toLinearMap))
        (rTensor Z (const (TensorProduct.comm k V W).toLinearMap)) := by
  rw [rTensor_const, lTensor_const, const_comp_const, const_comp_const, const_comp_const,
    const_comp_const]
  congr 1
  apply TensorProduct.ext_threefold
  intro v w z
  simp

/-- The second hexagon identity for the constant series of the reassociations and the
exchanges of factors. -/
theorem hexagon_reverse_const :
    comp (comp (const (TensorProduct.assoc k Z V W).symm.toLinearMap)
        (const (TensorProduct.comm k (V ⊗[k] W) Z).toLinearMap))
        (const (TensorProduct.assoc k V W Z).symm.toLinearMap) =
      comp (comp (rTensor W (const (TensorProduct.comm k V Z).toLinearMap))
        (const (TensorProduct.assoc k V Z W).symm.toLinearMap))
        (lTensor V (const (TensorProduct.comm k W Z).toLinearMap)) := by
  rw [rTensor_const, lTensor_const, const_comp_const, const_comp_const, const_comp_const,
    const_comp_const]
  congr 1
  ext v w z
  simp

end Coherence

end FormalHom
