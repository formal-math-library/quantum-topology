import Canon.Lemmas.Subfactor.FixedTower
import Canon.Lemmas.FurtherTheorems.IndexFour.Phase
import Canon.Subfactor.SmallIndex.Proofs.GroupSpin.LatticeTransfer
import Canon.Subfactor.Witnesses.JonesTowerAmplification
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Flat.Basic

/-!
# Fixed points in the amplified tower of two by two matrices

Let endomorphisms `π i` of the infinite tensor power of `M₂(ℂ)` preserve the levels and fix the
Jones projections, and let `β i` be endomorphisms of a star-algebra `C` with a faithful trace. The
fixed points of the `π i ⊗ β i` in the levels `M₂^{⊗ k} ⊗ C` form a Jones tower if its first step
has a basis. If the commutant in `C` of the fixed points of the `β i` is a copy of an algebra `D`,
the lattice of relative commutants is described in terms of `D` alone.

## Main results

* `FurtherTheorems.IndexFour.isAlgebraicJonesTower_fixedLevel`: the tower.
* `FurtherTheorems.IndexFour.relativeCommutant_fixedLevel_zero`: its relative commutants.
* `FurtherTheorems.IndexFour.lattice_isomorphic_of_zero`: two such towers with the same `D` have
  isomorphic lattices.
-/

noncomputable section

open scoped TensorProduct

namespace FurtherTheorems.IndexFour

open TensorTower Subfactor Subfactor.JonesAmplification
open Subfactor.Tower (lattice lexp mem_relativeCommutant_iff)

section Tensor

/-- Two additive maps of a tensor product agree if they agree on pure tensors. -/
theorem tensor_ext {B C D : Type*} [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
    [AddCommMonoid D] {F G : B ⊗[ℂ] C → D} (hF : ∀ x y, F (x + y) = F x + F y)
    (hG : ∀ x y, G (x + y) = G x + G y) (h : ∀ t a, F (t ⊗ₜ[ℂ] a) = G (t ⊗ₜ[ℂ] a))
    (x : B ⊗[ℂ] C) : F x = G x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [← TensorProduct.zero_tmul B (0 : C), h]
  | tmul t a => exact h t a
  | add x y hx hy => rw [hF, hG, hx, hy]

variable {B B' C C' : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [Ring B']
  [StarRing B'] [Algebra ℂ B'] [StarModule ℂ B'] [Ring C] [StarRing C] [Algebra ℂ C]
  [StarModule ℂ C] [Ring C'] [StarRing C'] [Algebra ℂ C'] [StarModule ℂ C']

/-- The tensor product of two star-homomorphisms. -/
def tensorHom (f : B →⋆ₐ[ℂ] B') (g : C →⋆ₐ[ℂ] C') : B ⊗[ℂ] C →⋆ₐ[ℂ] B' ⊗[ℂ] C' where
  toAlgHom := Algebra.TensorProduct.map f.toAlgHom g.toAlgHom
  map_star' x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul t a => simp [map_star]
    | add x y hx hy =>
      refine (congrArg _ (star_add x y)).trans ((map_add _ _ _).trans
        ((congrArg₂ (· + ·) hx hy).trans ((star_add _ _).symm.trans ?_)))
      exact congrArg star (map_add _ _ _).symm

/-- The value on a pure tensor. -/
theorem tensorHom_tmul (f : B →⋆ₐ[ℂ] B') (g : C →⋆ₐ[ℂ] C') (t : B) (a : C) :
    tensorHom f g (t ⊗ₜ[ℂ] a) = f t ⊗ₜ[ℂ] g a := rfl

/-- An injective homomorphism of the second factor stays injective. -/
theorem tensorHom_id_injective {g : C →⋆ₐ[ℂ] C'} (hg : Function.Injective g) :
    Function.Injective (tensorHom (StarAlgHom.id ℂ B) g) :=
  Module.Flat.lTensor_preserves_injective_linearMap (M := B) g.toAlgHom.toLinearMap hg

/-- The tensor product of two homomorphisms on an amplification. -/
theorem tensorHom_mem_ampLevel {f : B →⋆ₐ[ℂ] B'} {g : C →⋆ₐ[ℂ] C'} {S : StarSubalgebra ℂ B}
    {S' : StarSubalgebra ℂ B'} (hf : ∀ t ∈ S, f t ∈ S') {x : B ⊗[ℂ] C} (hx : x ∈ ampLevel C S) :
    tensorHom f g x ∈ ampLevel C' S' := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t, ht, a, rfl⟩ := hx
    exact tmul_mem_ampLevel (hf t ht) _
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact SMulMemClass.smul_mem c hx

end Tensor

section System

variable {ι C D : Type*} [Ring C] [StarRing C] [Algebra ℂ C] [StarModule ℂ C] [Ring D]
  [StarRing D] [Algebra ℂ D] [StarModule ℂ D]

/-- The fixed points of the `π i ⊗ β i` in the level `k` of the amplified tower. -/
def fixedLevel (π : ι → TensorTower 2 →⋆ₐ[ℂ] TensorTower 2) (β : ι → C →⋆ₐ[ℂ] C) (k : ℕ) :
    StarSubalgebra ℂ (TensorTower 2 ⊗[ℂ] C) :=
  FixedTower.level (fun i => tensorHom (π i) (β i)) (ampLevel C (level 2 k))

/-- The coefficient of a tensor at a functional of the first factor. -/
def slice (f : TensorTower 2 →ₗ[ℂ] ℂ) : TensorTower 2 ⊗[ℂ] C →ₗ[ℂ] C :=
  (TensorProduct.lid ℂ C).toLinearMap ∘ₗ TensorProduct.map f LinearMap.id

omit [StarRing C] [StarModule ℂ C] in
/-- The coefficient of a pure tensor. -/
theorem slice_tmul (f : TensorTower 2 →ₗ[ℂ] ℂ) (t : TensorTower 2) (a : C) :
    slice f (t ⊗ₜ[ℂ] a) = f t • a := by
  simp [slice]

omit [StarRing C] [StarModule ℂ C] in
/-- Left multiplication by `1 ⊗ p` acts on the coefficients from the left. -/
theorem slice_one_tmul_mul (f : TensorTower 2 →ₗ[ℂ] ℂ) (p : C) (z : TensorTower 2 ⊗[ℂ] C) :
    slice f ((1 : TensorTower 2) ⊗ₜ[ℂ] p * z) = p * slice f z :=
  tensor_ext (F := fun z => slice f ((1 : TensorTower 2) ⊗ₜ[ℂ] p * z))
    (G := fun z => p * slice f z) (fun x y => by rw [mul_add, map_add])
    (fun x y => by rw [map_add, mul_add]) (fun t a => by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, slice_tmul, slice_tmul, mul_smul_comm]) z

omit [StarRing C] [StarModule ℂ C] in
/-- Right multiplication by `1 ⊗ p` acts on the coefficients from the right. -/
theorem slice_mul_one_tmul (f : TensorTower 2 →ₗ[ℂ] ℂ) (p : C) (z : TensorTower 2 ⊗[ℂ] C) :
    slice f (z * (1 : TensorTower 2) ⊗ₜ[ℂ] p) = slice f z * p :=
  tensor_ext (F := fun z => slice f (z * (1 : TensorTower 2) ⊗ₜ[ℂ] p))
    (G := fun z => slice f z * p) (fun x y => by rw [add_mul, map_add])
    (fun x y => by rw [map_add, add_mul]) (fun t a => by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, slice_tmul, slice_tmul, smul_mul_assoc]) z

/-- The functional that reads a matrix entry of a local operator. -/
def entry (T : Finset ℕ) (j : Config 2 T × Config 2 T) : TensorTower 2 →ₗ[ℂ] ℂ :=
  (Fintype.card (Config 2 T) : ℂ) •
    TensorTower.tr ∘ₗ LinearMap.mulLeft ℂ (star (of T (Matrix.single j.1 j.2 (1 : ℂ))))

/-- The matrix entries of a matrix unit. -/
theorem entry_of_single (T : Finset ℕ) (j l : Config 2 T × Config 2 T) :
    entry T j (of T (Matrix.single l.1 l.2 (1 : ℂ))) = if j = l then 1 else 0 := by
  show (Fintype.card (Config 2 T) : ℂ) * TensorTower.tr _ = _
  rw [LinearMap.mulLeft_apply, tr_star_of_single_mul_of_single]
  split_ifs
  · push_cast
    exact mul_inv_cancel₀ (card_config_ne_zero T)
  · exact mul_zero _

variable {π : ι → TensorTower 2 →⋆ₐ[ℂ] TensorTower 2} {β : ι → C →⋆ₐ[ℂ] C}
  {δ : ι → D →⋆ₐ[ℂ] D} {g : D →⋆ₐ[ℂ] C}

/-- A fixed point of the `β i` gives an element of the zeroth level. -/
theorem one_tmul_mem_fixedLevel {a : C} (ha : ∀ i, β i a = a) (k : ℕ) :
    (1 : TensorTower 2) ⊗ₜ[ℂ] a ∈ fixedLevel π β k :=
  FixedTower.mem_level.2 ⟨tmul_mem_ampLevel (one_mem _) a, fun i => by
    rw [tensorHom_tmul, map_one, ha i]⟩

/-- The zeroth level consists of the fixed points of the `β i`. -/
theorem exists_eq_one_tmul {z : TensorTower 2 ⊗[ℂ] C} (hz : z ∈ fixedLevel π β 0) :
    ∃ a, (∀ i, β i a = a) ∧ z = (1 : TensorTower 2) ⊗ₜ[ℂ] a := by
  obtain ⟨hzf, hzg⟩ := FixedTower.mem_level.1 hz
  rw [level_zero] at hzf
  obtain ⟨a, rfl⟩ := exists_eq_one_tmul_of_mem_ampLevel_bot hzf
  refine ⟨a, fun i => ?_, rfl⟩
  have h := congrArg (slice TensorTower.tr) (hzg i)
  rwa [tensorHom_tmul, map_one, slice_tmul, slice_tmul, TensorTower.tr_one, one_smul,
    one_smul] at h

/-- An element of the amplified level whose coefficients lie in the range of `g` is in the range of
`1 ⊗ g`. -/
theorem exists_eq_tensorHom {k : ℕ} {z : TensorTower 2 ⊗[ℂ] C} (hz : z ∈ ampLevel C (level 2 k))
    (hzg : ∀ f, slice f z ∈ Set.range g) :
    ∃ y ∈ ampLevel D (level 2 k), z = tensorHom (StarAlgHom.id ℂ (TensorTower 2)) g y := by
  obtain ⟨b, hb⟩ := exists_eq_sum_of_single_tmul hz
  have hc : ∀ j, ∃ a, g a = b j := fun j => by
    have h := hzg (entry (Finset.range k) j)
    rwa [hb, map_sum, Finset.sum_eq_single j, slice_tmul, entry_of_single, if_pos rfl,
      one_smul] at h
    · exact fun l _ hl => by
        rw [slice_tmul, entry_of_single, if_neg (Ne.symm hl), zero_smul]
    · exact fun h => absurd (Finset.mem_univ j) h
  choose c hc using hc
  refine ⟨∑ j, of (Finset.range k) (Matrix.single j.1 j.2 (1 : ℂ)) ⊗ₜ[ℂ] c j,
    sum_mem fun j _ => tmul_mem_ampLevel (of_mem_loc _) _, ?_⟩
  rw [hb, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [tensorHom_tmul, hc]; rfl

/-- An element that commutes with the range of `g` commutes with that of `1 ⊗ g`. -/
theorem one_tmul_mul_tensorHom {a : C} (ha : ∀ b, a * g b = g b * a) (y : TensorTower 2 ⊗[ℂ] D) :
    (1 : TensorTower 2) ⊗ₜ[ℂ] a * tensorHom (StarAlgHom.id ℂ (TensorTower 2)) g y =
      tensorHom (StarAlgHom.id ℂ (TensorTower 2)) g y * (1 : TensorTower 2) ⊗ₜ[ℂ] a := by
  refine tensor_ext
    (F := fun y => (1 : TensorTower 2) ⊗ₜ[ℂ] a * tensorHom (StarAlgHom.id ℂ (TensorTower 2)) g y)
    (G := fun y => tensorHom (StarAlgHom.id ℂ (TensorTower 2)) g y * (1 : TensorTower 2) ⊗ₜ[ℂ] a)
    (fun x y => by rw [map_add, mul_add]) (fun x y => by rw [map_add, add_mul])
    (fun t b => ?_) y
  show (1 : TensorTower 2) ⊗ₜ[ℂ] a * (t ⊗ₜ[ℂ] g b) = (t ⊗ₜ[ℂ] g b) * (1 : TensorTower 2) ⊗ₜ[ℂ] a
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    ha]

/-- **The relative commutants of the zeroth level.** Let `g` identify `D` with the commutant in `C`
of the fixed points of the `β i`, and let the `δ i` be the `β i` on `D`. Then the relative
commutants of the zeroth level are the levels of the fixed points of the `π i ⊗ δ i`. -/
theorem relativeCommutant_fixedLevel_zero (hg : Function.Injective g)
    (hδ : ∀ i a, β i (g a) = g (δ i a))
    (hrange : ∀ c, (∀ a, (∀ i, β i a = a) → a * c = c * a) ↔ c ∈ Set.range g) (k : ℕ) :
    relativeCommutant (fixedLevel π β 0) (fixedLevel π β k) =
      (fixedLevel π δ k).map (tensorHom (StarAlgHom.id ℂ (TensorTower 2)) g) := by
  have hact : ∀ i y, tensorHom (π i) (β i) (tensorHom (StarAlgHom.id ℂ (TensorTower 2)) g y) =
      tensorHom (StarAlgHom.id ℂ (TensorTower 2)) g (tensorHom (π i) (δ i) y) := fun i =>
    tensor_ext (fun x y => by rw [map_add, map_add]) (fun x y => by rw [map_add, map_add])
      fun t a => by
        rw [tensorHom_tmul, tensorHom_tmul, tensorHom_tmul, tensorHom_tmul, hδ]
        rfl
  ext z
  rw [mem_relativeCommutant_iff, StarSubalgebra.mem_map]
  constructor
  · rintro ⟨hz, hcomm⟩
    obtain ⟨hzf, hzg⟩ := FixedTower.mem_level.1 hz
    obtain ⟨y, hy, rfl⟩ := exists_eq_tensorHom hzf fun f => (hrange _).1 fun a ha => by
      rw [← slice_one_tmul_mul, hcomm _ (one_tmul_mem_fixedLevel ha 0), slice_mul_one_tmul]
    refine ⟨y, FixedTower.mem_level.2 ⟨hy, fun i => tensorHom_id_injective hg ?_⟩, rfl⟩
    rw [← hact, hzg]
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hyl, hyg⟩ := FixedTower.mem_level.1 hy
    refine ⟨FixedTower.mem_level.2 ⟨tensorHom_mem_ampLevel (fun _ ht => ht) hyl,
      fun i => by rw [hact, hyg]⟩, fun s hs => ?_⟩
    obtain ⟨a, ha, rfl⟩ := exists_eq_one_tmul hs
    exact one_tmul_mul_tensorHom (fun b => (hrange (g b)).2 ⟨b, rfl⟩ a ha) y

section Lattice

variable {κ : Fin 2 → Fin 2 → D →⋆ₐ[ℂ] D} {V : Fin 2 → Fin 2 → C} {φ : C →ₗ[ℂ] ℂ}

/-- The elements `E_{pq} ⊗ V p q` of the amplified first level. -/
def twistedUnit (V : Fin 2 → Fin 2 → C) (p q : Fin 2) : TensorTower 2 ⊗[ℂ] C :=
  siteUnit 0 p q ⊗ₜ[ℂ] V p q

/-- The first vertical expectation on the level of `D`. -/
def diagMap (κ : Fin 2 → Fin 2 → D →⋆ₐ[ℂ] D) (y : TensorTower 2 ⊗[ℂ] D) : TensorTower 2 ⊗[ℂ] D :=
  (2 : ℂ)⁻¹ • ∑ p, ∑ q, siteUnit 0 p q ⊗ₜ[ℂ] (1 : D) *
    tensorHom (StarAlgHom.id ℂ (TensorTower 2)) (κ p q) y * siteUnit 0 q p ⊗ₜ[ℂ] (1 : D)

/-- Conjugation by the twisted matrix units on the range of `1 ⊗ g`. -/
theorem sum_twistedUnit_mul (hV : ∀ p q, V p q * star (V p q) = 1)
    (hκ : ∀ p q a, V p q * g a = g (κ p q a) * V p q) (y : TensorTower 2 ⊗[ℂ] D) :
    ∑ p, ∑ q, twistedUnit V p q * tensorHom (StarAlgHom.id ℂ (TensorTower 2)) g y *
        star (twistedUnit V p q) =
      (2 : ℂ) • tensorHom (StarAlgHom.id ℂ (TensorTower 2)) g (diagMap κ y) := by
  have h : ∀ p q, twistedUnit V p q * tensorHom (StarAlgHom.id ℂ (TensorTower 2)) g y *
      star (twistedUnit V p q) = tensorHom (StarAlgHom.id ℂ (TensorTower 2)) g
        (siteUnit 0 p q ⊗ₜ[ℂ] (1 : D) * tensorHom (StarAlgHom.id ℂ (TensorTower 2)) (κ p q) y *
          siteUnit 0 q p ⊗ₜ[ℂ] (1 : D)) := fun p q => by
    refine tensor_ext (F := fun y => twistedUnit V p q *
        tensorHom (StarAlgHom.id ℂ (TensorTower 2)) g y * star (twistedUnit V p q))
      (G := fun y => tensorHom (StarAlgHom.id ℂ (TensorTower 2)) g
        (siteUnit 0 p q ⊗ₜ[ℂ] (1 : D) * tensorHom (StarAlgHom.id ℂ (TensorTower 2)) (κ p q) y *
          siteUnit 0 q p ⊗ₜ[ℂ] (1 : D)))
      (fun x y => by rw [map_add, mul_add, add_mul])
      (fun x y => by rw [map_add, mul_add, add_mul, map_add]) (fun t b => ?_) y
    show siteUnit 0 p q ⊗ₜ[ℂ] V p q * (t ⊗ₜ[ℂ] g b) * star (siteUnit 0 p q ⊗ₜ[ℂ] V p q) = _
    rw [TensorProduct.star_tmul, star_siteUnit, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, hκ, mul_assoc (g _), hV, mul_one, tensorHom_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rfl
  rw [diagMap, map_smul, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun q _ => h p q

/-- A basis of the first level of the fixed points, in the form that serves for the tower and for
its first vertical expectation: it acts as the twisted matrix units on the commutant of the zeroth
level. -/
def HasTwistedBasis (π : ι → TensorTower 2 →⋆ₐ[ℂ] TensorTower 2) (β : ι → C →⋆ₐ[ℂ] C)
    (V : Fin 2 → Fin 2 → C) : Prop :=
  ∃ (m : ℕ) (u v : Fin m → TensorTower 2 ⊗[ℂ] C), (∀ i, u i ∈ fixedLevel π β 1) ∧
    (∀ i, v i ∈ fixedLevel π β 1) ∧
    ∀ x, (∀ a, (∀ i, β i a = a) →
        (1 : TensorTower 2) ⊗ₜ[ℂ] a * x = x * (1 : TensorTower 2) ⊗ₜ[ℂ] a) →
      ∑ i, u i * x * v i =
        (2 : ℂ) • ∑ p, ∑ q, twistedUnit V p q * x * star (twistedUnit V p q)

/-- The twisted matrix units sum the first Jones projection up to a scalar. -/
theorem sum_twistedUnit_mul_jones (hV : ∀ p q, V p q * star (V p q) = 1) :
    ∑ p, ∑ q, twistedUnit V p q * jones 2 1 ⊗ₜ[ℂ] (1 : C) * star (twistedUnit V p q) =
      (2 : ℂ)⁻¹ • 1 := by
  have h : ∀ p q : Fin 2, siteUnit 0 p q * jones 2 1 * siteUnit 0 q p =
      (2 : ℂ)⁻¹ • (siteUnit 0 p p * siteUnit 1 q q) := by
    intro p q
    rw [jones_of_pos le_rfl]
    show siteUnit 0 p q * jonesAt 0 1 * siteUnit 0 q p = _
    unfold jonesAt pairSum
    rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single q,
      Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single q]
    · rw [← mul_assoc, siteUnit_mul_siteUnit_same, mul_assoc,
        siteUnit_commute_siteUnit one_ne_zero, ← mul_assoc, siteUnit_mul_siteUnit_same]
      rfl
    · intro l _ hl
      rw [mul_assoc, mul_assoc, siteUnit_commute_siteUnit one_ne_zero, ← mul_assoc (siteUnit 0 q l),
        siteUnit_mul_siteUnit_of_ne 0 hl, zero_mul, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ q) h
    · intro k _ hk
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [← mul_assoc, siteUnit_mul_siteUnit_of_ne 0 (Ne.symm hk), zero_mul, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ q) h
  have h' : ∀ p q, twistedUnit V p q * jones 2 1 ⊗ₜ[ℂ] (1 : C) * star (twistedUnit V p q) =
      ((2 : ℂ)⁻¹ • (siteUnit 0 p p * siteUnit 1 q q)) ⊗ₜ[ℂ] (1 : C) := fun p q => by
    rw [twistedUnit, TensorProduct.star_tmul, star_siteUnit, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, hV, h]
  simp only [h', ← TensorProduct.sum_tmul, ← Finset.smul_sum, ← Finset.mul_sum]
  rw [← Finset.sum_mul, sum_siteUnit_diag, sum_siteUnit_diag, one_mul, ← TensorProduct.smul_tmul',
    Algebra.TensorProduct.one_def]

/-- **The fixed points form a Jones tower.** -/
theorem isAlgebraicJonesTower_fixedLevel (hπ : ∀ i k, ∀ t ∈ level 2 k, π i t ∈ level 2 k)
    (hπj : ∀ i k, π i (jones 2 k) = jones 2 k) (hφ1 : φ 1 = 1) (hφ : ∀ a b, φ (a * b) = φ (b * a))
    (hφpos : ∀ a : C, a ≠ 0 → ∃ r : ℝ, 0 < r ∧ φ (star a * a) = r)
    (hV : ∀ p q, V p q * star (V p q) = 1) (hbasis : HasTwistedBasis π β V) :
    IsAlgebraicJonesTower (fixedLevel π β) (fun k => jones 2 k ⊗ₜ[ℂ] (1 : C))
      (ampTr TensorTower.tr φ) := by
  obtain ⟨m, u, v, hu, hv, huv⟩ := hbasis
  refine FixedTower.isAlgebraicJonesTower (isAlgebraicJonesTower_ampLevel_level hφ1 hφ hφpos)
    (fun i k x hx => tensorHom_mem_ampLevel (hπ i k) hx)
    (fun i k => by rw [tensorHom_tmul, hπj, map_one]) hu hv ?_
  rw [huv _ fun a _ => by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      one_mul, mul_one], sum_twistedUnit_mul_jones hV, smul_smul, mul_inv_cancel₀ two_ne_zero,
    one_smul]

/-- **The first vertical expectation** in terms of the commutant `D`. -/
theorem lexp_tensorHom (hT : IsAlgebraicJonesTower (fixedLevel π β)
      (fun k => jones 2 k ⊗ₜ[ℂ] (1 : C)) (ampTr TensorTower.tr φ))
    (hV : ∀ p q, V p q * star (V p q) = 1) (hbasis : HasTwistedBasis π β V)
    (hκ : ∀ p q a, V p q * g a = g (κ p q a) * V p q)
    (hrange : ∀ b, ∀ a, (∀ i, β i a = a) → a * g b = g b * a) (y : TensorTower 2 ⊗[ℂ] D) :
    lexp (fixedLevel π β) (fun k => jones 2 k ⊗ₜ[ℂ] (1 : C)) (ampTr TensorTower.tr φ) 0
        (tensorHom (StarAlgHom.id ℂ (TensorTower 2)) g y) =
      tensorHom (StarAlgHom.id ℂ (TensorTower 2)) g (diagMap κ y) := by
  have hφ1 : φ 1 = 1 := by
    have h := hT.tr_one
    rwa [Algebra.TensorProduct.one_def, ampTr_tmul, TensorTower.tr_one, one_mul] at h
  obtain ⟨m, u, v, hu, hv, huv⟩ := hbasis
  have hb : Tower.IsBasisPairAt (fixedLevel π β) (fun k => jones 2 k ⊗ₜ[ℂ] (1 : C)) 0 u v :=
    ⟨hu, hv, by
      rw [huv _ fun a _ => by
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          mul_one, one_mul, mul_one], sum_twistedUnit_mul_jones hV, smul_smul,
        mul_inv_cancel₀ two_ne_zero, one_smul]⟩
  have hcomm : ∀ a, (∀ i, β i a = a) → (1 : TensorTower 2) ⊗ₜ[ℂ] a *
      tensorHom (StarAlgHom.id ℂ (TensorTower 2)) g y =
        tensorHom (StarAlgHom.id ℂ (TensorTower 2)) g y * (1 : TensorTower 2) ⊗ₜ[ℂ] a :=
    fun a ha => one_tmul_mul_tensorHom (fun b => hrange b a ha) y
  rw [Tower.lexp_apply hT hb fun s hs => by
    obtain ⟨a, ha, rfl⟩ := exists_eq_one_tmul hs
    exact hcomm a ha, huv _ hcomm, sum_twistedUnit_mul hV hκ, smul_smul, smul_smul]
  have htr : ampTr TensorTower.tr φ (jones 2 1 ⊗ₜ[ℂ] (1 : C)) = (2 : ℂ)⁻¹ ^ 2 := by
    rw [ampTr_tmul, tr_jones 1 le_rfl, hφ1, mul_one]
    norm_num
  rw [htr]
  norm_num

end Lattice

end System

/-- **Two towers whose relative commutants of the zeroth level are images of the same algebras have
isomorphic lattices** if their Jones projections and first vertical expectations correspond. -/
theorem lattice_isomorphic_of_zero {H K A B B' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Ring B] [StarRing B]
    [Algebra ℂ B] [StarModule ℂ B] [Ring B'] [StarRing B'] [Algebra ℂ B'] [StarModule ℂ B']
    {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K} {T : ℕ → StarSubalgebra ℂ B}
    {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ} {T' : ℕ → StarSubalgebra ℂ B'} {e' : ℕ → B'}
    {tr' : B' →ₗ[ℂ] ℂ} (hJ : IsJonesTower N M T e tr) (hJ' : IsJonesTower P Q T' e' tr')
    (f : A →⋆ₐ[ℂ] B) (f' : A →⋆ₐ[ℂ] B') (hf : Function.Injective f) (hf' : Function.Injective f')
    (s : ℕ → A) (W : ℕ → StarSubalgebra ℂ A) (L : A → A) (hs : ∀ j, e j = f (s j))
    (hs' : ∀ j, e' j = f' (s j)) (h : ∀ j, relativeCommutant (T 0) (T j) = (W j).map f)
    (h' : ∀ j, relativeCommutant (T' 0) (T' j) = (W j).map f')
    (hL : ∀ j, ∀ t ∈ W j, lexp T e tr 0 (f t) = f (L t))
    (hL' : ∀ j, ∀ t ∈ W j, lexp T' e' tr' 0 (f' t) = f' (L t)) :
    (lattice hJ).Isomorphic (lattice hJ') := by
  have key : ∀ j t, t ∈ W j → (f t ∈ relativeCommutant (T 1) (T j) ↔ L t = t) := fun j t ht => by
    have h0 : f t ∈ relativeCommutant (T 0) (T j) :=
      (h j).symm ▸ StarSubalgebra.mem_map.2 ⟨t, ht, rfl⟩
    constructor
    · intro h1
      have h2 := Tower.lexp_of_comm hJ.isAlgebraic (i := 0) (mem_relativeCommutant_iff.1 h1).2
      rw [hL j t ht] at h2
      exact hf h2
    · intro h1
      have h2 := Tower.lexp_mem_relativeCommutant_of_isJonesTower hJ 0 j h0
      rwa [hL j t ht, h1] at h2
  have key' : ∀ j t, t ∈ W j → (f' t ∈ relativeCommutant (T' 1) (T' j) ↔ L t = t) :=
    fun j t ht => by
    have h0 : f' t ∈ relativeCommutant (T' 0) (T' j) :=
      (h' j).symm ▸ StarSubalgebra.mem_map.2 ⟨t, ht, rfl⟩
    constructor
    · intro h1
      have h2 := Tower.lexp_of_comm hJ'.isAlgebraic (i := 0) (mem_relativeCommutant_iff.1 h1).2
      rw [hL' j t ht] at h2
      exact hf' h2
    · intro h1
      have h2 := Tower.lexp_mem_relativeCommutant_of_isJonesTower hJ' 0 j h0
      rwa [hL' j t ht, h1] at h2
  refine Tower.lattice_isomorphic_of_maps hJ hJ' f f' hf hf' s W
    (fun j => W j ⊓ (relativeCommutant (T 1) (T j)).comap f) L hs hs' h h' (fun j => ?_)
    (fun j => ?_) hL hL'
  · ext z
    rw [StarSubalgebra.mem_map]
    constructor
    · intro hz
      have h0 : z ∈ relativeCommutant (T 0) (T j) :=
        Tower.mem_relativeCommutant_of_le (hJ.isAlgebraic.mono 0) le_rfl hz
      rw [h j] at h0
      obtain ⟨t, ht, rfl⟩ := StarSubalgebra.mem_map.1 h0
      exact ⟨t, ⟨ht, hz⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ht.2
  · ext z
    rw [StarSubalgebra.mem_map]
    constructor
    · intro hz
      have h0 : z ∈ relativeCommutant (T' 0) (T' j) :=
        Tower.mem_relativeCommutant_of_le (hJ'.isAlgebraic.mono 0) le_rfl hz
      rw [h' j] at h0
      obtain ⟨t, ht, rfl⟩ := StarSubalgebra.mem_map.1 h0
      exact ⟨t, ⟨ht, (key j t ht).2 ((key' j t ht).1 hz)⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact (key' j t ht.1).2 ((key j t ht.1).1 ht.2)

end FurtherTheorems.IndexFour
