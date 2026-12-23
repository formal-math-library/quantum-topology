/-
Complex vectors with integral weights and their equivariant Thom class.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.Parameter
import Canon.Lemmas.GromovWitten.Orbibundle.Slice
import Canon.Lemmas.OpenCochains.Thom.OrbiAtlas

/-!
# Vectors with integral weights

The multiplicative group acts on the complex vectors with weights, which may be negative.  The
homotopy quotient of the vectors is a vector bundle over that of a point, so it has a Thom class.

## Main definitions

* `GromovWitten.WeightVector k`: the vectors with the weights `k`.
* `GromovWitten.WeightVector.atlas`: the atlas of the bundle.
-/

open Set Topology AlgebraicTopology OpenCochains StableMappingClass.Recon

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

/-- The complex vectors on which `t` multiplies the coordinate `i` by `t ^ k i`. -/
def WeightVector {n : ℕ} (_k : Fin n → ℤ) : Type :=
  Fin n → ℂ

namespace WeightVector

variable {n : ℕ} {k : Fin n → ℤ}

instance : TopologicalSpace (WeightVector k) :=
  inferInstanceAs (TopologicalSpace (Fin n → ℂ))

instance : Zero (WeightVector k) :=
  inferInstanceAs (Zero (Fin n → ℂ))

instance : MulAction (Unit → ℂˣ) (WeightVector k) where
  smul t v := fun i => (t () ^ k i) • v i
  one_smul v := funext fun i => by
    change ((1 : ℂˣ) ^ k i) • v i = v i
    rw [one_zpow, one_smul]
  mul_smul s t v := funext fun i => by
    change ((s () * t ()) ^ k i) • v i = (s () ^ k i) • (t () ^ k i) • v i
    rw [mul_zpow, mul_smul]

/-- The coordinates of a moved vector. -/
theorem smul_apply (t : Unit → ℂˣ) (v : WeightVector k) (i : Fin n) :
    (t • v) i = (t () ^ k i) • v i :=
  rfl

instance : ContinuousSMul (Unit → ℂˣ) (WeightVector k) where
  continuous_smul := by
    refine continuous_pi fun i => ?_
    have h : Continuous fun p : (Unit → ℂˣ) × WeightVector k => p.1 () ^ k i :=
      ((continuous_apply ()).comp continuous_fst).zpow (k i)
    exact h.smul ((continuous_apply i).comp continuous_snd)

/-- The numbers fix the origin. -/
theorem smul_zero (t : Unit → ℂˣ) : t • (0 : WeightVector k) = 0 :=
  funext fun i => _root_.smul_zero (t () ^ k i)

variable (k) in
/-- The projection of the homotopy quotient to that of a point. -/
def proj : C(HomotopyQuotient Unit (WeightVector k), HomotopyQuotient Unit (Still Unit)) :=
  homotopyQuotientMap id (ContinuousMap.const _ ()) fun _ _ => rfl

variable (k) in
/-- The part of the homotopy quotient off the origin. -/
def offOrigin : Set (HomotopyQuotient Unit (WeightVector k)) :=
  toHomotopyQuotient '' {p | p.1 ≠ 0}

/-- A class lies off the origin when its vector is not zero. -/
theorem toHomotopyQuotient_mem_offOrigin {p : WeightVector k × (Unit → NonzeroSeq)} :
    toHomotopyQuotient p ∈ offOrigin k ↔ p.1 ≠ 0 := by
  refine ⟨fun ⟨q, hq, h⟩ h0 => hq ?_, fun h => mem_image_of_mem _ h⟩
  obtain ⟨t, ht⟩ := toOrbitSpace_eq_iff.1 h
  rw [← congrArg Prod.fst ht]
  exact (congrArg (t.1 • ·) h0).trans (smul_zero t.1)

variable {m : ℕ} {k : Fin (m + 1) → ℤ}

variable (k) in
/-- The chart of the homotopy quotient over a slice. -/
def chart (l : ℕ) : OrbiChart (proj k) (offOrigin k) m where
  G := Unit
  N := Hyperplane l
  act := 1
  rep := 1
  source := univ
  isOpen_source := isOpen_univ
  act_mem _ _ _ := mem_univ _
  toBase x := sliceMap (Still Unit) l ((), x)
  continuousOn_toBase := ((sliceMap (Still Unit) l).continuous.comp
    (continuous_const.prodMk continuous_id)).continuousOn
  isOpen_image_toBase O _ hO := by
    have h : (fun x : Hyperplane l => sliceMap (Still Unit) l ((), x)) '' O =
        sliceMap (Still Unit) l '' (univ ×ˢ O) := by
      ext z
      exact ⟨fun ⟨x, hx, h⟩ => ⟨((), x), ⟨mem_univ _, hx⟩, h⟩, fun ⟨x, hx, h⟩ => ⟨x.2, hx.2, h⟩⟩
    rw [h]
    exact isOpenMap_sliceMap l _ (isOpen_univ.prod hO)
  toBase_eq_iff x _ y _ := ⟨fun h => ⟨(), congrArg Prod.snd (injective_sliceMap l h)⟩,
    fun ⟨_, h⟩ => congrArg (fun y => sliceMap (Still Unit) l ((), y)) h⟩
  toTotal p := sliceMap (WeightVector k) l (p.2, p.1)
  continuousOn_toTotal := ((sliceMap (WeightVector k) l).continuous.comp
    continuous_swap).continuousOn
  isOpen_image_toTotal O _ hO := by
    have h : (fun p : Hyperplane l × (Fin (m + 1) → ℂ) => sliceMap (WeightVector k) l (p.2, p.1)) ''
        O = sliceMap (WeightVector k) l '' (Prod.swap '' O) := (image_image _ _ _).symm
    rw [h]
    exact isOpenMap_sliceMap l _ ((Homeomorph.prodComm _ _).isOpenMap _ hO)
  toTotal_eq_iff x _ y _ v w := ⟨fun h => ⟨(), congrArg Prod.snd (injective_sliceMap l h),
      congrArg Prod.fst (injective_sliceMap l h)⟩,
    fun ⟨_, h, h'⟩ => congrArg (sliceMap (WeightVector k) l) (Prod.ext h' h)⟩
  proj_toTotal _ _ _ := rfl
  exists_toTotal x _ w hw := by
    obtain ⟨⟨v, e⟩, rfl⟩ := Quotient.mk_surjective w
    obtain ⟨t, ht⟩ := toOrbitSpace_eq_iff.1 hw.symm
    exact ⟨t.1 • v, toOrbitSpace_eq_iff.2 ⟨t, Prod.ext rfl (Prod.ext_iff.1 ht).2⟩⟩
  mem_iff x _ v := toHomotopyQuotient_mem_offOrigin

variable (k) in
/-- The homotopy quotient of the vectors is a vector bundle over that of a point. -/
def atlas : OrbiAtlas (proj k) (offOrigin k) m where
  chart := chart k
  cover b := by
    obtain ⟨l, ⟨_, x⟩, rfl⟩ := exists_sliceMap b
    exact ⟨l, x, mem_univ _, rfl⟩
  change i j x _ y _ h := by
    obtain ⟨t, -, ht⟩ := sliceMap_eq_iff.1 h.symm
    let L : (Fin (m + 1) → ℂ) ≃L[ℂ] (Fin (m + 1) → ℂ) := ContinuousLinearEquiv.piCongrRight
      fun i => ContinuousLinearEquiv.unitsEquivAut ℂ (t ^ k i)
    refine ⟨L, L.injective, fun v => sliceMap_eq_iff.2 ⟨t, funext fun i => ?_, ht⟩⟩
    exact mul_comm _ _

end WeightVector

end GromovWitten
