/-
The contraction of a twisted R-matrix with a balancing element.
-/
import Canon.Lemmas.Lie.Cabling.Units
import Canon.Lemmas.Lie.Casimir
import Canon.Lemmas.Lie.LegPair
import Canon.Lemmas.Lie.TensorCabling
import Canon.Lemmas.PowerSeries.Contraction
import Canon.Lie.LegPair

/-!
# The contraction `∑ β κ α` of a twisted R-matrix

For a series `R = ∑ α ⊗ β` over `U(g) ⊗ U(g)` and a series `κ` over `U(g)` let
`M = ∑ β κ α` (`UniversalEnvelopingAlgebra.seriesContraction`).  If `R = F₂₁ E F⁻¹` with `E` invariant,
`R` intertwines the twisted coproduct with its flip
(`UniversalEnvelopingAlgebra.mul_twist_comul`).  So `M` commutes with `e` when the twisted
coproduct sends `e` to `e ⊗ 1 + a ⊗ e`, or `a` to `a ⊗ a` and `a κ e = e κ a`
(`UniversalEnvelopingAlgebra.commute_contraction_of_twist`).
-/

open scoped TensorProduct

noncomputable section

namespace UniversalEnvelopingAlgebra

universe u v

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]

variable (k g) in
/-- The element of `U(g)` in the factor `j`. -/
def factor {ι : Type*} [DecidableEq ι] (j : ι) :
    UniversalEnvelopingAlgebra k g →ₐ[k] ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g :=
  PiTensorProduct.singleAlgHom (R := k) (A := fun _ : ι => UniversalEnvelopingAlgebra k g) j

/-- Cabling moves a factor to the only factor over it. -/
theorem map_pull_factor {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (f : κ → Option ι) (j : ι) (i : κ) (h : ∀ c, f c = some j ↔ c = i)
    (y : PowerSeries (UniversalEnvelopingAlgebra k g)) :
    PowerSeries.map (pull k g f).toRingHom (PowerSeries.map (factor k g j).toRingHom y) =
      PowerSeries.map (factor k g i).toRingHom y := by
  ext d
  simp only [PowerSeries.coeff_map]
  show pull k g f (PiTensorProduct.singleAlgHom j (PowerSeries.coeff d y)) = _
  rw [pull_single, show Finset.univ.filter (f · = some j) = {i} by ext c; simp [h],
    lift_legSumOn_singleton]
  rfl

/-- Elements in different factors commute. -/
theorem commute_factor {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} (h : i ≠ j)
    (a b : UniversalEnvelopingAlgebra k g) : Commute (factor k g i a) (factor k g j b) :=
  (Pi.mulSingle_commute (f := fun _ : ι => UniversalEnvelopingAlgebra k g) h a b).map
    (PiTensorProduct.tprodMonoidHom k)

variable (k g) in
/-- The product of the three factors, in their order. -/
def mulThree :
    (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) →ₗ[k] UniversalEnvelopingAlgebra k g :=
  PiTensorProduct.lift (MultilinearMap.mkPiAlgebraFin k 3 (UniversalEnvelopingAlgebra k g))

/-- The product on a pure tensor. -/
theorem mulThree_tprod (m : Fin 3 → UniversalEnvelopingAlgebra k g) :
    mulThree k g (PiTensorProduct.tprod k m) = m 0 * (m 1 * m 2) := by
  simp [mulThree, MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_succ]

variable (k g) in
/-- The series `∑ β κ α` of `R = ∑ α ⊗ β`. -/
def seriesContraction (κ : PowerSeries (UniversalEnvelopingAlgebra k g))
    (R : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
    PowerSeries (UniversalEnvelopingAlgebra k g) :=
  PowerSeries.mapCoeffs (mulThree k g) (PowerSeries.map (factor k g 1).toRingHom κ *
    PowerSeries.map (pull k g (![some 1, none, some 0] : Fin 3 → Option (Fin 2))).toRingHom R.val)

variable [Algebra ℚ k] {t : g ⊗[k] g}
  {F R : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ}
  (ht : ∀ z : g, ⁅z, t⁆ = 0)
  (hR : R.val = PowerSeries.map
      (pull k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom F.val *
    expHalf k g t * (F⁻¹).val)

include ht hR in
/-- `R` carries the twisted coproduct to its flip. -/
theorem mul_twist_comul (z : PowerSeries (⨂[k] (_ : Fin 1), UniversalEnvelopingAlgebra k g)) :
    R.val * (F.val * PowerSeries.map (pull k g fun _ : Fin 2 => some (0 : Fin 1)).toRingHom z *
        (F⁻¹).val) =
      PowerSeries.map (pull k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
        (F.val * PowerSeries.map (pull k g fun _ : Fin 2 => some (0 : Fin 1)).toRingHom z *
          (F⁻¹).val) * R.val := by
  set S := PowerSeries.map (pull k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
  set D := PowerSeries.map (pull k g fun _ : Fin 2 => some (0 : Fin 1)).toRingHom z
  have hS : S D = D := by
    rw [map_pull_map_pull]
    exact congrArg (fun c => PowerSeries.map (pull k g c).toRingHom z)
      (funext fun c => by fin_cases c <;> rfl)
  have hE : Commute D (expHalf k g t) := by
    have h := commute_map_pull_map_pull_of_fibre k g (fun _ : Fin 2 => some (0 : Fin 1))
      (some : Fin 2 → Option (Fin 2)) 0 (fun _ _ => rfl) z (x := expHalf k g t)
      (fun d => by rw [invariantsOn_fin]; exact coeff_expHalf_mem_invariants k g ht d)
    rwa [map_pull_some] at h
  have hinv : S (F⁻¹).val * S F.val = 1 := by rw [← map_mul, Units.inv_mul, map_one]
  rw [map_mul S, map_mul S, hS, hR]
  simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [← mul_assoc (S (F⁻¹).val), hinv, one_mul]
  congr 1
  rw [← mul_assoc, ← hE.eq, mul_assoc]

include ht hR in
/-- **The contraction commutes.**  `∑ β κ α` commutes with `e` if the twisted coproduct sends `e`
to `e ⊗ 1 + a ⊗ e` and the unit `a` to `a ⊗ a`, and `a κ e = e κ a`. -/
theorem commute_contraction_of_twist (a : (PowerSeries (UniversalEnvelopingAlgebra k g))ˣ)
    {e κ : PowerSeries (UniversalEnvelopingAlgebra k g)}
    (ha : F.val * PowerSeries.map (pull k g fun _ : Fin 2 => some (0 : Fin 1)).toRingHom
        (PowerSeries.map (factor k g 0).toRingHom a.val) * (F⁻¹).val =
      PowerSeries.map (factor k g 0).toRingHom a.val *
        PowerSeries.map (factor k g 1).toRingHom a.val)
    (he : F.val * PowerSeries.map (pull k g fun _ : Fin 2 => some (0 : Fin 1)).toRingHom
        (PowerSeries.map (factor k g 0).toRingHom e) * (F⁻¹).val =
      PowerSeries.map (factor k g 0).toRingHom e +
        PowerSeries.map (factor k g 0).toRingHom a.val *
          PowerSeries.map (factor k g 1).toRingHom e)
    (hκ : a.val * κ * e = e * κ * a.val) :
    Commute (seriesContraction k g κ R) e := by
  set f : Fin 3 → Option (Fin 2) := ![some 1, none, some 0]
  set sw : Fin 2 → Option (Fin 2) := ![some 1, some 0]
  have hf0 := map_pull_factor (k := k) (g := g) f 0 2 (by decide)
  have hf1 := map_pull_factor (k := k) (g := g) f 1 0 (by decide)
  have hs0 := map_pull_factor (k := k) (g := g) sw 0 1 (by decide)
  have hs1 := map_pull_factor (k := k) (g := g) sw 1 0 (by decide)
  have hA := congrArg (PowerSeries.map (pull k g f).toRingHom) (mul_twist_comul ht hR
    (PowerSeries.map (factor k g 0).toRingHom a.val))
  rw [ha, map_mul, map_mul, hf0, hf1, map_mul, map_mul, map_mul, hs0, hs1, hf0, hf1] at hA
  have hB := congrArg (PowerSeries.map (pull k g f).toRingHom) (mul_twist_comul ht hR
    (PowerSeries.map (factor k g 0).toRingHom e))
  rw [he, map_mul, map_add, map_mul, hf0, hf0, hf1, map_mul, map_add, map_mul, hs0, hs0, hs1,
    map_add, map_mul, hf0, hf1, hf1] at hB
  refine PowerSeries.commute_contraction (l := factor k g) (fun i j h => commute_factor h)
    (fun b x => ?_) (fun b x => ?_) (fun b x => ?_) (fun b x => ?_) (fun b => ?_) a ?_ hB hκ
  · induction x using PiTensorProduct.induction_on with
    | smul_tprod r m =>
      rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm]
      show r • mulThree k g (PiTensorProduct.tprod k (Pi.mulSingle (0 : Fin 3) b) *
        PiTensorProduct.tprod k m) = _
      simp [PiTensorProduct.tprod_mul_tprod, mulThree_tprod, mul_assoc]
    | add x y hx hy => simp only [mul_add, map_add, hx, hy]
  · induction x using PiTensorProduct.induction_on with
    | smul_tprod r m =>
      rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc]
      show r • mulThree k g (PiTensorProduct.tprod k m *
        PiTensorProduct.tprod k (Pi.mulSingle (2 : Fin 3) b)) = _
      simp [PiTensorProduct.tprod_mul_tprod, mulThree_tprod, mul_assoc]
    | add x y hx hy => simp only [add_mul, map_add, hx, hy]
  · induction x using PiTensorProduct.induction_on with
    | smul_tprod r m =>
      rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul]
      show r • mulThree k g (PiTensorProduct.tprod k m *
        PiTensorProduct.tprod k (Pi.mulSingle (0 : Fin 3) b)) =
        r • mulThree k g (PiTensorProduct.tprod k (Pi.mulSingle (1 : Fin 3) b) *
          PiTensorProduct.tprod k m)
      simp [PiTensorProduct.tprod_mul_tprod, mulThree_tprod, mul_assoc]
    | add x y hx hy => simp only [add_mul, mul_add, map_add, hx, hy]
  · induction x using PiTensorProduct.induction_on with
    | smul_tprod r m =>
      rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul]
      show r • mulThree k g (PiTensorProduct.tprod k (Pi.mulSingle (2 : Fin 3) b) *
          PiTensorProduct.tprod k m) =
        r • mulThree k g (PiTensorProduct.tprod k m *
          PiTensorProduct.tprod k (Pi.mulSingle (1 : Fin 3) b))
      simp [PiTensorProduct.tprod_mul_tprod, mulThree_tprod, mul_assoc]
    | add x y hx hy => simp only [add_mul, mul_add, map_add, hx, hy]
  · have h : PowerSeries.map (factor k g (1 : Fin 3)).toRingHom b =
        PowerSeries.map (pull k g (![none, some 0, none] : Fin 3 → Option (Fin 1))).toRingHom
          (PowerSeries.map (factor k g 0).toRingHom b) :=
      (map_pull_factor _ _ _ (by decide) b).symm
    rw [h]
    exact commute_map_pull_map_pull_of_disjoint k g _ _ (by decide) _ _
  · show _ = _
    rw [(PowerSeries.commute_map_map (commute_factor (k := k) (g := g)
      (by decide : (2 : Fin 3) ≠ 0)) a.val a.val).eq] at hA
    exact hA.symm

end UniversalEnvelopingAlgebra

end
