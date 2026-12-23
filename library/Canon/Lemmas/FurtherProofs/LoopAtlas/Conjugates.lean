/-
Conjugates of root vectors span the Lie algebra of a simply connected group.
-/
import Canon.Lemmas.FurtherProofs.LoopAtlas.Generation
import Mathlib.Algebra.DualNumber

/-!
# Conjugates of root vectors

If the coroots of a group `G = Spec H` with a big cell span the cocharacters, the Lie algebra of `G`
has a basis of conjugates of root vectors, in every characteristic.  So a point of `G` that reduces
to the unit along an ideal of square zero is a product of conjugates of root elements, whose
parameters are its values at fixed functions.

## Main results

* `HopfAlgebra.CellDatum.exists_conjugates`
-/

noncomputable section

open Coalgebra

universe u

namespace HopfAlgebra

section Points

variable {k H L : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing L] [Algebra k L]
  {J : Ideal L}

/-- Points that are the unit along an ideal. -/
theorem pointsMap_mk_eq_one_iff {z : Points k H L} :
    pointsMap k H (Ideal.Quotient.mkₐ k J) z = 1 ↔
      ∀ f, z.toAlgHom f - algebraMap k L (counit f) ∈ J := by
  have h (f : H) : (pointsMap k H (Ideal.Quotient.mkₐ k J) z).toAlgHom f =
      (1 : Points k H (L ⧸ J)).toAlgHom f ↔ z.toAlgHom f - algebraMap k L (counit f) ∈ J := by
    rw [Points.toAlgHom_pointsMap, Points.toAlgHom_one_apply, ← Ideal.Quotient.eq]
    rfl
  refine ⟨fun h1 f ↦ (h f).1 (h1 ▸ rfl), fun h1 ↦ ?_⟩
  exact Points.toAlgHom_injective (AlgHom.ext fun f ↦ (h f).2 (h1 f))

/-- Points that are the unit along an ideal of square zero add. -/
theorem Points.toAlgHom_mul_of_sq (hJ : J ^ 2 = ⊥) {z z' : Points k H L}
    (hz : ∀ f, z.toAlgHom f - algebraMap k L (counit f) ∈ J)
    (hz' : ∀ f, z'.toAlgHom f - algebraMap k L (counit f) ∈ J) (f : H) :
    (z * z').toAlgHom f = z.toAlgHom f + z'.toAlgHom f - algebraMap k L (counit f) := by
  have hmul : ∀ (a b : Points k H L), (a * b).toAlgHom f =
      Algebra.TensorProduct.lift a.toAlgHom b.toAlgHom (fun _ _ ↦ .all ..) (comul f) := fun a b ↦
    AlgHom.convMul_apply (a : WithConv (H →ₐ[k] L)) b f
  have key : ∀ t, Algebra.TensorProduct.lift z.toAlgHom z'.toAlgHom (fun _ _ ↦ .all ..) t =
      Algebra.TensorProduct.lift z.toAlgHom (1 : Points k H L).toAlgHom (fun _ _ ↦ .all ..) t +
        Algebra.TensorProduct.lift (1 : Points k H L).toAlgHom z'.toAlgHom (fun _ _ ↦ .all ..) t -
        Algebra.TensorProduct.lift (1 : Points k H L).toAlgHom (1 : Points k H L).toAlgHom
          (fun _ _ ↦ .all ..) t := fun t ↦ by
    induction t with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]; ring
    | tmul a b =>
      have h0 : (z.toAlgHom a - algebraMap k L (counit a)) *
          (z'.toAlgHom b - algebraMap k L (counit b)) = 0 := by
        rw [← Ideal.mem_bot, ← hJ, sq]
        exact Ideal.mul_mem_mul (hz a) (hz' b)
      simp only [Algebra.TensorProduct.lift_tmul, Points.toAlgHom_one_apply]
      linear_combination h0
  rw [hmul, key, ← hmul, ← hmul, ← hmul, mul_one, one_mul, one_mul, Points.toAlgHom_one_apply]

end Points

namespace CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)

/-- The points by which root elements are conjugated. -/
def conjugator : Option ι → Points k H k
  | none => 1
  | some i => D.x i 1 * D.x (D.opp i) (-1)

variable {L L' : Type*} [CommRing L] [Algebra k L] [CommRing L'] [Algebra k L']

/-- The conjugate of a root element. -/
def conjRoot (o : Option ι × ι) (r : L) : Points k H L :=
  pointsMap k H (Algebra.ofId k L) (D.conjugator o.1) * D.x o.2 r *
    (pointsMap k H (Algebra.ofId k L) (D.conjugator o.1))⁻¹

/-- Conjugates of root elements are natural. -/
theorem map_conjRoot (φ : L →ₐ[k] L') (o : Option ι × ι) (r : L) :
    pointsMap k H φ (D.conjRoot o r) = D.conjRoot o (φ r) := by
  rw [conjRoot, map_mul, map_mul, map_inv, pointsMap_pointsMap, map_x,
    Subsingleton.elim (φ.comp (Algebra.ofId k L)) (Algebra.ofId k L'), conjRoot]

/-- The conjugate at zero is the unit. -/
theorem conjRoot_zero (o : Option ι × ι) : D.conjRoot o (0 : L) = 1 := by
  rw [conjRoot, x_zero, mul_one, mul_inv_cancel]

/-- The derivation at the unit given by a conjugate of a root element. -/
def conjVector (o : Option ι × ι) : H →ₗ[k] k :=
  TrivSqZeroExt.sndHom k k ∘ₗ
    (D.conjRoot o (TrivSqZeroExt.inr 1 : TrivSqZeroExt k k)).toAlgHom.toLinearMap

/-- The conjugate of a root element at a parameter of square zero. -/
theorem toAlgHom_conjRoot (o : Option ι × ι) {r : L} (hr : r * r = 0) (f : H) :
    (D.conjRoot o r).toAlgHom f = algebraMap k L (counit f) + D.conjVector o f • r := by
  set ψ : DualNumber k →ₐ[k] L := DualNumber.lift ⟨(Algebra.ofId k L, r), hr, fun _ ↦ .all ..⟩
  have hψ : ψ (TrivSqZeroExt.inr 1) = r := DualNumber.lift_apply_eps _
  have h0 := congrArg (fun z ↦ Points.toAlgHom z f)
    (D.map_conjRoot (TrivSqZeroExt.fstHom k k k) o (TrivSqZeroExt.inr 1))
  have h1 := congrArg (fun z ↦ Points.toAlgHom z f) (D.map_conjRoot ψ o (TrivSqZeroExt.inr 1))
  simp only [Points.toAlgHom_pointsMap, AlgHom.comp_apply, hψ, TrivSqZeroExt.fstHom_apply,
    TrivSqZeroExt.fst_inr, conjRoot_zero, Points.toAlgHom_one_apply] at h0 h1
  rw [← h1]
  refine (DualNumber.lift_apply_apply _ _).trans ?_
  rw [h0]
  exact congrArg (_ + ·) (Algebra.smul_def _ _).symm

/-- The coroot at a unit near the unit element. -/
theorem cotor_eq_conjRoot (i : ι) {r : L} (hr : r * r = 0) {a : Lˣ} (ha : (a : L) = 1 + r) :
    D.cotor i a = D.conjRoot (none, i) r * D.conjRoot (some i, D.opp i) r *
      D.conjRoot (some i, i) r := by
  have ha' : ((a⁻¹ : Lˣ) : L) = 1 - r := by
    rw [← Units.eq_inv_of_mul_eq_one_right (u := a) (a := 1 - r)
      (by rw [ha]; linear_combination -hr)]
  rw [← mul_inv_eq_of_eq_mul (D.x_mul_x_mul_x i a), w, ha, ha', add_comm, x_add,
    show -(1 - r) = -1 + r by ring, x_add]
  simp only [conjRoot, conjugator, map_one, one_mul, inv_one, mul_one, map_mul, map_x, map_neg]
  group

/-- The derivations kill the unit. -/
theorem conjVector_one (o : Option ι × ι) : D.conjVector o 1 = 0 := by
  simp [conjVector]

/-- Independent derivations have a dual family of functions that vanish at the unit. -/
theorem exists_dual {m : ℕ} {b : Fin m → Option ι × ι}
    (hb : LinearIndependent k (D.conjVector ∘ b)) (j : Fin m) :
    ∃ h : H, counit (R := k) h = 0 ∧ ∀ l, D.conjVector (b l) h = if l = j then 1 else 0 := by
  obtain ⟨x, hx, hj⟩ : ∃ x, (∀ l, l ≠ j → D.conjVector (b l) x = 0) ∧
      D.conjVector (b j) x ≠ 0 := by
    by_contra! hc
    refine linearIndependent_iff_notMem_span.1 hb j (Submodule.span_mono ?_
      (mem_span_of_iInf_ker_le_ker (L := fun l : {l // l ≠ j} ↦ D.conjVector (b l))
        (K := D.conjVector (b j)) fun x hx ↦ hc x fun l hl ↦ ?_))
    · rintro _ ⟨l, rfl⟩
      exact ⟨l, ⟨trivial, l.2⟩, rfl⟩
    · exact (Submodule.mem_iInf _).1 hx ⟨l, hl⟩
  refine ⟨(D.conjVector (b j) x)⁻¹ • (x - algebraMap k H (counit x)), by simp, fun l ↦ ?_⟩
  rw [map_smul, map_sub, Algebra.algebraMap_eq_smul_one, map_smul, conjVector_one, smul_zero,
    sub_zero]
  split_ifs with h
  · rw [h, smul_eq_mul, inv_mul_cancel₀ hj]
  · rw [hx l h, smul_zero]

variable {J : Ideal L}

/-- The point `z` is the unit along `J`, with a combination of some derivations as difference. -/
def IsNear (J : Ideal L) {m : ℕ} (b : Fin m → Option ι × ι) (z : Points k H L) : Prop :=
  ∃ s : Fin m → L, (∀ j, s j ∈ J) ∧
    ∀ f, z.toAlgHom f = algebraMap k L (counit f) + ∑ j, D.conjVector (b j) f • s j

variable {D} {m : ℕ} {b : Fin m → Option ι × ι}

/-- Such points are the unit along the ideal. -/
theorem IsNear.sub_mem {z : Points k H L} (hz : D.IsNear J b z) (f : H) :
    z.toAlgHom f - algebraMap k L (counit f) ∈ J := by
  obtain ⟨s, hs, hz⟩ := hz
  rw [hz, add_sub_cancel_left]
  exact sum_mem fun j _ ↦ J.smul_of_tower_mem _ (hs j)

variable (D b) in
/-- The group of such points, for an ideal of square zero. -/
def nearPoints (hJ : J ^ 2 = ⊥) : Subgroup (Points k H L) where
  carrier := {z | D.IsNear J b z}
  one_mem' := ⟨0, fun _ ↦ J.zero_mem, fun f ↦ by simp [Points.toAlgHom_one_apply]⟩
  mul_mem' := by
    intro z z' hz hz'
    have h1 := Points.toAlgHom_mul_of_sq hJ hz.sub_mem hz'.sub_mem
    obtain ⟨s, hs, hz⟩ := hz
    obtain ⟨s', hs', hz'⟩ := hz'
    refine ⟨s + s', fun j ↦ J.add_mem (hs j) (hs' j), fun f ↦ ?_⟩
    rw [h1, hz, hz']
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
    ring
  inv_mem' := by
    intro z hz
    have h1 := Points.toAlgHom_mul_of_sq hJ hz.sub_mem (z' := z⁻¹) (pointsMap_mk_eq_one_iff.1 (by
      rw [map_inv, pointsMap_mk_eq_one_iff.2 hz.sub_mem, inv_one]))
    obtain ⟨s, hs, hz⟩ := hz
    refine ⟨-s, fun j ↦ J.neg_mem (hs j), fun f ↦ ?_⟩
    have h2 := h1 f
    rw [mul_inv_cancel, Points.toAlgHom_one_apply, hz] at h2
    simp only [Pi.neg_apply, smul_neg, Finset.sum_neg_distrib]
    linear_combination -h2

variable (D) [Finite ι] [Module.Finite ℤ X]
  (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤)

include hD

/-- The Lie algebra has a basis of conjugates of root vectors.  So every point reducing to the unit
along an ideal of square zero is a product of conjugates of root elements, whose parameters are its
values at functions `h j` dual to that basis. -/
theorem exists_conjugates :
    ∃ (m : ℕ) (c : Fin m → Points k H k) (i : Fin m → ι) (h : Fin m → H),
      (∀ j, counit (R := k) (h j) = 0) ∧
      ∀ (L : Type u) [CommRing L] [Algebra k L] (J : Ideal L), J ^ 2 = ⊥ →
        ∀ z : Points k H L, pointsMap k H (Ideal.Quotient.mkₐ k J) z = 1 →
          z = (List.ofFn fun j ↦ pointsMap k H (Algebra.ofId k L) (c j) *
            D.x (i j) (z.toAlgHom (h j)) * (pointsMap k H (Algebra.ofId k L) (c j))⁻¹).prod := by
  classical
  obtain ⟨κ, a, hinj, hspan, hli⟩ := exists_linearIndependent' k D.conjVector
  have : Finite κ := .of_injective a hinj
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  set b : Fin m → Option ι × ι := a ∘ e.symm
  have hspan : ∀ o, D.conjVector o ∈ Submodule.span k (Set.range (D.conjVector ∘ b)) := fun o ↦ by
    rw [← Function.comp_assoc, e.symm.surjective.range_comp, hspan]
    exact Submodule.subset_span ⟨o, rfl⟩
  choose h hε hb using D.exists_dual (b := b) (hli.comp _ e.symm.injective)
  refine ⟨m, fun j ↦ D.conjugator (b j).1, fun j ↦ (b j).2, h, hε, fun L _ _ J hJ z hz ↦ ?_⟩
  have hsq : ∀ r ∈ J, r * r = 0 := fun r hr ↦ by
    rw [← Ideal.mem_bot, ← hJ, sq]
    exact Ideal.mul_mem_mul hr hr
  have hM : ∀ o, ∀ r ∈ J, D.conjRoot o r ∈ D.nearPoints b hJ := fun o r hr ↦ by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (hspan o)
    refine ⟨fun j ↦ c j • r, fun j ↦ J.smul_of_tower_mem _ hr, fun f ↦ ?_⟩
    rw [D.toAlgHom_conjRoot o (hsq r hr), ← hc]
    simp [Finset.sum_smul, smul_smul, mul_comm]
  obtain ⟨s, hs, hzs⟩ : z ∈ D.nearPoints b hJ := by
    obtain ⟨f, hf, hsurj⟩ := D.exists_cellFunction
    have hu : IsUnit (z.toAlgHom f) := by
      have h1 := pointsMap_mk_eq_one_iff.1 hz f
      rw [← sub_add_cancel (z.toAlgHom f) (algebraMap k L (counit f))]
      exact IsNilpotent.isUnit_add_right_of_commute ⟨2, (sq _).trans (hsq _ h1)⟩
        (hf.isUnit.map (algebraMap k L)) (.all _ _)
    obtain ⟨t, a, rfl⟩ := hsurj z hu
    rw [map_cellPt, ← D.cellPt_one_zero] at hz
    obtain ⟨ht, ha⟩ := D.cellPoint_inj hz
    refine D.cellPt_mem _ (D.tor_mem_of_cotor_mem hD
      (U := (Units.map (Ideal.Quotient.mk J : L →* L ⧸ J)).ker) (fun i u hu ↦ ?_) fun x ↦
        Units.ext (DFunLike.congr_fun ht x)) fun i ↦ ?_
    · have h1 : (u : L) - 1 ∈ J := Ideal.Quotient.eq.1 (congrArg Units.val hu)
      rw [D.cotor_eq_conjRoot i (hsq _ h1) (add_sub_cancel 1 (u : L)).symm]
      exact mul_mem (mul_mem (hM _ _ h1) (hM _ _ h1)) (hM _ _ h1)
    · simpa [conjRoot, conjugator] using
        hM (none, i) _ (Ideal.Quotient.eq_zero_iff_mem.1 (congr_fun ha i))
  have hl : ∀ l, z.toAlgHom (h l) = s l := fun l ↦ by simp [hzs, hε, hb]
  have key (l : List (Fin m)) (f : H) : (l.map fun j ↦ D.conjRoot (b j) (s j)).prod.toAlgHom f =
      algebraMap k L (counit f) + (l.map fun j ↦ D.conjVector (b j) f • s j).sum := by
    induction l with
    | nil => simp [Points.toAlgHom_one_apply]
    | cons j l ih =>
      have h1 : (l.map fun j ↦ D.conjRoot (b j) (s j)).prod ∈ D.nearPoints b hJ :=
        list_prod_mem fun z hz ↦ by
          obtain ⟨i, -, rfl⟩ := List.mem_map.1 hz
          exact hM _ _ (hs i)
      rw [List.map_cons, List.prod_cons, Points.toAlgHom_mul_of_sq hJ (hM _ _ (hs j)).sub_mem
        h1.sub_mem, ih, D.toAlgHom_conjRoot _ (hsq _ (hs j)), List.map_cons, List.sum_cons]
      ring
  simp only [hl]
  refine Points.toAlgHom_injective (AlgHom.ext fun f ↦ ?_)
  rw [hzs, List.ofFn_eq_map, Fin.sum_univ_def]
  exact (key _ f).symm

end CellDatum

end HopfAlgebra
