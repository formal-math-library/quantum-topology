/-
Windows of the points of semi-infinite orbits in weight bases.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.WindowSpan
import Canon.Lemmas.LanglandsStatement.Satake.ArcWindow
import Canon.Lemmas.LanglandsStatement.Satake.CellTriangular
import Canon.Lemmas.LanglandsStatement.Satake.WindowModel

/-!
# Windows in weight bases

In weight bases the window of `u t^ν`, `u` raising a cocharacter `f` strictly, is the row span of
matrices with the identity in the slots of the lattice of `t^ν` whose other entries raise `f`
strictly, and these slots are the only ones with such matrices, even if `f` may stay.

## Main definitions

* `LanglandsStatement.MatrixRealisation.frameWindow`: the windows in the weight bases.

## Main results

* `Submodule.exists_leadingMatrix`, `Submodule.leading_unique`: subspaces with leading slots.
* `LanglandsStatement.MatrixRealisation.exists_cellMatrix`: the matrices of `u t^ν`.
* `LanglandsStatement.MatrixRealisation.window_eq_of_inLatticeSlot_iff`: the slots determine the
  windows of translations.
-/

noncomputable section

universe u

open AlgebraicGeometry HopfAlgebra Matrix
open LaurentSeries (windowVec truncate truncatedColumn bound degreeGE)

namespace Submodule

variable {k σ : Type*} [Field k] [Fintype σ] {W : Submodule k (σ → k)} {L : σ → Prop}
  {f : σ → ℤ}

/-- **A subspace with leading slots `L` is a row span with the identity there and entries raising
`f` elsewhere.** -/
theorem exists_leadingMatrix
    (hK : ∀ w ∈ W, ∀ q, ¬L q → (∀ p, L p → f p < f q → w p = 0) → w q = 0)
    (hraw : ∀ p, L p → ∃ r ∈ W, r p = 1 ∧ ∀ q, q ≠ p → f q ≤ f p → r q = 0) :
    ∃ M : {p // L p} → σ → k, (∀ p, M p p.1 = 1) ∧ (∀ p q : {p // L p}, p ≠ q → M p q.1 = 0) ∧
      (∀ p q, ¬L q → M p q ≠ 0 → f p.1 < f q) ∧ W = span k (Set.range M) := by
  classical
  let res : W →ₗ[k] {p // L p} → k := (LinearMap.funLeft k k Subtype.val).comp W.subtype
  have hinj : ∀ w : W, res w = 0 → w = 0 := fun w hw => Subtype.ext (funext fun q => by
    by_cases hq : L q
    · exact congrFun hw ⟨q, hq⟩
    · exact hK _ w.2 q hq fun p hp _ => congrFun hw ⟨p, hp⟩)
  choose r hrW hr1 hr0 using fun p : {p // L p} => hraw p.1 p.2
  let φ : ({p // L p} → k) →ₗ[k] W := ∑ p, (LinearMap.proj p).smulRight (⟨r p, hrW p⟩ : W)
  have hφ : ∀ c q, res (φ c) q = ∑ p, c p * r p q.1 := fun c q => by
    simp [res, φ, LinearMap.funLeft_apply, Finset.sum_apply]
  have hφinj : Function.Injective (res ∘ₗ φ) := by
    refine (injective_iff_map_eq_zero _).2 fun c hc => by_contra fun hne => ?_
    obtain ⟨p₀, hp₀⟩ := Function.ne_iff.1 hne
    obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun p => c p ≠ 0)
      (fun p => f p.1) ⟨p₀, by simpa using hp₀⟩
    refine (Finset.mem_filter.1 hp).2 ?_
    have h := congrFun hc p
    rw [LinearMap.comp_apply, hφ, Pi.zero_apply, Finset.sum_eq_single p (fun q _ hq => ?_)
      (by simp), hr1, mul_one] at h
    · exact h
    · by_cases hcq : c q = 0
      · rw [hcq, zero_mul]
      · rw [hr0 q p.1 (fun e => hq (Subtype.ext e).symm)
          (hmin q (by simp [hcq])), mul_zero]
  have hsurj := LinearMap.injective_iff_surjective.1 hφinj
  choose c hc using fun p => hsurj (Pi.single p 1)
  have hM : ∀ p q, (φ (c p)).1 q.1 = (Pi.single p 1 : {p // L p} → k) q := fun p q =>
    congrFun (hc p) q
  refine ⟨fun p => (φ (c p)).1, fun p => (hM p p).trans (Pi.single_eq_same _ _),
    fun p q hpq => (hM p q).trans (Pi.single_eq_of_ne (Ne.symm hpq) _), fun p q hq hne => ?_,
    le_antisymm (fun w hw => ?_) (span_le.2 (Set.range_subset_iff.2 fun p => (φ (c p)).2))⟩
  · by_contra hle
    exact hne (hK _ (φ (c p)).2 q hq fun p' hp' hlt =>
      (hM p ⟨p', hp'⟩).trans (Pi.single_eq_of_ne (fun e => by
        have e' := congrArg (fun x : {p // L p} => f x.1) e
        simp only at e'
        omega) _))
  · have he : (⟨w, hw⟩ : W) = ∑ p, res ⟨w, hw⟩ p • φ (c p) := by
      refine sub_eq_zero.1 (hinj _ (funext fun q => ?_))
      have hres : ∀ p, res (φ (c p)) = Pi.single p 1 := hc
      simp [map_sub, map_sum, map_smul, hres, Finset.sum_apply, Pi.single_apply]
    rw [show w = ∑ p, res ⟨w, hw⟩ p • (φ (c p)).1 by simpa using congrArg Subtype.val he]
    exact sum_mem fun p _ => smul_mem _ _ (subset_span ⟨p, rfl⟩)

/-- **The leading slots are unique**, even if the entries of the second matrix may keep `f`. -/
theorem leading_unique {L' : σ → Prop} {M : {p // L p} → σ → k} {M' : {p // L' p} → σ → k}
    (h1 : ∀ p, M p p.1 = 1) (h0 : ∀ p q : {p // L p}, p ≠ q → M p q.1 = 0)
    (hs : ∀ p q, ¬L q → M p q ≠ 0 → f p.1 < f q)
    (h1' : ∀ p, M' p p.1 = 1) (h0' : ∀ p q : {p // L' p}, p ≠ q → M' p q.1 = 0)
    (hs' : ∀ p q, ¬L' q → M' p q ≠ 0 → f p.1 ≤ f q)
    (h : span k (Set.range M) = span k (Set.range M')) (p : σ) : L p ↔ L' p := by
  classical
  have key : ∀ {L : σ → Prop} {M : {p // L p} → σ → k}, (∀ p, M p p.1 = 1) →
      (∀ p q : {p // L p}, p ≠ q → M p q.1 = 0) → ∀ w ∈ span k (Set.range M),
        w = ∑ p, w p.1 • M p := by
    intro L M g1 g0 w hw
    obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun k).1 hw
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    rw [Finset.sum_apply, Finset.sum_eq_single p (fun q _ hq => by simp [g0 q p hq]) (by simp)]
    simp [g1]
  have hsub : ∀ p, L p → L' p := fun p hp => by_contra fun hp' => by
    have h2 := congrFun (key h1' h0' _ (h ▸ subset_span ⟨⟨p, hp⟩, rfl⟩ :
      M ⟨p, hp⟩ ∈ span k (Set.range M'))) p
    rw [h1, Finset.sum_apply, Finset.sum_eq_zero (fun q _ => ?_)] at h2
    · exact one_ne_zero h2
    rw [Pi.smul_apply, smul_eq_mul]
    by_contra hne
    have hle := hs' q p hp' (right_ne_zero_of_mul hne)
    refine (left_ne_zero_of_mul hne) ?_
    by_cases hq : L q.1
    · exact h0 ⟨p, hp⟩ ⟨q.1, hq⟩ fun e => hp' (Subtype.mk.inj e ▸ q.2)
    · by_contra hne'
      exact hle.not_gt (hs ⟨p, hp⟩ q.1 hq hne')
  refine ⟨hsub p, fun hp' => by_contra fun hp => ?_⟩
  have h2 := congrFun (key h1 h0 _ (h.symm ▸ subset_span ⟨⟨p, hp'⟩, rfl⟩ :
    M' ⟨p, hp'⟩ ∈ span k (Set.range M))) p
  rw [h1', Finset.sum_apply, Finset.sum_eq_zero (fun q _ => ?_)] at h2
  · exact one_ne_zero h2
  rw [Pi.smul_apply, h0' ⟨p, hp'⟩ ⟨q.1, hsub _ q.2⟩
    (fun e => hp (Subtype.mk.inj e ▸ q.2)), zero_smul]

end Submodule

namespace HopfAlgebra.BorelTorus

/-- `t^(-l)` is the inverse of `t^l`. -/
theorem loopPoint_neg {k H X : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
    [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X) (l : X →+ ℤ) :
    P.loopPoint (-l) = (P.loopPoint l)⁻¹ := by
  obtain ⟨τ, hτ⟩ := P.exists_translationHom
  rw [← hτ, ← hτ, ofAdd_neg, map_inv]

end HopfAlgebra.BorelTorus

namespace LanglandsStatement.MatrixRealisation

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {ρ : MatrixRealisation k H} {P : BorelTorus k H X}
  (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j)) (N : ℕ)

/-- The window of a loop in the weight bases. -/
def frameWindow (g : LoopGroup k H k) (j : Fin ρ.count) : Submodule k (ρ.Slots j N → k) :=
  (ρ.window N g j).map (slotShift N (F j).inv 0).vecMulLinear

omit [IsAlgClosed k] in
/-- Constants on slots act entry by entry in each degree. -/
theorem vecMul_slotShift_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) k)
    (w : ULift.{u} (Fin n × Fin (2 * N)) → k) (q : ULift.{u} (Fin n × Fin (2 * N))) :
    (w ᵥ* slotShift N A 0) q = ∑ a, A q.down.1 a * w ⟨a, q.down.2⟩ := by
  simp only [Matrix.vecMul, dotProduct, slotShift, Matrix.of_apply, add_zero]
  rw [← Equiv.ulift.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single q.down.2 (fun s _ hs => ?_) (by simp)]
  · simp [mul_comm]
  · simp [Fin.val_inj, Ne.symm hs]

theorem slotShift_inv_mul_basis (j : Fin ρ.count) :
    slotShift N (F j).basis 0 * slotShift N (F j).inv 0 = 1 := by
  rw [slotShift_mul_slotShift, (F j).inv_mul, slotShift_one]

theorem slotShift_basis_mul_inv (j : Fin ρ.count) :
    slotShift N (F j).inv 0 * slotShift N (F j).basis 0 = 1 := by
  rw [slotShift_mul_slotShift, (F j).mul_inv, slotShift_one]

/-- The windows are those of the weight bases in the standard one. -/
theorem window_eq_map_frameWindow (g : LoopGroup k H k) (j : Fin ρ.count) :
    ρ.window N g j = (frameWindow F N g j).map (slotShift N (F j).basis 0).vecMulLinear := by
  rw [frameWindow, ← Submodule.map_comp]
  conv_lhs => rw [← Submodule.map_id (ρ.window N g j)]
  congr 1
  refine LinearMap.ext fun w => ?_
  simp [Matrix.vecMul_vecMul, slotShift_basis_mul_inv]

/-- The truncations of the columns of the matrix in the weight basis lie in the window. -/
theorem frameColumn_mem (g : LoopGroup k H k) (j : Fin ρ.count) (a : Fin (ρ.size j)) (i : ℕ) :
    (fun p : ρ.Slots j N => ((F j).pointMatrix g p.down.1 a).coeff
      ((p.down.2 : ℤ) - N - i)) ∈ frameWindow F N g j := by
  refine ⟨∑ b, (F j).basis b a • fun p : ρ.Slots j N =>
    (ρ.matrix g j p.down.1 b).coeff ((p.down.2 : ℤ) - N - i), sum_mem fun b _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(b, i), rfl⟩), funext fun q => ?_⟩
  rw [Matrix.vecMulLinear_apply, vecMul_slotShift_zero, FDComod.WeightFrame.pointMatrix]
  simp only [Matrix.mul_apply, Matrix.map_apply, LaurentSeries.algebraMap_apply,
    HahnSeries.coeff_sum, Finset.sum_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  simp only [mul_comm _ (HahnSeries.C ((F j).basis b a))]
  simp only [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  simp only [MatrixRealisation.matrix, Matrix.of_apply]
  ring

variable {N}

/-- Constants do not create poles in the matrix of a bounded loop. -/
theorem pointMatrix_mem_degreeGE {g : LoopGroup k H k} (hg : ρ.IsBounded N g) (j : Fin ρ.count)
    (a b : Fin (ρ.size j)) :
    (F j).pointMatrix g a b ∈ degreeGE (-N : ℤ) ∧
      (F j).pointMatrix g⁻¹ a b ∈ degreeGE (-N : ℤ) := by
  have h := (ρ.isBounded_iff N).1 hg j
  have key : ∀ y : LoopGroup k H k, ρ.HasNoPolesBelow N j y →
      (F j).pointMatrix y a b ∈ degreeGE (-N : ℤ) := fun y hy m hm => by
    simp only [FDComod.WeightFrame.pointMatrix, Matrix.mul_apply, Matrix.map_apply,
      LaurentSeries.algebraMap_apply, HahnSeries.coeff_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun p _ => ?_
    simp only [mul_comm _ (HahnSeries.C ((F j).basis q b))]
    simp only [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul]
    exact smul_eq_zero_of_right _ (smul_eq_zero_of_right _ (hy p q m hm))
  exact ⟨key g h.1, key g⁻¹ h.2⟩

/-- A vector lies in the window in the weight basis exactly when the inverse loop takes it to
vectors without poles. -/
theorem mem_frameWindow_iff {g : LoopGroup k H k} (hg : ρ.IsBounded N g) (j : Fin ρ.count)
    (w : ρ.Slots j N → k) :
    w ∈ frameWindow F N g j ↔
      (F j).pointMatrix g⁻¹ *ᵥ windowVec N (fun p => w ⟨p⟩) ∈ bound 0 := by
  have hc := ρ.isComatrix j
  have hA := pointMatrix_mem_degreeGE F hg j
  rw [← LaurentSeries.mem_span_truncatedColumns_iff ((F j).pointMatrix_mul_inv hc g)
    ((F j).pointMatrix_inv_mul hc g) (fun a b => (hA a b).1) fun a b => (hA a b).2]
  have hmap : frameWindow F N g j = (Submodule.span k (Set.range
      (truncatedColumn N ((F j).pointMatrix g)))).map
        (LinearEquiv.funCongrLeft k k Equiv.ulift).toLinearMap := by
    rw [Submodule.map_span, ← Set.range_comp]
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_))
      (Submodule.span_le.2 ?_)
    · rintro _ ⟨⟨b, i⟩, rfl⟩
      have e : (fun p : ρ.Slots j N => (ρ.matrix g j p.down.1 b).coeff
          ((p.down.2 : ℤ) - N - i)) ᵥ* slotShift N (F j).inv 0 =
          ∑ a, (F j).inv a b • fun p : ρ.Slots j N => ((F j).pointMatrix g p.down.1 a).coeff
            ((p.down.2 : ℤ) - N - i) := by
        funext q
        rw [vecMul_slotShift_zero]
        have e1 : (F j).inv.map (algebraMap k (LaurentSeries k)) * ρ.matrix g j =
            (F j).pointMatrix g * (F j).inv.map (algebraMap k (LaurentSeries k)) := by
          rw [FDComod.WeightFrame.pointMatrix, Matrix.mul_assoc, FDComod.WeightFrame.mul_inv_map,
            Matrix.mul_one]
          rfl
        have e2 := congrArg (fun f => f.coeff ((q.down.2 : ℤ) - N - i))
          (congrFun (congrFun e1 q.down.1) b)
        simp only [Matrix.mul_apply, Matrix.map_apply, LaurentSeries.algebraMap_apply,
          HahnSeries.coeff_sum] at e2
        simp only [HahnSeries.C_mul_eq_smul, mul_comm _ (HahnSeries.C _),
          HahnSeries.coeff_smul, smul_eq_mul] at e2
        simpa [Finset.sum_apply] using e2
      rw [SetLike.mem_coe, Submodule.mem_comap, Matrix.vecMulLinear_apply, e]
      exact sum_mem fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a, i), rfl⟩)
    · rintro _ ⟨⟨a, i⟩, rfl⟩
      exact frameColumn_mem F N g j a i
  rw [hmap, Submodule.mem_map_equiv]
  rfl

variable {ν f : X →+ ℤ} {u : LoopGroup k H k}

/-- A bounded `u t^ν` with `u` raising bounds `t^ν`. -/
theorem isBounded_loopPoint_of_isRaising
    (hu : ∀ j, ((F j).pointMatrix u).IsRaising (fun a => f ((F j).weight a)) ∧
      ((F j).pointMatrix u⁻¹).IsRaising (fun a => f ((F j).weight a)))
    (hg : ρ.IsBounded N (u * P.loopPoint ν)) : ρ.IsBounded N (P.loopPoint ν) := by
  refine (ρ.isBounded_iff N).2 fun j => ?_
  have hc := ρ.isComatrix j
  have hν : ∀ a, -(N : ℤ) ≤ ν ((F j).weight a) ∧ ν ((F j).weight a) ≤ N := fun a => by
    obtain ⟨h1, h2⟩ := pointMatrix_mem_degreeGE F hg j a a
    refine ⟨not_lt.1 fun hlt => ?_, not_lt.1 fun hlt => ?_⟩
    · have h3 := h1 _ hlt
      rw [(F j).pointMatrix_mul hc, (F j).pointMatrix_loopPoint, Matrix.mul_diagonal,
        (hu j).1 a a le_rfl, Matrix.one_apply_eq, one_mul, HahnSeries.coeff_single_same] at h3
      exact one_ne_zero h3
    · have h3 := h2 (-ν ((F j).weight a)) (by omega)
      rw [_root_.mul_inv_rev, ← P.loopPoint_neg, (F j).pointMatrix_mul hc,
        (F j).pointMatrix_loopPoint, Matrix.diagonal_mul, (hu j).2 a a le_rfl,
        Matrix.one_apply_eq, mul_one, AddMonoidHom.neg_apply, HahnSeries.coeff_single_same] at h3
      exact one_ne_zero h3
  have key : ∀ l : X →+ ℤ, (∀ a, -(N : ℤ) ≤ l ((F j).weight a)) →
      ρ.HasNoPolesBelow N j (P.loopPoint l) := fun l hl a b m hm => by
    have e : ρ.matrix (P.loopPoint l) j = (F j).basis.map (algebraMap k (LaurentSeries k)) *
        (F j).pointMatrix (P.loopPoint l) * (F j).inv.map (algebraMap k (LaurentSeries k)) := by
      simp only [FDComod.WeightFrame.pointMatrix, ← Matrix.mul_assoc,
        FDComod.WeightFrame.mul_inv_map, Matrix.one_mul]
      rw [Matrix.mul_assoc, FDComod.WeightFrame.mul_inv_map, Matrix.mul_one]
      rfl
    rw [e, (F j).pointMatrix_loopPoint, Matrix.mul_apply, HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [Matrix.mul_diagonal, Matrix.map_apply, Matrix.map_apply, LaurentSeries.algebraMap_apply,
      LaurentSeries.algebraMap_apply, mul_comm, ← mul_assoc, ← map_mul,
      HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
      HahnSeries.coeff_single_of_ne (by have := hl q; omega), smul_zero]
  refine ⟨key ν fun a => (hν a).1, ?_⟩
  rw [← P.loopPoint_neg]
  exact key _ fun a => by rw [AddMonoidHom.neg_apply]; have := (hν a).2; omega

/-- **The window of `u t^ν` in the weight bases.** -/
theorem exists_cellMatrix
    (hu : ∀ j, ((F j).pointMatrix u).IsRaising (fun a => f ((F j).weight a)) ∧
      ((F j).pointMatrix u⁻¹).IsRaising (fun a => f ((F j).weight a)))
    (hg : ρ.IsBounded N (u * P.loopPoint ν)) (j : Fin ρ.count) :
    ∃ M : {p : ρ.Slots j N // InLatticeSlot ν (F j).weight N p} → ρ.Slots j N → k,
      (∀ p, M p p.1 = 1) ∧ (∀ p q, p ≠ q → M p q.1 = 0) ∧
      (∀ p q, ¬InLatticeSlot ν (F j).weight N q → M p q ≠ 0 →
        f ((F j).weight p.1.down.1) < f ((F j).weight q.down.1)) ∧
      frameWindow F N (u * P.loopPoint ν) j = Submodule.span k (Set.range M) := by
  classical
  have hc := ρ.isComatrix j
  refine Submodule.exists_leadingMatrix (f := fun p : ρ.Slots j N => f ((F j).weight p.down.1))
    (fun w hw q hq hlow => ?_) fun p hp => ?_
  · rw [mem_frameWindow_iff F hg, _root_.mul_inv_rev, ← P.loopPoint_neg, (F j).pointMatrix_mul hc,
      (F j).pointMatrix_loopPoint] at hw
    set x := windowVec N (fun p : Fin (ρ.size j) × Fin (2 * N) => w ⟨p⟩) with hx
    have hwx : ∀ a (s : Fin (2 * N)), (x a).coeff ((s : ℤ) - N) = w ⟨a, s⟩ := fun a s =>
      congrFun (LaurentSeries.truncate_windowVec fun p => w ⟨p⟩) (a, s)
    by_contra hne
    obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun p : ρ.Slots j N =>
        ¬InLatticeSlot ν (F j).weight N p ∧
          f ((F j).weight p.down.1) ≤ f ((F j).weight q.down.1) ∧ w p ≠ 0)
      (fun p => f ((F j).weight p.down.1)) ⟨q, by simp [hq, hne]⟩
    obtain ⟨hp1, hp2, hp3⟩ := (Finset.mem_filter.1 hp).2
    have hzero : ∀ b, f ((F j).weight b) < f ((F j).weight p.down.1) → x b = 0 := fun b hb => by
      refine HahnSeries.ext (funext fun m => ?_)
      rw [HahnSeries.coeff_zero]
      by_cases hm : m < -(N : ℤ) ∨ (N : ℤ) ≤ m
      · exact LaurentSeries.coeff_windowVec_of_not_mem _ _ hm
      rw [not_or, not_lt, not_le] at hm
      have e := hwx b ⟨(m + N).toNat, by omega⟩
      simp only [show ((m + N).toNat : ℤ) - N = m by omega] at e
      rw [e]
      by_contra hne'
      by_cases hL : InLatticeSlot ν (F j).weight N (⟨b, ⟨(m + N).toNat, by omega⟩⟩ : ρ.Slots j N)
      · exact hne' (hlow _ hL (by change f ((F j).weight b) < _; omega))
      · exact (hmin _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hL,
          by change f ((F j).weight b) ≤ _; omega, hne'⟩)).not_gt hb
    have hmid : ((Matrix.diagonal (fun a => HahnSeries.single ((-ν) ((F j).weight a)) (1 : k)) *
        (F j).pointMatrix u⁻¹) *ᵥ x) p.down.1 =
        HahnSeries.single ((-ν) ((F j).weight p.down.1)) 1 * x p.down.1 := by
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Matrix.mulVec, dotProduct,
        Finset.sum_eq_single p.down.1 (fun b _ hb => ?_) (by simp), (hu j).2 _ _ le_rfl,
        Matrix.one_apply_eq, one_mul]
      rcases lt_or_ge (f ((F j).weight b)) (f ((F j).weight p.down.1)) with h | h
      · rw [hzero b h, mul_zero]
      · rw [(hu j).2 _ _ h, Matrix.one_apply_ne (Ne.symm hb), zero_mul]
    refine hp3 ?_
    rw [← hwx p.down.1 p.down.2]
    simp only [InLatticeSlot, not_le] at hp1
    have h0 := hw p.down.1 ((p.down.2 : ℤ) - N - ν ((F j).weight p.down.1)) (by omega)
    rw [hmid, AddMonoidHom.neg_apply, HahnSeries.coeff_single_mul, one_mul] at h0
    simpa [sub_neg_eq_add] using h0
  · obtain ⟨⟨a, s⟩⟩ := p
    have hp' : ν ((F j).weight a) + N ≤ (s : ℕ) := hp
    have e : ∀ (b : Fin (ρ.size j)) (m : ℤ), ((F j).pointMatrix (u * P.loopPoint ν) b a).coeff m =
        ((F j).pointMatrix u b a).coeff (m - ν ((F j).weight a)) := fun b m => by
      rw [(F j).pointMatrix_mul hc, (F j).pointMatrix_loopPoint, Matrix.mul_diagonal, mul_comm,
        HahnSeries.coeff_single_mul, one_mul]
    refine ⟨_, frameColumn_mem F N (u * P.loopPoint ν) j a
      ((s : ℤ) - N - ν ((F j).weight a)).toNat, ?_, fun q hq hle => ?_⟩
    · simp only [e]
      rw [show ((s : ℕ) : ℤ) - N - (((s : ℤ) - N - ν ((F j).weight a)).toNat : ℤ) -
          ν ((F j).weight a) = 0 by omega, (hu j).1 a a le_rfl, Matrix.one_apply_eq,
        HahnSeries.coeff_one, if_pos rfl]
    · simp only [e]
      rw [(hu j).1 _ _ hle]
      rcases eq_or_ne q.down.1 a with hqa | hqa
      · rw [hqa, Matrix.one_apply_eq, HahnSeries.coeff_one, if_neg]
        intro h0
        exact hq (ULift.ext _ _ (Prod.ext hqa
          (Fin.ext (show (q.down.2 : ℕ) = (s : ℕ) by omega))))
      · rw [Matrix.one_apply_ne hqa, HahnSeries.coeff_zero]

/-- The window of a translation consists of the vectors vanishing off its lattice slots. -/
theorem mem_frameWindow_loopPoint_iff (hl : ρ.IsBounded N (P.loopPoint ν)) (j : Fin ρ.count)
    (w : ρ.Slots j N → k) :
    w ∈ frameWindow F N (P.loopPoint ν) j ↔
      ∀ p, ¬InLatticeSlot ν (F j).weight N p → w p = 0 := by
  rw [mem_frameWindow_iff F hl, ← P.loopPoint_neg, (F j).pointMatrix_loopPoint]
  set x := windowVec N (fun p : Fin (ρ.size j) × Fin (2 * N) => w ⟨p⟩) with hx
  have hwx : ∀ a (s : Fin (2 * N)), (x a).coeff ((s : ℤ) - N) = w ⟨a, s⟩ := fun a s =>
    congrFun (LaurentSeries.truncate_windowVec fun p => w ⟨p⟩) (a, s)
  have hd : ∀ a, (Matrix.diagonal (fun a => HahnSeries.single ((-ν) ((F j).weight a)) (1 : k)) *ᵥ
      x) a = HahnSeries.single (-ν ((F j).weight a)) (1 : k) * x a := fun a =>
    Matrix.mulVec_diagonal _ _ a
  constructor
  · intro h p hp
    simp only [InLatticeSlot, not_le] at hp
    have h0 := h p.down.1 ((p.down.2 : ℤ) - N - ν ((F j).weight p.down.1)) (by omega)
    rw [hd, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add, sub_add_cancel, hwx] at h0
    exact h0
  · intro h a m hm
    rw [hd, HahnSeries.coeff_single_mul, one_mul]
    by_cases hm' : m - -ν ((F j).weight a) < -N ∨ (N : ℤ) ≤ m - -ν ((F j).weight a)
    · exact LaurentSeries.coeff_windowVec_of_not_mem _ _ hm'
    rw [not_or, not_lt, not_le] at hm'
    obtain ⟨s, hs⟩ : ∃ s : Fin (2 * N), ((s : ℕ) : ℤ) - N = m - -ν ((F j).weight a) :=
      ⟨⟨(m - -ν ((F j).weight a) + N).toNat, by omega⟩, by simp only; omega⟩
    rw [← hs, hwx]
    refine h _ ?_
    simp only [InLatticeSlot, not_le]
    omega

/-- Translations with the same lattice slots have the same windows. -/
theorem window_eq_of_inLatticeSlot_iff {μ : X →+ ℤ} (hν : ρ.IsBounded N (P.loopPoint ν))
    (hμ : ρ.IsBounded N (P.loopPoint μ)) (j : Fin ρ.count)
    (h : ∀ p : ρ.Slots j N,
      InLatticeSlot ν (F j).weight N p ↔ InLatticeSlot μ (F j).weight N p) :
    ρ.window N (P.loopPoint ν) j = ρ.window N (P.loopPoint μ) j := by
  have e : frameWindow F N (P.loopPoint ν) j = frameWindow F N (P.loopPoint μ) j :=
    Submodule.ext fun w => by
      rw [mem_frameWindow_loopPoint_iff F hν, mem_frameWindow_loopPoint_iff F hμ]
      exact forall_congr' fun p => by rw [h p]
  exact (window_eq_map_frameWindow F N (P.loopPoint ν) j).trans
    ((congrArg (Submodule.map (slotShift N (F j).basis 0).vecMulLinear) e).trans
      (window_eq_map_frameWindow F N (P.loopPoint μ) j).symm)

end LanglandsStatement.MatrixRealisation

end
