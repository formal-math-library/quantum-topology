import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.Dominance
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.RootDatum
import Canon.Lemmas.LanglandsSatake.Pinning.SeparatingPlace
import Canon.Lemmas.LanglandsStatement.Satake.CellWindow

/-!
# The degree from the flags of a cocharacter

Let a difference `δ` of cocharacters pair to at most `0` with the sum of the weights of each
place that are at most `r` along any regular dominant cocharacter, and to `0` with the sum of all
of them. Then `⟨2ρ, δ⟩ ≥ 0`, with equality only for `δ = 0`: the weights of a faithful realisation
give a positive definite form invariant under the reflections, and in it `2ρ` is, up to a
positive factor, dual to a regular dominant cocharacter.

## Main results

* `LanglandsSatake.sum_mul_nonneg_of_sum_filter_nonpos`: partial sums.
* `LanglandsSatake.two_mul_sum_coroot_mul_weight`: the form at a coroot.
* `LanglandsSatake.exists_regular_weightForm`: the regular cocharacter dual to `2ρ`.
* `LanglandsSatake.twoRho_nonneg_of_flags`, `LanglandsSatake.eq_zero_of_flags`.
-/

noncomputable section

universe u

open HopfAlgebra LanglandsStatement RootPairing

namespace LanglandsSatake

/-- If the sums of `d` over the indices with `g ≤ r` are at most `0` and the whole sum is `0`,
then `∑ g d` is at least `0`. -/
theorem sum_mul_nonneg_of_sum_filter_nonpos {σ : Type*} [Fintype σ] (g d : σ → ℤ)
    (h : ∀ r : ℤ, ∑ a ∈ Finset.univ.filter (fun a => g a ≤ r), d a ≤ 0) (h0 : ∑ a, d a = 0) :
    0 ≤ ∑ a, g a * d a := by
  classical
  obtain ⟨B, hB⟩ : ∃ B : ℤ, ∀ a, -B ≤ g a ∧ g a ≤ B :=
    ⟨∑ a, |g a|, fun a => abs_le.1 (Finset.single_le_sum (fun b _ => abs_nonneg (g b))
      (Finset.mem_univ a))⟩
  have hcount : ∀ a, ∑ r ∈ Finset.Ico (-B) B, (if g a ≤ r then d a else 0) =
      (B - g a) * d a := fun a => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [show (Finset.Ico (-B) B).filter (fun r => g a ≤ r) = Finset.Ico (g a) B from by
      ext r
      simp only [Finset.mem_filter, Finset.mem_Ico]
      have := hB a
      omega, Int.card_Ico]
    have := hB a
    omega
  have key : ∑ r ∈ Finset.Ico (-B) B, ∑ a, (if g a ≤ r then d a else 0) ≤ 0 :=
    Finset.sum_nonpos fun r _ => (Finset.sum_filter _ _).symm.trans_le (h r)
  rw [Finset.sum_comm, Finset.sum_congr rfl fun a _ => hcount a] at key
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h0, mul_zero] at key
  omega

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X}

omit [IsAlgClosed k] [CharZero k] [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- A Weyl representative permutes the weights of a weight basis. -/
theorem exists_perm_weight_reflection {ι : Type u} {D : CellDatum k H ι X (X →+ ℤ)}
    {T : H →ₐc[k] AddMonoidAlgebra k X} (hT : D.torus = T) {n : ℕ} {c : Fin n → Fin n → H}
    (hc : FDComod.IsComatrix (k := k) c) (F : FDComod.WeightFrame T c) (i : ι) :
    ∃ σ : Equiv.Perm (Fin n), ∀ m, F.weight m = D.P.reflection i (F.weight (σ m)) := by
  classical
  subst hT
  set A := F.pointMatrix (D.w i : Points k H k) with hA
  have hne : A.det ≠ 0 := fun h0 => by
    have h1 := congrArg Matrix.det (F.pointMatrix_mul_inv hc (D.w i : Points k H k))
    rw [Matrix.det_mul, ← hA, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  rw [Matrix.det_apply] at hne
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  refine ⟨σ, fun m => ?_⟩
  have hm : A (σ m) m ≠ 0 := fun hz => hσ (by
    rw [Finset.prod_eq_zero (f := fun l => A (σ l) l) (Finset.mem_univ m) hz, smul_zero])
  have h := congrArg (fun g => F.pointMatrix g (σ m) m) (D.w_tor i (AddMonoidAlgebra.of k X))
  simp only [F.pointMatrix_mul hc, CellDatum.tor, F.pointMatrix_torusPoint, Matrix.mul_diagonal,
    Matrix.diagonal_mul] at h
  have hw : F.pointMatrix (D.w i : Points k H (AddMonoidAlgebra k X)) (σ m) m =
      algebraMap k (AddMonoidAlgebra k X) (A (σ m) m) := by
    rw [← D.map_w (Algebra.ofId k (AddMonoidAlgebra k X)) i, FDComod.WeightFrame.pointMatrix_apply,
      hA, FDComod.WeightFrame.pointMatrix_apply]
    rfl
  simp only [hw, CellDatum.reflect, MonoidHom.comp_apply, AddMonoidAlgebra.of_apply,
    AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, AddMonoidAlgebra.single_mul_single,
    zero_add, add_zero, mul_one, one_mul] at h
  have h1 := congrArg (fun f => f.coeff) h
  simp only [AddMonoidAlgebra.coeff_single] at h1
  exact ((Finsupp.single_eq_single_iff _ _ _ _).1 h1).resolve_right (fun h' => hm h'.1) |>.1

omit [IsAlgClosed k] [CharZero k] [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- **The form of the weights at a coroot** is a multiple of the root. -/
theorem two_mul_sum_coroot_mul_weight {ι : Type u} {D : CellDatum k H ι X (X →+ ℤ)}
    (hev : ∀ x l, D.P.toLinearMap x l = l x) {T : H →ₐc[k] AddMonoidAlgebra k X}
    (hT : D.torus = T) {n : ℕ} {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)
    (F : FDComod.WeightFrame T c) (i : ι) (δ : X →+ ℤ) :
    2 * ∑ a, D.P.coroot i (F.weight a) * δ (F.weight a) =
      δ (D.P.root i) * ∑ a, D.P.coroot i (F.weight a) * D.P.coroot i (F.weight a) := by
  obtain ⟨σ, hσ⟩ := exists_perm_weight_reflection hT hc F i
  have hs : ∀ (l : X →+ ℤ) (x : X),
      l (D.P.reflection i x) = l x - D.P.coroot i x * l (D.P.root i) := fun l x => by
    rw [RootPairing.reflection_apply, map_sub, map_zsmul, smul_eq_mul, RootPairing.coroot',
      LinearMap.flip_apply, hev]
  have htwo : D.P.coroot i (D.P.root i) = 2 := by
    rw [← hev]; exact D.P.root_coroot_two i
  have h : ∑ a, D.P.coroot i (F.weight a) * δ (F.weight a) =
      ∑ a, D.P.coroot i (D.P.reflection i (F.weight a)) * δ (D.P.reflection i (F.weight a)) := by
    conv_lhs => enter [2, a]; rw [hσ a]
    exact Equiv.sum_comp σ fun a =>
      D.P.coroot i (D.P.reflection i (F.weight a)) * δ (D.P.reflection i (F.weight a))
  simp only [hs, htwo] at h
  rw [two_mul, Finset.mul_sum]
  nth_rw 2 [h]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

variable [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H) {ρ : MatrixRealisation k H}
  (F : ∀ i, FDComod.WeightFrame P.torus (ρ.coeff i))

include hG in
/-- The weights of a faithful realisation separate the cocharacters. -/
theorem eq_zero_of_forall_weight {δ : X →+ ℤ} (h : ∀ i a, δ ((F i).weight a) = 0) : δ = 0 := by
  by_contra hne
  have hb : ∀ l : X →+ ℤ, (∀ i a, l ((F i).weight a) = 0) →
      ρ.IsBounded 0 (P.loopPoint l) := fun l hl => by
    have hmat : ∀ l : X →+ ℤ, (∀ i a, l ((F i).weight a) = 0) → ∀ i,
        ρ.matrix (P.loopPoint l) i = 1 := fun l hl i => by
      have e : ρ.matrix (P.loopPoint l) i = (F i).basis.map (algebraMap k (LaurentSeries k)) *
          (F i).pointMatrix (P.loopPoint l) * (F i).inv.map (algebraMap k (LaurentSeries k)) := by
        simp only [FDComod.WeightFrame.pointMatrix, ← Matrix.mul_assoc,
          FDComod.WeightFrame.mul_inv_map, Matrix.one_mul]
        rw [Matrix.mul_assoc, FDComod.WeightFrame.mul_inv_map, Matrix.mul_one]
        rfl
      rw [e, (F i).pointMatrix_loopPoint,
        show (Matrix.diagonal fun a => HahnSeries.single (l ((F i).weight a)) (1 : k)) = 1 from by
          simp [hl i],
        Matrix.mul_one, (F i).mul_inv_map]
    refine (ρ.isBounded_iff 0).2 fun i => ⟨fun a c m hm => ?_, fun a c m hm => ?_⟩
    · rw [hmat l hl i, Matrix.one_apply]
      split_ifs <;> simp [HahnSeries.coeff_one]
      omega
    · rw [← P.loopPoint_neg, hmat (-l) (fun i a => by simp [hl i a]) i, Matrix.one_apply]
      split_ifs <;> simp [HahnSeries.coeff_one]
      omega
  obtain ⟨i, hi⟩ := exists_window_loopPoint_ne hG P ρ (hb δ h) (hb 0 fun i a => rfl) hne
  exact hi (MatrixRealisation.window_eq_of_inLatticeSlot_iff F (hb δ h) (hb 0 fun i a => rfl) i
    fun p => by simp [InLatticeSlot, h i])

include hG in
/-- **A regular dominant cocharacter dual to `2ρ`** in the form of the weights of all places. -/
theorem exists_regular_weightForm :
    ∃ (γ : X →+ ℤ) (L : ℤ), (∀ α ∈ P.positiveRoots, 0 < γ α) ∧ 0 < L ∧
      ∀ δ : X →+ ℤ, 2 * ∑ i, ∑ a, γ ((F i).weight a) * δ ((F i).weight a) = L * δ P.twoRho := by
  classical
  have := hG.1
  obtain ⟨ι, _, D, b, G, htor, -, -, _, hev, -, -, -, -, hpos⟩ := P.exists_cellDatum hG
  have := Fintype.ofFinite ι
  let B : ι → ℤ := fun l => ∑ i, ∑ a, D.P.coroot l ((F i).weight a) * D.P.coroot l ((F i).weight a)
  have hB : ∀ l, 0 < B l := fun l => by
    by_contra! hle
    have h2 := fun i => Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (f := fun a => D.P.coroot l ((F i).weight a) * D.P.coroot l ((F i).weight a))
      fun a _ => mul_self_nonneg _
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun a _ => mul_self_nonneg _).1
        (le_antisymm hle (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => mul_self_nonneg _))
    have h0 := eq_zero_of_forall_weight hG F (δ := D.P.coroot l) fun i a =>
      mul_self_eq_zero.1 ((h2 i).1 (h1 i (Finset.mem_univ i)) a (Finset.mem_univ a))
    have h3 := D.P.root_coroot_two l
    rw [hev, h0] at h3
    simp at h3
  have key : ∀ l (δ : X →+ ℤ),
      2 * ∑ i, ∑ a, D.P.coroot l ((F i).weight a) * δ ((F i).weight a) = δ (D.P.root l) * B l :=
    fun l δ => by
      simp only [B, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        simpa only [Finset.mul_sum] using
          two_mul_sum_coroot_mul_weight hev htor (ρ.isComatrix i) (F i) l δ
  let S : Finset ι := Finset.univ.filter fun l => b.IsPos l
  let γ : X →+ ℤ := ∑ l ∈ S, (∏ m ∈ S.erase l, B m) • D.P.coroot l
  have hpair : ∀ δ : X →+ ℤ, 2 * ∑ i, ∑ a, γ ((F i).weight a) * δ ((F i).weight a) =
      (∏ m ∈ S, B m) * δ P.twoRho := by
    intro δ
    have htwo : δ P.twoRho = ∑ l ∈ S, δ (D.P.root l) := by
      rw [BorelTorus.twoRho_eq hpos, ← map_sum]
      exact congrArg δ (finsum_mem_eq_toFinset_sum _ _ |>.trans
        (Finset.sum_congr (by ext; simp [S]) fun _ _ => rfl))
    simp only [γ, AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply, smul_eq_mul,
      Finset.sum_mul, mul_assoc]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm, htwo, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    simp only [← Finset.mul_sum]
    rw [mul_left_comm, key, mul_comm (δ _), ← mul_assoc, Finset.prod_erase_mul S B hl]
  have hL : 0 < ∏ m ∈ S, B m := Finset.prod_pos fun m _ => hB m
  have hsimple : ∀ j ∈ b.support, 0 < γ (D.P.root j) := by
    intro j hj
    have h1 := hpair (D.P.coroot j)
    rw [BorelTorus.coroot_twoRho hev hpos hj] at h1
    have h2 := key j γ
    simp only [mul_comm (γ _)] at h1
    rw [h1] at h2
    refine pos_of_mul_pos_left (b := B j) ?_ (hB j).le
    rw [← h2]
    exact mul_pos hL two_pos
  refine ⟨γ, _, fun α hα => ?_, hL, hpair⟩
  obtain ⟨i, hi, rfl⟩ := hpos ▸ hα
  refine RootPairing.Base.IsPos.induction_on_add (p := fun i => 0 < γ (D.P.root i)) hi hsimple ?_
  intro i j l hl hi hj
  rw [hl, map_add]
  exact add_pos hi (hsimple j hj)

variable (δ : X →+ ℤ)
  (hle : ∀ γ : X →+ ℤ, (∀ α ∈ P.positiveRoots, 0 < γ α) → ∀ i (r : ℤ),
    ∑ a ∈ Finset.univ.filter (fun a => γ ((F i).weight a) ≤ r), δ ((F i).weight a) ≤ 0)
  (htot : ∀ i, ∑ a, δ ((F i).weight a) = 0)

include hle htot in
/-- A regular dominant cocharacter pairs with `δ` to at least `0`. -/
theorem sum_weight_mul_nonneg_of_flags {γ : X →+ ℤ} (hγ : ∀ α ∈ P.positiveRoots, 0 < γ α) :
    0 ≤ ∑ i, ∑ a, γ ((F i).weight a) * δ ((F i).weight a) :=
  Finset.sum_nonneg fun i _ => sum_mul_nonneg_of_sum_filter_nonpos _ _ (hle γ hγ i) (htot i)

include hG hle htot in
/-- **The degree is at least `0`.** -/
theorem twoRho_nonneg_of_flags : 0 ≤ δ P.twoRho := by
  obtain ⟨γ, L, hγ, hL, hpair⟩ := exists_regular_weightForm hG F
  refine nonneg_of_mul_nonneg_right (?_ : 0 ≤ L * δ P.twoRho) hL
  rw [← hpair]
  exact mul_nonneg two_pos.le (sum_weight_mul_nonneg_of_flags F δ hle htot hγ)

include hG hle htot in
/-- **The degree is `0` only for `δ = 0`.** -/
theorem eq_zero_of_flags (h : δ P.twoRho = 0) : δ = 0 := by
  classical
  have := hG.1
  obtain ⟨γ, L, hγ, -, hpair⟩ := exists_regular_weightForm hG F
  have hfin : P.positiveRoots.Finite := by
    obtain ⟨ι, _, D, b, -, -, -, -, -, -, -, -, -, -, hpos⟩ := P.exists_cellDatum hG
    rw [hpos]
    exact Set.toFinite _
  let K : ℤ := 1 + ∑ α ∈ hfin.toFinset, |δ α|
  have he : ∀ α ∈ P.positiveRoots, 0 < (K • γ - δ) α := fun α hα => by
    rw [AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, smul_eq_mul]
    have h1 : δ α ≤ ∑ l ∈ hfin.toFinset, |δ l| := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun l => |δ l|) (fun l _ => abs_nonneg _)
        (hfin.mem_toFinset.2 hα))
    have h2 : K * 1 ≤ K * γ α := mul_le_mul_of_nonneg_left (hγ α hα) (by positivity)
    simp only [K] at h2 ⊢
    linarith
  have h1 := sum_weight_mul_nonneg_of_flags F δ hle htot he
  simp only [AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, smul_eq_mul, sub_mul,
    Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at h1
  have h0 : ∑ i, ∑ a, γ ((F i).weight a) * δ ((F i).weight a) = 0 := by
    have := hpair δ
    rw [h, mul_zero] at this
    omega
  rw [h0, mul_zero, zero_sub, neg_nonneg] at h1
  refine eq_zero_of_forall_weight hG F fun i a => ?_
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.sum_nonneg fun a _ => mul_self_nonneg (δ ((F i).weight a))).1 (le_antisymm h1
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => mul_self_nonneg _))
  exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun a _ => mul_self_nonneg _).1
    (h2 i (Finset.mem_univ i)) a (Finset.mem_univ a))

end LanglandsSatake

end
