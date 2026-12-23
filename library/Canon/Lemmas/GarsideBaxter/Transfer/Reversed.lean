/-
The modes of the quasi R-matrix with the factors exchanged.
-/
import Canon.Lemmas.GarsideBaxter.Transfer.Basic
import Canon.Lemmas.QuantumAffine.HeightFiltration

/-!
# The modes with the factors exchanged

For type 1 modules `V`, `W` the modes on `W ⊗ V`, with `W` restricted to the Borel algebra, are
moved to `V ⊗ W`, with `V` restricted: the coefficients of `R_21` without its Cartan factor.
They satisfy the exchanged relations, and the zeroth one is unipotent, as it only lowers the
weights of `V`; so their series has an inverse.

## Main statements

* `GarsideBaxter.Transfer.flipPair`, `GarsideBaxter.Transfer.reversedMode`.
* `GarsideBaxter.Transfer.reversedMode_relation_some`,
  `GarsideBaxter.Transfer.reversedMode_relation_none`.
* `GarsideBaxter.Transfer.isNilpotent_reversedMode_zero_sub_one`.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open GarsideBaxter.Borel (loopK)
open scoped ModuleCat

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

variable (V W : TypeOneModule C q)

/-- The exchange of the two factors, each read in the other module structure. -/
noncomputable def flipPair :
    Borel.restrict C q W ⊗[ℂ] V ≃ₗ[ℂ] Borel.restrict C q V ⊗[ℂ] W :=
  (TensorProduct.comm ℂ _ _).trans
    (TensorProduct.congr (Baxter.toRestrict V) (Baxter.toRestrict W).symm)

/-- The modes of `R_21` on `V ⊗ W`, without the Cartan factor. -/
noncomputable def reversedMode (Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q) (m : ℕ) :
    End ℂ (Borel.restrict C q V ⊗[ℂ] W) :=
  (flipPair V W).conjAlgEquiv ℂ (thetaMode (Borel.restrict C q W) V Θ m)

variable {V W}

/-- The exchange of two elements of the Borel algebra. -/
theorem conj_flipPair_pairEnd (a b : borel C q) :
    (flipPair V W).conjAlgEquiv ℂ
        (pairEnd (Borel.restrict C q W) V (a ⊗ₜ (b : QuantumLoop C q))) =
      pairEnd (Borel.restrict C q V) W (b ⊗ₜ (a : QuantumLoop C q)) := by
  refine TensorProduct.ext' fun v w => ?_
  rw [LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  have h : (flipPair V W).symm.toLinearMap (v ⊗ₜ[ℂ] w) =
      Baxter.toRestrict W w ⊗ₜ[ℂ] (Baxter.toRestrict V).symm v := by
    simp [flipPair]
  rw [h, pairEnd_tmul, pairEnd_tmul]
  simp only [LinearEquiv.coe_coe, flipPair, LinearEquiv.trans_apply, TensorProduct.comm_tmul,
    TensorProduct.congr_tmul]
  rfl

variable {e₀ : borel C q} {f₀ : QuantumLoop C q}
  {Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q}

/-- The exchanged relation with `e_i`, `i ∈ I`. -/
theorem reversedMode_relation_some (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) (i : I) (m : ℕ) :
    let P := fun a b : borel C q =>
      pairEnd (Borel.restrict C q V) W (a ⊗ₜ (b : QuantumLoop C q))
    reversedMode V W Θ m * P (Borel.e C q i) 1 +
        reversedMode V W Θ m * P (Borel.k C q (-1) i) (Borel.e C q i) =
      P (Borel.e C q i) 1 * reversedMode V W Θ m +
        P (Borel.k C q 1 i) (Borel.e C q i) * reversedMode V W Θ m := by
  intro P
  have h := congrArg ((flipPair V W).conjAlgEquiv ℂ)
    (thetaMode_relation_some (V := Borel.restrict C q W) (W := V) hC hq hΘ i m)
  simp only [map_add, map_mul, conj_flipPair_pairEnd] at h
  exact h

/-- The exchanged relation with `e_0`, from `m + 1` to `m`. -/
theorem reversedMode_relation_none (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) (m : ℕ) :
    let P := fun a b : borel C q =>
      pairEnd (Borel.restrict C q V) W (a ⊗ₜ (b : QuantumLoop C q))
    reversedMode V W Θ (m + 1) * P e₀ 1 +
        reversedMode V W Θ m * P (Borel.kZero C q (-1)) e₀ =
      P e₀ 1 * reversedMode V W Θ (m + 1) +
        P (Borel.kZero C q 1) e₀ * reversedMode V W Θ m := by
  intro P
  have h := congrArg ((flipPair V W).conjAlgEquiv ℂ)
    (thetaMode_relation_none (V := Borel.restrict C q W) (W := V) hC hq hΘ m)
  simp only [map_add, map_mul, conj_flipPair_pairEnd] at h
  exact h

/-- The zeroth mode commutes with `e_0 ⊗ 1`. -/
theorem reversedMode_zero_commute (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) :
    Commute (reversedMode V W Θ 0)
      (pairEnd (Borel.restrict C q V) W (e₀ ⊗ₜ ((1 : borel C q) : QuantumLoop C q))) := by
  have h := (thetaMode_zero_commute (V := Borel.restrict C q W) (W := V) hC hq hΘ).map
    ((flipPair V W).conjAlgEquiv ℂ)
  rwa [conj_flipPair_pairEnd] at h

/-- The zeroth exchanged mode is unipotent: its other components lower the weights of `V`. -/
theorem isNilpotent_reversedMode_zero_sub_one (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) :
    IsNilpotent (reversedMode V W Θ 0 - 1) := by
  have hqi : ∀ i, ¬ IsOfFinOrder (qPow C q i) := fun i h =>
    hq (IsOfFinOrder.of_pow h (C.d_pos i).ne')
  obtain ⟨c, hc⟩ := exists_height hC
  set G := heightSpace C q V (fun i => -c i)
  set X := thetaMode (Borel.restrict C q W) V Θ 0 - 1
  suffices hX : IsNilpotent X by
    have h := hX.map ((flipPair V W).conjAlgEquiv ℂ)
    rwa [map_sub, map_one] at h
  set S : ℤ → Submodule ℂ (End ℂ (Borel.restrict C q W ⊗[ℂ] V)) := fun n =>
    tensorMaps ⊤ (raisingMaps G n) with hS
  have hmul : ∀ {m n : ℤ} {R R' : End ℂ (Borel.restrict C q W ⊗[ℂ] V)},
      R ∈ S m → R' ∈ S n → R * R' ∈ S (m + n) := by
    intro m n R R' hR hR'
    refine apply_mem_of_tensorMaps (X := S (m + n)) (LinearMap.mulRight ℂ R') (fun a _ b hb =>
      apply_mem_of_tensorMaps (X := S (m + n)) (LinearMap.mulLeft ℂ (endTensor ℂ _ _ a b))
        (fun a' _ b' hb' => ?_) hR') hR
    rw [LinearMap.mulLeft_apply, endTensor_mul]
    exact endTensor_mem Submodule.mem_top (isFiltration_raisingMaps.mul_mem hb hb')
  have h0 : X ∈ S 1 := by
    have hfin := finite_pairEnd_ne_zero (V := Borel.restrict C q W) (W := V) hC hq hΘ 0
    set s := {β : Option I → ℕ | β none = 0}
    have hsplit : thetaMode (Borel.restrict C q W) V Θ 0 = pairEnd _ V (Θ 0) +
        ∑ᶠ β ∈ s \ {0}, pairEnd (Borel.restrict C q W) V (Θ β) := by
      have hs : s = insert 0 (s \ {0}) :=
        (Set.insert_sdiff_self_of_mem (show (0 : Option I → ℕ) ∈ s from rfl)).symm
      change ∑ᶠ β ∈ s, pairEnd (Borel.restrict C q W) V (Θ β) = _
      conv_lhs => rw [hs]
      exact finsum_mem_insert' _ (fun h => h.2 rfl) (hfin.subset fun β hβ => ⟨hβ.1.1, hβ.2⟩)
    have hX' : X = ∑ᶠ β ∈ s \ {0}, pairEnd (Borel.restrict C q W) V (Θ β) := by
      simp only [X, hsplit, rMatrix_zero hΘ, map_one, add_sub_cancel_left]
    rw [hX']
    refine finsum_mem_induction (· ∈ S 1) (zero_mem _) (fun _ _ => add_mem) fun β hβ => ?_
    obtain ⟨hβ0, hβne⟩ := hβ
    refine (Submodule.span_le (p := (S 1).comap
      (pairEnd (Borel.restrict C q W) V).toLinearMap)).2 ?_ (rMatrix_mem_span hΘ β)
    rintro _ ⟨l, l', -, hl', rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply]
    have hy : (l'.map (nodeF C q f₀)).prod ∈
        adWeight C (qPow C q) (loopK C q) (-degreeRoot C β) :=
      mem_adWeight_of_mem_loweringSpan (rMatrix_nodePair hΘ) (Submodule.subset_span ⟨l', hl', rfl⟩)
    have heq : pairEnd (Borel.restrict C q W) V
        ((l.map (nodeE C q e₀)).prod ⊗ₜ (l'.map (nodeF C q f₀)).prod) =
        endTensor ℂ _ _ (Algebra.lsmul ℂ ℂ (Borel.restrict C q W) (l.map (nodeE C q e₀)).prod)
          (V.loopEnd (l'.map (nodeF C q f₀)).prod) :=
      TensorProduct.ext' fun w v => by rw [pairEnd_tmul]; rfl
    rw [heq]
    refine endTensor_mem Submodule.mem_top ?_
    have hn : (1 : ℤ) ≤ ∑ i, (β (some i) : ℤ) := by
      obtain ⟨o, ho⟩ := Function.ne_iff.1 (show β ≠ 0 from hβne)
      cases o with
      | none => exact absurd hβ0 ho
      | some i =>
        refine le_trans ?_ (Finset.single_le_sum (f := fun i => (β (some i) : ℤ))
          (fun j _ => Int.natCast_nonneg _) (Finset.mem_univ i))
        simp only [Pi.zero_apply] at ho
        omega
    refine isFiltration_raisingMaps.anti hn (mem_raisingMaps_of_shift fun h => ?_)
    change G h ≤ (G _).comap (V.loopEnd _)
    refine iSup₂_le fun y hy' v hv => ?_
    refine Submodule.mem_iSup_of_mem _
      (Submodule.mem_iSup_of_mem ?_ (loopEnd_mem_weightSpace hy hv))
    have hw : ∀ i, C.toWeight (degreeRoot C β) i = ∑ j, C.cartan i j * (β (some j) : ℤ) := by
      intro i
      simp [CartanDatum.toWeight, degreeRoot, Loop.affineRoot, Fintype.sum_option,
        (show β none = 0 from hβ0), Finset.sum_apply, Pi.single_apply, CartanDatum.simpleRoot,
        mul_comm]
    change ∑ i, -c i * ((y i + C.toWeight (-degreeRoot C β) i : ℤ) : ℚ) = _
    have hy'' : ∑ i, -c i * (y i : ℚ) = h := hy'
    rw [C.toWeight_neg]
    push_cast [Pi.neg_apply, hw, mul_add, Finset.sum_add_distrib, hy'', mul_neg, neg_mul,
      Finset.sum_neg_distrib, neg_neg, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm, ← hy'']
    simp only [← Finset.sum_mul, hc, one_mul, neg_mul, Finset.sum_neg_distrib]
  have hpow : ∀ k : ℕ, X ^ k ∈ S k := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, ← endTensor_one]
      exact endTensor_mem Submodule.mem_top isFiltration_raisingMaps.one_mem
    | succ k ih => rw [pow_succ, Nat.cast_succ]; exact hmul ih h0
  obtain ⟨N, hN⟩ : ∃ N : ℕ, raisingMaps G N = ⊥ := by
    have hfin : {h : ℚ | G h ≠ ⊥}.Finite :=
      WellFoundedGT.finite_ne_bot_of_iSupIndep (iSupIndep_heightSpace hqi)
    obtain ⟨B, hB⟩ := hfin.bddAbove
    obtain ⟨A, hA⟩ := hfin.bddBelow
    refine ⟨⌈B - A⌉₊ + 1, (Submodule.eq_bot_iff _).2 fun a ha => LinearMap.ker_eq_top.1
      (eq_top_iff.2 (iSup_heightSpace (c := fun i => -c i) V.typeOne ▸ iSup_le fun h v hv => ?_))⟩
    by_cases hh : G h = ⊥
    · rw [show v = 0 from (Submodule.eq_bot_iff _).1 hh v hv]
      exact zero_mem _
    rw [LinearMap.mem_ker]
    refine (Submodule.eq_bot_iff _).1 ?_ _ (ha h v hv)
    refine eq_bot_iff.2 (iSup₂_le fun h' hh' => ?_)
    by_contra hne
    have h1 := hB (show G h' ≠ ⊥ from fun e => hne (e ▸ le_rfl))
    have h2 := hA hh
    have h3 := Nat.le_ceil (B - A)
    have h4 := Set.mem_Ici.1 hh'
    push_cast at h4
    linarith
  refine ⟨N, ?_⟩
  have h := hpow N
  simp only [hS] at h
  rw [hN, tensorMaps, Submodule.map₂_bot_right] at h
  exact h

end GarsideBaxter.Transfer
