import Canon.Lemmas.GarsideBaxter.Baxter.RestrictCharacter
import Canon.Lemmas.GarsideBaxter.Borel.DrinfeldModes
import Canon.Lemmas.QuantumAffine.HighestVectorMonomial
import Canon.Lemmas.QuantumAffine.LoopExistence.Basic

/-!
# Restrictions of simple modules to the Borel algebra are simple

The bracket with `h_{i,1}` shifts the modes of a current by one.  On a finite-dimensional module
the modes of a current span a finite-dimensional space of operators, on which the shift is
bijective; hence the Borel algebra, which contains the positive modes, gives all of them.  So the
restriction of a simple type 1 module is simple, of highest ℓ-weight the series of its highest
monomial.

## Main statements

* `GarsideBaxter.Prefundamental.loopEnd_x_mem`.
* `GarsideBaxter.Prefundamental.isSimpleModule_restrict`.
* `GarsideBaxter.Prefundamental.isSimpleOfLWeight_restrict`.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open scoped ModuleCat

namespace GarsideBaxter.Prefundamental

/-- Shifts in finite dimension: if `f` takes each term of a sequence to a nonzero multiple of the
next and a stable subspace contains the terms of positive index, it contains all of them. -/
theorem mem_of_shift {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    {f : End ℂ M} {a : ℤ → M} {c : ℂ} (hc : c ≠ 0) (h : ∀ n, f (a n) = c • a (n + 1))
    {T : Submodule ℂ M} (hT : T ≤ T.comap f) (ha : ∀ n, 1 ≤ n → a n ∈ T) (n : ℤ) : a n ∈ T := by
  set S := Submodule.span ℂ (Set.range a)
  have hS : ∀ z ∈ S, f z ∈ S := fun z hz => by
    induction hz using Submodule.span_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add z w _ _ hz hw => rw [map_add]; exact add_mem hz hw
    | smul d z _ hz => rw [map_smul]; exact S.smul_mem d hz
    | mem z hz =>
      obtain ⟨p, rfl⟩ := hz
      rw [h]
      exact S.smul_mem c (Submodule.subset_span ⟨p + 1, rfl⟩)
  have hinj : Function.Injective (f.restrict hS) := by
    rw [LinearMap.injective_iff_surjective]
    rintro ⟨z, hz⟩
    obtain ⟨w, hw, rfl⟩ : ∃ w ∈ S, f w = z := by
      induction hz using Submodule.span_induction with
      | zero => exact ⟨0, zero_mem _, map_zero f⟩
      | add z z' _ _ hz hz' =>
        obtain ⟨w, hw, rfl⟩ := hz
        obtain ⟨w', hw', rfl⟩ := hz'
        exact ⟨w + w', add_mem hw hw', map_add f w w'⟩
      | smul d z _ hz =>
        obtain ⟨w, hw, rfl⟩ := hz
        exact ⟨d • w, S.smul_mem d hw, map_smul f d w⟩
      | mem z hz =>
        obtain ⟨p, rfl⟩ := hz
        exact ⟨c⁻¹ • a (p - 1), S.smul_mem _ (Submodule.subset_span ⟨p - 1, rfl⟩), by
          rw [map_smul, h, smul_smul, inv_mul_cancel₀ hc, one_smul, sub_add_cancel]⟩
    exact ⟨⟨w, hw⟩, rfl⟩
  set U := T ⊓ S
  have hU : ∀ z ∈ U, f z ∈ U := fun z hz => ⟨hT hz.1, hS z hz.2⟩
  have hsurj : Function.Surjective (f.restrict hU) := LinearMap.injective_iff_surjective.mp
    fun x y he => Subtype.ext <| congrArg (fun z : S => (z : M))
      (hinj (a₁ := ⟨x, x.2.2⟩) (a₂ := ⟨y, y.2.2⟩)
        (Subtype.ext (congrArg (fun z : U => (z : M)) he)))
  suffices H : ∀ p : ℕ, a (1 - p) ∈ T by
    rcases le_or_gt 1 n with hn | hn
    · exact ha n hn
    · simpa [Int.toNat_of_nonneg (show 0 ≤ 1 - n by omega)] using H (1 - n).toNat
  intro p
  induction p with
  | zero => exact ha _ (by simp)
  | succ p ih =>
    push_cast
    obtain ⟨⟨t, ht⟩, he⟩ := hsurj ⟨a (1 - p), ih, Submodule.subset_span ⟨_, rfl⟩⟩
    have he' : (⟨a (1 - (p + 1)), Submodule.subset_span ⟨_, rfl⟩⟩ : S) = c • ⟨t, ht.2⟩ := by
      refine hinj (Subtype.ext ?_)
      change f (a (1 - (p + 1))) = f (c • t)
      rw [map_smul, h, show (1 : ℤ) - (p + 1) + 1 = 1 - p by ring]
      exact congrArg (c • ·) (congrArg (fun z : U => (z : M)) he).symm
    rw [show a (1 - (p + 1)) = c • t from congrArg Subtype.val he']
    exact T.smul_mem c ht.1

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
  (V : TypeOneModule C q)
include hC hind hq

/-- **The operators of the Borel algebra contain every mode of every current.** -/
theorem loopEnd_x_mem (s : ℤˣ) (i : I) (n : ℤ) :
    Algebra.lsmul ℂ ℂ V (x C q s i n) ∈ (borel C q).map V.loopEnd := by
  set π : QuantumAffine C q →ₐ[ℂ] End ℂ V := Algebra.lsmul ℂ ℂ V
  set R := (borel C q).map V.loopEnd
  have hR : ∀ u, toLoop C q u ∈ borel C q → π u ∈ R := fun u hu =>
    ⟨_, hu, LinearMap.ext fun v => Baxter.loopEnd_toLoop_apply V u v⟩
  set H := π (h C q i ⟨1, one_ne_zero⟩)
  have hc : ((s : ℤ) : ℂ) * qInt (qPow C q i) (C.cartan i i) ≠ 0 := by
    rw [C.cartan_diag]
    exact mul_ne_zero (Int.cast_ne_zero.2 s.ne_zero)
      (qInt_ne_zero (Borel.not_isOfFinOrder_qPow hq i) two_ne_zero)
  refine mem_of_shift (f := LinearMap.mulLeft ℂ H - LinearMap.mulRight ℂ H)
    (a := fun n => π (x C q s i n)) hc (fun n => ?_) (T := Subalgebra.toSubmodule R)
    (fun z hz => ?_) (fun n hn => hR _ ?_) n
  · simp [H, map_h_commutator_x (π := π) (LinearMap.ext V.typeOne.1), add_comm 1 n]
  · have := hR _ (Borel.h_one_mem_borel hC hind hq i)
    exact sub_mem (mul_mem this hz) (mul_mem hz this)
  · rcases Int.units_eq_one_or s with rfl | rfl
    · exact Borel.xPlus_mem_borel hC hind hq i (by omega)
    · exact Borel.xMinus_mem_borel hC hind hq i hn

/-- The operators of the Borel algebra contain every Cartan mode. -/
theorem loopEnd_phiMode_mem (s : ℤˣ) (i : I) (n : ℕ) :
    phiMode C q V s i n ∈ (borel C q).map V.loopEnd := by
  set π : QuantumAffine C q →ₐ[ℂ] End ℂ V := Algebra.lsmul ℂ ℂ V
  have hR : ∀ u, toLoop C q u ∈ borel C q → π u ∈ (borel C q).map V.loopEnd := fun u hu =>
    ⟨_, hu, LinearMap.ext fun v => Baxter.loopEnd_toLoop_apply V u v⟩
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact hR _ (Borel.phi_mem_borel hC hind hq i _)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine hR _ ?_
    rw [Nat.cast_zero, mul_zero, phi_zero]
    exact (QuantumAffine.Borel.k C q (-1) i).2
  have hδ : (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0 := by
    rw [Units.val_inv_eq_inv_val]
    exact sub_inv_ne_zero_of_not_isOfFinOrder (Borel.not_isOfFinOrder_qPow hq i)
  have hx := fun (t : ℤˣ) (l : ℤ) => loopEnd_x_mem hC hind hq V t i l
  have e := Subalgebra.smul_mem _
    (sub_mem (mul_mem (hx 1 (-n)) (hx (-1) 0)) (mul_mem (hx (-1) 0) (hx 1 (-n))))
    (-((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)))
  rw [map_x_commutator (π := π) (LinearMap.ext V.typeOne.1), add_zero,
    phi_eq_zero i (s := 1) (n := -(n : ℤ)) (by simpa using hn), map_zero, zero_sub, smul_smul,
    neg_mul, mul_inv_cancel₀ hδ, neg_smul, one_smul, neg_neg] at e
  simpa [phiMode, π] using e

/-- **The restriction of a simple type 1 module to the Borel algebra is simple.** -/
theorem isSimpleModule_restrict [IsSimpleModule (QuantumAffine C q) V] :
    IsSimpleModule (borel C q) (QuantumAffine.Borel.restrict C q V) := by
  have : Nontrivial V := IsSimpleModule.nontrivial (QuantumAffine C q) V
  have : Nontrivial (QuantumAffine.Borel.restrict C q V) :=
    (Baxter.toRestrict V).symm.toEquiv.nontrivial
  refine { eq_bot_or_eq_top := fun N => ?_ }
  set W : Submodule ℂ V :=
    (N.restrictScalars ℂ).comap (Baxter.toRestrict V : V →ₗ[ℂ] QuantumAffine.Borel.restrict C q V)
  have hW : ∀ z ∈ (borel C q).map V.loopEnd, W ≤ W.comap z := by
    rintro _ ⟨b, hb, rfl⟩ v hv
    have h := N.smul_mem (⟨b, hb⟩ : borel C q) hv
    exact h
  rcases isSimple_loopAction V.typeOne.1 (qPow_sub_inv_ne_zero hq) W
      (fun i n => hW _ (loopEnd_x_mem hC hind hq V 1 i n))
      (fun i n => hW _ (loopEnd_x_mem hC hind hq V (-1) i n))
      (fun y => hW _ (by rcases y with y | y <;> exact loopEnd_phiMode_mem hC hind hq V _ y.1 y.2))
    with h | h
  · refine Or.inl (eq_bot_iff.2 fun w hw => ?_)
    obtain ⟨v, rfl⟩ := (Baxter.toRestrict V).surjective w
    have hv : v ∈ W := hw
    rw [h, Submodule.mem_bot] at hv
    rw [Submodule.mem_bot, hv, map_zero]
  · refine Or.inr (eq_top_iff.2 fun w _ => ?_)
    obtain ⟨v, rfl⟩ := (Baxter.toRestrict V).surjective w
    exact (h.symm ▸ Submodule.mem_top : v ∈ W)

/-- **The restriction of a simple type 1 module is `L(Ψ)`**, `Ψ` the series of the monomial of a
highest vector. -/
theorem isSimpleOfLWeight_restrict [IsSimpleModule (QuantumAffine C q) V] {m : I × ℂˣ →₀ ℤ}
    {v : V} (hv0 : v ≠ 0)
    (hv : ∀ y, (loopAction C q V V.typeOne.1 (qPow_sub_inv_ne_zero hq)).cartan y v =
      _root_.QuantumAffine.monomialEigen C.d q m y • v)
    (hvp : ∀ i n, x C q 1 i n • v = 0) :
    QuantumAffine.Borel.IsSimpleOfLWeight C q (QuantumAffine.Borel.restrict C q V)
      (Baxter.monomialLWeight C q m) := by
  have := isSimpleModule_restrict hC hind hq V
  refine ⟨this, Borel.isHighestLWeight_of_generator (v := Baxter.toRestrict V v)
    (fun h => hv0 ((LinearEquiv.map_eq_zero_iff _).1 h))
    (IsSimpleModule.span_singleton_eq_top _ fun h => hv0 ((LinearEquiv.map_eq_zero_iff _).1 h))
    (fun i => ?_) fun i n => ⟨Borel.phi_mem_borel hC hind hq i n, ?_⟩⟩
  · exact (Baxter.smul_toRestrict V (x C q 1 i 0) (QuantumAffine.Borel.e C q i).2 v).trans
      (by rw [hvp, map_zero])
  · rw [Baxter.smul_toRestrict, Baxter.coeff_monomialLWeight, ← map_smul, ← hv (.inl (i, n))]
    simp [loopAction, phiMode]

end GarsideBaxter.Prefundamental
