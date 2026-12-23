/-
Dual modules of type one modules over the quantum affine algebra.
-/
import Canon.Lemmas.GarsideBaxter.Loop.AffineSerreFinite
import Canon.Lemmas.GarsideBaxter.Loop.BorelPair
import Canon.Lemmas.GarsideBaxter.Transfer.DualRestrict

/-!
# The action through the antipode

Without an antipode on the Drinfeld generators the dual of a type one module `W` is built as the
tensor product is: the module and finitely many others are put side by side with the dual, where
the finite quantum group acts through its antipode, and the two top vectors extend there to an
action of the whole algebra.  Read on `W` this is an algebra map `S` from the quantum loop algebra
to the opposite of the endomorphisms, with `S(k) = k⁻¹`, `S(e) = -k⁻¹ e` and `S(f) = -f k`.

## Main statements

* `GarsideBaxter.Transfer.exists_antipodeAction`.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine

namespace GarsideBaxter.Transfer

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- `S` has on `W` the values of the antipode on the Drinfeld–Jimbo generators `k_i^{±1}`, `e_o`
of all nodes and `f_i`. -/
structure IsAntipodeAction {W : TypeOneModule C q}
    (S : QuantumLoop C q →ₐ[ℂ] (End ℂ W)ᵐᵒᵖ) : Prop where
  k_eq : ∀ (s : ℤˣ) (i : I), S (toLoop C q (k C q s i)) =
    MulOpposite.op (W.loopEnd (toLoop C q (k C q (-s) i)))
  e_eq : ∀ (p : {p : List I × I // IsHighestRootPath C p.1 p.2}) (o : Option I),
    S (Borel.nodeLetter (q := q) p o : QuantumLoop C q) = MulOpposite.op
      (-(W.loopEnd (nodeK C q (-1) o : QuantumLoop C q) *
        W.loopEnd (Borel.nodeLetter (q := q) p o : QuantumLoop C q)))
  f_eq : ∀ i : I, S (toLoop C q (x C q (-1) i 0)) = MulOpposite.op
    (-(W.loopEnd (toLoop C q (x C q (-1) i 0)) * W.loopEnd (toLoop C q (k C q 1 i))))

/-- **The antipode acts on type one modules.** -/
theorem exists_antipodeAction (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) (W : TypeOneModule C q) :
    ∃ S : QuantumLoop C q →ₐ[ℂ] (End ℂ W)ᵐᵒᵖ, IsAntipodeAction S := by
  have hq' : ∀ i, ¬ IsOfFinOrder (qPow C q i) := fun i h => hq (h.of_pow (C.d_pos i).ne')
  have hqn : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1 := fun n hn h =>
    hq (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, h⟩)
  set πW : QuantumAffine C q →ₐ[ℂ] End ℂ W := Algebra.lsmul ℂ ℂ W
  obtain ⟨n, M, hM⟩ := exists_typeOne_family hC hqn (dualRestrict πW)
    (isTypeOne_dualRestrict hq W)
  set πM := AlgHom.pi fun a => (Algebra.lsmul ℂ ℂ (M a) : QuantumAffine C q →ₐ[ℂ] _)
  let π : QuantumAffine C q →ₐ[ℂ] End ℂ W × (∀ a, End ℂ (M a)) := πW.prod πM
  have hcW : πW (cHalf C q 1) = 1 := LinearMap.ext W.typeOne.1
  have hπ : π (cHalf C q 1) = 1 :=
    Prod.ext hcW (funext fun a => LinearMap.ext (M a).typeOne.1)
  let σ : Uq ℂ q (RootDatum.rootLattice C) →ₐ[ℂ]
      (End ℂ W × (∀ a, End ℂ (M a))) × End ℂ (Dual ℂ W) :=
    (π.comp (ofFinite C q)).prod (dualRestrict πW)
  let p := AlgHom.fst ℂ (End ℂ W × (∀ a, End ℂ (M a))) (End ℂ (Dual ℂ W))
  let snd' := AlgHom.snd ℂ (End ℂ W × (∀ a, End ℂ (M a))) (End ℂ (Dual ℂ W))
  have hσ : p.comp σ = π.comp (ofFinite C q) := rfl
  obtain ⟨kk, hk⟩ := exists_units_map_K σ
  have hofK : ∀ i, ofFinite C q (Uq.K ℂ q _ ((RootDatum.rootLattice C).root i)) = k C q 1 i :=
    fun i => by
      rw [ofFinite_K_eq, LatticeDatum.rootLattice_root, kMonomial_single, zpow_one]
      rfl
  have hkp : ∀ i, Units.map (p : _ →* _) (kk i) = kImage π i := fun i => Units.ext <| by
    rw [kImage_val, ← hofK i, ← AlgHom.comp_apply, ← hσ, AlgHom.comp_apply, hk]
    rfl
  let kD : I → (End ℂ (Dual ℂ W))ˣ := fun i => Units.map (snd' : _ →* _) (kk i)
  have hkD : ∀ i, dualRestrict πW
      (Uq.K ℂ q _ ((RootDatum.rootLattice C).root i)) = kD i := fun i => congrArg snd' (hk i)
  have hker : ∀ u, p (σ u) = 0 → σ u = 0 := fun u h => Prod.ext h <| hM u fun a m =>
    LinearMap.congr_fun (congrFun (congrArg (fun z => z.2) h) a) m
  obtain ⟨l, j, lam, -, hpath, hcom⟩ := exists_path_commutator.{0} (q := q) hC hind hq'
  set θ := pathSum l j
  set e := eZero C q l j
  set f := fZero C q l j
  set K := kTheta C q l j 1
  set K' := kTheta C q l j (-1)
  have hKK' : K * K' = 1 := by
    simp only [K, K', kTheta_one, kTheta_neg_one, kWeight_mul_neg]
  obtain ⟨hpZ, hZA, hZA'⟩ := top_lowering hπ hC hind hq' hpath
  obtain ⟨hpB, hBA, hBA'⟩ := top_raising hπ hC hind hq' hpath
  obtain ⟨hZD, hZD'⟩ := dual_top_lowering hkD hcW hC hind hq' hpath
  obtain ⟨hBD, hBD'⟩ := dual_top_raising hkD hcW hC hind hq' hpath
  let Z := (π (e * K), transposeHom W (MulOpposite.op (-πW e)))
  let B := (π (K' * f), transposeHom W (MulOpposite.op (-πW f)))
  have hweight : ∀ {μ : I → ℤ} {y : _ × _}, y.1 ∈ adWeight C (qPow C q) (kImage π) μ →
      y.2 ∈ adWeight C (qPow C q) kD μ → y ∈ adWeight C (qPow C q) kk μ := fun h1 h2 =>
    mem_adWeight.2 fun i => by
      have h1' := mem_adWeight.1 h1 i
      rw [← hkp i] at h1'
      exact Prod.ext h1' (mem_adWeight.1 h2 i)
  have hZw : Z ∈ adWeight C (qPow C q) kk (-θ) := hweight hZA hZD
  have hBw : B ∈ adWeight C (qPow C q) kk θ := hweight hBA hBD
  have hlower : ∀ (y : (End ℂ W × (∀ a, End ℂ (M a))) × End ℂ (Dual ℂ W)) u z,
      p (adLower y u z) = adLower (p y) (Units.map (p : _ →* _) u) (p z) ∧
      snd' (adLower y u z) = adLower (snd' y) (Units.map (snd' : _ →* _) u) (snd' z) :=
    fun y u z => ⟨by simp [adLower_apply, ← map_inv], by simp [adLower_apply, ← map_inv]⟩
  have hZlow : ∀ i, adLower (σ (Uq.F ℂ q _ i)) (kk i) Z = 0 := fun i => by
    refine Prod.ext ((hlower _ _ _).1.trans ?_) ((hlower _ _ _).2.trans (hZD' i))
    rw [hkp, show p (σ (Uq.F ℂ q _ i)) = π (x C q (-1) i 0) from congrArg π (ofFinite_F_eq i)]
    exact hZA' i
  have hBlow : ∀ i, adLower (σ (Uq.E ℂ q _ i)) (kk i)⁻¹ B = 0 := fun i => by
    refine Prod.ext ((hlower _ _ _).1.trans ?_) ((hlower _ _ _).2.trans ?_)
    · rw [map_inv, hkp, show p (σ (Uq.E ℂ q _ i)) = π (x C q 1 i 0) from
        congrArg π (ofFinite_E_eq i)]
      exact hBA' i
    · rw [map_inv]
      exact hBD' i
  have hZB : ⁅Z, B⁆ ∈ σ.range := by
    refine ⟨lam • (Uq.K ℂ q _ (Finsupp.equivFunOnFinite.symm (-θ)) -
      Uq.K ℂ q _ (Finsupp.equivFunOnFinite.symm θ)), ?_⟩
    change σ (lam • _) = ⁅Z, B⁆
    rw [map_smul, map_sub, Ring.lie_def]
    refine Prod.ext ?_ ?_
    · refine Eq.trans ?_ (top_commutator hπ hC hind hq' hpath (hcom _ π hπ)).symm
      rw [kTheta_one, kTheta_neg_one, map_kWeight_eq (π := π) rfl, map_kWeight_eq (π := π) rfl]
      rfl
    · exact (dual_top_commutator (hcom _ πW hcW)).symm
  have hcancel : πW (e * K) = 0 → πW e = 0 := fun h => by
    rw [← mul_one e, ← hKK', ← mul_assoc, map_mul, h, zero_mul]
  have hcancel' : πW (K' * f) = 0 → πW f = 0 := fun h => by
    rw [← one_mul f, ← hKK', mul_assoc, map_mul, h, mul_zero]
  have hinjZ := adjointHom_eq_zero_of_map_eq_zero hC hqn p hk hZw hZlow fun h => by
    refine Prod.ext h ?_
    change transposeHom W (MulOpposite.op (-πW e)) = 0
    rw [hcancel (congrArg (fun z => z.1) h), neg_zero, MulOpposite.op_zero, map_zero]
  have hinjB := adjointHom_eq_zero_of_map_eq_zero hC hqn p
    (σ := σ.comp (Uq.chevalleyHom ℂ q _)) (k := fun i => (kk i)⁻¹)
    (fun i => by rw [AlgHom.comp_apply, Uq.chevalleyHom_K, map_K_neg_root hk])
    (Z := B) (μ := -θ) (mem_adWeight_inv (by rwa [neg_neg]))
    (fun i => by simpa using hBlow i) fun h => by
      refine Prod.ext h ?_
      change transposeHom W (MulOpposite.op (-πW f)) = 0
      rw [hcancel' (congrArg (fun z => z.1) h), neg_zero, MulOpposite.op_zero, map_zero]
  obtain ⟨x', H, hseed, hE, hF, hZfold, hBfold⟩ := exists_loopSeed (Z := Z) (B := B) hC hind hq' hπ
    hσ hk hker hpath hZw hBw hZlow hBlow hpZ hpB hZB hinjZ hinjB
  obtain ⟨y, hy, hyx⟩ := hseed.exists_loopShifts hC hq'
  obtain ⟨φ₀, hφ⟩ := hy.exists_loopRelations hC hq'
  obtain ⟨R, hRc, hRk, hRx⟩ := hφ.exists_algHom hq'
  have hR0 : ∀ s i r, |r| ≤ 1 → R (x C q s i r) = x' s i r := fun s i r hr =>
    (hRx s i r).trans (hyx s i r hr)
  have hkR : ∀ i, kImage R i = kk i := fun i => Units.ext (hRk i)
  have hRσ : R.comp (ofFinite C q) = σ := by
    refine Uq.hom_ext_rootLattice (fun i => ?_) (fun i => ?_) fun i => ?_
    · rw [AlgHom.comp_apply, ofFinite_E_eq, hR0 1 i 0 (by simp), hE]
    · rw [AlgHom.comp_apply, ofFinite_F_eq, hR0 (-1) i 0 (by simp), hF]
    · rw [← LatticeDatum.rootLattice_root C i, AlgHom.comp_apply, hofK, hRk, hk]
  set ρ : QuantumAffine C q →ₐ[ℂ] End ℂ (Dual ℂ W) := snd'.comp R
  have hρk : ∀ (s : ℤˣ) i, ρ (k C q s i) = transposeHom W (MulOpposite.op (πW (k C q (-s) i))) := by
    intro s i
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact (congrArg snd' (hRk i)).trans (dual_k_val hkD i)
    · refine (congrArg (fun u : _ˣ => snd' u.val)
        (by rw [hkR] : (kImage R i)⁻¹ = (kk i)⁻¹)).trans ?_
      exact (show snd' ((kk i)⁻¹).val = ((kD i)⁻¹).val from rfl).trans
        ((dual_k_inv_val hkD i).trans (by rw [neg_neg]))
  have hρe : ∀ i, ρ (x C q 1 i 0) =
      transposeHom W (MulOpposite.op (-(πW (k C q (-1) i) * πW (x C q 1 i 0)))) := fun i =>
    (congrArg snd' ((hR0 1 i 0 (by simp)).trans (hE i))).trans (dualRestrict_E i)
  have hρf : ∀ i, ρ (x C q (-1) i 0) =
      transposeHom W (MulOpposite.op (-(πW (x C q (-1) i 0) * πW (k C q 1 i)))) := fun i =>
    (congrArg snd' ((hR0 (-1) i 0 (by simp)).trans (hF i))).trans (dualRestrict_F i)
  have hρe₀ : ρ e = transposeHom W (MulOpposite.op (-(πW K * πW e))) := by
    have hK' : ρ K' = transposeHom W (MulOpposite.op (πW K)) := by
      simp only [ρ, K', K, kTheta_one, kTheta_neg_one, AlgHom.comp_apply, map_kWeight_eq hRσ]
      change dualRestrict πW _ = _
      rw [dualRestrict_K]
      simp only [kWeight]
      congr 5
      ext; simp
    have hZ : R (e * K) = Z := by
      refine (top_lowering hRc hC hind hq' hpath).1.trans (Eq.trans ?_ hZfold)
      simp only [hkR, hR0 _ _ 0 (by simp : |(0 : ℤ)| ≤ 1), hR0 _ _ 1 (by simp : |(1 : ℤ)| ≤ 1)]
    rw [show e = e * K * K' by rw [mul_assoc, hKK', mul_one], map_mul,
      show ρ (e * K) = transposeHom W (MulOpposite.op (-πW e)) from congrArg snd' hZ, hK',
      ← map_mul, ← MulOpposite.op_mul, mul_neg, mul_assoc, hKK', mul_one]
  have hbij : Function.Bijective (transposeHom (W : Type)) := by
    have hinj : Function.Injective (transposeHom (W : Type)) :=
      (injective_iff_map_eq_zero _).2 fun a ha => MulOpposite.unop_injective <|
        LinearMap.ext fun w => (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun η =>
          LinearMap.congr_fun (LinearMap.congr_fun ha η) w
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (transposeHom (W : Type)).toLinearMap) (by
        rw [← (MulOpposite.opLinearEquiv ℂ).finrank_eq]
        simp [Module.finrank_linearMap])).1 hinj⟩
  set T := AlgEquiv.ofBijective (transposeHom (W : Type)) hbij
  set S₀ : QuantumAffine C q →ₐ[ℂ] (End ℂ W)ᵐᵒᵖ := T.symm.toAlgHom.comp ρ
  have hS₀ : ∀ u a, ρ u = transposeHom W a → S₀ u = a := fun u a h =>
    (congrArg T.symm h).trans (T.symm_apply_apply a)
  let S : QuantumLoop C q →ₐ[ℂ] (End ℂ W)ᵐᵒᵖ := RingQuot.liftAlgHom ℂ ⟨S₀, by
    rintro _ _ ⟨rfl, rfl⟩
    rw [map_one]
    exact hS₀ _ 1 ((congrArg snd' hRc).trans (map_one _).symm)⟩
  have hS : ∀ u, S (toLoop C q u) = S₀ u := fun u =>
    RingQuot.liftAlgHom_mkAlgHom_apply ℂ _ _ u
  have hW : ∀ u, W.loopEnd (toLoop C q u) = πW u := fun u =>
    RingQuot.liftAlgHom_mkAlgHom_apply ℂ _ _ u
  refine ⟨S, fun s i => ?_, fun p o => ?_, fun i => ?_⟩
  · rw [hS, hW]
    exact hS₀ _ _ (hρk s i)
  · cases o with
    | some i =>
      change S (toLoop C q (x C q 1 i 0)) = _
      rw [hS, show (nodeK C q (-1) (some i) : QuantumLoop C q) =
          toLoop C q (k C q (-1) i) from rfl,
        show (Borel.nodeLetter (q := q) p (some i) : QuantumLoop C q) =
          toLoop C q (x C q 1 i 0) from rfl, hW, hW]
      exact hS₀ _ _ (hρe i)
    | none =>
      obtain ⟨⟨l', j'⟩, hp⟩ := p
      obtain ⟨c, hc⟩ := Borel.pathsProportional hC hind hq l j l' j' hpath hp
      have hk0 : (nodeK C q (-1) none : QuantumLoop C q) = toLoop C q K := by
        change (QuantumAffine.Borel.kZero C q (-1) : QuantumLoop C q) = _
        simp only [QuantumAffine.Borel.kZero, K, kTheta]
        congr 3
        ext a
        simp [hpath.2]
      change S (toLoop C q (eZero C q l' j')) = MulOpposite.op
        (-(W.loopEnd (nodeK C q (-1) none : QuantumLoop C q) *
          W.loopEnd (toLoop C q (eZero C q l' j'))))
      rw [hc, hk0, map_smul, map_smul, hS, hW, hW, hS₀ e _ hρe₀, mul_smul_comm, ← smul_neg,
        MulOpposite.op_smul]
  · rw [hS, hW, hW]
    exact hS₀ _ _ (hρf i)

end GarsideBaxter.Transfer
