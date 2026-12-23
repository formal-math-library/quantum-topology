/-
The letters of the affine nodes on type one modules.
-/
import Canon.Lemmas.GarsideBaxter.Baxter.Restrict
import Canon.Lemmas.GarsideBaxter.Loop.BorelPair
import Canon.Lemmas.GarsideBaxter.Loop.WordCoproduct
import Canon.Lemmas.GarsideBaxter.Prefundamental.SymmetryScaling
import Canon.Lemmas.QuantumAffine.LoopExistence.SeedExists
import Canon.Lemmas.QuantumAffine.LoopExistence.TensorExists
import Canon.Lemmas.QuantumAffine.WeightSpaceIndep

/-!
# The affine letters on type one modules

The letters of the affine nodes shift the weight spaces of a type one module by the roots of the
nodes and the torus is diagonal on them; the letters act on twisted tensor products as
`e_a ⊗ k_a + b ^ [a = 0] • (1 ⊗ e_a)`, no letter vanishes on all modules, and every dominant weight
occurs.

## Main statements

* `GarsideBaxter.Loop.letterEnd_mem_weightSpace`, `torus_smul`.
* `GarsideBaxter.Loop.exists_tensor_twist`.
* `GarsideBaxter.Loop.exists_letterEnd_ne_zero`, `exists_highest_of_dominant`.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine
open _root_.QuantumAffine (adWeight mem_adWeight endTensor adRaise adLower)

namespace GarsideBaxter.Loop

open Borel (borelEnd)

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  (p : {p : List I × I // IsHighestRootPath C p.1 p.2})

/-- The letter of an affine node on a type one module. -/
noncomputable def letterEnd (V : TypeOneModule C q) (a : Option I) : End ℂ V :=
  borelEnd V (GarsideBaxter.Borel.nodeLetter p a)

/-- The group-like element of an affine node on a type one module. -/
noncomputable def nodeKEnd (V : TypeOneModule C q) (a : Option I) : End ℂ V :=
  borelEnd V (Transfer.torus C q (affineRoot C a))

variable {p}

omit [DecidableEq I] in
/-- A monomial in the `k_i` on a weight vector of a type one module. -/
theorem kWeight_smul {V : TypeOneModule C q} {y : I → ℤ} {v : V}
    (hv : v ∈ weightSpace C q V y) (μ : I → ℤ) :
    (kWeight C q μ : QuantumAffine C q) • v = ((q ^ C.form μ y : ℂˣ) : ℂ) • v := by
  classical
  rw [show C.form μ y = C.weight y (Finsupp.equivFunOnFinite.symm μ) by
    simp [CartanDatum.weight, CartanDatum.form, Finsupp.sum_fintype]]
  have h : ofFinite C q (Uq.K ℂ q (RootDatum.rootLattice C) (Finsupp.equivFunOnFinite.symm μ)) •
      v = _ := (mem_weightSpace_restrict_iff y v).2 hv (Finsupp.equivFunOnFinite.symm μ)
  rwa [show ofFinite C q (Uq.K ℂ q (RootDatum.rootLattice C) (Finsupp.equivFunOnFinite.symm μ)) =
    _ from Uq.lift_K ..] at h

/-- The torus of the Borel algebra on a weight vector. -/
theorem torus_smul {V : TypeOneModule C q} {y : I → ℤ} {v : V}
    (hv : v ∈ weightSpace C q V y) (μ : I → ℤ) :
    borelEnd V (Transfer.torus C q μ) v = ((q ^ C.form μ y : ℂˣ) : ℂ) • v :=
  (Baxter.loopEnd_toLoop_apply V _ v).trans (kWeight_smul hv μ)

/-- The group-like element of a node on a weight vector. -/
theorem nodeKEnd_apply {V : TypeOneModule C q} (a : Option I) (y : I → ℤ) (v : V)
    (hv : v ∈ weightSpace C q V y) :
    nodeKEnd V a v = ((q ^ C.form (affineRoot C a) y : ℂˣ) : ℂ) • v :=
  torus_smul hv _

/-- The letters shift the weights by the roots of the nodes. -/
theorem letterEnd_mem_weightSpace {V : TypeOneModule C q} (a : Option I) (y : I → ℤ) (v : V)
    (hv : v ∈ weightSpace C q V y) :
    letterEnd p V a v ∈ weightSpace C q V (y + C.toWeight (affineRoot C a)) := fun i => by
  have h := congrArg (fun z => V.loopEnd z v)
    (mem_adWeight.1 (GarsideBaxter.Borel.nodeLetter_mem_adWeight (q := q) p a) i)
  simp only [map_mul, map_smul, End.mul_apply, LinearMap.smul_apply] at h
  have hk : ∀ z, V.loopEnd (GarsideBaxter.Borel.loopK C q i : QuantumLoop C q) z =
      QuantumAffine.k C q 1 i • z := fun z => Baxter.loopEnd_toLoop_apply V _ z
  rw [hk, hk, hv i, map_smul, smul_smul, ← Units.val_mul, ← zpow_add, add_comm] at h
  exact h

omit [Fintype I] [DecidableEq I] in
/-- The weight spaces of a type one module are independent. -/
theorem iSupIndep_typeOne (hq : ¬ IsOfFinOrder q) (V : TypeOneModule C q) :
    iSupIndep (weightSpace C q V) :=
  iSupIndep_weightSpace fun i h => hq (h.of_pow (C.d_pos i).ne')

/-- An intertwiner of letters intertwines the evaluations of words. -/
theorem comp_eval_of_intertwines {J X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y]
    [Module ℂ Y] {A : J → End ℂ X} {B : J → End ℂ Y} {g : X →ₗ[ℂ] Y}
    (h : ∀ a, g ∘ₗ A a = B a ∘ₗ g) (x : List J →₀ ℂ) :
    g ∘ₗ Words.eval A x = Words.eval B x ∘ₗ g := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
  | single w c =>
    simp only [Words.eval_single, LinearMap.comp_smul, LinearMap.smul_comp]
    congr 1
    induction w with
    | nil => rfl
    | cons a w ih =>
      simp only [List.map_cons, List.prod_cons, End.mul_eq_comp]
      rw [← LinearMap.comp_assoc, h a, LinearMap.comp_assoc, ih, LinearMap.comp_assoc]

/-- A type one module with `e_0` scaled by `b` and the other letters and the weights unchanged. -/
theorem exists_twist (W : TypeOneModule C q) (b : ℂˣ) :
    ∃ (Wb : TypeOneModule C q) (ψ : W ≃ₗ[ℂ] Wb),
      (∀ s i w, ψ (k C q s i • w) = k C q s i • ψ w) ∧
      (∀ i w, ψ (x C q 1 i 0 • w) = x C q 1 i 0 • ψ w) ∧
      ∀ l j w, eZero C q l j • ψ w = (b : ℂ) • ψ (eZero C q l j • w) := by
  let ρ : QuantumAffine C q →ₐ[ℂ] End ℂ W :=
    W.loopEnd.comp ((GarsideBaxter.Borel.scaleLoop C q b).comp (toLoop C q))
  let : Module (QuantumAffine C q) (RepModule ρ) := inferInstance
  have hρ : ∀ u w, u • RepModule.of ρ w = RepModule.of ρ (ρ u w) := fun _ _ => rfl
  have hk : ∀ s i w, ρ (k C q s i) w = k C q s i • w := fun s i w => by
    change W.loopEnd (GarsideBaxter.Borel.scaleLoop C q b (toLoop C q (k C q s i))) w = _
    rw [GarsideBaxter.Borel.scaleLoop_k, Baxter.loopEnd_toLoop_apply]
  have hfin : Module.Finite ℂ (RepModule ρ) := inferInstanceAs (Module.Finite ℂ W)
  have htype : IsTypeOne C q (RepModule ρ) := by
    refine ⟨fun t => ?_, Submodule.eq_top_iff'.2 fun t => ?_⟩
    · obtain ⟨w, rfl⟩ := (RepModule.of ρ).surjective t
      rw [hρ]
      change RepModule.of ρ (W.loopEnd (GarsideBaxter.Borel.scaleLoop C q b (toLoop C q _)) w) = _
      rw [GarsideBaxter.Borel.toLoop_cHalf, map_one, map_one]
      rfl
    · obtain ⟨w, rfl⟩ := (RepModule.of ρ).surjective t
      have hw : w ∈ ⨆ y, weightSpace C q W y := W.typeOne.2 ▸ Submodule.mem_top
      induction hw using Submodule.iSup_induction' with
      | mem y w hw =>
        exact Submodule.mem_iSup_of_mem y fun i => by rw [hρ, hk, hw i, map_smul]
      | zero => rw [map_zero]; exact zero_mem _
      | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
  refine ⟨⟨RepModule ρ, htype⟩, RepModule.of ρ, fun s i w => ?_, fun i w => ?_, fun l j w => ?_⟩
  · exact (congrArg (RepModule.of ρ) (hk s i w)).symm.trans (hρ _ w).symm
  · refine Eq.trans ?_ (hρ _ w).symm
    change _ = RepModule.of ρ (W.loopEnd (GarsideBaxter.Borel.scaleLoop C q b (toLoop C q _)) w)
    rw [GarsideBaxter.Borel.scaleLoop_x, zpow_zero, Units.val_one, one_smul,
      Baxter.loopEnd_toLoop_apply]
  · refine (hρ _ w).trans ?_
    change RepModule.of ρ (W.loopEnd (GarsideBaxter.Borel.scaleLoop C q b (toLoop C q _)) w) = _
    rw [GarsideBaxter.Borel.scaleLoop_toLoop, GarsideBaxter.Borel.scaleAffine_eZero, map_smul,
      map_smul, LinearMap.smul_apply, Baxter.loopEnd_toLoop_apply, map_smul]

variable (p) in
/-- **The letters on a twisted tensor product**: some type one module is `V ⊗ W` as a space, with
the letters `e_a ⊗ k_a + b ^ [a = 0] • (1 ⊗ e_a)` and the sums of the weights. -/
theorem exists_tensor_twist (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) (hpath : GarsideBaxter.Borel.PathsProportional C q)
    (V W : TypeOneModule C q) (b : ℂˣ) :
    ∃ (T : TypeOneModule C q) (φ : V ⊗[ℂ] W ≃ₗ[ℂ] T),
      (∀ a, φ.toLinearMap ∘ₗ
          tensorLetter (letterEnd p V) (letterEnd p W) (nodeKEnd W) b a =
        letterEnd p T a ∘ₗ φ.toLinearMap) ∧
      ∀ (y z : I → ℤ) (v : V) (w : W), v ∈ weightSpace C q V y → w ∈ weightSpace C q W z →
        φ (v ⊗ₜ w) ∈ weightSpace C q T (y + z) := by
  obtain ⟨Wb, ψ, hψk, hψx, hψe⟩ := exists_twist W b
  obtain ⟨T, l, j, hl, φ, hφ⟩ := exists_isTensorProduct hC hind hq V Wb
  refine ⟨T, (LinearEquiv.lTensor V ψ).trans φ, fun a => TensorProduct.ext' fun v w => ?_, ?_⟩
  · obtain ⟨hx, -, -, he, -⟩ := hφ v (ψ w)
    cases a with
    | some i =>
      have hk' : ∀ u, nodeKEnd W (some i) u = k C q 1 i • u := fun u => by
        refine (Baxter.loopEnd_toLoop_apply W _ u).trans ?_
        rw [affineRoot, kWeight_single, zpow_one]
        rfl
      have hl' : ∀ (U : TypeOneModule C q) (u : U), letterEnd p U (some i) u = x C q 1 i 0 • u :=
        fun U u => Baxter.loopEnd_toLoop_apply U _ u
      simp only [LinearMap.comp_apply, tensorLetter, List.count_singleton, LinearMap.add_apply,
        LinearMap.smul_apply, _root_.QuantumAffine.endTensor_apply, TensorProduct.map_tmul,
        End.one_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.lTensor_tmul,
        map_add, map_smul, hk', hl', hx i, hψk, hψx]
      simp
    | none =>
      obtain ⟨c, hc⟩ := hpath l j p.1.1 p.1.2 hl p.2
      have hl' : ∀ (U : TypeOneModule C q) (u : U),
          letterEnd p U none u = c • eZero C q l j • u := fun U u => by
        change U.loopEnd (toLoop C q (eZero C q p.1.1 p.1.2)) u = _
        rw [hc, map_smul, LinearMap.smul_apply, Baxter.loopEnd_toLoop_apply]
      have hk' : ∀ u, nodeKEnd W none u = kTheta C q l j (-1) • u := fun u => by
        refine (Baxter.loopEnd_toLoop_apply W _ u).trans ?_
        rw [affineRoot, kTheta_neg_one, hl.2]
      have hs : ∀ (r : ℂ) (u : V) (u' : W), (r • u) ⊗ₜ[ℂ] u' = r • (u ⊗ₜ[ℂ] u') :=
        fun r u u' => (TensorProduct.smul_tmul' r u u').symm
      have hkψ : ∀ u, ψ (kTheta C q l j (-1) • u) = kTheta C q l j (-1) • ψ u := by
        intro u
        rw [kTheta_neg_one]
        have hu : u ∈ ⨆ y, weightSpace C q W y := W.typeOne.2 ▸ Submodule.mem_top
        induction hu using Submodule.iSup_induction' with
        | mem y u hu =>
          rw [kWeight_smul hu, map_smul, kWeight_smul (V := Wb) (y := y) fun i => by
            rw [← hψk, hu i, map_smul]]
        | zero => simp only [smul_zero, map_zero]
        | add u v _ _ hu hv => rw [smul_add, map_add, map_add, smul_add, hu, hv]
      simp only [LinearMap.comp_apply, tensorLetter, List.count_singleton_self,
        LinearMap.add_apply, LinearMap.smul_apply, _root_.QuantumAffine.endTensor_apply,
        TensorProduct.map_tmul, End.one_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
        LinearEquiv.lTensor_tmul, map_add, map_smul, hk', hl', he, hψe,
        TensorProduct.tmul_smul, hs, pow_one, smul_add, smul_smul, hkψ]
      rw [mul_comm (b : ℂ)]
  · intro y z v w hv hw i
    obtain ⟨-, -, hkk, -, -⟩ := hφ v (ψ w)
    simp only [LinearEquiv.trans_apply, LinearEquiv.lTensor_tmul]
    rw [hkk 1 i, ← hψk, hv i, hw i, map_smul, TensorProduct.smul_tmul_smul, ← Units.val_mul,
      ← zpow_add, map_smul, Pi.add_apply]

omit [DecidableEq I] in
/-- Every dominant weight is the weight of a vector of a type one module killed by the raising
currents, with the given points of its highest ℓ-weight. -/
theorem exists_highest_of_dominant (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) (n : I → ℕ) :
    ∃ (V : TypeOneModule C q) (v : V), v ≠ 0 ∧ v ∈ weightSpace C q V (fun i => (n i : ℤ)) ∧
      (∀ i r, x C q 1 i r • v = 0) ∧
      ∀ i, n i = 1 → ∃ c : ℂ, c ≠ 0 ∧ phi C q 1 i 1 • v = c • v := by
  have hqn : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1 := fun m hm h =>
    hq (isOfFinOrder_iff_pow_eq_one.2 ⟨m, Nat.pos_of_ne_zero hm, h⟩)
  obtain ⟨W, _, _, _, _, _, -, h1, v, hv⟩ := exists_simple_typeOne_of_points.{0} (C := C) hC hqn
    (N := n) (fun _ _ => 1) fun _ _ => one_ne_zero
  obtain ⟨hv0, -, hx, hP⟩ := hv
  refine ⟨⟨W, h1⟩, v, hv0, fun i => ?_, hx, fun i hi => ?_⟩
  · obtain ⟨hP0, Ψ, hΨ, h, -⟩ := hP i
    have h0 := hΨ 1 0
    rw [Nat.cast_zero, mul_zero, phi_zero] at h0
    rw [h0, PowerSeries.coeff_zero_eq_constantCoeff]
    congr 1
    have h' := congrArg PowerSeries.constantCoeff h
    rw [map_mul, Polynomial.constantCoeff_coe, Polynomial.constantCoeff_coe] at h'
    simp only [Polynomial.coeff_C_mul, Polynomial.comp_C_mul_X_coeff, pow_zero, mul_one, hP0] at h'
    rw [h', (LoweringWord.pointPolynomial_natDegree (qPow C q i) (x := fun _ : Fin (n i) => (1 : ℂ))
      fun _ => one_ne_zero).1, Fintype.card_fin, ← Units.val_pow_eq_pow_val, zpow_natCast]
  · obtain ⟨-, Ψ, hΨ, h, -⟩ := hP i
    refine ⟨PowerSeries.coeff 1 (Ψ 1), fun h0 => ?_, by simpa using hΨ 1 1⟩
    set w : ℂ := (qPow C q i : ℂ) with hw
    have hP1 : LoweringWord.pointPolynomial (qPow C q i) (fun _ : Fin (n i) => (1 : ℂ)) =
        1 - Polynomial.C (1 / w) * Polynomial.X := by
      simp [LoweringWord.pointPolynomial, hi, hw]
    have hdeg : (1 - Polynomial.C (1 / w) * Polynomial.X : Polynomial ℂ).natDegree = 1 := by
      rw [← hP1, (LoweringWord.pointPolynomial_natDegree (qPow C q i)
        (x := fun _ : Fin (n i) => (1 : ℂ)) fun _ => one_ne_zero).1, Fintype.card_fin, hi]
    simp only [hP1, hdeg, pow_one, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.X_comp] at h
    have e0 := congrArg (PowerSeries.coeff 0) h
    have e1 := congrArg (PowerSeries.coeff 1) h
    simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, 
      Units.val_inv_eq_inv_val, ← hw] at e0 e1
    rw [h0, e0] at e1
    have hne : w ≠ 0 := (qPow C q i).ne_zero
    field_simp at e1
    have h2 : w ^ 2 ≠ 1 := fun h2 => hq (IsOfFinOrder.of_pow (n := C.d i)
      (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, Units.ext (by simpa [hw, qPow] using h2)⟩)
      (C.d_pos i).ne')
    apply h2
    linear_combination -e1

variable (p) in
/-- Every letter is nonzero on some weight vector of some type one module. -/
theorem exists_letterEnd_ne_zero (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) (a : Option I) :
    ∃ (W : TypeOneModule C q) (y : I → ℤ) (w : W),
      w ∈ weightSpace C q W y ∧ letterEnd p W a w ≠ 0 := by
  obtain ⟨i, hai⟩ : ∃ i : I, a = none ∨ a = some i := by
    cases a with
    | none => exact ⟨hind.1.some, .inl rfl⟩
    | some i => exact ⟨i, .inr rfl⟩
  obtain ⟨W, v, hv0, hv, hx, hphi⟩ := exists_highest_of_dominant hC hq (Pi.single i 1)
  obtain ⟨c, hc, hcv⟩ := hphi i (by simp)
  by_contra! hzero
  have hall : ∀ w, letterEnd p W a w = 0 := fun w => by
    have hw : w ∈ ⨆ y, weightSpace C q W y := W.typeOne.2 ▸ Submodule.mem_top
    induction hw using Submodule.iSup_induction' with
    | mem y w hw => exact hzero W y w hw
    | zero => exact map_zero _
    | add u u' _ _ hu hu' => rw [map_add, hu, hu', add_zero]
  have hq' : ∀ m, ¬ IsOfFinOrder (qPow C q m) := fun m h => hq (h.of_pow (C.d_pos m).ne')
  have hne : ∀ m, (qPow C q m : ℂ) - ((qPow C q m)⁻¹ : ℂˣ) ≠ 0 := fun m => by
    rw [Units.val_inv_eq_inv_val]
    exact _root_.QuantumAffine.sub_inv_ne_zero_of_not_isOfFinOrder (hq' m)
  set π : QuantumAffine C q →ₐ[ℂ] End ℂ W := Algebra.lsmul ℂ ℂ W
  have hπ : π (cHalf C q 1) = 1 := LinearMap.ext W.typeOne.1
  rcases hai with rfl | rfl
  · obtain ⟨hZ, -, -⟩ := top_lowering hπ hC hind hq' p.2
    have hZ0 : π (eZero C q p.1.1 p.1.2 * kTheta C q p.1.1 p.1.2 1) = 0 := by
      refine LinearMap.ext fun w => ?_
      change (eZero C q p.1.1 p.1.2 * kTheta C q p.1.1 p.1.2 1) • w = 0
      rw [mul_smul, ← Baxter.loopEnd_toLoop_apply]
      exact hall _
    have hmem := exists_preimage_lowering hπ hq' hC hind p.2 (S := ⊥)
      (fun m y hy => by rw [(Submodule.mem_bot ℂ).1 hy, map_zero]; exact zero_mem _)
      (by rw [← hZ, hZ0]; exact zero_mem _) i
    have h := congrArg (fun f : End ℂ W => f v) (map_x_commutator hπ i 0 1)
    rw [(Submodule.mem_bot ℂ).1 hmem, mul_zero, zero_mul, sub_self] at h
    have hneg : phi C q (-1) i (0 + 1) = 0 := by simp [phi, freePhi]
    rw [hneg, map_zero, sub_zero, zero_add, LinearMap.zero_apply, LinearMap.smul_apply] at h
    change (0 : W) = _ • (phi C q 1 i 1 • v) at h
    rw [hcv, smul_smul, eq_comm, smul_eq_zero] at h
    exact h.elim (mul_ne_zero (inv_ne_zero (hne i)) hc) hv0
  · have h := congrArg (fun f : End ℂ W => f v) (map_x_commutator hπ i 0 0)
    have hx0 : π (x C q 1 i 0) = 0 := LinearMap.ext fun w =>
      (Baxter.loopEnd_toLoop_apply W _ w).symm.trans (hall w)
    rw [hx0, mul_zero, zero_mul, sub_self, add_zero, phi_zero, phi_zero, LinearMap.zero_apply,
      LinearMap.smul_apply, LinearMap.sub_apply] at h
    change (0 : W) = _ • (k C q 1 i • v - k C q (-1) i • v) at h
    have hinv : k C q (-1) i • v = ((qPow C q i : ℂˣ)⁻¹ : ℂˣ).val • v := by
      have h' := congrArg (k C q (-1) i • ·) (hv i)
      dsimp only at h'
      rw [← mul_smul, show k C q (-1) i * k C q 1 i = 1 by
          simpa using k_mul_k_neg (C := C) (q := q) (-1) i, one_smul, smul_comm] at h'
      rw [Pi.single_eq_same, Nat.cast_one, zpow_one] at h'
      conv_rhs => rw [h', smul_smul, Units.inv_mul, one_smul]
    rw [hv i, hinv] at h
    beta_reduce at h
    rw [Pi.single_eq_same, Nat.cast_one, zpow_one, ← sub_smul, smul_smul,
      inv_mul_cancel₀ (hne i), one_smul] at h
    exact hv0 h.symm

end GarsideBaxter.Loop
