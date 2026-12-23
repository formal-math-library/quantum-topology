import Canon.Lemmas.GarsideBaxter.Baxter.OneDimensionalSimple
import Canon.Lemmas.GarsideBaxter.Borel.DrinfeldModes
import Canon.Lemmas.GarsideBaxter.Loop.BorelHopf
import Canon.Lemmas.GarsideBaxter.QChar.TensorWeight

/-!
# Twists by one-dimensional modules

Tensoring with the one-dimensional module `[ω]` changes the action of the generators of the Borel
algebra only in `k_i^{±1} ↦ ω_i^{±1} k_i^{±1}`.  Then every `φ⁺_{i,n}` is multiplied by `ω_i`, so
weights and ℓ-weights are multiplied by `ω` and a simple `L(Ψ)` becomes `L(ω Ψ)`.

## Main statements

* `GarsideBaxter.Prefundamental.twist_apply_phi`
* `GarsideBaxter.Prefundamental.exists_weightTwist`
* `GarsideBaxter.Prefundamental.isSimpleOfLWeight_twist`
* `GarsideBaxter.Prefundamental.lWeightSpace_twist`
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine
open GarsideBaxter.Borel (eNought loopK adE lowerWord)
open scoped ModuleCat

namespace GarsideBaxter.Prefundamental

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

section hom

variable {A : Type*} [Ring A] [Algebra ℂ A] {f g : borel C q →ₐ[ℂ] A} {ω : I → ℂˣ}
  (hk : ∀ (s : ℤˣ) i, f (QuantumAffine.Borel.k C q s i) =
    ((ω i ^ (s : ℤ) : ℂˣ) : ℂ) • g (QuantumAffine.Borel.k C q s i))
  (he : ∀ i, f (QuantumAffine.Borel.e C q i) = g (QuantumAffine.Borel.e C q i))
  (h0 : ∀ p, f (eNought C q p) = g (eNought C q p))

include hk in
/-- Two maps that differ by `ω` on the `k_i^{±1}` differ by `∏ ω_i ^ μ_i` on a monomial. -/
theorem twist_apply_kMonomial (μ : I →₀ ℤ) :
    f ⟨_, toLoop_kMonomial_mem_borel C q μ⟩ =
      ((∏ i, ω i ^ μ i : ℂˣ) : ℂ) • g ⟨_, toLoop_kMonomial_mem_borel C q μ⟩ := by
  have hmul : ∀ {b b' c : borel C q} {x y z : ℂˣ}, c = b * b' → z = x * y →
      f b = (x : ℂ) • g b → f b' = (y : ℂ) • g b' → f c = (z : ℂ) • g c := by
    rintro b b' _ x y _ rfl rfl hb hb'
    rw [map_mul, map_mul, hb, hb', smul_mul_smul_comm, Units.val_mul]
  have hone : ∀ {b : borel C q}, b = 1 → f b = ((1 : ℂˣ) : ℂ) • g b := by
    rintro _ rfl
    simp
  induction μ using Finsupp.induction_linear with
  | zero =>
    convert hone (b := ⟨_, toLoop_kMonomial_mem_borel C q (0 : I →₀ ℤ)⟩)
      (Subtype.ext (by simp)) using 3
    simp
  | add μ ν hμ hν =>
    exact hmul (Subtype.ext (by simp [kMonomial_add]))
      (by simp [zpow_add, Finset.prod_mul_distrib]) hμ hν
  | single i n =>
    have hpr : ∀ n : ℤ, ∏ l, ω l ^ (Finsupp.single i n : I →₀ ℤ) l = ω i ^ n := fun n => by
      rw [Finset.prod_eq_single i (fun l _ hl => by simp [Ne.symm hl])
        (by simp), Finsupp.single_eq_same]
    simp only [hpr]
    induction n with
    | zero => exact (zpow_zero (ω i)).symm ▸ hone (Subtype.ext (by simp))
    | succ n ih =>
      exact hmul (Subtype.ext (by
          change toLoop C q _ = toLoop C q _ * toLoop C q _
          rw [kMonomial_single, kMonomial_single, zpow_add_one, Units.val_mul,
            map_mul]
          rfl)) (zpow_add (ω i) n 1) ih (hk 1 i)
    | pred n ih =>
      exact hmul (Subtype.ext (by
          change toLoop C q _ = toLoop C q _ * toLoop C q _
          rw [kMonomial_single, kMonomial_single, zpow_sub_one, Units.val_mul,
            map_mul]
          rfl)) (zpow_add (ω i) (-(n : ℤ)) (-1)) ih (hk (-1) i)

include hk he h0 in
/-- **Two maps that differ by `ω` on the `k_i^{±1}` and agree on the other generators differ by
`ω_i` on every `φ⁺_{i,n}`.** -/
theorem twist_apply_phi (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) (i : I) (n : ℕ) :
    f ⟨_, Borel.phi_mem_borel hC hind hq i n⟩ =
      (ω i : ℂ) • g ⟨_, Borel.phi_mem_borel hC hind hq i n⟩ := by
  -- the elements on which the maps differ by a given scalar
  let E : ℂˣ → Submodule ℂ (QuantumLoop C q) := fun c =>
    (LinearMap.ker (f.toLinearMap - (c : ℂ) • g.toLinearMap)).map (borel C q).val.toLinearMap
  have hE : ∀ {c : ℂˣ} {b : borel C q}, f b = (c : ℂ) • g b → (b : QuantumLoop C q) ∈ E c :=
    fun {c b} hb => ⟨b, by simp [hb], rfl⟩
  have hE' : ∀ {c : ℂˣ} {y : QuantumLoop C q}, y ∈ E c → ∃ h : y ∈ borel C q,
      f ⟨y, h⟩ = (c : ℂ) • g ⟨y, h⟩ := by
    rintro c _ ⟨b, hb, rfl⟩
    exact ⟨b.2, sub_eq_zero.1 (by simpa using hb)⟩
  have hmul : ∀ {c d : ℂˣ} {y z : QuantumLoop C q}, y ∈ E c → z ∈ E d → y * z ∈ E (c * d) :=
    fun {c d y z} hy hz => by
      obtain ⟨hy, hy'⟩ := hE' hy
      obtain ⟨hz, hz'⟩ := hE' hz
      exact hE (b := ⟨y, hy⟩ * ⟨z, hz⟩) (by
        rw [map_mul, map_mul, hy', hz', smul_mul_smul_comm, Units.val_mul])
  have hbr : ∀ {c d : ℂˣ} {y z : QuantumLoop C q}, y ∈ E c → z ∈ E d →
      y * z - z * y ∈ E (c * d) :=
    fun hy hz => sub_mem (hmul hy hz) (mul_comm (_ : ℂˣ) _ ▸ hmul hz hy)
  have heE : ∀ a, toLoop C q (x C q 1 a 0) ∈ E 1 := fun a =>
    hE (b := QuantumAffine.Borel.e C q a) (by simp [he])
  have hkE : ∀ (s : ℤˣ) a, toLoop C q (QuantumAffine.k C q s a) ∈ E (ω a ^ (s : ℤ)) := fun s a =>
    hE (hk s a)
  have hadE : ∀ a {c : ℂˣ} {y}, y ∈ E c → adE C q a y ∈ E (c * (ω a)⁻¹) := fun a c y hy => by
    rw [show adE C q a y = Adjoint.adE (toLoop C q) a y from rfl, Adjoint.adE_apply]
    simpa using hmul (hbr (heE a) hy) (hkE (-1) a)
  -- on the weight spaces of the lowering part the scalar is `ω ^ (-μ)`
  set W := _root_.QuantumAffine.adWeight C (qPow C q) (loopK C q)
  let T : (I → ℤ) → Submodule ℂ (QuantumLoop C q) := fun μ => W μ ⊓ E (∏ a, ω a ^ (-μ a))
  have hS : ∀ a, ∀ y ∈ ⨆ μ, T μ, adE C q a y ∈ ⨆ μ, T μ := fun a y hy => by
    refine (iSup_le fun μ z hz => ?_ : ⨆ μ, T μ ≤ (⨆ μ, T μ).comap (adE C q a)) hy
    refine Submodule.mem_iSup_of_mem (μ + Pi.single a 1)
      ⟨(chevalleyTriples (toLoop C q)).adRaise_mem a hz.1, ?_⟩
    have hc : ∏ l, ω l ^ (-(μ + Pi.single a 1 : I → ℤ) l) =
        (∏ l, ω l ^ (-μ l)) * (ω a)⁻¹ := by
      simp only [Pi.add_apply, neg_add, zpow_add, Finset.prod_mul_distrib, mul_right_inj]
      rw [Finset.prod_eq_single a (fun l _ hl => by simp [hl]) (by simp), Pi.single_eq_same,
        zpow_neg_one]
    rw [hc]
    exact hadE a hz.2
  have hxm : ∀ a, toLoop C q (x C q (-1) a 1) ∈ E (ω a) := fun a => by
    obtain ⟨l, j, hpath⟩ := Borel.exists_isHighestRootPath hC hind hq
    have hlow : lowerWord C q l j ∈ ⨆ μ, T μ := by
      refine Submodule.mem_iSup_of_mem (-pathSum l j) ⟨Borel.lowerWord_mem_adWeight l j, ?_⟩
      rw [Borel.lowerWord_eq_eZero_mul, ← one_mul (∏ a, ω a ^ (-(-pathSum l j) a))]
      refine hmul (hE (b := eNought C q ⟨(l, j), hpath⟩) (by simp [h0])) ?_
      convert hE (twist_apply_kMonomial hk
        (Finsupp.equivFunOnFinite.symm fun a => ((1 : ℤˣ) : ℤ) * pathSum l j a)) using 1
      all_goals first | rfl | simp
    have hmem := Adjoint.foldr_x_mem_of_adE_stable Borel.toLoop_cHalf hC
      (Borel.not_isOfFinOrder_qPow hq) hind hpath _ hS hlow [] a
    set ν : I → ℤ := -Pi.single a 1
    have hν : toLoop C q (x C q (-1) a 1) ∈ W ν := by
      simpa [ν, W] using Borel.x_mem_adWeight (C := C) (q := q) (-1) a 1
    obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.1
      ((iSup_le fun μ => by
        rcases eq_or_ne μ ν with rfl | hne
        · exact le_sup_left
        · exact ((inf_le_left : T μ ≤ W μ).trans
            (le_iSup₂ (f := fun μ (_ : μ ≠ ν) => W μ) μ hne)).trans le_sup_right :
        ⨆ μ, T μ ≤ T ν ⊔ ⨆ (μ) (_ : μ ≠ ν), W μ) hmem)
    have hw0 : w = 0 := Submodule.disjoint_def.1
      (Adjoint.iSupIndep_weight (toLoop C q) hC (Borel.not_isOfFinOrder_qPow hq) ν) w
      ((Submodule.add_mem_iff_right _ hu.1).1 (huw ▸ hν)) hw
    rw [hw0, add_zero] at huw
    have h := hu.2
    rw [Finset.prod_eq_single a (fun l _ hl => by simp [ν, hl]) (by simp)] at h
    simpa [ν, huw] using h
  -- the shift by `h_{a,1}` and the commutators
  have hh : ∀ a, toLoop C q (h C q a ⟨1, one_ne_zero⟩) ∈ E 1 := fun a => by
    rw [← Adjoint.adE_x Borel.toLoop_cHalf (Borel.not_isOfFinOrder_qPow hq), ← mul_inv_cancel (ω a)]
    exact hadE a (hxm a)
  have hshift : ∀ {s : ℤˣ} {a : I} {r : ℤ} {c : ℂˣ}, toLoop C q (x C q s a r) ∈ E c →
      toLoop C q (x C q s a (r + 1)) ∈ E c := fun {s a r c} hx => by
    have hne : ((s : ℤ) : ℂ) * qInt (qPow C q a) 2 ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.2 s.ne_zero)
        (_root_.QuantumAffine.qInt_ne_zero (Borel.not_isOfFinOrder_qPow hq a) two_ne_zero)
    have e := hbr (hh a) hx
    rw [map_h_commutator_x Borel.toLoop_cHalf, C.cartan_diag, add_comm, one_mul] at e
    simp only [Int.cast_one, inv_one, one_mul, mul_one] at e
    have := (E c).smul_mem (((s : ℤ) : ℂ) * qInt (qPow C q a) 2)⁻¹ e
    rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
  have hxp : ∀ r : ℕ, toLoop C q (x C q 1 i r) ∈ E 1 := fun r => by
    induction r with
    | zero => exact heE i
    | succ r ih => push_cast; exact hshift ih
  suffices toLoop C q (phi C q 1 i n) ∈ E (ω i) from (hE' this).2
  rcases n with _ | r
  · rw [Nat.cast_zero, phi_zero]
    simpa using hkE 1 i
  · have hne : (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0 := by
      rw [Units.val_inv_eq_inv_val]
      exact _root_.QuantumAffine.sub_inv_ne_zero_of_not_isOfFinOrder
        (Borel.not_isOfFinOrder_qPow hq i)
    have e := hbr (hxp r) (hxm i)
    rw [map_x_commutator Borel.toLoop_cHalf, one_mul,
      phi_eq_zero i (s := -1) (n := (r : ℤ) + 1)
        (by simp only [Units.val_neg, Units.val_one]; omega),
      map_zero, sub_zero] at e
    have := (E (ω i)).smul_mem ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)) e
    rwa [smul_smul, mul_inv_cancel₀ hne, one_smul, ← Nat.cast_succ] at this

end hom

/-- **Twists exist**: tensor with the one-dimensional module. -/
theorem exists_weightTwist (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) (M : ModuleCat.{0} (borel C q)) (ω : I → ℂˣ) :
    ∃ (N : ModuleCat.{0} (borel C q)) (ψ : M ≃ₗ[ℂ] N),
      (∀ (s : ℤˣ) i v, QuantumAffine.Borel.k C q s i • ψ v =
        ((ω i ^ (s : ℤ) : ℂˣ) : ℂ) • ψ (QuantumAffine.Borel.k C q s i • v)) ∧
      (∀ i v, QuantumAffine.Borel.e C q i • ψ v = ψ (QuantumAffine.Borel.e C q i • v)) ∧
      ∀ p v, eNought C q p • ψ v = ψ (eNought C q p • v) := by
  obtain ⟨P, -, hP1, hP⟩ := Baxter.exists_constant_finrank_one hC hind hq ω
  obtain ⟨p₀, hp₀, hne⟩ :=
    (Submodule.ne_bot_iff _).1 (Baxter.weightSpace_ne_bot_of_constant hP)
  have hall : ∀ w : P, ∃ c : ℂ, c • p₀ = w := (finrank_eq_one_iff_of_nonzero' p₀ hne).1 hP1
  have hPk : ∀ (s : ℤˣ) i,
      QuantumAffine.Borel.k C q s i • p₀ = ((ω i ^ (s : ℤ) : ℂˣ) : ℂ) • p₀ := fun s i => by
    have h1 := Borel.mem_weightSpace_iff.1 hp₀ i
    rcases Int.units_eq_one_or s with rfl | rfl
    · simpa using h1
    · have hinv : QuantumAffine.Borel.k C q (-1) i * QuantumAffine.Borel.k C q 1 i = 1 :=
        Subtype.ext (by
          simpa [QuantumAffine.Borel.k] using Adjoint.map_k_mul_k_neg (toLoop C q) (-1) i)
      have h2 := congrArg (QuantumAffine.Borel.k C q (-1) i • ·) h1
      simp only [← mul_smul, hinv, one_smul,
        smul_comm (QuantumAffine.Borel.k C q (-1) i) (ω i : ℂ)] at h2
      rw [Units.val_neg, Units.val_one, zpow_neg_one, Units.val_inv_eq_inv_val]
      exact (inv_smul_eq_iff₀ (ω i).ne_zero).2 h2 |>.symm
  have hPe : ∀ i (w : P), QuantumAffine.Borel.e C q i • w = 0 := fun i w => by
    obtain ⟨c, rfl⟩ := hall w
    rw [smul_comm, Baxter.e_smul_eq_zero_of_finrank_eq_one hq hP1 hne hp₀, smul_zero]
  have hP0 : ∀ p (w : P), eNought C q p • w = 0 := by
    rintro ⟨⟨l, j⟩, hp⟩ w
    have hlow : ∀ u : P, Borel.act C q P (lowerWord C q l j) u = 0 := fun u => by
      obtain ⟨c, rfl⟩ := hall u
      rw [map_smul]
      suffices h : Borel.act C q P (lowerWord C q l j) p₀ = 0 by rw [h, smul_zero]
      obtain ⟨d, hd⟩ := hall (Borel.act C q P (lowerWord C q l j) p₀)
      have hmem := Borel.act_apply_mem_weightSpace
        (Borel.lowerWord_mem_borel hC hind hq l j)
        (χ := Borel.rootWeight C q (-pathSum l j))
        (fun i => _root_.QuantumAffine.mem_adWeight.1 (Borel.lowerWord_mem_adWeight l j) i) hp₀
      refine Submodule.disjoint_def.1 ((Borel.iSupIndep_weightSpace C q P).pairwiseDisjoint ?_)
        _ (hd ▸ Submodule.smul_mem _ d hp₀) hmem
      rw [Ne, eq_comm, mul_eq_left, ← Borel.rootWeight_zero (C := C) (q := q)]
      intro h
      have := congrFun (Borel.rootWeight_injective hC hq h) j
      simp [pathSum] at this
      omega
    have hk0 : toLoop C q (kTheta C q l j (-1)) ∈ borel C q :=
      toLoop_kMonomial_mem_borel C q _
    have h : (eNought C q ⟨(l, j), hp⟩ : QuantumLoop C q) =
        lowerWord C q l j * toLoop C q (kTheta C q l j (-1)) := by
      rw [← Borel.toLoop_foldr_wOperator, ← map_mul]
      rfl
    rw [← Borel.act_apply (eNought C q ⟨(l, j), hp⟩).2, h,
      Borel.act_mul (Borel.lowerWord_mem_borel hC hind hq l j) hk0, End.mul_apply, hlow]
  obtain ⟨T, hT⟩ := Borel.exists_tensorProduct hC hind hq ![M, P]
  obtain ⟨φ, ρ, hρ, hρk, hρe, hρ0⟩ := QChar.exists_tensorAction hT
  let eP : ℂ ≃ₗ[ℂ] P := LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℂ P p₀)
    ⟨fun c d hcd => smul_left_injective ℂ hne hcd, hall⟩
  have heP : eP 1 = p₀ := one_smul ℂ p₀
  refine ⟨T, (TensorProduct.lid ℂ M).symm ≪≫ₗ TensorProduct.congr eP (LinearEquiv.refl ℂ M) ≪≫ₗ φ,
    fun s i v => ?_, fun i v => ?_, fun p v => ?_⟩ <;>
    simp only [LinearEquiv.trans_apply, TensorProduct.lid_symm_apply, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, heP, ← hρ]
  · rw [hρk, TensorProduct.map_tmul, Algebra.lsmul_apply, Algebra.lsmul_apply, hPk, ← smul_tmul',
      map_smul]
  · rw [hρe, LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
      Algebra.lsmul_apply, hPe, zero_tmul, zero_add]
    rfl
  · obtain ⟨⟨l, j⟩, hp⟩ := p
    rw [hρ0 l j hp, LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
      Algebra.lsmul_apply, hP0, zero_tmul, zero_add]
    rfl

section twist

variable {M N : ModuleCat.{0} (borel C q)} {ω : I → ℂˣ} {ψ : M ≃ₗ[ℂ] N}
  (hk : ∀ (s : ℤˣ) i v, QuantumAffine.Borel.k C q s i • ψ v =
    ((ω i ^ (s : ℤ) : ℂˣ) : ℂ) • ψ (QuantumAffine.Borel.k C q s i • v))
  (he : ∀ i v, QuantumAffine.Borel.e C q i • ψ v = ψ (QuantumAffine.Borel.e C q i • v))
  (h0 : ∀ p v, eNought C q p • ψ v = ψ (eNought C q p • v))

include hk he h0 in
/-- On a twist every `φ⁺_{i,n}` is multiplied by `ω_i`. -/
theorem phi_smul_twist (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) (i : I) (n : ℕ) (v : M) :
    (⟨_, Borel.phi_mem_borel hC hind hq i n⟩ : borel C q) • ψ v =
      (ω i : ℂ) • ψ ((⟨_, Borel.phi_mem_borel hC hind hq i n⟩ : borel C q) • v) := by
  let f : borel C q →ₐ[ℂ] End ℂ M :=
    (ψ.symm.conjAlgEquiv ℂ).toAlgHom.comp (Algebra.lsmul ℂ ℂ N)
  have hf : ∀ b w, ψ (f b w) = b • ψ w := fun b w => by simp [f, LinearEquiv.conjAlgEquiv]
  have hext : ∀ {b} {F : End ℂ M}, (∀ w, b • ψ w = ψ (F w)) → f b = F := fun h =>
    LinearMap.ext fun w => ψ.injective (by rw [hf, h])
  have h := twist_apply_phi (f := f) (g := Algebra.lsmul ℂ ℂ M) (ω := ω)
    (fun s a => hext fun w => by rw [hk, LinearMap.smul_apply, map_smul ψ]; rfl)
    (fun a => hext (he a)) (fun p => hext (h0 p)) hC hind hq i n
  rw [← hf, h, LinearMap.smul_apply, map_smul]
  rfl

include hk in
/-- The weight spaces of a twist. -/
theorem weightSpace_twist (ν : I → ℂˣ) :
    QuantumAffine.Borel.weightSpace C q N (ω * ν) =
      (QuantumAffine.Borel.weightSpace C q M ν).map (ψ : M →ₗ[ℂ] N) := by
  ext w
  obtain ⟨v, rfl⟩ := ψ.surjective w
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, Borel.mem_weightSpace_iff,
    Borel.mem_weightSpace_iff]
  refine forall_congr' fun i => ?_
  rw [hk, Units.val_one, zpow_one, Pi.mul_apply, Units.val_mul, mul_smul, ← map_smul ψ (ν i : ℂ) v,
    (smul_right_injective N (ω i).ne_zero).eq_iff, ψ.injective.eq_iff]

include hk in
/-- The dimensions of the weight spaces of a twist. -/
theorem finrank_weightSpace_twist (ν : I → ℂˣ) :
    finrank ℂ (QuantumAffine.Borel.weightSpace C q N (ω * ν)) =
      finrank ℂ (QuantumAffine.Borel.weightSpace C q M ν) := by
  rw [weightSpace_twist hk, LinearEquiv.finrank_map_eq]

include hk in
/-- A twist of an object of category `O` is one. -/
theorem isCategoryO_twist (hM : QuantumAffine.Borel.IsCategoryO C q M) :
    QuantumAffine.Borel.IsCategoryO C q N := by
  have hsp : ∀ ν, QuantumAffine.Borel.weightSpace C q N ν =
      (QuantumAffine.Borel.weightSpace C q M (ω⁻¹ * ν)).map (ψ : M →ₗ[ℂ] N) := fun ν => by
    rw [← weightSpace_twist hk, mul_inv_cancel_left]
  obtain ⟨S, hS⟩ := hM.2.2
  classical
  refine ⟨?_, fun ν => ?_, S.image (ω * ·), fun ν hν => ?_⟩
  · refine eq_top_iff.2 ?_
    rw [show (⊤ : Submodule ℂ N) = (⊤ : Submodule ℂ M).map (ψ : M →ₗ[ℂ] N) by
      rw [Submodule.map_top, LinearEquiv.range], ← hM.1, Submodule.map_iSup]
    exact iSup_le fun ν => le_of_eq_of_le (weightSpace_twist hk ν).symm (le_iSup _ (ω * ν))
  · have := hM.2.1 (ω⁻¹ * ν)
    rw [hsp]
    exact Module.Finite.map _ _
  · obtain ⟨t, ht, n, hn⟩ := hS (ω⁻¹ * ν) fun h => hν (by rw [hsp, h, Submodule.map_bot])
    exact ⟨ω * t, Finset.mem_image_of_mem _ ht, n, by rw [mul_assoc, ← hn, mul_inv_cancel_left]⟩

include hk he h0 in
/-- **A twist of `L(Ψ)` is `L(ω Ψ)`.** -/
theorem isSimpleOfLWeight_twist (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) {Ψ : I → PowerSeries ℂ}
    (hM : QuantumAffine.Borel.IsSimpleOfLWeight C q M Ψ) :
    QuantumAffine.Borel.IsSimpleOfLWeight C q N
      (QuantumAffine.Borel.constantLWeight ω * Ψ) := by
  have := Borel.nontrivial_of_isSimpleOfLWeight hM
  obtain ⟨hsimple, hh⟩ := hM
  obtain ⟨v, hv, -, hev, hphi⟩ := Borel.exists_generator hh
  have hstable : ∀ (S : Submodule (borel C q) N) (b : borel C q) w, ψ w ∈ S → ψ (b • w) ∈ S := by
    rintro S ⟨b, hb⟩
    induction hb using Algebra.adjoin_induction with
    | mem u hu =>
      intro w hw
      rcases hu with ⟨s, i, rfl⟩ | ⟨i, rfl⟩ | ⟨l, j, hlj, rfl⟩
      · refine (Submodule.smul_mem_iff (S.restrictScalars ℂ) (ω i ^ (s : ℤ)).ne_zero).1 ?_
        exact hk s i w ▸ S.smul_mem (QuantumAffine.Borel.k C q s i) hw
      · exact he i w ▸ S.smul_mem (QuantumAffine.Borel.e C q i) hw
      · exact h0 ⟨(l, j), hlj⟩ w ▸ S.smul_mem (eNought C q ⟨(l, j), hlj⟩) hw
    | algebraMap c =>
      intro w hw
      rw [show (⟨algebraMap ℂ (QuantumLoop C q) c, _⟩ : borel C q) = algebraMap ℂ (borel C q) c
        from rfl, algebraMap_smul, map_smul]
      exact S.smul_of_tower_mem c hw
    | add a b ha hb iha ihb =>
      intro w hw
      rw [show (⟨a + b, _⟩ : borel C q) = ⟨a, ha⟩ + ⟨b, hb⟩ from rfl, add_smul, map_add]
      exact add_mem (iha w hw) (ihb w hw)
    | mul a b ha hb iha ihb =>
      intro w hw
      rw [show (⟨a * b, _⟩ : borel C q) = ⟨a, ha⟩ * ⟨b, hb⟩ from rfl, mul_smul]
      exact iha _ (ihb w hw)
  have hne : ψ v ≠ 0 := by simpa using hv
  have hsimp : IsSimpleModule (borel C q) N := by
    rw [isSimpleModule_iff]
    refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := fun S => ?_ }
    · intro h
      exact hne ((Submodule.mem_bot (borel C q)).1 (h ▸ Submodule.mem_top))
    · let S' : Submodule (borel C q) M :=
        { carrier := {w | ψ w ∈ S}
          add_mem' := fun {a b} ha hb => by
            change ψ (a + b) ∈ S
            rw [map_add]; exact S.add_mem ha hb
          zero_mem' := by change ψ 0 ∈ S; rw [map_zero]; exact S.zero_mem
          smul_mem' := hstable S }
      refine (IsSimpleOrder.eq_bot_or_eq_top S').imp (fun h => eq_bot_iff.2 fun w hw => ?_)
        fun h => Submodule.eq_top_iff'.2 fun w => ?_
      · have : ψ.symm w ∈ S' := show ψ (ψ.symm w) ∈ S by rwa [ψ.apply_symm_apply]
        rw [h, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at this
        exact (Submodule.mem_bot _).2 this
      · have : ψ (ψ.symm w) ∈ S := show ψ.symm w ∈ S' from h ▸ Submodule.mem_top
        rwa [ψ.apply_symm_apply] at this
  refine ⟨hsimp, Borel.isHighestLWeight_of_generator hne ?_
    (fun i => by rw [he, hev, map_zero]) fun i m => ⟨Borel.phi_mem_borel hC hind hq i m, ?_⟩⟩
  · exact (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left fun h =>
      hne (Submodule.span_singleton_eq_bot.1 h)
  · obtain ⟨hmem, hval⟩ := hphi i m
    rw [phi_smul_twist hk he h0 hC hind hq, hval, map_smul, smul_smul, Pi.mul_apply,
      QuantumAffine.Borel.constantLWeight, PowerSeries.coeff_C_mul]

include hk he h0 in
/-- The ℓ-weight spaces of a twist. -/
theorem lWeightSpace_twist (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) (Φ : I → PowerSeries ℂ) :
    Borel.lWeightSpace C q N (QuantumAffine.Borel.constantLWeight ω * Φ) =
      (Borel.lWeightSpace C q M Φ).map (ψ : M →ₗ[ℂ] N) := by
  simp only [Borel.lWeightSpace, Submodule.map_iSup]
  refine iSup_congr fun p => Submodule.ext fun w => ?_
  obtain ⟨v, rfl⟩ := ψ.surjective w
  simp only [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply,
    iSup_pos (Borel.phi_mem_borel hC hind hq _ _), Submodule.mem_iInf,
    End.mem_genEigenspace_nat, LinearMap.mem_ker, Pi.mul_apply,
    QuantumAffine.Borel.constantLWeight, PowerSeries.coeff_C_mul]
  refine forall_congr' fun i => forall_congr' fun m => ?_
  set b : borel C q := ⟨_, Borel.phi_mem_borel hC hind hq i m⟩
  set c := PowerSeries.coeff m (Φ i)
  have hpow : ∀ (p : ℕ) (u : M),
      ((Algebra.lsmul ℂ ℂ N b - ((ω i : ℂ) * c) • (1 : End ℂ N)) ^ p) (ψ u) =
        (ω i : ℂ) ^ p • ψ (((Algebra.lsmul ℂ ℂ M b - c • (1 : End ℂ M)) ^ p) u) := by
    intro p
    induction p with
    | zero => simp
    | succ p ih =>
      intro u
      rw [pow_succ, End.mul_apply, LinearMap.sub_apply, Algebra.lsmul_apply,
        phi_smul_twist hk he h0 hC hind hq, LinearMap.smul_apply, End.one_apply,
        mul_smul (ω i : ℂ) c (ψ u), ← map_smul ψ c u, ← smul_sub, ← map_sub, map_smul, ih,
        smul_smul, ← pow_succ',
        pow_succ (Algebra.lsmul ℂ ℂ M b - c • (1 : End ℂ M)), End.mul_apply]
      rfl
  rw [hpow, smul_eq_zero, or_iff_right (pow_ne_zero _ (ω i).ne_zero),
    LinearEquiv.map_eq_zero_iff]

end twist

end GarsideBaxter.Prefundamental
