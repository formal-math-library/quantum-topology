import Canon.Lemmas.FurtherTheory.OblomkovRozansky.ExteriorGenerators

/-!
# Uniqueness of Koszul complexes

A Koszul complex is a factorization on `Λ ⊗ V`, for an exterior algebra `Λ` with generators `θ k`,
whose differential is the multiplication with `∑ g k θ k`, up to terms that do not raise the degree.
If the functions `g k` are a regular sequence, then it is determined by its differential in degree
zero, where all these functions vanish.

## Main results

* `FurtherTheory.exists_commutator`: an operator that commutes with the totals and vanishes there
  in degree zero is a commutator with them.
* `FurtherTheory.exists_iso_of_gens`: the uniqueness.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace
open FurtherTheory.EquivariantSplitting
open scoped TensorProduct

namespace FurtherTheory

section Complex

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {K N : MixedFactorization S F} {ι : Type} [Fintype ι]
  {V : Type} [AddCommGroup V] [Module ℂ V] {ρ₀ : Representation ℂ (EquivGroup G n ℓ) V}
  {σ₀ : V →ₗ[ℂ] V} {χ : ι → EquivGroup G n ℓ →* ℂˣ} {g : ι → S.Point → ℂ} (hg : ∀ k, g k ∈ S.ring)
  {gens : ExteriorAlgebra ℂ (ι → ℂ) ⊗[ℂ] V ≃ₗ[ℂ] K.carrier}
  (hρ : ∀ h ω v, K.rep h (gens (ω ⊗ₜ v)) = gens (ExteriorAlgebra.map
    (LinearMap.mulLeft ℂ fun k => (χ k h : ℂ)) ω ⊗ₜ ρ₀ h v))
  (hσ : ∀ ω v, K.sign (gens (ω ⊗ₜ v)) = gens (CliffordAlgebra.involute ω ⊗ₜ σ₀ v))
  (hd : ∀ T z k, ∀ ω ∈ ⋀[ℂ]^k (ι → ℂ), ∀ v, K.diff T z (gens (ω ⊗ₜ v)) -
    (if T = ∅ then gens ((ExteriorAlgebra.ι ℂ (fun k => g k z) * ω) ⊗ₜ v) else 0) ∈
      exteriorLT gens (k + 1))

include hρ hd in
/-- The total operator raises the degree by the multiplication with the functions only. -/
theorem valueC_part_total {j l : ℕ} (h : j < l) (w : K.carrier) :
    valueC (onGens gens (exteriorPart ι l)) (cochainTotal K (constC (onGens gens
      (exteriorPart ι j) w)) - ∑ k, mulC ⟨g k, hg k⟩ (constC (mulGen gens k
        (onGens gens (exteriorPart ι j) w)))) = 0 := by
  have e₀ : ∀ T z w, K.diff T z (onGens gens (exteriorPart ι j) w) - (if T = ∅ then onGens gens
      (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ fun k => g k z))
        (onGens gens (exteriorPart ι j) w) else 0) ∈ exteriorLT gens (j + 1) := fun T z w => by
    obtain ⟨q, rfl⟩ := gens.surjective w
    induction q with
    | zero => simp
    | tmul ω v =>
      have h := hd T z j _ (exteriorPart_mem j ω) v
      simpa only [onGens_apply, LinearMap.mulLeft_apply] using h
    | add x y hx hy =>
      convert add_mem hx hy using 1
      split_ifs <;> simp only [map_add] <;> abel
  have e₁ : valueC (onGens gens (exteriorPart ι l)) (ceC K.rational (constC (onGens gens
      (exteriorPart ι j) w) : S.cochains K.carrier)) = 0 := by
    rw [← ceC_valueC K.rational K.rational fun a t w => (rep_part hρ _ l w).symm,
      Equation.valueC_constC, part_part, if_neg h.ne', map_zero, map_zero]
  set x := onGens gens (exteriorPart ι j) w
  have e₂ : ∀ T z, (∑ k, mulC ⟨g k, hg k⟩ (constC (mulGen gens k x)) : S.cochains K.carrier).1 T z =
      if T = ∅ then onGens gens (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ fun k => g k z)) x
        else 0 := fun T z => by
    rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_apply, ← sum_smul_mulGen]
    split_ifs with hT
    · subst hT
      exact Finset.sum_congr rfl fun k _ => by
        rw [coe_mulC, coe_constC, Forms.single_apply_self]
    · exact Finset.sum_eq_zero fun k _ => by
        rw [coe_mulC, coe_constC, Forms.single_apply_ne hT, Pi.zero_apply, smul_zero]
  have e₃ : cochainTotal K (constC x) = ceC K.rational (constC x) +
      actC K.sign K.sign K.diff (isHomogeneousFor_top K.homogeneous).regular (constC x) := rfl
  rw [e₃, add_sub_assoc, map_add, e₁, zero_add]
  refine Subtype.ext (funext fun T => funext fun z => ?_)
  rw [coe_valueC, AddSubgroupClass.coe_sub, Pi.sub_apply, Pi.sub_apply, e₂, coe_actC_constC]
  exact part_of_mem h (e₀ T z w)

include hρ hσ in
theorem isFormMap_part (k : ℕ) : IsFormMap ⊤ 0 K.rep K.sign K.rep K.sign
    (valueC (S := S) (onGens gens (exteriorPart ι k))) :=
  isFormMap_valueC (fun h w => (rep_part hρ h k w).symm) fun w => (sign_part hσ k w).symm

include hρ hσ hd in
/-- An operator that vanishes up to some degree takes there the total operator to the multiplication
with the functions. -/
theorem apply_total {p : ℤ} {A : S.cochains K.carrier →ₗ[ℂ] S.cochains N.carrier}
    (hA : IsFormMap ⊤ p K.rep K.sign N.rep N.sign A) {j : ℕ}
    (h : ∀ l ≤ j, ∀ w, A (constC (onGens gens (exteriorPart ι l) w)) = 0) (w : K.carrier) :
    A (cochainTotal K (constC (onGens gens (exteriorPart ι j) w))) = ∑ k, mulC ⟨g k, hg k⟩
      (A (constC (mulGen gens k (onGens gens (exteriorPart ι j) w)))) := by
  set x := cochainTotal K (constC (onGens gens (exteriorPart ι j) w)) - ∑ k, mulC ⟨g k, hg k⟩
    (constC (mulGen gens k (onGens gens (exteriorPart ι j) w))) with hx
  have hx' : x = ∑ l ∈ Finset.range (Fintype.card ι + 1),
      valueC (onGens gens (exteriorPart ι l)) x := by
    refine Subtype.ext (funext fun T => funext fun z => ?_)
    rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_apply]
    exact (sum_part (gens := gens) (x.1 T z)).symm
  have h0 : A x = 0 := by
    rw [hx', map_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rcases le_or_gt l j with hl | hl
    · have e := (hA.comp (isFormMap_part hρ hσ l)).toIsFormLinear.eq_zero fun w => by
        rw [LinearMap.comp_apply, Equation.valueC_constC, h l hl]
      exact LinearMap.congr_fun e x
    · rw [valueC_part_total hg hρ hd hl, map_zero]
  rw [hx, map_sub, sub_eq_zero, map_sum] at h0
  exact h0.trans (Finset.sum_congr rfl fun k _ => hA.map_mul _ _)

include hρ hσ hd in
/-- An operator from a Koszul complex that commutes with the total operators is a commutator with
them, if its values in degree zero vanish where all the functions do. -/
theorem exists_commutator {Z₀ : BorelSpace G R₀ n ℓ} {i : Z₀.Point → S.Point}
    (hQ : IsKoszulExact i (fun k => ⟨g k, hg k⟩) fun k s => χ k (strongIncl G n ℓ s))
    (hF : F ∈ S.ring) {p : ℤ} {A : S.cochains K.carrier →ₗ[ℂ] S.cochains N.carrier}
    (hA : IsFormMap ⊤ p K.rep K.sign N.rep N.sign A)
    (hD : ∀ m, cochainTotal N (A m) = (-1 : ℂ) ^ p • A (cochainTotal K m))
    (h0 : ∀ v T z, (A (constC (gens (1 ⊗ₜ v)))).1 T (i z) = 0) :
    ∃ H : S.cochains K.carrier →ₗ[ℂ] S.cochains N.carrier,
      IsFormMap ⊤ (p - 1) K.rep K.sign N.rep N.sign H ∧ (∀ v, H (constC (gens (1 ⊗ₜ v))) = 0) ∧
        ∀ m, A m = cochainTotal N (H m) + (-1 : ℂ) ^ p • H (cochainTotal K m) := by
  have hs : (-1 : ℂ) ^ p * (-1 : ℂ) ^ p = 1 := neg_one_zpow_mul_self p
  have hs0 : (-1 : ℂ) ^ p ≠ 0 := left_ne_zero_of_mul_eq_one hs
  suffices ∀ (j k : ℕ), j + k = Fintype.card ι + 1 →
      ∀ A : S.cochains K.carrier →ₗ[ℂ] S.cochains N.carrier,
      IsFormMap ⊤ p K.rep K.sign N.rep N.sign A →
      (∀ m, cochainTotal N (A m) = (-1 : ℂ) ^ p • A (cochainTotal K m)) →
      (∀ l < k, ∀ w, A (constC (onGens gens (exteriorPart ι l) w)) = 0) →
      (∀ v T z, (A (constC (gens (1 ⊗ₜ v)))).1 T (i z) = 0) →
      ∃ H : S.cochains K.carrier →ₗ[ℂ] S.cochains N.carrier,
        IsFormMap ⊤ (p - 1) K.rep K.sign N.rep N.sign H ∧ (∀ v, H (constC (gens (1 ⊗ₜ v))) = 0) ∧
          ∀ m, A m = cochainTotal N (H m) + (-1 : ℂ) ^ p • H (cochainTotal K m) from
    this _ 0 (add_zero _) A hA hD (fun l hl => absurd hl l.not_lt_zero) h0
  clear h0 hD hA A
  intro j
  induction j with
  | zero =>
    intro k hk A hA _ hlow _
    have hA0 : A = 0 := hA.toIsFormLinear.eq_zero fun w => by
      rw [← sum_part (gens := gens) w, map_sum, map_sum]
      exact Finset.sum_eq_zero fun l hl => hlow l (by simpa [← hk] using hl) w
    exact ⟨0, ⟨⟨fun _ _ => by simp, fun _ _ => by simp⟩, fun _ => by simp, fun _ _ _ => by simp⟩,
      fun _ => rfl, fun m => by simp [hA0]⟩
  | succ j ih =>
    intro k hk A hA hD hlow h0
    have hπ := isFormMap_part (S := S) hρ hσ
    have hφ := isValueMap_constC (add_zero p ▸ hA.comp (hπ k))
    have eφ : ∀ w, ((A ∘ₗ valueC (onGens gens (exteriorPart ι k))) ∘ₗ constC) w =
        A (constC (onGens gens (exteriorPart ι k) w)) := fun w =>
      congrArg A (Equation.valueC_constC _ w)
    obtain ⟨ψ, hψ, eψ⟩ := hQ (isParityRep_rep K) (isParityRep_rep N) (isExteriorFamily_gens hρ hσ)
      hφ (fun w => by
        change ∑ i, mulC ⟨g i, hg i⟩ (((A ∘ₗ valueC (onGens gens (exteriorPart ι k))) ∘ₗ constC)
          (mulGen gens i w)) = 0
        simp only [eφ]
        cases k with
        | zero =>
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [part_zero_mulGen, map_zero, map_zero, map_zero]
        | succ k =>
          simp only [part_succ_mulGen]
          rw [← apply_total hg hρ hσ hd hA (fun l hl => hlow l (Nat.lt_succ_of_le hl)) w]
          have h := hD (constC (onGens gens (exteriorPart ι k) w))
          rw [hlow k k.lt_succ_self, map_zero] at h
          exact (smul_eq_zero.1 h.symm).resolve_left hs0) fun w hw T z => by
        obtain ⟨v, rfl⟩ := exists_gens_one_eq hw
        rw [eφ, part_one]
        split_ifs
        · exact h0 v T z
        · rw [map_zero, map_zero]
          rfl
    obtain ⟨H₀, hH₀, eH₀⟩ := hψ.exists_formMap (isParityRep_rep K) (isParityRep_rep N)
    let H₁ := H₀ ∘ₗ valueC (S := S) (onGens gens (exteriorPart ι (k + 1)))
    have hH₁ : IsFormMap ⊤ (p - 1) K.rep K.sign N.rep N.sign H₁ :=
      add_zero (p - 1) ▸ hH₀.comp (hπ (k + 1))
    have eH₁ : ∀ w, H₁ (constC w) = ψ (onGens gens (exteriorPart ι (k + 1)) w) := fun w =>
      (congrArg H₀ (Equation.valueC_constC _ w)).trans (eH₀ _)
    have hlow₁ : ∀ l ≤ k, ∀ w, H₁ (constC (onGens gens (exteriorPart ι l) w)) = 0 := by
      intro l hl w
      rw [eH₁, part_part, if_neg (Nat.lt_succ_of_le hl).ne', map_zero]
    have hD₁ : ∀ l ≤ k, ∀ w, H₁ (cochainTotal K (constC (onGens gens (exteriorPart ι l) w))) =
        A (constC (onGens gens (exteriorPart ι k) (onGens gens (exteriorPart ι l) w))) :=
      fun l hl w => by
        rw [apply_total hg hρ hσ hd hH₁ (fun m hm => hlow₁ m (hm.trans hl)) w]
        simp only [eH₁, part_succ_mulGen]
        refine (eψ _).trans ((eφ _).trans ?_)
        rw [part_part k k, if_pos rfl]
    let C := (-1 : ℂ) ^ p • cochainTotal N ∘ₗ H₁ + H₁ ∘ₗ cochainTotal K
    have hC : IsFormMap ⊤ p K.rep K.sign N.rep N.sign C := by
      have h : IsFormMap ⊤ (p - 1 + 1) K.rep K.sign N.rep N.sign (cochainTotal N ∘ₗ H₁ -
          (-1 : ℂ) ^ (p - 1) • H₁ ∘ₗ cochainTotal K) :=
        hH₁.commutator (isParityRep_rep K) (isParityRep_rep N) (isHomogeneousFor_top K.homogeneous)
          (isHomogeneousFor_top N.homogeneous)
      convert (sub_add_cancel p 1 ▸ h).smul ((-1 : ℂ) ^ p) using 1
      refine LinearMap.ext fun m => ?_
      change (-1 : ℂ) ^ p • cochainTotal N (H₁ m) + H₁ (cochainTotal K m) = (-1 : ℂ) ^ p •
        (cochainTotal N (H₁ m) - (-1 : ℂ) ^ (p - 1) • H₁ (cochainTotal K m))
      rw [smul_sub, smul_smul, zpow_sub_one₀ (by norm_num), ← mul_assoc, hs, one_mul, inv_neg,
        inv_one, neg_smul, one_smul, sub_neg_eq_add]
    have eC : ∀ m, C m = (-1 : ℂ) ^ p • cochainTotal N (H₁ m) + H₁ (cochainTotal K m) :=
      fun _ => rfl
    have eB : ∀ m, (A + (-1 : ℂ) • C) m = A m - C m := fun m => by
      rw [LinearMap.add_apply, LinearMap.smul_apply, neg_one_smul, sub_eq_add_neg]
    have hlow' : ∀ l < k + 1, ∀ w,
        (A + (-1 : ℂ) • C) (constC (onGens gens (exteriorPart ι l) w)) = 0 := fun l hl w => by
      rw [eB, eC, hlow₁ l (Nat.le_of_lt_succ hl), hD₁ l (Nat.le_of_lt_succ hl),
        part_part, map_zero, smul_zero, zero_add]
      split_ifs with h
      · rw [sub_self]
      · rw [hlow l (by omega), map_zero, map_zero, sub_zero]
    obtain ⟨H', hH', hH'₀, eH'⟩ := ih (k + 1) (by omega) (A + (-1 : ℂ) • C) (hA.add (hC.smul _))
      (fun m => by
        simp only [eB, eC, map_sub, map_add, map_smul, hD, Equation.cochainTotal_sq hF, smul_sub,
          smul_add, smul_smul, hs, one_smul, hH₁.map_mul]
        abel) hlow' fun v T z => by
        have h := hlow' 0 k.succ_pos (gens (1 ⊗ₜ v))
        rw [part_one, if_pos rfl] at h
        rw [h]
        rfl
    refine ⟨(-1 : ℂ) ^ p • H₁ + H', (hH₁.smul _).add hH', fun v => ?_, fun m => ?_⟩
    · have h := hlow₁ 0 k.zero_le (gens (1 ⊗ₜ v))
      rw [part_one, if_pos rfl] at h
      rw [LinearMap.add_apply, LinearMap.smul_apply, h, hH'₀, smul_zero, add_zero]
    · have h := eH' m
      rw [eB, eC, sub_eq_iff_eq_add] at h
      rw [h, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        map_add, map_smul, smul_add, smul_smul, hs, one_smul]
      abel

include hρ hσ hd in
/-- Maps from a Koszul complex are homotopic, if they agree in degree zero where all the functions
vanish. -/
theorem homotopic_of_gens_one {Z₀ : BorelSpace G R₀ n ℓ} {i : Z₀.Point → S.Point}
    (hQ : IsKoszulExact i (fun k => ⟨g k, hg k⟩) fun k s => χ k (strongIncl G n ℓ s))
    (hF : F ∈ S.ring) {f f' : K ⟶ N}
    (h : ∀ v T z, (cochainMap f (constC (gens (1 ⊗ₜ v)))).1 T (i z) =
      (cochainMap f' (constC (gens (1 ⊗ₜ v)))).1 T (i z)) :
    EquivariantFactorization.homotopic f f' := by
  have e : ∀ m, (cochainMap f + (-1 : ℂ) • cochainMap f') m = cochainMap f m - cochainMap f' m :=
    fun m => by rw [LinearMap.add_apply, LinearMap.smul_apply, neg_one_smul, sub_eq_add_neg]
  obtain ⟨H, hH, -, eH⟩ := exists_commutator hg hρ hσ hd hQ hF
    ((isFormMap_cochainMap f).add ((isFormMap_cochainMap f').smul (-1)))
    (fun m => by
      rw [e, e, map_sub, cochainMap_cochainTotal, cochainMap_cochainTotal, zpow_zero, one_smul])
    fun v T z => by
      rw [e, AddSubgroupClass.coe_sub, Pi.sub_apply, Pi.sub_apply, h, sub_self]
  exact (homotopic_iff f f').2 ⟨H, zero_sub (1 : ℤ) ▸ hH, fun m => by
    rw [← e, eH, zpow_zero, one_smul]⟩

include hρ hσ hd in
/-- A map from the degree zero of a Koszul complex extends, if it commutes with the differentials
where all the functions vanish. -/
theorem exists_hom_gens_one {Z₀ : BorelSpace G R₀ n ℓ} {i : Z₀.Point → S.Point}
    (hQ : IsKoszulExact i (fun k => ⟨g k, hg k⟩) fun k s => χ k (strongIncl G n ℓ s))
    (hF : F ∈ S.ring) {L : K.carrier →ₗ[ℂ] N.carrier} (hL : ∀ h w, L (K.rep h w) = N.rep h (L w))
    (hL' : ∀ w, L (K.sign w) = N.sign (L w)) (h : ∀ T z v, N.diff T (i z) (L (gens (1 ⊗ₜ v))) =
      L (K.diff T (i z) (gens (1 ⊗ₜ v)))) :
    ∃ f : K ⟶ N, ∀ v, cochainMap f (constC (gens (1 ⊗ₜ v))) = constC (L (gens (1 ⊗ₜ v))) := by
  have hA := isFormMap_valueC (S := S) hL hL'
  let B := cochainTotal N ∘ₗ valueC L - (-1 : ℂ) ^ (0 : ℤ) • valueC L ∘ₗ cochainTotal K
  have hB : IsFormMap ⊤ (0 + 1) K.rep K.sign N.rep N.sign B :=
    hA.commutator (isParityRep_rep K) (isParityRep_rep N) (isHomogeneousFor_top K.homogeneous)
      (isHomogeneousFor_top N.homogeneous)
  have e : ∀ m, B m = cochainTotal N (valueC L m) - valueC L (cochainTotal K m) := fun m => by
    simp only [B, zpow_zero, one_smul]
    rfl
  have hT : ∀ (X : MixedFactorization S F) (m : S.cochains X.carrier), cochainTotal X m =
      ceC X.rational m + actC X.sign X.sign X.diff (isHomogeneousFor_top X.homogeneous).regular m :=
    fun _ _ => rfl
  obtain ⟨H, hH, hH₀, eH⟩ := exists_commutator hg hρ hσ hd hQ hF (zero_add (1 : ℤ) ▸ hB)
    (fun m => by
      rw [e, e, map_sub, Equation.cochainTotal_sq hF, Equation.cochainTotal_sq hF, hA.map_mul,
        zpow_one]
      module)
    fun v T z => by
      rw [e, hT, hT, ceC_valueC K.rational N.rational fun a t w => hL _ w, map_add,
        add_sub_add_left_eq_sub, AddSubgroupClass.coe_sub, Pi.sub_apply, Pi.sub_apply, coe_valueC,
        Equation.valueC_constC, coe_actC_constC, coe_actC_constC]
      exact sub_eq_zero.2 (h T z v)
  refine ⟨homOfCochainMap (valueC L + (-1 : ℂ) • H) (hA.add ((sub_self (1 : ℤ) ▸ hH).smul _))
    fun m => ?_, fun v => ?_⟩
  · have h := eH m
    rw [e, zpow_one, sub_eq_iff_eq_add] at h
    rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      map_add, map_smul, h]
    module
  · rw [cochainMap_homOfCochainMap, LinearMap.add_apply, LinearMap.smul_apply, hH₀, smul_zero,
      add_zero, Equation.valueC_constC]

section Iso

variable {K' : MixedFactorization S F} {gens' : ExteriorAlgebra ℂ (ι → ℂ) ⊗[ℂ] V ≃ₗ[ℂ] K'.carrier}
  (hρ' : ∀ h ω v, K'.rep h (gens' (ω ⊗ₜ v)) = gens' (ExteriorAlgebra.map
    (LinearMap.mulLeft ℂ fun k => (χ k h : ℂ)) ω ⊗ₜ ρ₀ h v))
  (hσ' : ∀ ω v, K'.sign (gens' (ω ⊗ₜ v)) = gens' (CliffordAlgebra.involute ω ⊗ₜ σ₀ v))
  (hd' : ∀ T z k, ∀ ω ∈ ⋀[ℂ]^k (ι → ℂ), ∀ v, K'.diff T z (gens' (ω ⊗ₜ v)) -
    (if T = ∅ then gens' ((ExteriorAlgebra.ι ℂ (fun k => g k z) * ω) ⊗ₜ v) else 0) ∈
      exteriorLT gens' (k + 1))
  {Z₀ : BorelSpace G R₀ n ℓ} {i : Z₀.Point → S.Point}
  (hQ : IsKoszulExact i (fun k => ⟨g k, hg k⟩) fun k s => χ k (strongIncl G n ℓ s))
  (hF : F ∈ S.ring) {D : Finset (Root n ℓ) → Z₀.Point → V → V}
  (hD : ∀ T z v, K.diff T (i z) (gens (1 ⊗ₜ v)) = gens (1 ⊗ₜ D T z v))
  (hD' : ∀ T z v, K'.diff T (i z) (gens' (1 ⊗ₜ v)) = gens' (1 ⊗ₜ D T z v))
include hρ hσ hd hρ' hσ' hQ hF hD hD'

/-- The identity of the degree zero extends to Koszul complexes. -/
theorem exists_hom_gens : ∃ f : K ⟶ K', ∀ v,
    cochainMap f (constC (gens (1 ⊗ₜ v))) = constC (gens' (1 ⊗ₜ v)) := by
  obtain ⟨f, hf⟩ := exists_hom_gens_one (N := K') hg hρ hσ hd hQ hF
    (L := (gens.symm.trans gens').toLinearMap)
    (fun s => LinearMap.congr_fun (gens_ext (gens := gens) (f := (gens.symm.trans gens').toLinearMap
      ∘ₗ K.rep s) (g := K'.rep s ∘ₗ (gens.symm.trans gens').toLinearMap)
        fun ω v => by simp [hρ, hρ']))
    (LinearMap.congr_fun (gens_ext (gens := gens) (f := (gens.symm.trans gens').toLinearMap ∘ₗ
      K.sign) (g := K'.sign ∘ₗ (gens.symm.trans gens').toLinearMap) fun ω v => by simp [hσ, hσ']))
    fun T z v => by simp [hD, hD']
  exact ⟨f, fun v => by simp [hf]⟩

include hd' in
/-- Koszul complexes with the same differential in degree zero are isomorphic, by a map that is the
identity there. -/
theorem exists_iso_of_gens : ∃ (f : K ⟶ K') (e : (CategoryTheory.Quotient.functor
    (EquivariantFactorization.homotopicOf (S := S) (F := F) (split := false) true)).obj K ≅
      (CategoryTheory.Quotient.functor _).obj K'),
    (CategoryTheory.Quotient.functor _).map f = e.hom ∧
      ∀ v, cochainMap f (constC (gens (1 ⊗ₜ v))) = constC (gens' (1 ⊗ₜ v)) := by
  obtain ⟨f, hf⟩ := exists_hom_gens hg hρ hσ hd hρ' hσ' hQ hF hD hD'
  obtain ⟨f', hf'⟩ := exists_hom_gens hg hρ' hσ' hd' hρ hσ hQ hF hD' hD
  have hid : ∀ (X : MixedFactorization S F) (m : S.cochains X.carrier), cochainMap (𝟙 X) m = m :=
    fun X m => Subtype.ext (act_idField X.sign_sign m.1)
  refine ⟨f, ⟨(CategoryTheory.Quotient.functor _).map f, (CategoryTheory.Quotient.functor _).map f',
    ?_, ?_⟩, rfl, hf⟩
  · rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact CategoryTheory.Quotient.sound _ (homotopic_of_gens_one hg hρ hσ hd hQ hF fun v T z => by
      rw [cochainMap_comp, hf, hf', hid])
  · rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact CategoryTheory.Quotient.sound _ (homotopic_of_gens_one hg hρ' hσ' hd' hQ hF
      fun v T z => by rw [cochainMap_comp, hf', hf, hid])

end Iso

end Complex

end FurtherTheory
