import Canon.Lemmas.FurtherTheory.OblomkovRozansky.CochainMaps

/-!
# Perturbed contractions

An operator on the cochains of a factorization that need not be linear over the functions gives one
that is, by its values on constants.  If the operator contracts the total operator on a subspace up
to terms that raise a finite filtration, each map to the factorization with values in this subspace
that commutes with the totals is a commutator.

## Main results

* `FurtherNotions.KnorrerPush.exists_isFormMap`: the map with given values on constants.
* `FurtherNotions.KnorrerPush.exists_commutator`: the commutator.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace
open FurtherTheory FurtherTheory.EquivariantSplitting

namespace FurtherNotions.KnorrerPush

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}

section Values

variable {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {ρ : Representation ℂ (EquivGroup G n ℓ) W} {σ : W →ₗ[ℂ] W}
  {ρ' : Representation ℂ (EquivGroup G n ℓ) W'} {σ' : W' →ₗ[ℂ] W'} {p : ℤ}

theorem signC_constC (w : W) : signC σ (constC w : S.cochains W) = constC (σ w) := by
  refine Subtype.ext (funext fun T => funext fun z => ?_)
  by_cases hT : T = ∅ <;> simp [Forms.totalSign, Forms.single, hT]

theorem weightC_constC (s : StrongGroup G n ℓ) (w : W) :
    weightC ρ s (constC w : S.cochains W) = constC (ρ (strongIncl G n ℓ s) w) := by
  refine Subtype.ext (funext fun T => funext fun z => ?_)
  by_cases hT : T = ∅ <;> simp [Forms.single, hT]

/-- A homogeneous map from the values to the cochains extends to one that is linear over the
forms. -/
theorem exists_isFormMap (h : IsParityRep R₀ ρ σ) (h' : IsParityRep R₀ ρ' σ')
    {B : W →ₗ[ℂ] S.cochains W'} (hσ : ∀ w, B (σ w) = (-1 : ℂ) ^ p • signC σ' (B w))
    (hρ : ∀ s w, B (ρ (strongIncl G n ℓ s) w) = (s.2.2.2 : ℂ) ^ p • weightC ρ' s (B w)) :
    ∃ A : S.cochains W →ₗ[ℂ] S.cochains W', IsFormMap ⊤ p ρ σ ρ' σ' A ∧
      ∀ w, A (constC w) = B w := by
  let f : S.Field W W' := fun T z =>
    LinearMap.proj z ∘ₗ LinearMap.proj T ∘ₗ (S.cochains W').subtype ∘ₗ B
  have hf : IsHomogeneousFor S ⊤ ρ σ ρ' σ' p f :=
    { regular := fun T w => (B w).2 T
      parity := fun T z w => by
        show σ' ((B w).1 T z) = _ • (B (σ w)).1 T z
        rw [hσ]
        simp only [Submodule.coe_smul, coe_signC, Pi.smul_apply, Forms.totalSign, smul_smul]
        rw [zpow_add₀ (by norm_num), zpow_natCast, mul_mul_mul_comm, neg_one_zpow_mul_self,
          ← mul_pow]
        simp
      equivariant := fun s _ T z w => by
        show (B (ρ _ w)).1 T _ = _ • ρ' _ ((B w).1 T z)
        rw [hρ]
        simp only [Submodule.coe_smul, Pi.smul_apply, coe_weightC, smul_smul]
        rw [monomialWeight, MonoidHom.finsetProd_apply, Units.coe_prod, mul_comm, inv_mul_cancel,
          one_smul] }
  exact ⟨_, isFormMap_actC h h' hf, fun w => Subtype.ext (coe_actC_constC f hf.regular w)⟩

/-- A map that is linear over the forms has its values in a subspace that is stable under the forms
once it has those on the constants there. -/
theorem IsFormLinear.mem {A : S.cochains W →ₗ[ℂ] S.cochains W'} (hA : IsFormLinear p A)
    {K : Submodule ℂ (S.cochains W')} (hext : ∀ a, ∀ m ∈ K, extC a m ∈ K)
    (hmul : ∀ g, ∀ m ∈ K, mulC g m ∈ K) (h : ∀ w, A (constC w) ∈ K) (m : S.cochains W) :
    A m ∈ K := by
  induction m using EquivariantSplitting.cochains_induction with
  | const w => exact h w
  | add m m' hm hm' => exact map_add A m m' ▸ add_mem hm hm'
  | mul g m hm => exact hA.map_mul g m ▸ hmul g _ hm
  | ext a m hm => exact hA.map_ext a m ▸ K.smul_mem _ (hext a _ hm)

end Values

variable {F : S.Point → ℂ} {N P : MixedFactorization S F}
  {s : Module.End ℂ (S.cochains P.carrier)}

/-- If an operator contracts the total operator of `P` on a subspace, up to terms that raise a
finite filtration, then each map with values in this subspace that commutes with the total operators
is the commutator of another one. -/
theorem exists_commutator (hF : F ∈ S.ring) (hσ : ∀ m, s (signC P.sign m) = -signC P.sign (s m))
    (hρ : ∀ g m, s (weightC P.rep g m) = (g.2.2.2 : ℂ)⁻¹ • weightC P.rep g (s m))
    {K : Submodule ℂ (S.cochains P.carrier)} (hK : ∀ a, ∀ m ∈ K, extC a m ∈ K)
    (hK' : ∀ g, ∀ m ∈ K, mulC g m ∈ K) (hKt : ∀ m ∈ K, cochainTotal P m ∈ K) (hs : ∀ m, s m ∈ K)
    {Φ : ℕ → Submodule ℂ (S.cochains P.carrier)} (h₀ : Φ 0 = ⊤) {N₀ : ℕ} (hN₀ : Φ N₀ = ⊥)
    (hΦ : ∀ k a, ∀ m ∈ Φ k, extC a m ∈ Φ k) (hΦ' : ∀ k g, ∀ m ∈ Φ k, mulC g m ∈ Φ k)
    (hsΦ : ∀ k, ∀ m ∈ Φ k, s m ∈ Φ (k + 1))
    (hc : ∀ k, ∀ m ∈ K, m ∈ Φ k →
      m - (cochainTotal P (s m) + s (cochainTotal P m)) ∈ Φ (k + 1)) {p : ℤ}
    {A : S.cochains N.carrier →ₗ[ℂ] S.cochains P.carrier}
    (hA : IsFormMap ⊤ p N.rep N.sign P.rep P.sign A) (hAK : ∀ m, A m ∈ K)
    (hA' : ∀ m, cochainTotal P (A m) = (-1 : ℂ) ^ p • A (cochainTotal N m)) :
    ∃ B : S.cochains N.carrier →ₗ[ℂ] S.cochains P.carrier,
      IsFormMap ⊤ (p - 1) N.rep N.sign P.rep P.sign B ∧ (∀ m, B m ∈ K) ∧
        ∀ m, A m = cochainTotal P (B m) + (-1 : ℂ) ^ p • B (cochainTotal N m) := by
  suffices ∀ k j (A : S.cochains N.carrier →ₗ[ℂ] S.cochains P.carrier), j + k = N₀ →
      IsFormMap ⊤ p N.rep N.sign P.rep P.sign A → (∀ m, A m ∈ K) → (∀ m, A m ∈ Φ j) →
      (∀ m, cochainTotal P (A m) = (-1 : ℂ) ^ p • A (cochainTotal N m)) →
      ∃ B : S.cochains N.carrier →ₗ[ℂ] S.cochains P.carrier,
        IsFormMap ⊤ (p - 1) N.rep N.sign P.rep P.sign B ∧ (∀ m, B m ∈ K) ∧
          ∀ m, A m = cochainTotal P (B m) + (-1 : ℂ) ^ p • B (cochainTotal N m) from
    this N₀ 0 A (zero_add _) hA hAK (fun m => by rw [h₀]; trivial) hA'
  clear! A
  intro k
  induction k with
  | zero =>
    rintro j A rfl - - hA -
    refine ⟨0, ⟨⟨fun a m => by simp, fun g m => by simp⟩, fun m => by simp, fun g _ m => by simp⟩,
      fun m => K.zero_mem, fun m => ?_⟩
    have := hA m
    rw [add_zero] at hN₀
    rw [hN₀, Submodule.mem_bot] at this
    simp [this]
  | succ k ih =>
    intro j A hj hA hAK hAΦ hAt
    have hP := isParityRep_rep P
    have hN := isParityRep_rep N
    have h1 : (-1 : ℂ) ^ (p - 1) = -(-1 : ℂ) ^ p := by
      rw [zpow_sub_one₀ (by norm_num)]
      norm_num
    obtain ⟨B, hB, e⟩ := exists_isFormMap hN hP (p := p - 1) (B := s ∘ₗ A ∘ₗ constC)
      (fun w => by
        simp only [LinearMap.comp_apply]
        rw [← signC_constC, hA.map_sign, map_smul, hσ, h1]
        module)
      fun g w => by
        simp only [LinearMap.comp_apply]
        rw [← weightC_constC, hA.map_weight g trivial, map_smul, hρ, smul_smul,
          zpow_sub_one₀ (Units.ne_zero _)]
    have hBK (m) : B m ∈ K := IsFormLinear.mem hB.toIsFormLinear hK hK' (fun w => e w ▸ hs _) m
    have hBΦ (m) : B m ∈ Φ (j + 1) :=
      IsFormLinear.mem hB.toIsFormLinear (hΦ _) (hΦ' _) (fun w => e w ▸ hsΦ j _ (hAΦ _)) m
    let A' := A + (-1 : ℂ) • (cochainTotal P ∘ₗ B - (-1 : ℂ) ^ (p - 1) • B ∘ₗ cochainTotal N)
    have hA' : IsFormMap ⊤ p N.rep N.sign P.rep P.sign A' := by
      have h := hB.commutator hN hP (isHomogeneousFor_top N.homogeneous)
        (isHomogeneousFor_top P.homogeneous)
      rw [sub_add_cancel] at h
      exact hA.add (h.smul _)
    have eA (m) : A' m = A m - (cochainTotal P (B m) + (-1 : ℂ) ^ p • B (cochainTotal N m)) := by
      simp only [A', LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
        LinearMap.comp_apply, h1]
      module
    have hF₁ (m) : cochainTotal P (cochainTotal P m) = mulC ⟨F, hF⟩ m :=
      Subtype.ext (cochainTotal_cochainTotal P m)
    have hF₂ (m) : cochainTotal N (cochainTotal N m) = mulC ⟨F, hF⟩ m :=
      Subtype.ext (cochainTotal_cochainTotal N m)
    have hA'K (m) : A' m ∈ K := by
      rw [eA]
      exact sub_mem (hAK m) (add_mem (hKt _ (hBK m)) (K.smul_mem _ (hBK _)))
    have hA'Φ (m) : A' m ∈ Φ (j + 1) := by
      refine IsFormLinear.mem hA'.toIsFormLinear (hΦ _) (hΦ' _) (fun w => ?_) m
      have h₁ := hc j _ (hAK (constC w)) (hAΦ _)
      have h₂ := hsΦ j _ (hAΦ (cochainTotal N (constC w)))
      have h₃ := hBΦ (cochainTotal N (constC w))
      rw [hAt, map_smul] at h₁
      have := add_mem h₁ ((Φ (j + 1)).smul_mem ((-1 : ℂ) ^ p) (sub_mem h₂ h₃))
      convert this using 1
      rw [eA, e]
      simp only [LinearMap.comp_apply]
      module
    have hA't (m) : cochainTotal P (A' m) = (-1 : ℂ) ^ p • A' (cochainTotal N m) := by
      rw [eA, eA, map_sub, map_add, map_smul, hF₁, hAt, hF₂, hB.map_mul, smul_sub, smul_add,
        smul_smul, neg_one_zpow_mul_self, one_smul]
      abel
    obtain ⟨B', hB', hB'K, e'⟩ := ih (j + 1) A' (by omega) hA' hA'K hA'Φ hA't
    refine ⟨B + B', hB.add hB', fun m => add_mem (hBK m) (hB'K m), fun m => ?_⟩
    have := (eA m).symm.trans (e' m)
    rw [sub_eq_iff_eq_add] at this
    rw [this, LinearMap.add_apply, LinearMap.add_apply, map_add]
    module

end FurtherNotions.KnorrerPush

end
