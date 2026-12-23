import Canon.Lemmas.FurtherTheory.EquivariantResolution.StrictTarget

/-!
# The field of a map of resolutions

The composite of a map of resolutions with the projection to the second module is a field of
operators.  If the second factorization has no corrections, this is compatible with the
differentials.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace TensorProduct

namespace FurtherTheory.EquivariantResolution

open EquivariantSplitting (IsHomogeneousFor weightGroup)

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {graded : Bool} {X Y : MixedFactorization S F graded} {p : ℤ}

theorem resCounit_resParity (t : Resolved X) :
    resCounit X (resParity X t) = sectionParity X (resCounit X t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul v m =>
    have h : resParity X (v ⊗ₜ m) = degreeSign v ⊗ₜ sectionParity X m := rfl
    rw [h, resCounit_tmul, resCounit_tmul, counit_degreeSign, map_smul]

theorem resCounit_resMul (r : S.ring) (t : Resolved X) :
    resCounit X (resMul X r t) = sectionMul X r (resCounit X t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul v m => rw [resMul, LinearMap.lTensor_tmul, resCounit_tmul, resCounit_tmul, map_smul]

theorem resCounit_resWeight (s : StrongGroup G n ℓ) (t : Resolved X) :
    resCounit X (resWeight X s t) = sectionWeight X s (resCounit X t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul v m =>
    rw [resWeight, TensorProduct.map_tmul, resCounit_tmul, resCounit_tmul, counit_chainWeight,
      map_smul]

/-- The composite of a map of resolutions with the projection comes from a homogeneous field. -/
theorem IsResolvedMap.exists_field {Ψ : Resolved X →ₗ[ℂ] Resolved Y} (h : IsResolvedMap X Y p Ψ)
    (q : ℕ) : ∃ (f : S.Field X.carrier Y.carrier)
      (hf : IsHomogeneousFor S (weightGroup G n ℓ graded) X.rep X.sign Y.rep Y.sign p f),
      fieldForm f hf.regular = valueForm q (resCounit Y ∘ₗ Ψ) := by
  let θ : MapForm X Y := valueForm q (resCounit Y ∘ₗ Ψ)
  have hθ : ∀ T m, θ T () m = (-1 : ℂ) ^ (q * T.card) • resCounit Y (Ψ (monomial T ⊗ₜ m)) :=
    fun _ _ => rfl
  let c : X.carrier →ₗ[ℂ] regularMaps S.ring X.carrier :=
    { toFun := fun w => ⟨fun _ => w, const_mem_regularMaps w⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let f : S.Field X.carrier Y.carrier := fun T z =>
    { toFun := fun w => (θ T () (c w)).1 z
      map_add' := fun w w' => by simp
      map_smul' := fun a w => by simp }
  have hf : IsHomogeneousFor S (weightGroup G n ℓ graded) X.rep X.sign Y.rep Y.sign p f :=
    { regular := fun T w => (θ T () (c w)).2
      parity := fun T z w => by
        have e : sectionParity Y (θ T () (c w)) =
            (-1 : ℂ) ^ (p + T.card) • θ T () (c (X.sign w)) := by
          have e₁ : c (X.sign w) = sectionParity X (c w) := rfl
          rw [hθ, hθ, map_smul, ← resCounit_resParity, h.parity, totalParity_monomial, map_smul,
            map_smul, map_smul, smul_smul, smul_smul, smul_smul, zpow_add₀ (by norm_num),
            zpow_natCast, e₁]
          congr 1
          ring
        exact congrFun (congrArg Subtype.val e) z
      equivariant := fun s hs T z w => by
        have e : θ T () (c (X.rep (strongIncl G n ℓ s) w)) =
            ((monomialWeight G T s : ℂ) * (s.2.2.2 : ℂ) ^ p) •
              sectionWeight Y s (θ T () (c w)) := by
          have e₁ := h.weight s hs (monomial T ⊗ₜ c w)
          have e₂ : resWeight X s (monomial T ⊗ₜ c w) = (monomialWeight G T s : ℂ)⁻¹ •
              monomial T ⊗ₜ c (X.rep (strongIncl G n ℓ s) w) := by
            rw [resWeight, TensorProduct.map_tmul, chainWeight_monomial, TensorProduct.smul_tmul']
            rfl
          rw [e₂, map_smul, inv_smul_eq_iff₀ (Units.ne_zero _)] at e₁
          rw [hθ, hθ, e₁, map_smul, map_smul, map_smul, resCounit_resWeight, smul_smul, smul_smul,
            smul_smul]
          congr 1
          ring
        have e' := congrFun (congrArg Subtype.val e) (strongIncl G n ℓ s • z)
        have e₁ : Y.rep (strongIncl G n ℓ s) ((θ T () (c w)).1 ((strongIncl G n ℓ s)⁻¹ •
            strongIncl G n ℓ s • z)) = Y.rep (strongIncl G n ℓ s) ((θ T () (c w)).1 z) := by
          rw [inv_smul_smul]
        exact e'.trans (congrArg (((monomialWeight G T s : ℂ) * (s.2.2.2 : ℂ) ^ p) • ·) e₁) }
  refine ⟨f, hf, ?_⟩
  funext T u
  refine LinearMap.ext fun m => Subtype.ext (funext fun z => ?_)
  obtain ⟨m, hm⟩ := m
  suffices e : ∃ hm : m ∈ regularMaps S.ring X.carrier,
      (θ T () (c (m z))).1 z = (θ T () ⟨m, hm⟩).1 z from e.2
  refine regularMaps_induction (P := fun m => ∃ hm : m ∈ regularMaps S.ring X.carrier,
    (θ T () (c (m z))).1 z = (θ T () ⟨m, hm⟩).1 z) hm (fun a ha v => ?_)
      fun m m' ⟨hm, e⟩ ⟨hm', e'⟩ => ?_
  · refine ⟨smul_vec_mem_regularMaps ha v, ?_⟩
    have e₁ : θ T () (sectionMul X ⟨a, ha⟩ (c v)) = sectionMul Y ⟨a, ha⟩ (θ T () (c v)) := by
      have e₂ := h.mul ⟨a, ha⟩ (monomial T ⊗ₜ c v)
      rw [hθ, hθ, map_smul, ← resCounit_resMul, ← e₂]
      rfl
    refine Eq.trans ?_ (congrFun (congrArg Subtype.val e₁) z).symm
    rw [map_smul, map_smul]
    rfl
  · refine ⟨Submodule.add_mem _ hm hm', ?_⟩
    have e₁ := map_add (θ T ()) ⟨m, hm⟩ ⟨m', hm'⟩
    refine Eq.trans ?_ (congrFun (congrArg Subtype.val e₁) z).symm
    rw [Pi.add_apply, map_add, map_add]
    exact congrArg₂ (· + ·) e e'

/-- The projection of the map of resolutions of a form. -/
theorem valueForm_resCounit_resMap (k : ℕ) (f : MapForm X Y) :
    valueForm k (resCounit Y ∘ₗ resMap k f) = f := by
  funext T u
  refine LinearMap.ext fun m => ?_
  show (-1 : ℂ) ^ (k * T.card) • resCounit Y (resMap k f (monomial T ⊗ₜ m)) = f T () m
  rw [formMap_monomial _ _ (sectionParity_sectionParity Y), map_sum,
    Finset.sum_eq_single_of_mem ∅ (Finset.empty_mem_powerset T) fun U _ hU => ?_]
  · rw [map_smul, resCounit_tmul, counit_monomial_empty, Finset.sdiff_empty]
    simp [smul_smul, ← mul_pow]
  · have h : counit n ℓ (monomial U) = 0 := by simp [counit, monomial, hU.symm]
    rw [map_smul, resCounit_tmul, h, zero_smul, smul_zero]

/-- The equation of a field with the total differentials, from its form. -/
theorem commutator_of_commForm {f g : S.Field X.carrier Y.carrier}
    (hf : S.IsTorusHomogeneous X.rep X.sign Y.rep Y.sign p f)
    (hg : ∀ T w, (fun z => g T z w) ∈ regularMaps S.ring Y.carrier)
    (h : commForm X Y p (fieldForm f hf.1) = fieldForm g hg)
    {m : Finset (Root n ℓ) → S.Point → X.carrier} (hm : m ∈ S.cochains X.carrier) :
    Y.total (S.act X.sign Y.sign f m) - (-1 : ℂ) ^ p • S.act X.sign Y.sign f (X.total m) =
      S.act X.sign Y.sign g m := by
  have e := points_commutator hf fun T _ => ⟨m T, hm T⟩
  exact e.symm.trans ((congrArg (fun θ => points (evalForm _ _ θ _)) h).trans
    (act_points g hg fun T _ => ⟨m T, hm T⟩).symm)

/-- The projection of a commutator with the total differentials, for a strict factorization. -/
theorem IsResolvedMap.commForm_eq (hY : ∀ T : Finset (Root n ℓ), T ≠ ∅ → Y.diff T = 0)
    {Ψ : Resolved X →ₗ[ℂ] Resolved Y} (h : IsResolvedMap X Y p Ψ) {q : ℕ}
    (hq : (-1 : ℂ) ^ p = (-1) ^ q) : commForm X Y q (valueForm q (resCounit Y ∘ₗ Ψ)) =
      valueForm (q + 1) (resCounit Y ∘ₗ (resTotal Y ∘ₗ Ψ - (-1 : ℂ) ^ q • Ψ ∘ₗ resTotal X)) := by
  obtain ⟨f, hf, hfθ⟩ := h.exists_field q
  have hθ := (isResolvedMap_formMap hf (k := q)).parity
  rw [hfθ, hq] at hθ
  have h₀ : resCounit Y ∘ₗ resMap q (valueForm q (resCounit Y ∘ₗ Ψ)) = resCounit Y ∘ₗ Ψ :=
    eq_of_valueForm (y := sectionRoot Y) (k := q)
      (fun a t => (congrArg (resCounit Y) (resMap_root q _ a t)).trans (resCounit_resRoot a _))
      (fun a t => (congrArg (resCounit Y) (h.root a t)).trans (resCounit_resRoot a _))
      (valueForm_resCounit_resMap q _)
  rw [← valueForm_resCounit_resMap (q + 1) (commForm X Y q _), ← resTotal_comp_resMap hθ]
  congr 1
  refine LinearMap.ext fun t => ?_
  have h₁ := LinearMap.congr_fun h₀
  simp only [LinearMap.comp_apply] at h₁
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul,
    resCounit_resTotal hY, h₁]

end FurtherTheory.EquivariantResolution
