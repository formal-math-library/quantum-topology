import Canon.Lemmas.GarsideBaxter.QChar.LWeight
import Canon.Lemmas.GarsideBaxter.QChar.TensorWeight
import Canon.Lemmas.GarsideBaxter.QChar.Triangular
import Canon.Lemmas.GarsideBaxter.QChar.TriangularTensor

/-!
# The q-character of a tensor product

In each weight space of a tensor product of two objects of category `O` the modes `φ^+_{i,n}`
have the spectrum of the products of the series of the factors, so the q-character of the tensor
product is the product of the q-characters.

## Main statements

* `GarsideBaxter.QChar.qCharacter_of_isTensorProduct`.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine
open QuantumGroup.QuantumAffine.Borel (IsCategoryO)
open scoped ModuleCat

namespace GarsideBaxter.QChar

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

open scoped Classical in
/-- The weight of the constant terms of a family of series, one at a zero constant term. -/
noncomputable def constantWeight {I : Type} (Ψ : I → PowerSeries ℂ) : I → ℂˣ :=
  fun i => if h : PowerSeries.constantCoeff (Ψ i) = 0 then 1 else Units.mk0 _ h

/-- The weight of invertible constant terms. -/
theorem constantWeight_eq {I : Type} {Ψ : I → PowerSeries ℂ} {ω : I → ℂˣ}
    (h : ∀ i, PowerSeries.constantCoeff (Ψ i) = (ω i : ℂ)) : constantWeight Ψ = ω :=
  funext fun i => Units.ext <| by
    rw [constantWeight, dif_neg ((h i).trans_ne (ω i).ne_zero), Units.val_mk0, h]

variable (hφ : ∀ (i : I) (m : ℕ), toLoop C q (phi C q 1 i m) ∈ borel C q)
include hφ

/-- A nonzero eigenspace of the modes lies in the weight space of its constant terms. -/
theorem phiSpace_le_constantWeight {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module (borel C q) V] [IsScalarTower ℂ (borel C q) V] (hV : IsCategoryO C q V)
    {Ψ : I → PowerSeries ℂ} (hΨ : phiSpace C q V Ψ ≠ ⊥) :
    (∀ i, PowerSeries.constantCoeff (Ψ i) = (constantWeight Ψ i : ℂ)) ∧
      phiSpace C q V Ψ ≤ Borel.weightSpace C q V (constantWeight Ψ) := by
  obtain ⟨ω, hω, hle⟩ := exists_weight_of_lWeightSpace_ne_bot hφ hV (Ψ := Ψ)
    (by rwa [lWeightSpace_eq_phiSpace hφ hV])
  rw [constantWeight_eq hω]
  exact ⟨hω, (lWeightSpace_eq_phiSpace hφ hV Ψ).ge.trans hle⟩

variable {M N T : ModuleCat.{0} (borel C q)}

/-- Finitely many pairs of ℓ-weights of two objects of category `O` have a given weight. -/
theorem finite_setOf_lWeight_pair (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (hM : IsCategoryO C q M) (hN : IsCategoryO C q N) (ν : I → ℂˣ) :
    {p : (I → PowerSeries ℂ) × (I → PowerSeries ℂ) | (phiSpace C q N p.1 ≠ ⊥ ∧
      phiSpace C q M p.2 ≠ ⊥) ∧ constantWeight p.1 * constantWeight p.2 = ν}.Finite := by
  refine ((finite_setOf_weight_pair hC hq hM hN ν).biUnion fun w _ =>
    (finite_setOf_lWeightSpace_ne_bot hφ hN w.1).prod
      (finite_setOf_lWeightSpace_ne_bot hφ hM w.2)).subset ?_
  rintro p ⟨⟨h1, h2⟩, hw⟩
  obtain ⟨hc1, hle1⟩ := phiSpace_le_constantWeight hφ hN h1
  obtain ⟨hc2, hle2⟩ := phiSpace_le_constantWeight hφ hM h2
  exact Set.mem_biUnion (x := (constantWeight p.1, constantWeight p.2))
    ⟨hw, ne_bot_of_le_ne_bot h1 hle1, ne_bot_of_le_ne_bot h2 hle2⟩
    ⟨⟨(lWeightSpace_eq_phiSpace hφ hN _).trans_ne h1, hc1⟩,
      ⟨(lWeightSpace_eq_phiSpace hφ hM _).trans_ne h2, hc2⟩⟩

/-- The eigenspaces of the modes span an object of category `O`. -/
theorem iSup_phiSpace_eq_top (hM : IsCategoryO C q M) : ⨆ Ψ, phiSpace C q M Ψ = ⊤ :=
  (iSup_congr fun Ψ => (lWeightSpace_eq_phiSpace hφ hM Ψ).symm).trans
    (iSup_lWeightSpace_eq_top hφ hM)

/-- The modes preserve their eigenspaces. -/
theorem phiPlus_mem_phiSpace (Ψ : I → PowerSeries ℂ) (x : I × ℕ) {v : M}
    (hv : v ∈ phiSpace C q M Ψ) :
    GarsideBaxter.Borel.phiPlus C q M x.1 x.2 v ∈ phiSpace C q M Ψ :=
  (Submodule.mem_iInf _).2 fun y =>
    End.mapsTo_maxGenEigenspace_of_comm (commute_phiPlus hφ (V := M) y x) _
      ((Submodule.mem_iInf _).1 hv y)

/-- A weight space of the first factor, tensored, is spanned by the eigenspaces of its weight. -/
theorem range_map_weightSpace_le (hM : IsCategoryO C q M) (hN : IsCategoryO C q N)
    (b : I → ℂˣ) :
    LinearMap.range (TensorProduct.map (Borel.weightSpace C q N b).subtype
        (LinearMap.id : M →ₗ[ℂ] M)) ≤
      ⨆ p ∈ {p : (I → PowerSeries ℂ) × (I → PowerSeries ℂ) | (phiSpace C q N p.1 ≠ ⊥ ∧
          phiSpace C q M p.2 ≠ ⊥) ∧ constantWeight p.1 = b},
        LinearMap.range (mapIncl (phiSpace C q N p.1) (phiSpace C q M p.2)) := by
  have h1 : LinearMap.range (TensorProduct.map (Borel.weightSpace C q N b).subtype
      (LinearMap.id : M →ₗ[ℂ] M)) ≤ LinearMap.range (mapIncl
        (⨆ Ψ, Borel.weightSpace C q N b ⊓ GarsideBaxter.Borel.lWeightSpace C q N Ψ)
        (⨆ Ψ, phiSpace C q M Ψ)) := by
    rw [iSup_weightSpace_inf_lWeightSpace hφ hN, iSup_phiSpace_eq_top hφ hM]
    exact range_map_mono le_rfl (by simp)
  refine h1.trans ?_
  rw [range_mapIncl_iSup]
  refine iSup₂_le fun Ψ Ψ' => ?_
  by_cases h : Borel.weightSpace C q N b ⊓ GarsideBaxter.Borel.lWeightSpace C q N Ψ = ⊥ ∨
      phiSpace C q M Ψ' = ⊥
  · rw [range_mapIncl_eq_bot h]
    exact bot_le
  · push Not at h
    have hb := constantWeight_eq ((weightSpace_inf_lWeightSpace hφ hN).resolve_left h.1)
    have hle : Borel.weightSpace C q N b ⊓ GarsideBaxter.Borel.lWeightSpace C q N Ψ ≤
        phiSpace C q N Ψ := inf_le_right.trans_eq (lWeightSpace_eq_phiSpace hφ hN Ψ)
    exact le_iSup₂_of_le (Ψ, Ψ') ⟨⟨ne_bot_of_le_ne_bot h.1 hle, h.2⟩, hb⟩
      (range_mapIncl_mono hle le_rfl)

omit hφ [Fintype I] [DecidableEq I] in
/-- The Cauchy product of the coefficients is that of the product of the series. -/
theorem cauchy_coeff (Ψ Ψ' : I → PowerSeries ℂ) :
    cauchy (fun x => PowerSeries.coeff x.2 (Ψ x.1)) (fun x => PowerSeries.coeff x.2 (Ψ' x.1)) =
      fun x : I × ℕ => PowerSeries.coeff x.2 ((Ψ * Ψ') x.1) :=
  funext fun x => by simp [cauchy, PowerSeries.coeff_mul]

/-- A product of eigenspaces lies over the weight of the product of their constant terms. -/
theorem range_mapIncl_phiSpace_le (hM : IsCategoryO C q M) (hN : IsCategoryO C q N)
    (φ : N ⊗[ℂ] M ≃ₗ[ℂ] T)
    (hk : ∀ i (n : N) (m : M), Borel.k C q 1 i • φ (n ⊗ₜ m) =
      φ ((Borel.k C q 1 i • n) ⊗ₜ (Borel.k C q 1 i • m)))
    {p : (I → PowerSeries ℂ) × (I → PowerSeries ℂ)}
    (hp : phiSpace C q N p.1 ≠ ⊥ ∧ phiSpace C q M p.2 ≠ ⊥) :
    LinearMap.range (mapIncl (phiSpace C q N p.1) (phiSpace C q M p.2)) ≤
      (Borel.weightSpace C q T (constantWeight p.1 * constantWeight p.2)).comap
        (φ : N ⊗[ℂ] M →ₗ[ℂ] T) := fun _ hz =>
  map_range_mapIncl_le_weightSpace hk _ _ ⟨_, range_mapIncl_mono
    (phiSpace_le_constantWeight hφ hN hp.1).2 (phiSpace_le_constantWeight hφ hM hp.2).2 hz, rfl⟩

/-- **The ℓ-weight spaces of a tensor product.** -/
theorem finrank_phiSpace_of_isTensorProduct (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) (hM : IsCategoryO C q M) (hN : IsCategoryO C q N)
    (h : Borel.IsTensorProduct C q ![M, N] T) {Φ : I → PowerSeries ℂ} {ν : I → ℂˣ}
    (hν : ∀ i, PowerSeries.constantCoeff (Φ i) = (ν i : ℂ))
    [DecidablePred fun p : (I → PowerSeries ℂ) × (I → PowerSeries ℂ) => p.1 * p.2 = Φ] :
    finrank ℂ (phiSpace C q T Φ) =
      ∑ p ∈ (finite_setOf_lWeight_pair hφ hC hq hM hN ν).toFinset with p.1 * p.2 = Φ,
        finrank ℂ (phiSpace C q N p.1) * finrank ℂ (phiSpace C q M p.2) := by
  classical
  obtain ⟨φ, ρ, hρ, hkk, hee, he0⟩ := exists_tensorAction h
  have hk : ∀ i (n : N) (m : M), Borel.k C q 1 i • φ (n ⊗ₜ m) =
      φ ((Borel.k C q 1 i • n) ⊗ₜ (Borel.k C q 1 i • m)) := fun i n m => by
    rw [← hρ, hkk, TensorProduct.map_tmul]
    rfl
  have hT : (⨆ ω, Borel.weightSpace C q T ω) = ⊤ :=
    (weightSpace_eq_iSup_of_isTensorProduct hk hM.1 hN.1).1
  obtain ⟨H, hH⟩ := exists_weightHeight (C := C) hC hq
  set f : I × ℕ → End ℂ (N ⊗[ℂ] M) := fun x => ρ (phiBorel hφ x)
  set E := fun p : (I → PowerSeries ℂ) × (I → PowerSeries ℂ) =>
    LinearMap.range (mapIncl (phiSpace C q N p.1) (phiSpace C q M p.2))
  set S := (finite_setOf_lWeight_pair hφ hC hq hM hN ν).toFinset
  have hmemS : ∀ p, p ∈ S ↔ (phiSpace C q N p.1 ≠ ⊥ ∧ phiSpace C q M p.2 ≠ ⊥) ∧
      constantWeight p.1 * constantWeight p.2 = ν := fun p => Set.Finite.mem_toFinset _
  have hfx : ∀ x z, φ (f x z) = GarsideBaxter.Borel.phiPlus C q T x.1 x.2 (φ z) := fun x z => by
    rw [phiPlus_eq hφ x]
    exact hρ _ z
  have hweight : ∀ p ∈ S, E p ≤ (Borel.weightSpace C q T ν).comap (φ : N ⊗[ℂ] M →ₗ[ℂ] T) :=
    fun p hp => ((hmemS p).1 hp).2 ▸ range_mapIncl_phiSpace_le hφ hM hN φ hk ((hmemS p).1 hp).1
  have hsep : ∀ (P : Set ((I → PowerSeries ℂ) × (I → PowerSeries ℂ))) z,
      (∀ p ∈ P, phiSpace C q N p.1 ≠ ⊥ ∧ phiSpace C q M p.2 ≠ ⊥) → z ∈ ⨆ p ∈ P, E p →
      φ z ∈ Borel.weightSpace C q T ν → z ∈ ⨆ p ∈ {p | p ∈ S ∧ p ∈ P}, E p := by
    intro P z hP hz hzT
    have h1 := mem_biSup_of_apply_mem (E := E) (f := (φ : N ⊗[ℂ] M →ₗ[ℂ] T))
      (GarsideBaxter.Borel.iSupIndep_weightSpace C q T) φ.injective
      (fun p => constantWeight p.1 * constantWeight p.2)
      (fun p hp => range_mapIncl_phiSpace_le hφ hM hN φ hk (hP p hp)) ν hz hzT
    have h2 : (⨆ p ∈ {p | p ∈ P ∧ constantWeight p.1 * constantWeight p.2 = ν}, E p) ≤
        ⨆ p ∈ {p | p ∈ S ∧ p ∈ P}, E p :=
      biSup_mono fun p hp => ⟨(hmemS p).2 ⟨hP p hp.1, hp.2⟩, hp.1⟩
    exact h2 h1
  -- the sum of the products of weight `ν` is the weight space
  have hU : (⨆ p : S, E p.1) =
      (Borel.weightSpace C q T ν).comap (φ : N ⊗[ℂ] M →ₗ[ℂ] T) := by
    refine le_antisymm (iSup_le fun p => hweight p.1 p.2) fun z hz => ?_
    have htop : z ∈ ⨆ p ∈ {p : (I → PowerSeries ℂ) × (I → PowerSeries ℂ) |
        phiSpace C q N p.1 ≠ ⊥ ∧ phiSpace C q M p.2 ≠ ⊥}, E p := by
      refine (iSup_le fun p => ?_ : (⨆ p, E p) ≤ _)
        ((iSup_range_mapIncl_eq_top (iSup_phiSpace_eq_top hφ hN)
          (iSup_phiSpace_eq_top hφ hM)).symm ▸ Submodule.mem_top)
      by_cases hb : phiSpace C q N p.1 = ⊥ ∨ phiSpace C q M p.2 = ⊥
      · exact (range_mapIncl_eq_bot hb).le.trans bot_le
      · push Not at hb
        exact le_iSup₂_of_le p hb le_rfl
    exact (iSup₂_le fun p hp => le_iSup_of_le (⟨p, hp.1⟩ : S) le_rfl :
      (⨆ p ∈ {p | p ∈ S ∧ p ∈ {p : (I → PowerSeries ℂ) × (I → PowerSeries ℂ) |
        phiSpace C q N p.1 ≠ ⊥ ∧ phiSpace C q M p.2 ≠ ⊥}}, E p) ≤ _)
      (hsep _ z (fun _ hp => hp) htop hz)
  -- the triangularity
  have htri : ∀ p ∈ S, ∀ x, ∀ z ∈ E p,
      f x z - cauchyMap (fun y => GarsideBaxter.Borel.phiPlus C q N y.1 y.2)
          (fun y => GarsideBaxter.Borel.phiPlus C q M y.1 y.2) x z ∈
        ⨆ p' ∈ {p' | p' ∈ S ∧ H (constantWeight p.1) < H (constantWeight p'.1)}, E p' := by
    intro p hp x z hz
    have hzN : z ∈ LinearMap.range (TensorProduct.map
        (Borel.weightSpace C q N (constantWeight p.1)).subtype LinearMap.id) :=
      range_map_mono (by simpa using (phiSpace_le_constantWeight hφ hN ((hmemS p).1 hp).1.1).2)
        (by simp) hz
    have h1 : f x z - cauchyMap (fun y => GarsideBaxter.Borel.phiPlus C q N y.1 y.2)
          (fun y => GarsideBaxter.Borel.phiPlus C q M y.1 y.2) x z ∈
        ⨆ p' ∈ {p' : (I → PowerSeries ℂ) × (I → PowerSeries ℂ) | (phiSpace C q N p'.1 ≠ ⊥ ∧
          phiSpace C q M p'.2 ≠ ⊥) ∧ H (constantWeight p.1) < H (constantWeight p'.1)}, E p' := by
      refine (iSup₂_le fun b hb => (range_map_weightSpace_le hφ hM hN b).trans
        (biSup_mono fun p' hp' => ⟨hp'.1, hp'.2.symm ▸ hb⟩) :
          (⨆ b ∈ {b : I → ℂˣ | H (constantWeight p.1) < H b}, LinearMap.range
            (TensorProduct.map (Borel.weightSpace C q N b).subtype LinearMap.id)) ≤ _) ?_
      rw [cauchyMap, LinearMap.sum_apply]
      exact exists_triangular_phi hC hind hq hH ρ hkk hee he0 x.1 x.2 (hφ x.1 x.2) _ hzN
    have h2 : φ (f x z - cauchyMap (fun y => GarsideBaxter.Borel.phiPlus C q N y.1 y.2)
        (fun y => GarsideBaxter.Borel.phiPlus C q M y.1 y.2) x z) ∈
          Borel.weightSpace C q T ν := by
      rw [map_sub, hfx]
      exact sub_mem (phiPlus_mem_weightSpace hφ x (hweight p hp hz))
        (hweight p hp (cauchyMap_apply_mem (fun y _ => phiPlus_mem_phiSpace hφ p.1 y)
          (fun y _ => phiPlus_mem_phiSpace hφ p.2 y) x hz))
    exact SetLike.le_def.1 (biSup_mono (f := E) fun p' hp' => ⟨hp'.1, hp'.2.2⟩)
      (hsep _ _ (fun _ hp' => hp'.1) h1 h2)
  -- the eigenspace in `T`
  have hmap : (⨅ x, (f x).maxGenEigenspace (PowerSeries.coeff x.2 (Φ x.1))).map
      (φ : N ⊗[ℂ] M →ₗ[ℂ] T) = phiSpace C q T Φ := by
    refine le_antisymm ?_ fun z hz => ⟨φ.symm z, ?_, φ.apply_symm_apply z⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact End.apply_mem_iInf_maxGenEigenspace (S := ⊤) _ (fun _ _ _ => Submodule.mem_top)
        (fun x v _ => hfx x v) ⟨hz, Submodule.mem_top⟩
    · exact End.apply_mem_iInf_maxGenEigenspace (S := ⊤) (φ.symm : T →ₗ[ℂ] N ⊗[ℂ] M)
        (fun _ _ _ => Submodule.mem_top) (fun x v _ => φ.injective (by simp [hfx]))
        ⟨hz, Submodule.mem_top⟩
  have key := finrank_inf_iInf_maxGenEigenspace_of_triangular_tensor
    (A := phiSpace C q N) (B := phiSpace C q M)
    (r := fun (Ψ : I → PowerSeries ℂ) x => PowerSeries.coeff x.2 (Ψ x.1))
    (r' := fun (Ψ : I → PowerSeries ℂ) x => PowerSeries.coeff x.2 (Ψ x.1))
    (commute_phiPlus hφ (V := N)) (commute_phiPlus hφ (V := M))
    (iSupIndep_phiSpace hφ) (iSup_phiSpace_eq_top hφ hN)
    (iSupIndep_phiSpace hφ) (iSup_phiSpace_eq_top hφ hM)
    (finiteDimensional_phiSpace hφ hN) (finiteDimensional_phiSpace hφ hM)
    (fun Ψ x _ => phiPlus_mem_phiSpace hφ Ψ x) (fun Ψ x _ => phiPlus_mem_phiSpace hφ Ψ x)
    (fun _ => le_rfl) (fun _ => le_rfl) (f := f) (fun x y => (commute_phiBorel hφ x y).map ρ) S
    (fun Ψ => H (constantWeight Ψ)) htri (fun x => PowerSeries.coeff x.2 (Φ x.1))
  have hiff : ∀ p : (I → PowerSeries ℂ) × (I → PowerSeries ℂ),
      (cauchy (fun x => PowerSeries.coeff x.2 (p.1 x.1))
        (fun x => PowerSeries.coeff x.2 (p.2 x.1)) =
          fun x : I × ℕ => PowerSeries.coeff x.2 (Φ x.1)) ↔ p.1 * p.2 = Φ := fun p => by
    rw [cauchy_coeff]
    exact ⟨fun he => funext fun i => PowerSeries.ext fun n => congrFun he (i, n),
      fun he => by rw [he]⟩
  rw [← Finset.filter_congr fun p _ => hiff p, ← key, hU, ← LinearEquiv.finrank_map_eq φ,
    Submodule.map_inf _ φ.injective, hmap, Submodule.map_comap_eq_of_surjective φ.surjective]
  exact LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _
    (inf_eq_right.2 (phiSpace_le_weightSpace hφ hT hν)).symm)

omit hφ in
/-- **The q-character of a tensor product is the product of the q-characters.** -/
theorem qCharacter_of_isTensorProduct (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) (hM : IsCategoryO C q M) (hN : IsCategoryO C q N)
    (h : Borel.IsTensorProduct C q ![M, N] T) :
    GarsideBaxter.Borel.qCharacter C q T = GarsideBaxter.Borel.lCharacterMul
      (GarsideBaxter.Borel.qCharacter C q M) (GarsideBaxter.Borel.qCharacter C q N) := by
  classical
  have hφ : ∀ (i : I) (m : ℕ), toLoop C q (phi C q 1 i m) ∈ borel C q := fun i m =>
    GarsideBaxter.Borel.phi_mem_borel hC hind hq i m
  obtain ⟨φ, ρ, hρ, hkk, -, -⟩ := exists_tensorAction h
  have hT : IsCategoryO C q T := isCategoryO_of_isTensorProduct (φ := φ) (fun i n m => by
    rw [← hρ, hkk, TensorProduct.map_tmul]; rfl) hC hq hM hN
  have hdim : ∀ (V : ModuleCat.{0} (borel C q)), IsCategoryO C q V → ∀ Ψ,
      GarsideBaxter.Borel.qCharacter C q V Ψ = finrank ℂ (phiSpace C q V Ψ) := fun V hV Ψ => by
    rw [GarsideBaxter.Borel.qCharacter, lWeightSpace_eq_phiSpace hφ hV]
  funext Φ
  rw [hdim T hT, GarsideBaxter.Borel.lCharacterMul]
  have hne : ∀ {V : ModuleCat.{0} (borel C q)}, IsCategoryO C q V → ∀ {Ψ},
      GarsideBaxter.Borel.qCharacter C q V Ψ ≠ 0 → phiSpace C q V Ψ ≠ ⊥ := fun {V} hV Ψ hx h0 =>
    hx (by rw [hdim V hV, h0, finrank_bot, Nat.cast_zero])
  by_cases h0 : ∀ i, PowerSeries.constantCoeff (Φ i) ≠ 0
  · set ν : I → ℂˣ := fun i => Units.mk0 _ (h0 i)
    rw [finrank_phiSpace_of_isTensorProduct hφ hC hind hq hM hN h (ν := ν) fun i => rfl,
      finsum_eq_sum_of_support_subset
        (s := ((finite_setOf_lWeight_pair hφ hC hq hM hN ν).toFinset.filter
          fun p => p.1 * p.2 = Φ).image Prod.swap)]
    · rw [Finset.sum_image Prod.swap_injective.injOn, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Prod.fst_swap, Prod.snd_swap, if_pos ((mul_comm _ _).trans (Finset.mem_filter.1 hp).2),
        hdim M hM, hdim N hN, Nat.cast_mul, mul_comm]
    · intro p hp
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall, mul_eq_zero,
        not_or] at hp
      obtain ⟨hprod, h1, h2⟩ := hp
      obtain ⟨hc1, -⟩ := phiSpace_le_constantWeight hφ hM (hne hM h1)
      obtain ⟨hc2, -⟩ := phiSpace_le_constantWeight hφ hN (hne hN h2)
      refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(p.2, p.1), Finset.mem_filter.2
        ⟨(Set.Finite.mem_toFinset _).2 ⟨⟨hne hN h2, hne hM h1⟩, funext fun i => Units.ext ?_⟩,
          (mul_comm _ _).trans hprod⟩, rfl⟩)
      rw [Pi.mul_apply, Units.val_mul, ← hc2, ← hc1, Units.val_mk0, ← hprod, Pi.mul_apply,
        map_mul, mul_comm]
  · push Not at h0
    obtain ⟨i, hi⟩ := h0
    rw [phiSpace_eq_bot_of_constantCoeff hφ hT.1 hi, finrank_bot, Nat.cast_zero,
      finsum_eq_zero_of_forall_eq_zero]
    intro p
    rw [ite_eq_right_iff]
    intro hprod
    by_contra hne'
    rw [mul_eq_zero, not_or] at hne'
    obtain ⟨hc1, -⟩ := phiSpace_le_constantWeight hφ hM (hne hM hne'.1)
    obtain ⟨hc2, -⟩ := phiSpace_le_constantWeight hφ hN (hne hN hne'.2)
    rw [← hprod, Pi.mul_apply, map_mul, hc1, hc2] at hi
    exact mul_ne_zero (Units.ne_zero _) (Units.ne_zero _) hi

end GarsideBaxter.QChar
