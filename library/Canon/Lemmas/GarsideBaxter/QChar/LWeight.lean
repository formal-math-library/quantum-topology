import Canon.GarsideBaxter.CategoryO
import Canon.Lemmas.GarsideBaxter.Borel.Action
import Canon.Lemmas.GarsideBaxter.QChar.JointSpectrum
import Canon.Lemmas.GarsideBaxter.QChar.Subquotient
import Canon.Lemmas.QuantumAffine.OfModule
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The Cartan modes on modules of category `O`

The modes `φ^+_{i,m}` of the Borel algebra commute and preserve weight spaces.  On a
`k`-diagonalisable module their joint generalised eigenspace for the eigenvalues of an ℓ-weight lies
in the weight space of the constant terms, so in category `O` it is finite-dimensional, one power
of the shifted modes kills it, there are finitely many in each weight space, they decompose it, and
their dimensions are additive in exact sequences.

Membership of the modes in the Borel algebra is the argument `hφ`.

## Main statements

* `GarsideBaxter.QChar.iSup_weightSpace_inf_phiSpace`.
* `GarsideBaxter.QChar.finrank_phiSpace_of_exact`.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine
open QuantumGroup.QuantumAffine.Borel (IsCategoryO)

namespace GarsideBaxter.QChar

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

variable (C q) in
/-- The modes `φ^+_{i,m}` commute in the loop algebra. -/
theorem commute_toLoop_phi (i j : I) (m n : ℕ) :
    Commute (toLoop C q (phi C q 1 i m)) (toLoop C q (phi C q 1 j n)) := by
  let _ : Module (QuantumAffine C q) (QuantumLoop C q) :=
    Module.compHom _ (toLoop C q).toRingHom
  have : IsScalarTower ℂ (QuantumAffine C q) (QuantumLoop C q) := ⟨fun c a u => by
    change toLoop C q (c • a) * u = c • (toLoop C q a * u)
    rw [map_smul, smul_mul_assoc]⟩
  have hc : ∀ u : QuantumLoop C q, cHalf C q 1 • u = u := fun u => by
    change toLoop C q (cHalf C q 1) * u = u
    rw [show toLoop C q (cHalf C q 1) = 1 from
      (RingQuot.mkAlgHom_rel ℂ ⟨rfl, rfl⟩).trans (map_one _), one_mul]
  have h := LinearMap.congr_fun (commute_phiMode hc 1 1 i j m n).eq 1
  change toLoop C q _ * toLoop C q _ = toLoop C q _ * toLoop C q _
  simpa [phiMode, Units.val_one, mul_one, show ∀ (a : QuantumAffine C q) (u : QuantumLoop C q),
    a • u = toLoop C q a * u from fun _ _ => rfl] using h

variable [Fintype I] [DecidableEq I]
variable (hφ : ∀ (i : I) (m : ℕ), toLoop C q (phi C q 1 i m) ∈ borel C q)

/-- The mode `φ^+_{i,m}` as an element of the Borel algebra. -/
noncomputable def phiBorel (x : I × ℕ) : borel C q :=
  ⟨_, hφ x.1 x.2⟩

/-- The mode of degree zero is `k_i`. -/
theorem phiBorel_zero (i : I) : phiBorel hφ (i, 0) = Borel.k C q 1 i :=
  Subtype.ext (congrArg (toLoop C q) (phi_zero 1 i))

/-- The modes commute in the Borel algebra. -/
theorem commute_phiBorel (x y : I × ℕ) : Commute (phiBorel hφ x) (phiBorel hφ y) :=
  Subtype.ext (commute_toLoop_phi C q x.1 y.1 x.2 y.2).eq

variable (V : Type*) [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V]

omit hφ in
variable (C q) in
/-- The joint generalised eigenspace of the operators `phiPlus` for the coefficients of `Ψ`. -/
noncomputable def phiSpace (Ψ : I → PowerSeries ℂ) : Submodule ℂ V :=
  ⨅ x : I × ℕ, (GarsideBaxter.Borel.phiPlus C q V x.1 x.2).maxGenEigenspace
    (PowerSeries.coeff x.2 (Ψ x.1))

variable {V}

include hφ in
/-- The operator of a mode is the action of the element of the Borel algebra. -/
theorem phiPlus_eq (x : I × ℕ) :
    GarsideBaxter.Borel.phiPlus C q V x.1 x.2 = Algebra.lsmul ℂ ℂ V (phiBorel hφ x) :=
  GarsideBaxter.Borel.act_coe (phiBorel hφ x)

include hφ in
/-- The modes commute on a module. -/
theorem commute_phiPlus (x y : I × ℕ) :
    Commute (GarsideBaxter.Borel.phiPlus C q V x.1 x.2)
      (GarsideBaxter.Borel.phiPlus C q V y.1 y.2) := by
  rw [phiPlus_eq hφ, phiPlus_eq hφ]
  exact (commute_phiBorel hφ x y).map _

include hφ in
/-- The modes preserve the weight spaces. -/
theorem phiPlus_mem_weightSpace {ω : I → ℂˣ} (x : I × ℕ) {v : V}
    (hv : v ∈ Borel.weightSpace C q V ω) :
    GarsideBaxter.Borel.phiPlus C q V x.1 x.2 v ∈ Borel.weightSpace C q V ω := by
  simp only [Borel.weightSpace, Submodule.mem_iInf, End.mem_eigenspace_iff, Algebra.lsmul_apply,
    phiPlus_eq hφ] at hv ⊢
  intro i
  rw [← phiBorel_zero hφ i, ← mul_smul, (commute_phiBorel hφ (i, 0) x).eq, mul_smul,
    phiBorel_zero hφ i, hv i, smul_comm]

omit hφ in
/-- A weight space lies in the generalised eigenspaces of the `k_i`. -/
theorem weightSpace_le_maxGenEigenspace (ω : I → ℂˣ) (i : I) :
    Borel.weightSpace C q V ω ≤
      End.maxGenEigenspace (Algebra.lsmul ℂ ℂ V (Borel.k C q 1 i)) (ω i : ℂ) :=
  (iInf_le _ i).trans End.eigenspace_le_maxGenEigenspace

omit hφ in
/-- On a diagonalisable module the generalised eigenspaces of the `k_i` are the eigenspaces. -/
theorem maxGenEigenspace_k_le_eigenspace (htop : ⨆ ω, Borel.weightSpace C q V ω = ⊤) (i : I)
    (c : ℂ) : End.maxGenEigenspace (Algebra.lsmul ℂ ℂ V (Borel.k C q 1 i)) c ≤
      End.eigenspace (Algebra.lsmul ℂ ℂ V (Borel.k C q 1 i)) c := by
  refine (maxGenEigenspace_eq_of_iSup_eq_top (Algebra.lsmul ℂ ℂ V (Borel.k C q 1 i)) htop
    (c := fun ω : I → ℂˣ => (ω i : ℂ)) (fun ω => weightSpace_le_maxGenEigenspace ω i) c).trans_le
      (iSup₂_le fun ω hω => ?_)
  rw [← hω]
  exact iInf_le _ i

include hφ in
/-- On a diagonalisable module the constant terms give the weight. -/
theorem phiSpace_le_weightSpace (htop : ⨆ ω, Borel.weightSpace C q V ω = ⊤)
    {Ψ : I → PowerSeries ℂ} {ω : I → ℂˣ}
    (hω : ∀ i, PowerSeries.constantCoeff (Ψ i) = ω i) :
    phiSpace C q V Ψ ≤ Borel.weightSpace C q V ω := by
  refine le_iInf fun i => (iInf_le _ (i, 0)).trans ?_
  have h := maxGenEigenspace_k_le_eigenspace htop i (ω i : ℂ)
  rw [PowerSeries.coeff_zero_eq_constantCoeff, hω, phiPlus_eq hφ, phiBorel_zero]
  exact h

include hφ in
/-- On a diagonalisable module every constant term is invertible. -/
theorem phiSpace_eq_bot_of_constantCoeff (htop : ⨆ ω, Borel.weightSpace C q V ω = ⊤)
    {Ψ : I → PowerSeries ℂ} {i : I} (hΨ : PowerSeries.constantCoeff (Ψ i) = 0) :
    phiSpace C q V Ψ = ⊥ := by
  refine eq_bot_iff.2 ((iInf_le _ (i, 0)).trans ?_)
  rw [PowerSeries.coeff_zero_eq_constantCoeff, hΨ, phiPlus_eq hφ, phiBorel_zero]
  exact (maxGenEigenspace_eq_of_iSup_eq_top (Algebra.lsmul ℂ ℂ V (Borel.k C q 1 i)) htop
    (c := fun ω : I → ℂˣ => (ω i : ℂ)) (fun ω => weightSpace_le_maxGenEigenspace ω i) 0).trans_le
      (iSup₂_le fun ω hω => absurd hω (ω i).ne_zero)

include hφ in
/-- The eigenspaces of different series are independent. -/
theorem iSupIndep_phiSpace : iSupIndep (phiSpace C q V) :=
  (End.iSupIndep_iInf_maxGenEigenspace_of_commute (commute_phiPlus hφ)).comp fun _ _ h =>
    funext fun i => PowerSeries.ext fun n => congrFun h (i, n)

include hφ in
/-- A finite-dimensional weight space is the sum of its eigenspaces of the modes. -/
theorem iSup_weightSpace_inf_phiSpace (ω : I → ℂˣ)
    [FiniteDimensional ℂ (Borel.weightSpace C q V ω)] :
    ⨆ Ψ, Borel.weightSpace C q V ω ⊓ phiSpace C q V Ψ = Borel.weightSpace C q V ω := by
  refine le_antisymm (iSup_le fun _ => inf_le_left) ((iSup_inf_iInf_maxGenEigenspace
    (commute_phiPlus hφ) fun x _ hv => phiPlus_mem_weightSpace hφ x hv).ge.trans ?_)
  refine iSup_le fun p => le_iSup_of_le (fun i => PowerSeries.mk fun n => p (i, n))
    (le_of_eq (congrArg _ (iInf_congr fun x => ?_)))
  simp

include hφ in
/-- A finite-dimensional weight space meets finitely many eigenspaces of the modes. -/
theorem finite_setOf_weightSpace_inf_phiSpace_ne_bot (ω : I → ℂˣ)
    [FiniteDimensional ℂ (Borel.weightSpace C q V ω)] :
    {Ψ | Borel.weightSpace C q V ω ⊓ phiSpace C q V Ψ ≠ ⊥}.Finite :=
  Set.Finite.of_finite_image
    (f := fun (Ψ : I → PowerSeries ℂ) (x : I × ℕ) => PowerSeries.coeff x.2 (Ψ x.1))
    ((finite_setOf_inf_iInf_maxGenEigenspace_ne_bot (commute_phiPlus hφ)
      fun x _ hv => phiPlus_mem_weightSpace hφ x hv).subset (by rintro _ ⟨Ψ, hΨ, rfl⟩; exact hΨ))
    fun Ψ _ Ψ' _ h => funext fun i => PowerSeries.ext fun n => congrFun h (i, n)

include hφ in
/-- In category `O` one power of the shifted modes kills an eigenspace of the modes. -/
theorem exists_pow_apply_eq_zero (hV : IsCategoryO C q V) (Ψ : I → PowerSeries ℂ) :
    ∃ p : ℕ, ∀ v ∈ phiSpace C q V Ψ, ∀ x : I × ℕ,
      ((GarsideBaxter.Borel.phiPlus C q V x.1 x.2 - PowerSeries.coeff x.2 (Ψ x.1) • 1) ^ p) v =
        0 := by
  by_cases h0 : ∀ i, PowerSeries.constantCoeff (Ψ i) ≠ 0
  · set ω : I → ℂˣ := fun i => Units.mk0 _ (h0 i) with hω
    have := hV.2.1 ω
    exact ⟨finrank ℂ (Borel.weightSpace C q V ω), fun v hv x =>
      pow_finrank_apply_eq_zero (fun y _ hu => phiPlus_mem_weightSpace hφ y hu)
        (phiSpace_le_weightSpace hφ hV.1 (ω := ω) (fun i => rfl) hv) hv x⟩
  · push Not at h0
    obtain ⟨i, hi⟩ := h0
    refine ⟨0, fun v hv x => ?_⟩
    rw [phiSpace_eq_bot_of_constantCoeff hφ hV.1 hi, Submodule.mem_bot] at hv
    rw [hv, map_zero]

include hφ in
/-- In category `O` the eigenspaces of the modes are finite-dimensional. -/
theorem finiteDimensional_phiSpace (hV : IsCategoryO C q V) (Ψ : I → PowerSeries ℂ) :
    FiniteDimensional ℂ (phiSpace C q V Ψ) := by
  by_cases h0 : ∀ i, PowerSeries.constantCoeff (Ψ i) ≠ 0
  · have := hV.2.1 fun i => Units.mk0 _ (h0 i)
    exact Submodule.finiteDimensional_of_le
      (phiSpace_le_weightSpace hφ hV.1 (ω := fun i => Units.mk0 _ (h0 i)) fun i => rfl)
  · push Not at h0
    obtain ⟨i, hi⟩ := h0
    rw [phiSpace_eq_bot_of_constantCoeff hφ hV.1 hi]
    infer_instance

include hφ in
/-- **The ℓ-weight spaces of an object of category `O` are the joint generalised eigenspaces.** -/
theorem lWeightSpace_eq_phiSpace (hV : IsCategoryO C q V) (Ψ : I → PowerSeries ℂ) :
    GarsideBaxter.Borel.lWeightSpace C q V Ψ = phiSpace C q V Ψ := by
  have hop : ∀ (i : I) (m p : ℕ), (⨆ h : toLoop C q (phi C q 1 i m) ∈ borel C q,
      End.genEigenspace (Algebra.lsmul ℂ ℂ V (⟨_, h⟩ : borel C q))
        (PowerSeries.coeff m (Ψ i)) p) =
      End.genEigenspace (GarsideBaxter.Borel.phiPlus C q V i m) (PowerSeries.coeff m (Ψ i)) p := by
    intro i m p
    rw [iSup_pos (hφ i m), phiPlus_eq hφ (i, m)]
    rfl
  rw [GarsideBaxter.Borel.lWeightSpace]
  simp only [hop]
  refine le_antisymm (iSup_le fun p => le_iInf fun x => (iInf_le_of_le x.1 (iInf_le _ x.2)).trans
    ((End.genEigenspace _ _).monotone le_top)) fun v hv => ?_
  obtain ⟨p, hp⟩ := exists_pow_apply_eq_zero hφ hV Ψ
  refine Submodule.mem_iSup_of_mem p ?_
  simp only [Submodule.mem_iInf, End.mem_genEigenspace_nat, LinearMap.mem_ker]
  exact fun i m => hp v hv (i, m)

variable {N P : Type*} [AddCommGroup N] [Module ℂ N] [Module (borel C q) N]
  [IsScalarTower ℂ (borel C q) N] [AddCommGroup P] [Module ℂ P] [Module (borel C q) P]
  [IsScalarTower ℂ (borel C q) P]

include hφ in
/-- **The dimensions of the eigenspaces of the modes are additive in exact sequences.** -/
theorem finrank_phiSpace_of_exact (hV : IsCategoryO C q V) (f : N →ₗ[borel C q] V)
    (g : V →ₗ[borel C q] P) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : Function.Exact f g) (Ψ : I → PowerSeries ℂ) :
    finrank ℂ (phiSpace C q V Ψ) = finrank ℂ (phiSpace C q N Ψ) + finrank ℂ (phiSpace C q P Ψ) := by
  have hPtop := (isCategoryO_of_surjective hV hg).1
  have hmapf : ∀ x, ∀ v ∈ phiSpace C q N x, f v ∈ phiSpace C q V x := fun x v hv =>
    End.apply_mem_iInf_maxGenEigenspace (S := ⊤) (f.restrictScalars ℂ)
      (fun _ _ _ => Submodule.mem_top) (fun y u _ => by
        simp [phiPlus_eq hφ y, f.map_smul (phiBorel hφ y) u])
      ⟨hv, Submodule.mem_top⟩
  by_cases h0 : ∀ i, PowerSeries.constantCoeff (Ψ i) ≠ 0
  · set ω : I → ℂˣ := fun i => Units.mk0 _ (h0 i)
    have := hV.2.1 ω
    have hle : phiSpace C q N Ψ ≤ (Borel.weightSpace C q V ω).comap (f.restrictScalars ℂ) :=
      fun v hv => phiSpace_le_weightSpace hφ hV.1 (ω := ω) (fun i => rfl) (hmapf _ v hv)
    have key := finrank_inf_iInf_maxGenEigenspace_of_exact (commute_phiPlus hφ (V := N))
      (commute_phiPlus hφ (V := V)) (commute_phiPlus hφ (V := P)) (f.restrictScalars ℂ)
      (g.restrictScalars ℂ) hf hex
      (fun y u => by simp [phiPlus_eq hφ y, f.map_smul (phiBorel hφ y) u])
      (fun y u => by simp [phiPlus_eq hφ y, g.map_smul (phiBorel hφ y) u])
      (fun y _ hu => phiPlus_mem_weightSpace hφ y hu) rfl (map_weightSpace_of_surjective hV.1 hg ω)
      (fun x => PowerSeries.coeff x.2 (Ψ x.1))
    change finrank ℂ ↥(_ ⊓ phiSpace C q V Ψ) = finrank ℂ ↥(_ ⊓ phiSpace C q N Ψ) +
    finrank ℂ ↥(_ ⊓ phiSpace C q P Ψ) at key
    rwa [inf_eq_right.2 (phiSpace_le_weightSpace hφ hV.1 (ω := ω) fun i => rfl), inf_eq_right.2 hle,
      inf_eq_right.2 (phiSpace_le_weightSpace hφ hPtop (ω := ω) fun i => rfl)] at key
  · push Not at h0
    obtain ⟨i, hi⟩ := h0
    have hN : phiSpace C q N Ψ = ⊥ := by
      refine eq_bot_iff.2 fun v hv => (Submodule.mem_bot _).2 (hf ?_)
      rw [map_zero, ← Submodule.mem_bot ℂ, ← phiSpace_eq_bot_of_constantCoeff hφ hV.1 hi]
      exact hmapf Ψ v hv
    rw [phiSpace_eq_bot_of_constantCoeff hφ hV.1 hi, hN,
      phiSpace_eq_bot_of_constantCoeff hφ hPtop hi, finrank_bot, finrank_bot, finrank_bot]

include hφ in
/-- **The q-character is additive on short exact sequences.** -/
theorem qCharacter_add_of_exact (hV : IsCategoryO C q V) (f : N →ₗ[borel C q] V)
    (g : V →ₗ[borel C q] P) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : Function.Exact f g) :
    GarsideBaxter.Borel.qCharacter C q V =
      GarsideBaxter.Borel.qCharacter C q N + GarsideBaxter.Borel.qCharacter C q P := by
  funext Ψ
  rw [Pi.add_apply, GarsideBaxter.Borel.qCharacter, GarsideBaxter.Borel.qCharacter,
    GarsideBaxter.Borel.qCharacter, lWeightSpace_eq_phiSpace hφ hV,
    lWeightSpace_eq_phiSpace hφ (isCategoryO_of_injective hV hf),
    lWeightSpace_eq_phiSpace hφ (isCategoryO_of_surjective hV hg)]
  exact_mod_cast finrank_phiSpace_of_exact hφ hV f g hf hg hex Ψ

variable (hV : IsCategoryO C q V)
include hφ hV

/-- In category `O` an ℓ-weight space is finite-dimensional. -/
theorem finite_lWeightSpace (Ψ : I → PowerSeries ℂ) :
    Module.Finite ℂ (GarsideBaxter.Borel.lWeightSpace C q V Ψ) := by
  rw [lWeightSpace_eq_phiSpace hφ hV]
  exact finiteDimensional_phiSpace hφ hV Ψ

/-- A nonzero ℓ-weight space has its constant terms as a weight of the module. -/
theorem exists_weight_of_lWeightSpace_ne_bot {Ψ : I → PowerSeries ℂ}
    (hΨ : GarsideBaxter.Borel.lWeightSpace C q V Ψ ≠ ⊥) :
    ∃ ω : I → ℂˣ, (∀ i, PowerSeries.constantCoeff (Ψ i) = (ω i : ℂ)) ∧
      GarsideBaxter.Borel.lWeightSpace C q V Ψ ≤ Borel.weightSpace C q V ω := by
  rw [lWeightSpace_eq_phiSpace hφ hV] at hΨ ⊢
  have h0 : ∀ i, PowerSeries.constantCoeff (Ψ i) ≠ 0 := fun i hi =>
    hΨ (phiSpace_eq_bot_of_constantCoeff hφ hV.1 hi)
  exact ⟨fun i => Units.mk0 _ (h0 i), fun i => rfl,
    phiSpace_le_weightSpace hφ hV.1 fun i => rfl⟩

/-- An ℓ-weight space lies in the weight space of any weight it meets. -/
theorem weightSpace_inf_lWeightSpace {Ψ : I → PowerSeries ℂ} {ω : I → ℂˣ} :
    Borel.weightSpace C q V ω ⊓ GarsideBaxter.Borel.lWeightSpace C q V Ψ = ⊥ ∨
      ∀ i, PowerSeries.constantCoeff (Ψ i) = (ω i : ℂ) := by
  refine or_iff_not_imp_right.2 fun hne => eq_bot_iff.2 fun v hv => ?_
  push Not at hne
  obtain ⟨i, hi⟩ := hne
  obtain ⟨h1, h2⟩ := hv
  rw [SetLike.mem_coe, lWeightSpace_eq_phiSpace hφ hV] at h2
  refine Submodule.disjoint_def.1 (End.disjoint_genEigenspace _ hi ⊤ ⊤) v ?_
    (weightSpace_le_maxGenEigenspace ω i h1)
  have h := (Submodule.mem_iInf _).1 h2 (i, 0)
  rwa [phiPlus_eq hφ, phiBorel_zero, PowerSeries.coeff_zero_eq_constantCoeff] at h

/-- **The ℓ-weight spaces decompose each weight space.** -/
theorem iSup_weightSpace_inf_lWeightSpace (ω : I → ℂˣ) :
    ⨆ Ψ, Borel.weightSpace C q V ω ⊓ GarsideBaxter.Borel.lWeightSpace C q V Ψ =
      Borel.weightSpace C q V ω := by
  have := hV.2.1 ω
  simp only [lWeightSpace_eq_phiSpace hφ hV]
  exact iSup_weightSpace_inf_phiSpace hφ ω

/-- **The ℓ-weight spaces span an object of category `O`.** -/
theorem iSup_lWeightSpace_eq_top : ⨆ Ψ, GarsideBaxter.Borel.lWeightSpace C q V Ψ = ⊤ := by
  rw [eq_top_iff, ← hV.1]
  exact iSup_le fun ω => (iSup_weightSpace_inf_lWeightSpace hφ hV ω).ge.trans
    (iSup_mono fun Ψ => inf_le_right)

/-- Finitely many ℓ-weights of a given weight occur. -/
theorem finite_setOf_lWeightSpace_ne_bot (ω : I → ℂˣ) :
    {Ψ | GarsideBaxter.Borel.lWeightSpace C q V Ψ ≠ ⊥ ∧
      ∀ i, PowerSeries.constantCoeff (Ψ i) = (ω i : ℂ)}.Finite := by
  have := hV.2.1 ω
  refine (finite_setOf_weightSpace_inf_phiSpace_ne_bot hφ (V := V) ω).subset fun Ψ hΨ => ?_
  rw [Set.mem_ofPred_eq, inf_eq_right.2 (phiSpace_le_weightSpace hφ hV.1 hΨ.2),
    ← lWeightSpace_eq_phiSpace hφ hV]
  exact hΨ.1

/-- **The dimension of a weight space is the sum over its ℓ-weights.** -/
theorem finrank_weightSpace_eq_sum (ω : I → ℂˣ) {P : Finset (I → PowerSeries ℂ)}
    (hP : ∀ Ψ ∈ P, ∀ i, PowerSeries.constantCoeff (Ψ i) = (ω i : ℂ))
    (hmem : ∀ Ψ, (∀ i, PowerSeries.constantCoeff (Ψ i) = (ω i : ℂ)) →
      GarsideBaxter.Borel.lWeightSpace C q V Ψ ≠ ⊥ → Ψ ∈ P) :
    finrank ℂ (Borel.weightSpace C q V ω) =
      ∑ Ψ ∈ P, finrank ℂ (GarsideBaxter.Borel.lWeightSpace C q V Ψ) := by
  have := hV.2.1 ω
  set G := fun Ψ => Borel.weightSpace C q V ω ⊓ GarsideBaxter.Borel.lWeightSpace C q V Ψ with hG
  have hind : iSupIndep G := fun Ψ => ((iSupIndep_phiSpace hφ (V := V) Ψ).mono
    (inf_le_right.trans_eq (lWeightSpace_eq_phiSpace hφ hV Ψ))
    (iSup₂_mono fun Φ _ => inf_le_right.trans_eq (lWeightSpace_eq_phiSpace hφ hV Φ)))
  let G' := fun Ψ => (G Ψ).comap (Borel.weightSpace C q V ω).subtype
  have hmap : ∀ Ψ, (G' Ψ).map (Borel.weightSpace C q V ω).subtype = G Ψ := fun Ψ => by
    rw [Submodule.map_comap_subtype, inf_eq_right.2 inf_le_left]
  have hind' : iSupIndep G' := fun Ψ => disjoint_iff.2 <|
    Submodule.map_injective_of_injective (Borel.weightSpace C q V ω).injective_subtype <| by
      rw [Submodule.map_inf _ (Borel.weightSpace C q V ω).injective_subtype, Submodule.map_bot]
      simp only [Submodule.map_iSup, hmap]
      exact (hind Ψ).eq_bot
  have htop : P.sup G' = ⊤ := by
    refine Submodule.map_injective_of_injective (Borel.weightSpace C q V ω).injective_subtype ?_
    rw [Submodule.map_top, Submodule.range_subtype, Finset.sup_eq_iSup, Submodule.map_iSup]
    simp only [Submodule.map_iSup, hmap]
    refine le_antisymm (iSup₂_le fun _ _ => inf_le_left)
      ((iSup_weightSpace_inf_lWeightSpace hφ hV ω).ge.trans (iSup_le fun Ψ => ?_))
    rcases weightSpace_inf_lWeightSpace hφ hV (Ψ := Ψ) (ω := ω) with h | h
    · exact h.le.trans bot_le
    · by_cases h' : GarsideBaxter.Borel.lWeightSpace C q V Ψ = ⊥
      · exact (inf_le_right.trans h'.le).trans bot_le
      · exact le_iSup₂_of_le Ψ (hmem Ψ h h') le_rfl
  rw [← finrank_top, ← htop, End.finrank_sup_of_iSupIndep hind']
  refine Finset.sum_congr rfl fun Ψ hΨ => ?_
  rw [← Submodule.finrank_map_subtype_eq, hmap]
  have hle : GarsideBaxter.Borel.lWeightSpace C q V Ψ ≤ Borel.weightSpace C q V ω :=
    (lWeightSpace_eq_phiSpace hφ hV Ψ).trans_le (phiSpace_le_weightSpace hφ hV.1 (hP Ψ hΨ))
  exact LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ (inf_eq_right.2 hle))

/-- **The q-character of an object of category `O` is in `ℰ_ℓ`** once its ℓ-weights are
rational. -/
theorem qCharacter_mem_lCharacterGroup
    (hrat : ∀ Ψ, GarsideBaxter.Borel.lWeightSpace C q V Ψ ≠ ⊥ → Borel.IsRationalLWeight Ψ) :
    GarsideBaxter.Borel.qCharacter C q V ∈ GarsideBaxter.Borel.lCharacterGroup C q := by
  have hne : ∀ Ψ, GarsideBaxter.Borel.qCharacter C q V Ψ ≠ 0 →
      GarsideBaxter.Borel.lWeightSpace C q V Ψ ≠ ⊥ := fun Ψ h h' =>
    h (by rw [GarsideBaxter.Borel.qCharacter, h', finrank_bot, Nat.cast_zero])
  obtain ⟨S, hS⟩ := hV.2.2
  refine ⟨fun Ψ h => hrat Ψ (hne Ψ h), ⟨S, fun Ψ h => ?_⟩, fun ω =>
    (finite_setOf_lWeightSpace_ne_bot hφ hV ω).subset fun Ψ h => ⟨hne Ψ h.1, h.2⟩⟩
  obtain ⟨ω, hω, hle⟩ := exists_weight_of_lWeightSpace_ne_bot hφ hV (hne Ψ h)
  obtain ⟨top, htop, n, hn⟩ := hS ω fun h0 => hne Ψ h (eq_bot_iff.2 (h0 ▸ hle))
  exact ⟨top, htop, ω, ⟨n, hn⟩, hω⟩

end GarsideBaxter.QChar
