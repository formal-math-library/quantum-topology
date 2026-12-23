/-
Smooth trivialisations of families of marked surfaces with representations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.FormSum
import Canon.Lemmas.FurtherTheory.Faithful.Charts.OrbitSum
import Canon.Lemmas.FurtherTheory.Faithful.Charts.SymmetricCone
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Basic
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Surface

/-!
# Trivialisations of families

Over a smooth family of points of Teichmüller space with irreducible representations there are,
near every parameter, equivariant maps of the half-plane and of matrices from the data at this
parameter to the others, smooth in the point and the parameter.

## Main definitions

* `FurtherTheory.Faithful.transferHom`: the surface group acting on matrices through two
  representations.
* `FurtherTheory.Faithful.congruenceHom`: a subgroup of `SL(2, ℝ)` acting on symmetric matrices.

## Main results

* `FurtherTheory.Faithful.exists_trivialisation`: the equivariant maps.
-/

open Complex Set Filter Topology LowDimensionalTopology.TwistedHodge FlatConnection QuantumRep.SUn
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open StableMappingClass.Moduli
open scoped ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

section Hom

variable {g n : ℕ} {d : ZMod n}

/-- Multiplication on the left by one unitary matrix and on the right by the inverse of
another. -/
def transferAut (n : ℕ) :
    Matrix.specialUnitaryGroup (Fin n) ℂ × Matrix.specialUnitaryGroup (Fin n) ℂ →*
      Module.End ℝ (Matrix (Fin n) (Fin n) ℂ) where
  toFun U := (LinearMap.mulLeft ℝ U.1.1).comp (LinearMap.mulRight ℝ (star U.2.1))
  map_one' := LinearMap.ext fun X => by simp
  map_mul' U V := LinearMap.ext fun X => by simp [mul_assoc]

/-- For two representations with the same value at the relator, this value acts trivially. -/
theorem transferAut_relator (ρ ρ' : IrreducibleRep g n d) :
    ∀ r ∈ ({FreeGroup.mk (surfaceWord g)} : Set (FreeGroup (Fin g × Fin 2))),
      FreeGroup.lift (fun x => (transferAut n).toHomUnits (ρ.1.1 (some x), ρ'.1.1 (some x))) r =
        1 := by
  rintro r rfl
  have e : (FreeGroup.lift fun x => (transferAut n).toHomUnits (ρ.1.1 (some x), ρ'.1.1 (some x))) =
      (transferAut n).toHomUnits.comp ((FreeGroup.lift fun x => ρ.1.1 (some x)).prod
        (FreeGroup.lift fun x => ρ'.1.1 (some x))) := FreeGroup.ext_hom _ _ fun x => by simp
  rw [e]
  refine Units.ext (LinearMap.ext fun X => ?_)
  change ρ.holonomy _ * (X * star (ρ'.holonomy _)) = X
  rw [ρ.holonomy_relator, ← ρ'.holonomy_relator, ← mul_assoc]
  have hc : ρ'.holonomy (FreeGroup.mk (surfaceWord g)) * X =
      X * ρ'.holonomy (FreeGroup.mk (surfaceWord g)) := by
    rw [ρ'.holonomy_relator]
    simp [specialUnitaryCentre]
  rw [hc, mul_assoc, ρ'.holonomy_mul_star, mul_one]

/-- The surface group acts on matrices by two representations with the same value at the relator,
on the left by the first and on the right by the inverse of the second. -/
def transferHom (ρ ρ' : IrreducibleRep g n d) :
    RelatorGroup g →* Module.End ℝ (Matrix (Fin n) (Fin n) ℂ) :=
  (Units.coeHom _).comp (PresentedGroup.toGroup (transferAut_relator ρ ρ'))

/-- The action through two representations at the class of a word. -/
theorem transferHom_mk (ρ ρ' : IrreducibleRep g n d) (w : FreeGroup (Fin g × Fin 2))
    (X : Matrix (Fin n) (Fin n) ℂ) :
    transferHom ρ ρ' (PresentedGroup.mk _ w) X = ρ.holonomy w * X * star (ρ'.holonomy w) := by
  have e : (transferHom ρ ρ').comp (PresentedGroup.mk _) =
      (transferAut n).comp ((FreeGroup.lift fun x => ρ.1.1 (some x)).prod
        (FreeGroup.lift fun x => ρ'.1.1 (some x))) := FreeGroup.ext_hom _ _ fun x => by
    simp only [MonoidHom.comp_apply, MonoidHom.prod_apply, FreeGroup.lift_apply_of]
    exact congrArg Units.val (PresentedGroup.toGroup.of (x := x) (transferAut_relator ρ ρ'))
  rw [← MonoidHom.comp_apply, e, mul_assoc]
  rfl

/-- A group of real matrices acts on symmetric matrices by congruence. -/
def congruenceHom {Γ : Type*} [Group Γ] (ι : Γ →* SL(2, ℝ)) :
    Γ →* Module.End ℝ (Matrix (Fin 2) (Fin 2) ℝ) where
  toFun γ := (LinearMap.mulLeft ℝ (ι γ).1).comp (LinearMap.mulRight ℝ (ι γ).1.transpose)
  map_one' := LinearMap.ext fun X => by simp
  map_mul' U V := LinearMap.ext fun X => by simp [mul_assoc]

/-- The action by congruence on a matrix. -/
theorem congruenceHom_apply {Γ : Type*} [Group Γ] (ι : Γ →* SL(2, ℝ)) (γ : Γ)
    (S : Matrix (Fin 2) (Fin 2) ℝ) :
    congruenceHom ι γ S = (ι γ).1 * S * (ι γ).1.transpose :=
  (mul_assoc _ _ _).symm

end Hom

section Family

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]

/-- The derivative in a vector variable of a function that is smooth in this variable and a
parameter is smooth in both. -/
theorem contMDiffAt_fderiv_param [IsManifold J ∞ N] {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : N → F → G} {q : N} {z : F}
    (hf : ContMDiffAt (J.prod 𝓘(ℝ, F)) 𝓘(ℝ, G) ∞ (fun p : N × F => f p.1 p.2) (q, z)) :
    ContMDiffAt (J.prod 𝓘(ℝ, F)) 𝓘(ℝ, F →L[ℝ] G) ∞
      (fun p : N × F => fderiv ℝ (f p.1) p.2) (q, z) := by
  have h : ContMDiffAt ((J.prod 𝓘(ℝ, F)).prod 𝓘(ℝ, F)) 𝓘(ℝ, G) ∞
      (Function.uncurry fun (p : N × F) (w : F) => f p.1 w) ((q, z), z) :=
    ContMDiffAt.comp (f := fun x : (N × F) × F => (x.1.1, x.2)) ((q, z), z) hf
      ((contMDiffAt_fst.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd)
  have h' := h.mfderiv (fun (p : N × F) (w : F) => f p.1 w) Prod.snd contMDiffAt_snd
    (show (∞ : WithTop ℕ∞) + 1 ≤ ∞ from le_rfl)
  have e := inTangentCoordinates_model_space (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, G)) (Prod.snd : N × F → F)
    (fun p => f p.1 p.2) (fun p : N × F => mfderiv 𝓘(ℝ, F) 𝓘(ℝ, G) (f p.1) p.2) (q, z)
  simp only [mfderiv_eq_fderiv] at e h'
  exact e ▸ h'

/-- Products of smooth complex functions are smooth. -/
theorem contMDiffAt_mul_complex {f h : N → ℂ} {q : N} (hf : ContMDiffAt J 𝓘(ℝ, ℂ) ∞ f q)
    (hh : ContMDiffAt J 𝓘(ℝ, ℂ) ∞ h q) : ContMDiffAt J 𝓘(ℝ, ℂ) ∞ (fun p => f p * h p) q :=
  (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.contMDiffAt.comp q (hf.prodMk_space hh)

/-- The entries of the values at words of a family of matrices in `SL(2, ℝ)` are smooth when those
at the generators are. -/
theorem contMDiffAt_lift {κ : Type*} {a : N → κ → SL(2, ℝ)} {q : N}
    (ha : ∀ x i j, ContMDiffAt J 𝓘(ℝ) ∞ (fun p => (a p x).1 i j) q) (w : FreeGroup κ)
    (i j : Fin 2) :
    ContMDiffAt J 𝓘(ℝ) ∞ (fun p => (FreeGroup.lift (a p) w).1 i j) q := by
  induction w using FreeGroup.induction_on generalizing i j with
  | C1 => simpa only [map_one] using contMDiffAt_const
  | of x => simpa only [FreeGroup.lift_apply_of] using ha x i j
  | inv_of x _ =>
    simp only [map_inv, FreeGroup.lift_apply_of, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j
    · exact ha x 1 1
    · exact (ha x 0 1).neg
    · exact (ha x 1 0).neg
    · exact ha x 0 0
  | mul v w hv hw =>
    simp only [map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
    exact ContMDiffAt.sum fun l _ => (hv i l).mul (hw l j)

end Family

section Average

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)}

/-- A cocompact group has a cut-off function. -/
theorem exists_isCutoff (h : IsProperCocompact ι) : ∃ χ, IsCutoff ι χ := by
  obtain ⟨χ, h1, h2, h3, h4, h5⟩ := h.exists_cutoff
  exact ⟨χ, h1, h2, h3, h4, h5⟩

variable {χ : ℂ → ℝ}

/-- Near a point finitely many translates of a cut-off function sum to one. -/
theorem IsCutoff.exists_sum (hχ : IsCutoff ι χ) (h : IsProperCocompact ι) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) : ∃ S : Finset Γ, ∀ᶠ w in 𝓝 z,
      (∀ γ, moebius (ι γ) w ∈ tsupport χ → γ ∈ S) ∧ ∑ γ ∈ S, χ (moebius (ι γ) w) = 1 := by
  obtain ⟨S, hS⟩ := exists_finset_nhds h hχ.hasCompactSupport hχ.tsupport_subset hz
  refine ⟨S, (hS.and (isOpen_upperHalfPlaneSet.mem_nhds hz)).mono fun w hw => ⟨hw.1, ?_⟩⟩
  have e := hχ.periodize_eq w hw.2
  rw [periodize, finsum_eq_sum_of_support_subset (s := S) _ fun γ hγ => hw.1 γ (subset_tsupport χ
    fun h0 => hγ (by simp only [h0, ofReal_zero]))] at e
  exact_mod_cast e

/-- The average of the images of a point under the elements `ι' γ⁻¹ ι γ`. -/
def averagePoint (ι ι' : Γ →* SL(2, ℝ)) (χ : ℂ → ℝ) (z : ℂ) : ℂ :=
  formPoint (orbitSum ι (congruenceHom ι') (fun w => χ w • formMatrix w) z)

/-- The weighted translates have support in the support of the weight. -/
theorem support_smul_subset_tsupport (χ : ℂ → ℝ) {W : Type*} [AddCommGroup W] [Module ℝ W]
    (φ : ℂ → W) : Function.support (fun w => χ w • φ w) ⊆ tsupport χ := fun w hw =>
  subset_tsupport χ fun h => hw (by simp only [h, zero_smul])

/-- Near a point the weighted sum is finite, for all representations and functions. -/
theorem IsCutoff.exists_finset (hχ : IsCutoff ι χ) (h : IsProperCocompact ι) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) : ∃ S : Finset Γ, ∀ᶠ w in 𝓝 z, ∑ γ ∈ S, χ (moebius (ι γ) w) = 1 ∧
      ∀ (W : Type) [AddCommGroup W] [Module ℝ W] (T : Γ →* Module.End ℝ W) (φ : ℂ → W),
        orbitSum ι T (fun w => χ w • φ w) w =
          ∑ γ ∈ S, χ (moebius (ι γ) w) • T γ⁻¹ (φ (moebius (ι γ) w)) := by
  obtain ⟨S, hS⟩ := hχ.exists_sum h hz
  refine ⟨S, hS.mono fun w hw => ⟨hw.2, fun W _ _ T φ => ?_⟩⟩
  rw [orbitSum, finsum_eq_sum_of_support_subset (s := S) _ fun γ hγ => hw.1 γ
    (subset_tsupport χ fun h0 => hγ (by simp only [h0, zero_smul, map_zero]))]
  simp only [map_smul]

/-- The average is a point of the half-plane, and the averaged matrix is a multiple of its
matrix. -/
theorem IsCutoff.averagePoint_spec (hχ : IsCutoff ι χ) (h : IsProperCocompact ι)
    (ι' : Γ →* SL(2, ℝ)) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    averagePoint ι ι' χ z ∈ upperHalfPlaneSet ∧ ∃ r : ℝ, 0 < r ∧
      orbitSum ι (congruenceHom ι') (fun w => χ w • formMatrix w) z =
        r • formMatrix (averagePoint ι ι' χ z) := by
  obtain ⟨S, hS⟩ := hχ.exists_finset h hz
  obtain ⟨h1, hsum⟩ := hS.self_of_nhds
  have e := hsum _ (congruenceHom ι') formMatrix
  have e' : ∀ γ ∈ S, χ (moebius (ι γ) z) • congruenceHom ι' γ⁻¹ (formMatrix (moebius (ι γ) z)) =
      χ (moebius (ι γ) z) • formMatrix (moebius (ι' γ⁻¹) (moebius (ι γ) z)) := fun γ _ => by
    rw [congruenceHom_apply, formMatrix_moebius _ (moebius_mem _ hz)]
  rw [Finset.sum_congr rfl e'] at e
  obtain ⟨r, hr, hmem, hr'⟩ := exists_sum_formMatrix_eq S (fun γ => χ (moebius (ι γ) z))
    (fun γ => moebius (ι' γ⁻¹) (moebius (ι γ) z)) (fun _ _ => hχ.nonneg _)
    (fun _ _ => moebius_mem _ (moebius_mem _ hz)) (h1 ▸ one_pos)
  rw [averagePoint, e]
  exact ⟨hmem, r, hr, hr'⟩

/-- The average is equivariant. -/
theorem IsCutoff.averagePoint_moebius (hχ : IsCutoff ι χ) (h : IsProperCocompact ι)
    (ι' : Γ →* SL(2, ℝ)) (δ : Γ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    averagePoint ι ι' χ (moebius (ι δ) z) = moebius (ι' δ) (averagePoint ι ι' χ z) := by
  obtain ⟨hmem, r, hr, e⟩ := hχ.averagePoint_spec h ι' hz
  rw [averagePoint, orbitSum_moebius h hχ.hasCompactSupport hχ.tsupport_subset
    (support_smul_subset_tsupport χ _) _ _ hz, e, map_smul, congruenceHom_apply,
    ← formMatrix_moebius _ hmem, formPoint_smul_formMatrix hr (moebius_mem _ hmem)]

/-- For equal homomorphisms the average is the point itself. -/
theorem IsCutoff.averagePoint_self (hχ : IsCutoff ι χ) (h : IsProperCocompact ι) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) : averagePoint ι ι χ z = z := by
  obtain ⟨S, hS⟩ := hχ.exists_finset h hz
  obtain ⟨h1, hsum⟩ := hS.self_of_nhds
  have e' : ∀ γ ∈ S, χ (moebius (ι γ) z) • congruenceHom ι γ⁻¹ (formMatrix (moebius (ι γ) z)) =
      χ (moebius (ι γ) z) • formMatrix z := fun γ _ => by
    rw [congruenceHom_apply, ← formMatrix_moebius _ (moebius_mem _ hz), map_inv,
      moebius_inv_moebius _ hz]
  rw [averagePoint, hsum _ (congruenceHom ι) formMatrix, Finset.sum_congr rfl e', ← Finset.sum_smul,
    h1, formPoint_smul_formMatrix one_pos hz]

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]

/-- The translates of a point are smooth in the point. -/
theorem contMDiffAt_moebius_snd (a : SL(2, ℝ)) {q : N} {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    ContMDiffAt (J.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : N × ℂ => moebius a p.2) (q, z) :=
  ContMDiffAt.comp (q, z) (((contDiffOn_moebius a).contDiffAt
    (isOpen_upperHalfPlaneSet.mem_nhds hz)).contMDiffAt) contMDiffAt_snd

/-- The average depends smoothly on the point and on the homomorphism. -/
theorem IsCutoff.contMDiffAt_averagePoint (hχ : IsCutoff ι χ) (h : IsProperCocompact ι)
    {ι' : N → Γ →* SL(2, ℝ)} {q : N}
    (hι' : ∀ γ i j, ContMDiffAt J 𝓘(ℝ) ∞ (fun p => (ι' p γ).1 i j) q) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) :
    ContMDiffAt (J.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : N × ℂ => averagePoint ι (ι' p.1) χ p.2)
      (q, z) := by
  obtain ⟨hmem, r, hr, e⟩ := hχ.averagePoint_spec h (ι' q) hz
  refine contMDiffAt_formPoint (fun k l => ?_) hr hmem e
  obtain ⟨S, hS⟩ := hχ.exists_finset h hz
  have hS' : ∀ᶠ p : N × ℂ in 𝓝 (q, z),
      orbitSum ι (congruenceHom (ι' p.1)) (fun w => χ w • formMatrix w) p.2 k l =
        ∑ γ ∈ S, χ (moebius (ι γ) p.2) * ∑ j, (∑ i, (ι' p.1 γ⁻¹).1 k i *
          formMatrix (moebius (ι γ) p.2) i j) * (ι' p.1 γ⁻¹).1 l j := by
    filter_upwards [continuousAt_snd.eventually hS] with p hp
    rw [hp.2 _ (congruenceHom (ι' p.1)) formMatrix, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [congruenceHom_apply]
    rfl
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hS'
  have h1 : ∀ γ i j, ContMDiffAt (J.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ) ∞
      (fun p : N × ℂ => (ι' p.1 γ).1 i j) (q, z) := fun γ i j =>
    ContMDiffAt.comp (q, z) (hι' γ i j) contMDiffAt_fst
  refine ContMDiffAt.sum fun γ _ => ContMDiffAt.mul (ContMDiffAt.comp (q, z)
    hχ.contDiff.contDiffAt.contMDiffAt (contMDiffAt_moebius_snd _ hz))
    (ContMDiffAt.sum fun j _ => ContMDiffAt.mul (ContMDiffAt.sum fun i _ => ContMDiffAt.mul
      (h1 _ _ _) (contMDiffAt_formMatrix (contMDiffAt_moebius_snd _ hz) (moebius_mem _ hz) _ _))
      (h1 _ _ _))

end Average

section Frame

variable {g n : ℕ} {d : ZMod n} {ι : RelatorGroup g →* SL(2, ℝ)} {χ : ℂ → ℝ}

/-- The average of the transfers from one representation to another. -/
def averageFrame (ι : RelatorGroup g →* SL(2, ℝ)) (ρ ρ₀ : IrreducibleRep g n d) (χ : ℂ → ℝ)
    (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  orbitSum ι (transferHom ρ ρ₀) (fun w => χ w • 1) z

/-- The averaged transfer is equivariant. -/
theorem IsCutoff.averageFrame_moebius (hχ : IsCutoff ι χ) (h : IsProperCocompact ι)
    (ρ ρ₀ : IrreducibleRep g n d) (w : FreeGroup (Fin g × Fin 2)) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) :
    averageFrame ι ρ ρ₀ χ (moebius (ι (PresentedGroup.mk _ w)) z) =
      ρ.holonomy w * averageFrame ι ρ ρ₀ χ z * star (ρ₀.holonomy w) := by
  rw [averageFrame, orbitSum_moebius h hχ.hasCompactSupport hχ.tsupport_subset
    (support_smul_subset_tsupport χ _) _ _ hz, transferHom_mk]
  rfl

/-- The averaged transfer from a representation to itself is the identity. -/
theorem IsCutoff.averageFrame_self (hχ : IsCutoff ι χ) (h : IsProperCocompact ι)
    (ρ : IrreducibleRep g n d) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    averageFrame ι ρ ρ χ z = 1 := by
  obtain ⟨S, hS⟩ := hχ.exists_finset h hz
  obtain ⟨h1, hsum⟩ := hS.self_of_nhds
  have e' : ∀ γ ∈ S, χ (moebius (ι γ) z) • transferHom ρ ρ γ⁻¹ 1 =
      χ (moebius (ι γ) z) • (1 : Matrix (Fin n) (Fin n) ℂ) := fun γ _ => by
    obtain ⟨w, hw⟩ := PresentedGroup.mk_surjective _ γ⁻¹
    rw [← hw, transferHom_mk, mul_one, ρ.holonomy_mul_star]
  rw [averageFrame, hsum _ (transferHom ρ ρ) fun _ => 1, Finset.sum_congr rfl e', ← Finset.sum_smul,
    h1, one_smul]

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]

/-- The averaged transfer depends smoothly on the point and on the representation. -/
theorem IsCutoff.contMDiffAt_averageFrame (hχ : IsCutoff ι χ) (h : IsProperCocompact ι)
    {F : N → IrreducibleRep g n d} (ρ₀ : IrreducibleRep g n d) {q : N}
    (hF : IsSmoothFamilyAt J F q) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) (i j : Fin n) :
    ContMDiffAt (J.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : N × ℂ => averageFrame ι (F p.1) ρ₀ χ p.2 i j)
      (q, z) := by
  obtain ⟨S, hS⟩ := hχ.exists_finset h hz
  choose w hw using fun γ : RelatorGroup g => PresentedGroup.mk_surjective _ γ⁻¹
  have hS' : ∀ᶠ p : N × ℂ in 𝓝 (q, z), averageFrame ι (F p.1) ρ₀ χ p.2 i j =
      ∑ γ ∈ S, (χ (moebius (ι γ) p.2) : ℂ) * ∑ l, (F p.1).holonomy (w γ) i l *
        star (ρ₀.holonomy (w γ)) l j := by
    filter_upwards [continuousAt_snd.eventually hS] with p hp
    rw [averageFrame, hp.2 _ (transferHom (F p.1) ρ₀) fun _ => 1, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [← hw, transferHom_mk, mul_one, Matrix.smul_apply, Complex.real_smul, Matrix.mul_apply]
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hS'
  refine ContMDiffAt.sum fun γ _ => contMDiffAt_mul_complex (ContMDiffAt.comp (q, z)
    (ofRealCLM.contDiff.comp hχ.contDiff).contDiffAt.contMDiffAt (contMDiffAt_moebius_snd _ hz))
    (ContMDiffAt.sum fun l _ => contMDiffAt_mul_complex (ContMDiffAt.comp (q, z)
      (hF.contMDiffAt_holonomy (w γ) i l) contMDiffAt_fst) contMDiffAt_const)

/-- The Jacobian of a Moebius transformation is positive. -/
theorem det_fderiv_moebius_pos (a : SL(2, ℝ)) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    0 < (fderiv ℝ (moebius a) z).det := by
  rw [det_fderiv, (wirtinger_of_differentiableAt (differentiableAt_moebius a hz)).1,
    (wirtinger_of_differentiableAt (differentiableAt_moebius a hz)).2, map_zero, sub_zero,
    normSq_pos, (hasDerivAt_moebius a hz).deriv]
  exact inv_ne_zero (pow_ne_zero _ (denom_moebius_ne_zero a hz))

/-- **Trivialisations of a family.**  Near a parameter `q₀` of a smooth family of points of
Teichmüller space with irreducible representations there are smooth families of equivariant maps of
the half-plane with positive Jacobian and of equivariant invertible matrices, from the data at `q₀`
to the others. -/
theorem exists_trivialisation [IsManifold J ∞ N] (hg : 2 ≤ g)
    {c : N → SurfaceGroupExtension g →* SL(2, ℝ)} {F : N → IrreducibleRep g n d} {q₀ : N}
    (hc : ∀ᶠ q in 𝓝 q₀, IsTeichmullerPoint (c q))
    (hcs : ∀ᶠ q in 𝓝 q₀, ∀ x i j,
      ContMDiffAt J 𝓘(ℝ) ∞ (fun p => (markedGenerator (c p) x).1 i j) q)
    (hF : ∀ᶠ q in 𝓝 q₀, IsSmoothFamilyAt J F q) :
    ∃ (U : Set N) (w : N → ℂ → ℂ) (u : N → ℂ → Matrix (Fin n) (Fin n) ℂ), IsOpen U ∧ q₀ ∈ U ∧
      ContMDiffOn (J.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : N × ℂ => w p.1 p.2)
        (U ×ˢ upperHalfPlaneSet) ∧
      (∀ i j, ContMDiffOn (J.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : N × ℂ => u p.1 p.2 i j)
        (U ×ˢ upperHalfPlaneSet)) ∧
      (∀ q ∈ U, ∀ z ∈ upperHalfPlaneSet,
        w q z ∈ upperHalfPlaneSet ∧ 0 < (fderiv ℝ (w q) z).det ∧ IsUnit (u q z)) ∧
      (∀ q ∈ U, ∀ v : FreeGroup (Fin g × Fin 2), ∀ z ∈ upperHalfPlaneSet,
        w q (moebius (FreeGroup.lift (markedGenerator (c q₀)) v) z) =
            moebius (FreeGroup.lift (markedGenerator (c q)) v) (w q z) ∧
          u q (moebius (FreeGroup.lift (markedGenerator (c q₀)) v) z) =
            (F q).holonomy v * u q z * star ((F q₀).holonomy v)) ∧
      ∀ z ∈ upperHalfPlaneSet, w q₀ z = z ∧ u q₀ z = 1 := by
  classical
  obtain ⟨ι₀, hι₀, hp⟩ := exists_surfaceHom hg hc.self_of_nhds
  have hex : ∀ q, IsTeichmullerPoint (c q) → ∃ ι' : RelatorGroup g →* SL(2, ℝ),
      ∀ x, ι' (PresentedGroup.of x) = markedGenerator (c q) x := fun q h =>
    (exists_surfaceHom hg h).imp fun _ h => h.1
  let ι' : N → RelatorGroup g →* SL(2, ℝ) := fun q =>
    if h : IsTeichmullerPoint (c q) then (hex q h).choose else 1
  have hι'of : ∀ q, IsTeichmullerPoint (c q) → ∀ x,
      ι' q (PresentedGroup.of x) = markedGenerator (c q) x := fun q h => by
    simp only [ι', dif_pos h]
    exact (hex q h).choose_spec
  have hι' : ∀ q, IsTeichmullerPoint (c q) → ∀ v,
      ι' q (PresentedGroup.mk _ v) = FreeGroup.lift (markedGenerator (c q)) v := fun q h v =>
    congrArg (fun φ : FreeGroup _ →* _ => φ v) (FreeGroup.ext_hom
      ((ι' q).comp (PresentedGroup.mk _)) (FreeGroup.lift (markedGenerator (c q))) fun x => by
        simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
        exact hι'of q h x)
  have h0 : ι' q₀ = ι₀ := PresentedGroup.ext fun x => by
    rw [hι'of q₀ hc.self_of_nhds, hι₀]
  obtain ⟨χ, hχ⟩ := exists_isCutoff hp
  obtain ⟨U₀, hU₀, hU₀o, hq₀⟩ := mem_nhds_iff.1 (hc.and (hcs.and hF))
  have hsm : ∀ q ∈ U₀, ∀ z ∈ upperHalfPlaneSet, ContMDiffAt (J.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun p : N × ℂ => averagePoint ι₀ (ι' p.1) χ p.2) (q, z) := fun q hq z hz =>
    hχ.contMDiffAt_averagePoint hp (fun γ i j => by
      obtain ⟨v, rfl⟩ := PresentedGroup.mk_surjective _ γ
      refine (contMDiffAt_lift (hU₀ hq).2.1 v i j).congr_of_eventuallyEq ?_
      filter_upwards [hU₀o.mem_nhds hq] with p hp
      rw [hι' p (hU₀ hp).1]) hz
  have hsu : ∀ q ∈ U₀, ∀ z ∈ upperHalfPlaneSet, ∀ i j, ContMDiffAt (J.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun p : N × ℂ => averageFrame ι₀ (F p.1) (F q₀) χ p.2 i j) (q, z) := fun q hq z hz i j =>
    hχ.contMDiffAt_averageFrame hp (F q₀) (hU₀ hq).2.2 hz i j
  have hself : ∀ z ∈ upperHalfPlaneSet, averagePoint ι₀ (ι' q₀) χ z = z := fun z hz => by
    rw [h0, hχ.averagePoint_self hp hz]
  obtain ⟨K, hK, hKU, hcov⟩ := hp.2
  have hpos : ∀ᶠ q in 𝓝 q₀, ∀ z ∈ K, 0 < (fderiv ℝ (averagePoint ι₀ (ι' q) χ) z).det ∧
      (averageFrame ι₀ (F q) (F q₀) χ z).det ≠ 0 := by
    refine hK.eventually_forall_of_forall_eventually fun z hz => ?_
    have hz' := hKU hz
    refine Filter.Eventually.and ?_ ?_
    · have hc1 : ContinuousAt (fun p : N × ℂ =>
          (fderiv ℝ (averagePoint ι₀ (ι' p.1) χ) p.2).det) (q₀, z) :=
        ContinuousLinearMap.continuous_det.continuousAt.comp
          (contMDiffAt_fderiv_param (f := fun q => averagePoint ι₀ (ι' q) χ)
            (hsm q₀ hq₀ z hz')).continuousAt
      refine hc1.eventually (lt_mem_nhds ?_)
      have e : averagePoint ι₀ (ι' q₀) χ =ᶠ[𝓝 z] id := by
        filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz'] with x hx using hself x hx
      simp only [e.fderiv_eq, fderiv_id, ContinuousLinearMap.det, ContinuousLinearMap.coe_id,
        LinearMap.det_id, zero_lt_one]
    · have hc2 : ContinuousAt (fun p : N × ℂ => averageFrame ι₀ (F p.1) (F q₀) χ p.2) (q₀, z) :=
        continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (hsu q₀ hq₀ z hz' i j).continuousAt
      have hc3 := (Continuous.matrix_det (A := fun M : Matrix (Fin n) (Fin n) ℂ => M)
        continuous_id).continuousAt.comp hc2
      refine hc3.eventually_ne ?_
      simp only [Function.comp_apply, hχ.averageFrame_self hp _ hz', Matrix.det_one]
      exact one_ne_zero
  obtain ⟨U, hU, hUo, hqU⟩ := mem_nhds_iff.1 (hpos.and (hU₀o.mem_nhds hq₀))
  have heq : ∀ q ∈ U, ∀ v : FreeGroup (Fin g × Fin 2), ∀ z ∈ upperHalfPlaneSet,
      averagePoint ι₀ (ι' q) χ (moebius (FreeGroup.lift (markedGenerator (c q₀)) v) z) =
          moebius (FreeGroup.lift (markedGenerator (c q)) v) (averagePoint ι₀ (ι' q) χ z) ∧
        averageFrame ι₀ (F q) (F q₀) χ (moebius (FreeGroup.lift (markedGenerator (c q₀)) v) z) =
          (F q).holonomy v * averageFrame ι₀ (F q) (F q₀) χ z * star ((F q₀).holonomy v) := by
    intro q hq v z hz
    rw [← hι' q₀ hc.self_of_nhds, h0, ← hι' q (hU₀ (hU hq).2).1]
    exact ⟨hχ.averagePoint_moebius hp _ _ hz, hχ.averageFrame_moebius hp _ _ _ hz⟩
  refine ⟨U, fun q => averagePoint ι₀ (ι' q) χ, fun q => averageFrame ι₀ (F q) (F q₀) χ, hUo, hqU,
    fun p hp => (hsm p.1 (hU hp.1).2 p.2 hp.2).contMDiffWithinAt,
    fun i j p hp => (hsu p.1 (hU hp.1).2 p.2 hp.2 i j).contMDiffWithinAt, fun q hq z hz => ?_, heq,
    fun z hz => ⟨hself z hz, hχ.averageFrame_self hp _ hz⟩⟩
  have hmem : ∀ x ∈ upperHalfPlaneSet, averagePoint ι₀ (ι' q) χ x ∈ upperHalfPlaneSet := fun x hx =>
    (hχ.averagePoint_spec hp (ι' q) hx).1
  have hdiff : ∀ x ∈ upperHalfPlaneSet, DifferentiableAt ℝ (averagePoint ι₀ (ι' q) χ) x :=
    fun x hx => by
      have h := ContMDiffAt.comp (f := fun y : ℂ => (q, y)) x (hsm q (hU hq).2 x hx)
        (contMDiffAt_const.prodMk contMDiffAt_id)
      exact h.contDiffAt.differentiableAt (by simp)
  obtain ⟨γ, hγ⟩ := hcov z hz
  obtain ⟨v, rfl⟩ := PresentedGroup.mk_surjective _ γ
  obtain ⟨h1, h2⟩ := (hU hq).1 _ hγ
  refine ⟨hmem z hz, ?_, ?_⟩
  · have e : averagePoint ι₀ (ι' q) χ ∘ moebius (ι₀ (PresentedGroup.mk _ v)) =ᶠ[𝓝 z]
        moebius (ι' q (PresentedGroup.mk _ v)) ∘ averagePoint ι₀ (ι' q) χ := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with x hx using
        hχ.averagePoint_moebius hp _ _ hx
    have e' := e.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ (hdiff _ (moebius_mem _ hz))
      (DifferentiableAt.restrictScalars ℝ (differentiableAt_moebius _ hz)), fderiv_comp _
      (DifferentiableAt.restrictScalars ℝ (differentiableAt_moebius _ (hmem z hz)))
      (hdiff z hz)] at e'
    have hdet : ∀ A B : ℂ →L[ℝ] ℂ, (A.comp B).det = A.det * B.det := fun A B =>
      LinearMap.det_comp _ _
    have h3 := mul_pos h1 (det_fderiv_moebius_pos (ι₀ (PresentedGroup.mk _ v)) hz)
    rw [← hdet, e', hdet] at h3
    exact pos_of_mul_pos_right h3 (det_fderiv_moebius_pos _ (hmem z hz)).le
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    rw [hχ.averageFrame_moebius hp _ _ _ hz, Matrix.det_mul, Matrix.det_mul] at h2
    exact right_ne_zero_of_mul (left_ne_zero_of_mul h2)

end Frame

end FurtherTheory.Faithful
