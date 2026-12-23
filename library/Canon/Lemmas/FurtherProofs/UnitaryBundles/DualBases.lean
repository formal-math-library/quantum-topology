/-
Flat bundles of compact groups have dual bases with poles.
-/
import Canon.Lemmas.AffineGroup.MatrixEmbedding
import Canon.Lemmas.FurtherProofs.UnitaryBundles.PolarFrames
import Canon.Lemmas.WittenVolume.Semisimple

/-!
# Dual bases of flat bundles

A representation of a compact group is unitary in some basis, and together with its conjugate it has
determinant one.  So the frames of the flat bundles with values in `SU(N)` give dual bases with poles
to the vector bundles of all flat bundles of the group.  They are smooth near a given representation.

## Main results

* `UnitaryBundles.exists_dual`
-/

noncomputable section

open Filter Topology UpperHalfPlane Matrix
open FlatConnection LowDimensionalTopology.TwistedHodge QuantumRep.SUn FurtherProofs.LaszloSection
open scoped ContDiff MatrixGroups Matrix.Norms.L2Operator

namespace UnitaryBundles

section Doubled

variable {n : ℕ}

/-- A function with values in the matrices is smooth if its entries are. -/
theorem contDiff_of_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Matrix (Fin n) (Fin n) ℂ} (h : ∀ a b, ContDiff ℝ ∞ fun x => F x a b) :
    ContDiff ℝ ∞ F := by
  have e : F = fun x => ∑ a, ∑ b, F x a b • single a b 1 := funext fun x => by
    conv_lhs => rw [matrix_eq_sum_single (F x)]
    simp
  rw [e]
  exact ContDiff.sum fun a _ => ContDiff.sum fun b _ => (h a b).smul contDiff_const

/-- The sum of a matrix and its conjugate. -/
def doubled (U : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin (n + n)) (Fin (n + n)) ℂ :=
  (fromBlocks U 0 0 (U.map (starRingEnd ℂ))).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- Products. -/
theorem doubled_mul (U V : Matrix (Fin n) (Fin n) ℂ) : doubled (U * V) = doubled U * doubled V := by
  rw [doubled, doubled, doubled, submatrix_mul_equiv, fromBlocks_multiply]
  simp [Matrix.map_mul]

/-- The unit matrix. -/
theorem doubled_one : doubled (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  simp [doubled, Matrix.map_one]

/-- The sum of a unitary matrix and its conjugate is unitary of determinant one. -/
theorem doubled_mem {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ unitaryGroup (Fin n) ℂ) :
    doubled U ∈ specialUnitaryGroup (Fin (n + n)) ℂ := by
  have h1 : star (doubled U) = doubled (star U) := by
    rw [doubled, doubled, star_eq_conjTranspose, conjTranspose_submatrix, fromBlocks_conjTranspose,
      conjTranspose_zero]
    rfl
  refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, ?_⟩
  · rw [h1, ← doubled_mul, mem_unitaryGroup_iff.1 hU, doubled_one]
  · rw [doubled, det_submatrix_equiv_self, det_fromBlocks_zero₂₁, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det, ← det_one (n := Fin n) (R := ℂ), ← mem_unitaryGroup_iff.1 hU, det_mul,
      star_eq_conjTranspose, det_conjTranspose]
    rfl

/-- The sum depends smoothly on the matrix. -/
theorem contDiff_doubled : ContDiff ℝ ∞ (doubled : Matrix (Fin n) (Fin n) ℂ → _) :=
  contDiff_of_entries fun a b => by
    have h1 : ∀ a b : Fin n, ContDiff ℝ ∞ fun U : Matrix (Fin n) (Fin n) ℂ => U a b := fun a b =>
      (LaszloRoute.entryCLM a b).contDiff.restrict_scalars ℝ
    simp only [doubled, submatrix_apply]
    rcases finSumFinEquiv.symm a with a | a <;> rcases finSumFinEquiv.symm b with b | b
    exacts [h1 a b, contDiff_const, contDiff_const, Complex.conjCLE.contDiff.comp (h1 a b)]

end Doubled

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {A : Type} [CommRing A] [HopfAlgebra ℂ A]
  {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  {ι : K →* WithConv (A →ₐ[ℂ] ℂ)}

/-- The composition of a smooth function with a map. -/
theorem IsSmoothIn.comp_map {X Y V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {c : X → V}
    {f : X → ℂ} (m : Y → X) {y : Y} (hf : IsSmoothIn c (m y) f) :
    IsSmoothIn (fun y => c (m y)) y fun y => f (m y) := by
  obtain ⟨F, hF, e⟩ := hf
  exact ⟨F, hF, (tendsto_comap_iff.2 tendsto_comap).eventually e⟩

/-- A matrix of coefficients is a summand of a representation in `SU(N)`, which is a smooth function
of it. -/
theorem exists_summand (hι : HopfAlgebra.IsComplexification ι) {n : ℕ} {c : Fin n → Fin n → A}
    (hc : FDComod.IsComatrix (k := ℂ) c) :
    ∃ (W : K →* specialUnitaryGroup (Fin (n + n)) ℂ) (Φ : Matrix (Fin n) (Fin n) ℂ → _)
      (P : Matrix (Fin n) (Fin (n + n)) ℂ) (Q : Matrix (Fin (n + n)) (Fin n) ℂ),
      ContDiff ℝ ∞ Φ ∧ P * Q = 1 ∧ ∀ x, (W x).1 = Φ ((of c).map (ι x).ofConv) ∧
        P * (W x).1 = (of c).map (ι x).ofConv * P ∧ (W x).1 * Q = Q * (of c).map (ι x).ofConv := by
  let R : K →* Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun x => (of c).map (ι x).ofConv
      map_one' := by rw [map_one, HopfAlgebra.map_comatrix_convOne hc]
      map_mul' := fun x y => by rw [map_mul, HopfAlgebra.map_comatrix_convMul hc] }
  obtain ⟨S, T, hST, hTS, hU⟩ := WittenVolume.exists_conj_mem_unitaryGroup R (continuous_matrix
    fun i j => (hι.range_eq.le ⟨c i j, rfl⟩ : IsRepresentativeFunction _).1)
  refine ⟨
    { toFun := fun x => ⟨doubled (S * R x * T), doubled_mem (hU x)⟩
      map_one' := Subtype.ext (by simp [hST, doubled_one])
      map_mul' := fun x y => Subtype.ext (by
        change doubled _ = doubled _ * doubled _
        rw [← doubled_mul, map_mul, mul_assoc (S * R x), ← mul_assoc T, ← mul_assoc T, hTS, one_mul]
        simp only [mul_assoc]) },
    fun X => doubled (S * X * T), (fromCols T 0).submatrix id finSumFinEquiv.symm,
    (fromRows S 0).submatrix finSumFinEquiv.symm id, ?_, ?_, fun x => ⟨rfl, ?_, ?_⟩⟩
  · exact contDiff_doubled.comp ((contDiff_const.mul contDiff_id).mul contDiff_const)
  · rw [submatrix_mul_equiv, fromCols_mul_fromRows, hTS, Matrix.mul_zero, add_zero, submatrix_id_id]
  · change _ * doubled (S * R x * T) = R x * _
    rw [doubled, submatrix_mul_equiv, fromCols_mul_fromBlocks, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hTS]
    change _ = (R x * fromCols T 0).submatrix id finSumFinEquiv.symm
    simp [mul_fromCols]
  · change doubled (S * R x * T) * _ = _ * R x
    rw [doubled, submatrix_mul_equiv, fromBlocks_mul_fromRows, Matrix.mul_assoc, hTS]
    change _ = (fromRows S 0 * R x).submatrix finSumFinEquiv.symm id
    simp [fromRows_mul]

/-- **Dual bases.**  The vector bundles of the flat bundles have columns `φ` and rows `f` with poles
in `D` that are dual bases off `D`, smooth near `ρ₀`. -/
theorem exists_dual (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) (hι : HopfAlgebra.IsComplexification ι)
    (ρ₀ : RelatorGroup g →* K) {D : Set ℍ} (hD : D.Nonempty)
    (hDh : ∀ γ z, mirrorHom h γ • z ∈ D ↔ z ∈ D) {n : ℕ} {c : Fin n → Fin n → A}
    (hc : FDComod.IsComatrix (k := ℂ) c) :
    ∃ (r : ℕ) (f φ : Fin r → Fin n → smoothFamilies ι ρ₀ D),
      (∀ γ (ρ : RelatorGroup g →* K) (z z' : {z // z ∉ D}), mirrorHom h γ • z.1 = z' → ∀ i,
        (∀ s, (f i s).1 (ρ, z') = ∑ l, (f i l).1 (ρ, z) * (ι (ρ γ⁻¹)).ofConv (c l s)) ∧
        ∀ l, ∑ s, (ι (ρ γ⁻¹)).ofConv (c l s) * (φ i s).1 (ρ, z') = (φ i l).1 (ρ, z)) ∧
      ∀ l s, ∑ i, f i l * φ i s = if l = s then 1 else 0 := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, fun i => i.elim0, fun i => i.elim0, fun _ _ _ _ _ i => i.elim0, fun l => l.elim0⟩
  have : NeZero (n + n) := ⟨by omega⟩
  obtain ⟨W, Φ, P, Q, hΦ, hPQ, hW⟩ := exists_summand hι hc
  obtain ⟨k, X, hX, hs⟩ := exists_isPolarFrame hg hh hD hDh (W.comp ρ₀)
  let S : Finset (RelatorGroup g × A) := Finset.univ.image
    fun p : (Fin g × Fin 2) × Fin n × Fin n => (PresentedGroup.of p.1, c p.2.1 p.2.2)
  let p (x) (i j : Fin n) : S := ⟨(PresentedGroup.of x, c i j),
    Finset.mem_image_of_mem _ (Finset.mem_univ (x, i, j))⟩
  let r : (S → ℂ) × ℂ → (Fin g × Fin 2 → Matrix (Fin (n + n)) (Fin (n + n)) ℂ) × ℂ := fun v =>
    (fun x => Φ (of fun i j => v.1 (p x i j)), v.2)
  have hr : ContDiff ℝ ∞ r := (contDiff_pi.2 fun x => hΦ.comp (contDiff_of_entries fun i j =>
    (contDiff_apply ℝ ℂ (p x i j)).comp contDiff_fst)).prodMk contDiff_snd
  have hrc : r ∘ pointCoefficients ι D S = fun y => (generatorValues (W.comp y.1), ↑y.2) :=
    funext fun y => Prod.ext (funext fun x => (hW (y.1 (PresentedGroup.of x))).1.symm) rfl
  let M : Matrix (Fin (n + n)) (Fin (n + n)) (smoothFamilies ι ρ₀ D) := of fun a b =>
    ⟨fun y => X (W.comp y.1) y.2 a b, fun z => ⟨S, .of_comp hr (by
      rw [hrc]
      exact IsSmoothIn.comp_map (fun y : (RelatorGroup g →* K) × {z // z ∉ D} =>
        (W.comp y.1, (y.2 : ℂ))) (y := (ρ₀, z)) (hs z z.2 a b))⟩,
      k, fun ρ => (hX (W.comp ρ)).hasPoles a b⟩
  have hM : ∀ ρ z, (familyEval ι ρ₀ D ρ z).mapMatrix M = X (W.comp ρ) z := fun ρ z => rfl
  have hdet : M.det = 1 := Subtype.ext (funext fun y => by
    have h1 := AlgHom.map_det (familyEval ι ρ₀ D y.1 y.2) M
    rw [hM, (hX _).det_eq_one _ y.2.2] at h1
    exact h1)
  have hinv : ∀ x, (W x⁻¹).1 * (W x).1 = 1 := fun x =>
    congrArg Subtype.val ((map_mul W x⁻¹ x).symm.trans (by rw [inv_mul_cancel, map_one]))
  have hadj : ∀ x, (W x).1.adjugate = (W x⁻¹).1 := fun x => by
    rw [← one_mul (adjugate _), ← hinv, mul_assoc, mul_adjugate,
      (mem_specialUnitaryGroup_iff.1 (W x).2).2, one_smul, mul_one]
  have hf : ∀ ρ z i l, ((M.adjugate * Q.map (algebraMap ℂ (smoothFamilies ι ρ₀ D))) i l).1 (ρ, z) =
      ((X (W.comp ρ) z).adjugate * Q) i l := fun ρ z i l => by
    rw [← hM, ← AlgHom.map_adjugate]
    exact congrFun (congrFun (Matrix.map_mul (f := (familyEval ι ρ₀ D ρ z).toRingHom)) i) l
  have hφ : ∀ ρ z i s, ((P.map (algebraMap ℂ (smoothFamilies ι ρ₀ D)) * M) s i).1 (ρ, z) =
      (P * X (W.comp ρ) z) s i := fun ρ z i s => by
    rw [← hM]
    exact congrFun (congrFun (Matrix.map_mul (f := (familyEval ι ρ₀ D ρ z).toRingHom)) s) i
  refine ⟨n + n, fun i l => (M.adjugate * Q.map (algebraMap ℂ (smoothFamilies ι ρ₀ D))) i l,
    fun i s => (P.map (algebraMap ℂ (smoothFamilies ι ρ₀ D)) * M) s i,
    fun γ ρ z z' hz i => ⟨fun s => ?_, fun l => ?_⟩, fun l s => ?_⟩
  · simp only [hf]
    rw [← hz, (hX _).apply_smul, adjugate_mul_distrib, MonoidHom.comp_apply, hadj, Matrix.mul_assoc,
      ← map_inv, (hW _).2.2, ← Matrix.mul_assoc]
    rfl
  · simp only [hφ]
    rw [← hz, (hX _).apply_smul]
    change ((of c).map (ι (ρ γ⁻¹)).ofConv * (P * ((W (ρ γ)).1 * X (W.comp ρ) z))) l i = _
    rw [← Matrix.mul_assoc, ← (hW _).2.1, Matrix.mul_assoc, ← Matrix.mul_assoc (W _).1, map_inv,
      hinv, Matrix.one_mul]
  · have h1 : P.map (algebraMap ℂ (smoothFamilies ι ρ₀ D)) * M *
        (M.adjugate * Q.map (algebraMap ℂ (smoothFamilies ι ρ₀ D))) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc M, mul_adjugate, hdet, one_smul, Matrix.one_mul,
        ← Matrix.map_mul, hPQ, Matrix.map_one _ (map_zero _) (map_one _)]
    exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans
      ((congrFun (congrFun h1 s) l).trans (by simp only [one_apply, eq_comm]))

end UnitaryBundles
