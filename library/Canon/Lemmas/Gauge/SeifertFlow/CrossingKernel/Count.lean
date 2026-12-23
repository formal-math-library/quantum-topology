/-
The count of the kernel at a crossing.
-/
import Canon.Lemmas.Gauge.SeifertFlow.Arithmetic
import Canon.Lemmas.Gauge.SeifertFlow.CrossingKernel.Action
import Canon.Lemmas.Gauge.SeifertFlow.CrossingKernel.Kernel

/-!
# The kernel at a crossing

Let one fibre component pass through an integral difference. The common kernel of the fibre and the
horizontal part at the crossing is the sum of the pairs without antiholomorphic and of those
without holomorphic part, on which the change of the fibre part is half and minus half the
identity. The difference of their dimensions is twice the sum of floor and ceiling over the entry
lines.

* `Gauge.SeifertFlow.finrank_eq_sum_of_parts`: dimensions by parts.
* `Gauge.SeifertFlow.exists_crossing_subspaces`: the two spaces.
-/

open Set Function Filter Topology Module Manifold3.SeifertBlocks
open scoped Manifold ContDiff ComplexConjugate Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.SeifertFlow

/-- The line kernels have finite dimension. -/
theorem finiteDimensional_lineKernel {β : Fin 3 → ℤ} (hβ : ∀ i, 0 < β i) (N m : Fin 3 → ℤ) :
    FiniteDimensional ℝ (lineKernel N β fun i => (m i : ℝ) / β i) := by
  rw [← map_poleSpace_weightMul hβ N m]
  exact Module.Finite.trans ℂ _

/-- A subspace that two families of linear maps send bijectively onto given finite-dimensional
spaces has the sum of their dimensions. -/
theorem finrank_eq_sum_of_parts {V : Type*} [AddCommGroup V] [Module ℝ V] {β : Fin 3 → ℤ}
    (hβ : ∀ i, 0 < β i) (U : Submodule ℝ V) (φ : V →ₗ[ℝ] Fin 2 → (ℂ → ℂ) × (ℂ → ℂ))
    (N : Fin 2 → Fin 3 → ℤ) (hmem : ∀ v ∈ U, ∀ i, φ v i ∈ lineSpace (N i) β)
    (hinj : ∀ v ∈ U, φ v = 0 → v = 0)
    (hsurj : ∀ y, (∀ i, y i ∈ lineSpace (N i) β) → ∃ v ∈ U, φ v = y) :
    FiniteDimensional ℝ U ∧
      finrank ℝ U = ∑ i, (finrank ℝ (lineKernel (N i) β fun _ => 0) +
        finrank ℝ (lineKernel (N i) β fun l => (coneExponent β l : ℝ) / β l)) := by
  have f0 : ∀ i, FiniteDimensional ℝ (lineKernel (N i) β fun _ => 0) := fun i => by
    rw [show (fun _ : Fin 3 => (0 : ℝ)) = fun l => (((0 : Fin 3 → ℤ) l : ℤ) : ℝ) / β l by
      funext l; simp]
    exact finiteDimensional_lineKernel hβ (N i) 0
  have f1 := fun i => finiteDimensional_lineKernel hβ (N i) (coneExponent β)
  let ψ : U →ₗ[ℝ] ∀ i, ((lineKernel (N i) β fun _ => 0) ×
      (lineKernel (N i) β fun l => (coneExponent β l : ℝ) / β l)) :=
    { toFun := fun v i => (⟨(φ v i).1, (hmem v v.2 i).1⟩, ⟨(φ v i).2, (hmem v v.2 i).2⟩)
      map_add' := fun v w => funext fun i => by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> simp
      map_smul' := fun r v => funext fun i => by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> simp }
  have hψ : Bijective ψ := by
    refine ⟨(injective_iff_map_eq_zero ψ).2 fun v h =>
      Subtype.ext (hinj v v.2 (funext fun i => ?_)), fun y => ?_⟩
    · exact Prod.ext (congrArg Subtype.val (congrArg Prod.fst (congrFun h i)))
        (congrArg Subtype.val (congrArg Prod.snd (congrFun h i)))
    · obtain ⟨v, hv, he⟩ := hsurj (fun i => ((y i).1.1, (y i).2.1)) fun i => ⟨(y i).1.2, (y i).2.2⟩
      exact ⟨⟨v, hv⟩, funext fun i => Prod.ext (Subtype.ext (congrArg Prod.fst (congrFun he i)))
        (Subtype.ext (congrArg Prod.snd (congrFun he i)))⟩
  let e := LinearEquiv.ofBijective ψ hψ
  refine ⟨e.symm.finiteDimensional, ?_⟩
  rw [e.finrank_eq, finrank_pi_fintype]
  exact Finset.sum_congr rfl fun i _ => finrank_prod

/-- A kernel carried along an equivalence, for a symbol with square `-1`. -/
theorem mem_kernel_iff_conj {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] (Q : V ≃ₗ[ℝ] W) (S L T : Module.End ℝ W) (hS : ∀ x, S (S x) = -x) (v : V) :
    Q v ∈ LinearMap.ker L ⊓ LinearMap.ker T ↔
      Q.symm.conj (S ∘ₗ L) v = 0 ∧ Q.symm.conj T v = 0 := by
  simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_symm, LinearMap.comp_apply, LinearEquiv.map_eq_zero_iff]
  refine and_congr_left' ⟨fun h => by rw [h, map_zero], fun h => ?_⟩
  exact neg_eq_zero.1 ((hS _).symm.trans (by rw [h, map_zero]))

/-- A difference of operators carried along an equivalence. -/
theorem conj_sub_apply_eq {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] (Q : V ≃ₗ[ℝ] W) (S L₁ L₀ : Module.End ℝ W) {r : ℝ} {v : V}
    (h : S (L₁ (Q v) - L₀ (Q v)) = r • Q v) :
    Q.symm.conj (S ∘ₗ L₁) v - Q.symm.conj (S ∘ₗ L₀) v = r • v := by
  refine Q.injective ?_
  simpa [LinearEquiv.conj_apply_apply] using h

/-- The signed count of several lines. -/
theorem sum_alternating {β : Fin 3 → ℤ} (hβ : ∀ i, 0 < β i) (N : Fin 2 → Fin 3 → ℤ) :
    ((∑ i, (finrank ℝ (lineKernel (N i) β fun _ => 0) +
        finrank ℝ (lineKernel (N i) β fun l => (coneExponent β l : ℝ) / β l)) : ℕ) : ℤ) -
      (∑ i, (finrank ℝ (lineKernel (-N i) β fun _ => 0) +
        finrank ℝ (lineKernel (-N i) β fun l => (coneExponent β l : ℝ) / β l)) : ℕ) =
      2 * ∑ l, ∑ i, floorCeil (β l) (N i l) := by
  have h0 := finrank_lineKernel_alternating hβ (N 0)
  have h1 := finrank_lineKernel_alternating hβ (N 1)
  simp only [Fin.sum_univ_two, Fin.sum_univ_three] at h0 h1 ⊢
  push_cast
  linear_combination h0 + h1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  {B : Manifold3.SeifertBlocks o α β a b} (hβ : ∀ i, 0 < β i)
  {n n' : Fin 3 → Fin 2 → ℤ} {G H : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
  (hG : IsPantsFrame α β a b n G) (hH : IsPantsFrame α β a b n' H)
  {c : ℝ} {d : Fin 2 → ℝ} {k : ℤ} (hk : c - d 0 = k) (hne : ∀ k' : ℤ, c - d 1 ≠ k')
  {f e e₀ e₁ : skewHermitianForms (𝓡 3) M}
  (hf : HasReading B G (lineForm α β n fun _ => c) f.1)
  (he : HasReading B H (lineForm α β n' d) e.1)
  (hF : ∀ (x : M) (v : TangentSpace (𝓡 3) x),
    twistedCurvature (matrixPair (𝓡 3) M (f, e)).1 x ((B.fibreData hβ).field x) v = 0)
  (hΦ : Manifold.IsSmoothForm (𝓡 3) (matrixPair (𝓡 3) M (f, e)).1)

include hne in
/-- The second column has no integral difference. -/
theorem ne_of_ne_zero {l : Fin 2} (hl : l ≠ 0) (k' : ℤ) : c - d l ≠ k' := by
  rw [show l = 1 by omega]
  exact hne k'

/-- The kernel on the sections. -/
theorem mem_invariantKernel_iff (v : (pairCharts (B.contactMetric hβ one_ne_zero) o
      MatrixValues).SmoothSection) :
    pairEquiv (B.contactMetric hβ one_ne_zero) o MatrixValues v ∈ invariantKernel hβ hF hΦ ↔
      (B.fibreData hβ).fibreOp hF hΦ v = 0 ∧ (B.fibreData hβ).horizontalOp hF hΦ v = 0 :=
  mem_kernel_iff_conj (pairEquiv (B.contactMetric hβ one_ne_zero) o MatrixValues)
    ((B.fibreData hβ).circleCalculus hF hΦ).symbol ((B.fibreData hβ).circleCalculus hF hΦ).liePair
    ((B.fibreData hβ).circleCalculus hF hΦ).horizontalPart
    ((B.fibreData hβ).circleCalculus hF hΦ).symbol_symbol v

variable (he₀ : HasReading B H (lineForm α β n' (d + ![1 / 4, 0])) e₀.1)
  (he₁ : HasReading B H (lineForm α β n' (d - ![1 / 4, 0])) e₁.1)
  (hF₀ : ∀ (x : M) (v : TangentSpace (𝓡 3) x),
    twistedCurvature (matrixPair (𝓡 3) M (f, e₀)).1 x ((B.fibreData hβ).field x) v = 0)
  (hΦ₀ : Manifold.IsSmoothForm (𝓡 3) (matrixPair (𝓡 3) M (f, e₀)).1)
  (hF₁ : ∀ (x : M) (v : TangentSpace (𝓡 3) x),
    twistedCurvature (matrixPair (𝓡 3) M (f, e₁)).1 x ((B.fibreData hβ).field x) v = 0)
  (hΦ₁ : Manifold.IsSmoothForm (𝓡 3) (matrixPair (𝓡 3) M (f, e₁)).1)

include hG hH hk hne hf he he₀ he₁ in
/-- **The eigenvalue on a part.** On invariant pairs with `h = σ I f` and `v = σ I u` the fibre
part changes by `σ / 2`. -/
theorem fibreOp_sub_eq {σ : ℝ} (hσ : σ * σ = 1)
    {w : valuedForms (𝓡 3) M MatrixValues 1 × valuedForms (𝓡 3) M MatrixValues 3}
    (hw : w ∈ invariantKernel hβ hF hΦ)
    (hs : ∀ (i : Fin 2) (z : ℂ),
      sliceEntry G H i 0 (densityReading B hβ w.2) z =
          (σ : ℂ) * Complex.I * sliceEntry G H i 0 (valueReading B ((1 : ℝ), 0) w.1) z ∧
        sliceEntry G H i 0 (liftReading B Complex.I w.1) z =
          (σ : ℂ) * Complex.I * sliceEntry G H i 0 (liftReading B 1 w.1) z) :
    ((B.fibreData hβ).circleCalculus hF₁ hΦ₁).symbol
        (((B.fibreData hβ).circleCalculus hF₁ hΦ₁).liePair w -
          ((B.fibreData hβ).circleCalculus hF₀ hΦ₀).liePair w) = (σ * (1 / 2)) • w := by
  rw [symbol_liePair_sub_eq hβ hG hH hf he₀ he₁ hF₀ hΦ₀ hF₁ hΦ₁ (j := 0) hσ
    (fun p hp i l hl => frameEntry_readings_eq_zero hβ hG hH hf he hF hΦ hw
      (ne_of_ne_zero hne hl) hp)
    fun p hp i => ?_]
  · rw [show (d + ![1 / 4, 0] : Fin 2 → ℝ) 0 - (d - ![1 / 4, 0] : Fin 2 → ℝ) 0 = (1 / 2 : ℝ) by
      simp; ring]
  obtain ⟨r1, r2, r3⟩ := frameEntry_readings_eq hβ hG hH hf he hF hΦ hw (i := i) hk hp
  rw [r1, r2, r3, r3, (hs i p.2).1, (hs i p.2).2]
  constructor <;> ring

include hG hH hk hne hf he he₀ he₁ in
/-- Without antiholomorphic part the fibre part changes by a half. -/
theorem eigen_of_antiParts
    {w : valuedForms (𝓡 3) M MatrixValues 1 × valuedForms (𝓡 3) M MatrixValues 3}
    (hw : w ∈ invariantKernel hβ hF hΦ) (h : antiParts B hβ G H 0 w = 0) :
    ((B.fibreData hβ).circleCalculus hF₁ hΦ₁).symbol
        (((B.fibreData hβ).circleCalculus hF₁ hΦ₁).liePair w -
          ((B.fibreData hβ).circleCalculus hF₀ hΦ₀).liePair w) = (1 / 2 : ℝ) • w := by
  rw [fibreOp_sub_eq hβ hG hH hk hne hf he hF hΦ he₀ he₁ hF₀ hΦ₀ hF₁ hΦ₁ (σ := 1) (one_mul 1)
    hw fun i z => ?_, one_mul]
  have h1 := congrArg conj (congrFun (congrArg Prod.fst (congrFun h i)) z)
  have h2 := congrArg conj (congrFun (congrArg Prod.snd (congrFun h i)) z)
  rw [antiParts_fst, Complex.conj_conj] at h1
  rw [antiParts_snd, Complex.conj_conj] at h2
  simp only [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, map_zero] at h1 h2
  push_cast
  exact ⟨by linear_combination h1,
    by linear_combination -Complex.I * h2 +
      sliceEntry G H i 0 (liftReading B Complex.I w.1) z * Complex.I_mul_I⟩

include hG hH hk hne hf he he₀ he₁ in
/-- Without holomorphic part it changes by minus a half. -/
theorem eigen_of_holoParts
    {w : valuedForms (𝓡 3) M MatrixValues 1 × valuedForms (𝓡 3) M MatrixValues 3}
    (hw : w ∈ invariantKernel hβ hF hΦ) (h : holoParts B hβ G H 0 w = 0) :
    ((B.fibreData hβ).circleCalculus hF₁ hΦ₁).symbol
        (((B.fibreData hβ).circleCalculus hF₁ hΦ₁).liePair w -
          ((B.fibreData hβ).circleCalculus hF₀ hΦ₀).liePair w) = (-(1 / 2) : ℝ) • w := by
  rw [fibreOp_sub_eq hβ hG hH hk hne hf he hF hΦ he₀ he₁ hF₀ hΦ₀ hF₁ hΦ₁ (σ := -1) (by norm_num)
    hw fun i z => ?_, neg_one_mul]
  have h1 := (congrFun (congrArg Prod.fst (congrFun h i)) z)
  have h2 := (congrFun (congrArg Prod.snd (congrFun h i)) z)
  rw [holoParts_fst] at h1
  rw [holoParts_snd] at h2
  simp only [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero] at h1 h2
  push_cast
  exact ⟨by linear_combination h1,
    by linear_combination Complex.I * h2 +
      sliceEntry G H i 0 (liftReading B Complex.I w.1) z * Complex.I_mul_I⟩

/-- The kernel pairs without antiholomorphic part. -/
def holomorphicKernel (G H : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ) :
    Submodule ℝ (valuedForms (𝓡 3) M MatrixValues 1 × valuedForms (𝓡 3) M MatrixValues 3) :=
  invariantKernel hβ hF hΦ ⊓ LinearMap.ker (antiParts B hβ G H 0)

/-- The kernel pairs without holomorphic part. -/
def antiholomorphicKernel (G H : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ) :
    Submodule ℝ (valuedForms (𝓡 3) M MatrixValues 1 × valuedForms (𝓡 3) M MatrixValues 3) :=
  invariantKernel hβ hF hΦ ⊓ LinearMap.ker (holoParts B hβ G H 0)

include hG hH hk hne hf he in
/-- The dimension of the pairs without antiholomorphic part. -/
theorem finrank_holomorphicKernel :
    FiniteDimensional ℝ (holomorphicKernel hβ hF hΦ G H) ∧
      finrank ℝ (holomorphicKernel hβ hF hΦ G H) =
        ∑ i, (finrank ℝ (lineKernel (entryLine α n n' k i 0) β fun _ => 0) +
          finrank ℝ (lineKernel (entryLine α n n' k i 0) β
            fun l => (coneExponent β l : ℝ) / β l)) := by
  have hkk : ∀ i : Fin 2, (fun _ => c) i - d 0 = k := fun _ => hk
  refine finrank_eq_sum_of_parts hβ _ (holoParts B hβ G H 0) _ (fun v hv i => ?_)
    (fun v hv h => ?_) fun y hy => ?_
  · exact (parts_mem_lineSpace hβ hG hH hf he hF hΦ (Submodule.mem_inf.1 hv).1 (hkk i)).1
  · exact eq_zero_of_parts hβ hG hH hf he hF hΦ (Submodule.mem_inf.1 hv).1 hkk
      (fun _ _ hl => ne_of_ne_zero hne hl) h (Submodule.mem_inf.1 hv).2
  · obtain ⟨w, hw, h1, h2⟩ :=
      exists_parts_eq hβ hG hH hf he hF hΦ hkk hy (y' := 0) fun i => zero_mem _
    exact ⟨w, Submodule.mem_inf.2 ⟨hw, h2⟩, h1⟩

include hG hH hk hne hf he in
/-- The dimension of the pairs without holomorphic part. -/
theorem finrank_antiholomorphicKernel :
    FiniteDimensional ℝ (antiholomorphicKernel hβ hF hΦ G H) ∧
      finrank ℝ (antiholomorphicKernel hβ hF hΦ G H) =
        ∑ i, (finrank ℝ (lineKernel (-entryLine α n n' k i 0) β fun _ => 0) +
          finrank ℝ (lineKernel (-entryLine α n n' k i 0) β
            fun l => (coneExponent β l : ℝ) / β l)) := by
  have hkk : ∀ i : Fin 2, (fun _ => c) i - d 0 = k := fun _ => hk
  refine finrank_eq_sum_of_parts hβ _ (antiParts B hβ G H 0) _ (fun v hv i => ?_)
    (fun v hv h => ?_) fun y hy => ?_
  · exact (parts_mem_lineSpace hβ hG hH hf he hF hΦ (Submodule.mem_inf.1 hv).1 (hkk i)).2
  · exact eq_zero_of_parts hβ hG hH hf he hF hΦ (Submodule.mem_inf.1 hv).1 hkk
      (fun _ _ hl => ne_of_ne_zero hne hl) (Submodule.mem_inf.1 hv).2 h
  · obtain ⟨w, hw, h1, h2⟩ :=
      exists_parts_eq hβ hG hH hf he hF hΦ hkk (y := 0) (fun i => zero_mem _) hy
    exact ⟨w, Submodule.mem_inf.2 ⟨hw, h1⟩, h2⟩

include hG hH hk hf he in
/-- Every pair of the kernel is a sum of the two kinds. -/
theorem mem_sup_of_mem_invariantKernel
    {w : valuedForms (𝓡 3) M MatrixValues 1 × valuedForms (𝓡 3) M MatrixValues 3}
    (hw : w ∈ invariantKernel hβ hF hΦ) :
    w ∈ holomorphicKernel hβ hF hΦ G H ⊔ antiholomorphicKernel hβ hF hΦ G H := by
  have hkk : ∀ i : Fin 2, (fun _ => c) i - d 0 = k := fun _ => hk
  obtain ⟨w₁, hw₁, e1, e2⟩ := exists_parts_eq hβ hG hH hf he hF hΦ hkk
    (y := holoParts B hβ G H 0 w) (y' := 0)
    (fun i => (parts_mem_lineSpace hβ hG hH hf he hF hΦ hw (hkk i)).1) fun i => zero_mem _
  rw [← add_sub_cancel w₁ w]
  exact Submodule.add_mem_sup (Submodule.mem_inf.2 ⟨hw₁, e2⟩)
    (Submodule.mem_inf.2 ⟨Submodule.sub_mem _ hw hw₁,
      (map_sub _ _ _).trans (sub_eq_zero.2 e1.symm)⟩)

/-- A pair of the kernel as a section. -/
theorem fibreOp_facts_of_pair {r : ℝ}
    (v : (pairCharts (B.contactMetric hβ one_ne_zero) o MatrixValues).SmoothSection)
    (hv : pairEquiv (B.contactMetric hβ one_ne_zero) o MatrixValues v ∈ invariantKernel hβ hF hΦ)
    (h : ((B.fibreData hβ).circleCalculus hF₁ hΦ₁).symbol
        (((B.fibreData hβ).circleCalculus hF₁ hΦ₁).liePair
            (pairEquiv (B.contactMetric hβ one_ne_zero) o MatrixValues v) -
          ((B.fibreData hβ).circleCalculus hF₀ hΦ₀).liePair
            (pairEquiv (B.contactMetric hβ one_ne_zero) o MatrixValues v)) =
      r • pairEquiv (B.contactMetric hβ one_ne_zero) o MatrixValues v) :
    (B.fibreData hβ).fibreOp hF hΦ v = 0 ∧ (B.fibreData hβ).horizontalOp hF hΦ v = 0 ∧
      (B.fibreData hβ).fibreOp hF₁ hΦ₁ v - (B.fibreData hβ).fibreOp hF₀ hΦ₀ v = r • v :=
  ⟨((mem_invariantKernel_iff hβ hF hΦ v).1 hv).1, ((mem_invariantKernel_iff hβ hF hΦ v).1 hv).2,
    conj_sub_apply_eq (pairEquiv (B.contactMetric hβ one_ne_zero) o MatrixValues)
      ((B.fibreData hβ).circleCalculus hF₁ hΦ₁).symbol
      ((B.fibreData hβ).circleCalculus hF₁ hΦ₁).liePair
      ((B.fibreData hβ).circleCalculus hF₀ hΦ₀).liePair h⟩

include hG hH hk hne hf he he₀ he₁ in
/-- The sections of the pairs without antiholomorphic part. -/
theorem fibreOp_facts_holomorphic
    (v : (pairCharts (B.contactMetric hβ one_ne_zero) o MatrixValues).SmoothSection)
    (hv : pairEquiv (B.contactMetric hβ one_ne_zero) o MatrixValues v ∈
      holomorphicKernel hβ hF hΦ G H) :
    (B.fibreData hβ).fibreOp hF hΦ v = 0 ∧ (B.fibreData hβ).horizontalOp hF hΦ v = 0 ∧
      (B.fibreData hβ).fibreOp hF₁ hΦ₁ v - (B.fibreData hβ).fibreOp hF₀ hΦ₀ v =
        (1 / 2 : ℝ) • v := by
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hv
  exact fibreOp_facts_of_pair hβ hF hΦ hF₀ hΦ₀ hF₁ hΦ₁ v h1
    (eigen_of_antiParts hβ hG hH hk hne hf he hF hΦ he₀ he₁ hF₀ hΦ₀ hF₁ hΦ₁ h1 h2)

include hG hH hk hne hf he he₀ he₁ in
/-- The sections of the pairs without holomorphic part. -/
theorem fibreOp_facts_antiholomorphic
    (v : (pairCharts (B.contactMetric hβ one_ne_zero) o MatrixValues).SmoothSection)
    (hv : pairEquiv (B.contactMetric hβ one_ne_zero) o MatrixValues v ∈
      antiholomorphicKernel hβ hF hΦ G H) :
    (B.fibreData hβ).fibreOp hF hΦ v = 0 ∧ (B.fibreData hβ).horizontalOp hF hΦ v = 0 ∧
      (B.fibreData hβ).fibreOp hF₁ hΦ₁ v - (B.fibreData hβ).fibreOp hF₀ hΦ₀ v =
        (-(1 / 2) : ℝ) • v := by
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hv
  exact fibreOp_facts_of_pair hβ hF hΦ hF₀ hΦ₀ hF₁ hΦ₁ v h1
    (eigen_of_holoParts hβ hG hH hk hne hf he hF hΦ he₀ he₁ hF₀ hΦ₀ hF₁ hΦ₁ h1 h2)

include hG hH hk hne hf he he₀ he₁ in
/-- **The crossing.** The common kernel is spanned by two spaces on which the fibre part changes by
a half and by minus a half, with the difference of dimensions given by the entry lines. -/
theorem exists_crossing_subspaces :
    ∃ U U' : Submodule ℝ (pairCharts (B.contactMetric hβ one_ne_zero) o MatrixValues).SmoothSection,
      FiniteDimensional ℝ U ∧ FiniteDimensional ℝ U' ∧
      (∀ v ∈ U, (B.fibreData hβ).fibreOp hF hΦ v = 0 ∧ (B.fibreData hβ).horizontalOp hF hΦ v = 0 ∧
        (B.fibreData hβ).fibreOp hF₁ hΦ₁ v - (B.fibreData hβ).fibreOp hF₀ hΦ₀ v =
          (1 / 2 : ℝ) • v) ∧
      (∀ v ∈ U', (B.fibreData hβ).fibreOp hF hΦ v = 0 ∧ (B.fibreData hβ).horizontalOp hF hΦ v = 0 ∧
        (B.fibreData hβ).fibreOp hF₁ hΦ₁ v - (B.fibreData hβ).fibreOp hF₀ hΦ₀ v =
          (-(1 / 2) : ℝ) • v) ∧
      (∀ v, (B.fibreData hβ).fibreOp hF hΦ v = 0 → (B.fibreData hβ).horizontalOp hF hΦ v = 0 →
        v ∈ U ⊔ U') ∧
      (finrank ℝ U : ℤ) - finrank ℝ U' =
        2 * ∑ l, ∑ i, floorCeil (β l) (n l i - n' l 0 + k * α l) := by
  have h1 := finrank_holomorphicKernel hβ hG hH hk hne hf he hF hΦ
  have h2 := finrank_antiholomorphicKernel hβ hG hH hk hne hf he hF hΦ
  have := h1.1
  have := h2.1
  refine ⟨(holomorphicKernel hβ hF hΦ G H).map
      (pairEquiv (B.contactMetric hβ one_ne_zero) o MatrixValues).symm.toLinearMap,
    (antiholomorphicKernel hβ hF hΦ G H).map
      (pairEquiv (B.contactMetric hβ one_ne_zero) o MatrixValues).symm.toLinearMap,
    inferInstance, inferInstance,
    fun v hv => ?_, fun v hv => ?_, fun v hv hv' => ?_, ?_⟩
  · exact fibreOp_facts_holomorphic hβ hG hH hk hne hf he hF hΦ he₀ he₁ hF₀ hΦ₀ hF₁ hΦ₁ v
      ((Submodule.mem_map_equiv _).1 hv)
  · exact fibreOp_facts_antiholomorphic hβ hG hH hk hne hf he hF hΦ he₀ he₁ hF₀ hΦ₀ hF₁ hΦ₁ v
      ((Submodule.mem_map_equiv _).1 hv)
  · rw [← Submodule.map_sup, Submodule.mem_map_equiv, LinearEquiv.symm_symm]
    exact mem_sup_of_mem_invariantKernel hβ hG hH hk hf he hF hΦ
      ((mem_invariantKernel_iff hβ hF hΦ v).2 ⟨hv, hv'⟩)
  · rw [LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq, h1.2, h2.2]
    exact sum_alternating hβ (fun i => entryLine α n n' k i 0)

end Gauge.SeifertFlow

end
