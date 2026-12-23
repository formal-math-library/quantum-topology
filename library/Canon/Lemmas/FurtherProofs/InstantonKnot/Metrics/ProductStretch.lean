/-
Metrics on both factors of a product.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Positive
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ProductFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Comap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.One

/-!
# Metrics on both factors

Let the metrics of two Riemannian manifolds change.  Their product gets another metric, too, which
is the product of the new metrics.

## Main definition

* `FurtherProofs.InstantonKnot.MetricFrame.Stretch.prod`: the metric of the product.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.stretch_prod`: it is the product of the new metrics.
* `FurtherProofs.InstantonKnot.MetricFrame.IsIsometry.prod`: products of isometries.
-/

open scoped Manifold ContDiff Matrix
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {m n : ℕ}

section Turn

variable (A A' : Matrix (Fin m) (Fin m) ℝ) (B B' : Matrix (Fin n) (Fin n) ℝ)

theorem productTurn_mul :
    productTurn A B * productTurn A' B' = productTurn (A * A') (B * B') := by
  simp [productTurn, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]

theorem transpose_productTurn : (productTurn A B)ᵀ = productTurn Aᵀ Bᵀ := by
  simp [productTurn, Matrix.fromBlocks_transpose]

theorem det_productTurn : (productTurn A B).det = A.det * B.det := by
  rw [productTurn, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]

end Turn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {N : Type*} [TopologicalSpace N] [ChartedSpace K N]
  [IsManifold J ∞ N] {T : MetricFrame I M m} {T' : MetricFrame J N n}

namespace MetricFrame

/-- The matrices of metrics on both factors are smooth in the gauges. -/
private theorem contMDiffOn_productTurn {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {G : P → T.Stretch} (hG : IsSmoothFamily G) {G' : P → T'.Stretch} (hG' : IsSmoothFamily G')
    (k : (T.prod T').Index) (i j : Fin (m + n)) :
    ContMDiffOn (𝓘(ℝ, P).prod (I.prod J)) 𝓘(ℝ, ℝ) ∞
      (fun z : P × M × N => ((T.prod T').turn k z.2 * productTurn ((G z.1).toFun z.2.1)
        ((G' z.1).toFun z.2.2) * ((T.prod T').turn k z.2)ᵀ) i j)
          (univ ×ˢ (T.prod T').source k) := by
  have h (z : P × M × N) : (T.prod T').turn k z.2 * productTurn ((G z.1).toFun z.2.1)
      ((G' z.1).toFun z.2.2) * ((T.prod T').turn k z.2)ᵀ =
        productTurn ((G z.1).turned k.1 z.2.1) ((G' z.1).turned k.2 z.2.2) := by
    rw [Stretch.turned, Stretch.turned, ← productTurn_mul, ← productTurn_mul,
      ← transpose_productTurn]
    rfl
  simp only [h]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [productTurn_castAdd_castAdd]
    exact (hG k.1 i j).comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).contMDiffOn
      fun _ hz => ⟨hz.1, hz.2.1⟩
  · simp only [productTurn_castAdd_natAdd]
    exact contMDiffOn_const
  · simp only [productTurn_natAdd_castAdd]
    exact contMDiffOn_const
  · simp only [productTurn_natAdd_natAdd]
    have h1 : ContMDiff (𝓘(ℝ, P).prod (I.prod J)) (𝓘(ℝ, P).prod J) ∞
        fun z : P × M × N => (z.1, z.2.2) := contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd)
    have h2 := (hG' k.2 i j).comp h1.contMDiffOn (s := univ ×ˢ (T.prod T').source k)
      fun _ hz => ⟨hz.1, hz.2.2⟩
    exact h2

/-- **The metric of a product** whose factors have other metrics. -/
def Stretch.prod (G : T.Stretch) (G' : T'.Stretch) : (T.prod T').Stretch where
  toFun p := productTurn (G.toFun p.1) (G'.toFun p.2)
  det_pos p := by
    rw [det_productTurn]
    exact mul_pos (G.det_pos p.1) (G'.det_pos p.2)
  contMDiffOn k i j := by
    have h := contMDiffOn_productTurn (isSmoothFamily_const (P := ℝ) G) (isSmoothFamily_const G') k
      i j
    exact h.comp (f := fun p : M × N => ((0 : ℝ), p))
      (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun _ hp => ⟨mem_univ _, hp⟩

/-- **Smooth families** of metrics on both factors. -/
theorem IsSmoothFamily.prod {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {G : P → T.Stretch} (hG : IsSmoothFamily G) {G' : P → T'.Stretch} (hG' : IsSmoothFamily G') :
    IsSmoothFamily fun s => (G s).prod (G' s) := contMDiffOn_productTurn hG hG'

/-- The metric of the frames. -/
theorem stretch_one (T : MetricFrame I M m) : T.stretch 1 = T := by
  have h1 : (T.stretch 1).frame = T.frame := funext₂ fun i x => by
    show ∑ j, (1 : Matrix (Fin m) (Fin m) ℝ) i j • T.frame j x = T.frame i x
    simp [Matrix.one_apply]
  cases T
  unfold MetricFrame.stretch at h1 ⊢
  congr 1

/-- **The new metric of the product** is the product of the new metrics. -/
theorem stretch_prod (G : T.Stretch) (G' : T'.Stretch) :
    (T.prod T').stretch (G.prod G') = (T.stretch G).prod (T'.stretch G') := by
  have h1 : ((T.prod T').stretch (G.prod G')).frame =
      ((T.stretch G).prod (T'.stretch G')).frame := funext₂ fun i p => by
    refine (sum_smul_productFrame (e := T.frame) (e' := T'.frame) _ p).trans ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Eq.trans ?_ (productFrame_castAdd _ _ i p).symm
      simp only [Stretch.prod, productTurn_castAdd_castAdd, productTurn_castAdd_natAdd]
      refine Prod.ext rfl ?_
      show ∑ j, (0 : ℝ) • (T'.frame j p.2 : F) = 0
      simp only [zero_smul, Finset.sum_const_zero]
    · refine Eq.trans ?_ (productFrame_natAdd _ _ i p).symm
      simp only [Stretch.prod, productTurn_natAdd_castAdd, productTurn_natAdd_natAdd]
      refine Prod.ext ?_ rfl
      show ∑ j, (0 : ℝ) • (T.frame j p.1 : E) = 0
      simp only [zero_smul, Finset.sum_const_zero]
  unfold MetricFrame.stretch MetricFrame.prod at h1 ⊢
  congr 1

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [IsManifold I₁ ∞ M₁]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] {K₁ : Type*} [TopologicalSpace K₁]
  {J₁ : ModelWithCorners ℝ F₁ K₁} {N₁ : Type*} [TopologicalSpace N₁] [ChartedSpace K₁ N₁]
  [IsManifold J₁ ∞ N₁] {T₁ : MetricFrame I₁ M₁ m} {T₁' : MetricFrame J₁ N₁ n}

/-- The derivative of a product of maps in the frames. -/
theorem mfderiv_prodMap_frame {f : M₁ → M} {g : N₁ → N} {p : M₁ × N₁}
    (hf : MDifferentiableAt I₁ I f p.1) (hg : MDifferentiableAt J₁ J g p.2)
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i, mfderiv I₁ I f p.1 (T₁.frame i p.1) = ∑ l, A i l • T.frame l (f p.1))
    (hB : ∀ i, mfderiv J₁ J g p.2 (T₁'.frame i p.2) = ∑ l, B i l • T'.frame l (g p.2))
    (i : Fin (m + n)) :
    mfderiv (I₁.prod J₁) (I.prod J) (Prod.map f g) p ((T₁.prod T₁').frame i p) =
      ∑ l, productTurn A B i l • (T.prod T').frame l (f p.1, g p.2) := by
  refine (congrArg (fun L : E₁ × F₁ →L[ℝ] E × F => L (productFrame T₁.frame T₁'.frame i p))
    (mfderiv_prodMap hf hg)).trans (Eq.trans ?_
      (sum_smul_productFrame (e := T.frame) (e' := T'.frame) _ (f p.1, g p.2)).symm)
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [productFrame_castAdd]
    simp only [productTurn_castAdd_castAdd, productTurn_castAdd_natAdd]
    refine Prod.ext (hA i) ((map_zero (mfderiv J₁ J g p.2)).trans ?_)
    show (0 : F) = ∑ j, (0 : ℝ) • (T'.frame j (g p.2) : F)
    exact (Finset.sum_eq_zero fun j _ => zero_smul ℝ _).symm
  · rw [productFrame_natAdd]
    simp only [productTurn_natAdd_castAdd, productTurn_natAdd_natAdd]
    refine Prod.ext ((map_zero (mfderiv I₁ I f p.1)).trans ?_) (hB i)
    show (0 : E) = ∑ j, (0 : ℝ) • (T.frame j (f p.1) : E)
    exact (Finset.sum_eq_zero fun j _ => zero_smul ℝ _).symm

variable {i : OpenPartialHomeomorph M₁ M} {j : OpenPartialHomeomorph N₁ N}

/-- **The product of two isometries.** -/
theorem IsIsometry.prod (hi : T₁.IsIsometry T i) (hj : T₁'.IsIsometry T' j) :
    (T₁.prod T₁').IsIsometry (T.prod T') (i.prod j) where
  contMDiffOn := hi.contMDiffOn.prodMap hj.contMDiffOn
  contMDiffOn_symm := hi.contMDiffOn_symm.prodMap hj.contMDiffOn_symm
  exists_turn p hp := by
    obtain ⟨A, hA, hA'⟩ := hi.exists_turn p.1 hp.1
    obtain ⟨B, hB, hB'⟩ := hj.exists_turn p.2 hp.2
    exact ⟨_, productTurn_mem hA hB, mfderiv_prodMap_frame
      ((hi.isPositive.contMDiffAt hp.1).mdifferentiableAt (by simp))
      ((hj.isPositive.contMDiffAt hp.2).mdifferentiableAt (by simp)) hA' hB'⟩

/-- **A factor keeps the orientation** if the product with the identity does so. -/
theorem IsPositive.of_prod [Nonempty N]
    (h : (T₁.prod T').IsPositive (T.prod T') (i.prod (.refl N))) : T₁.IsPositive T i := by
  have y := Classical.arbitrary N
  have hi : ContMDiffOn I₁ I ∞ i i.source :=
    contMDiff_fst.comp_contMDiffOn (h.contMDiffOn.comp (f := fun x => (x, y))
      (contMDiff_id.prodMk contMDiff_const).contMDiffOn fun _ hx => ⟨hx, trivial⟩)
  have hi' : ContMDiffOn I I₁ ∞ i.symm i.target :=
    contMDiff_fst.comp_contMDiffOn (h.contMDiffOn_symm.comp (f := fun x => (x, y))
      (contMDiff_id.prodMk contMDiff_const).contMDiffOn fun _ hx => ⟨hx, trivial⟩)
  refine ⟨hi, hi', fun x hx => ?_⟩
  obtain ⟨C, hC, hC'⟩ := h.exists_matrix (x, y) ⟨hx, trivial⟩
  refine ⟨T₁.derivMatrix T i x, ?_, mfderiv_frame_eq_sum T₁ T i x⟩
  have h1 : productTurn (T₁.derivMatrix T i x) (1 : Matrix (Fin n) (Fin n) ℝ) = C :=
    (T.prod T').eq_of_sum_smul_frame_eq (x := (i x, y)) fun k => (mfderiv_prodMap_frame (g := id)
      ((hi.contMDiffAt (i.open_source.mem_nhds hx)).mdifferentiableAt (by simp))
      mdifferentiableAt_id (mfderiv_frame_eq_sum T₁ T i x) (fun l => by
        rw [mfderiv_id]
        simp [Matrix.one_apply]) k).symm.trans (hC' k)
  rwa [← h1, det_productTurn, Matrix.det_one, mul_one] at hC

end MetricFrame

end FurtherProofs.InstantonKnot
