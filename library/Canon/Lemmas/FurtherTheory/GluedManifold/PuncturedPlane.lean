import Canon.Lemmas.FurtherTheory.FactorizationHomology.SphereGluing
import Mathlib.Analysis.Complex.Circle

/-!
# A collar-gluing of the plane without the integers

The plane without the integers is the union of two planes that overlap in infinitely many strips:
it has a collar-gluing with two planes as its pieces and the real line without the integers as its
hypersurface.

* `FurtherTheory.GluedManifold.exists_isCollarGluing_compl_image_ofReal`: the same for any non-empty
  closed set of points of the real axis.
* `FurtherTheory.GluedManifold.exists_isCollarGluing_compl_range_int`: the integers.
-/

open FactorizationHomology Set Topology

namespace FurtherTheory.GluedManifold

/-- A space with an open embedding in Euclidean space is a manifold of the same dimension. -/
theorem isManifold_of_isOpenEmbedding {d : ℕ} {X : Type*} [TopologicalSpace X]
    {g : X → EuclideanSpace ℝ (Fin d)} (h : IsOpenEmbedding g) : IsCollarGluing.IsManifold d X :=
  ⟨h.isEmbedding.t2Space, h.isEmbedding.secondCountableTopology,
    (isEmpty_or_nonempty X).elim (fun _ => ⟨ChartedSpace.empty _ X⟩)
      fun _ => ⟨h.singletonChartedSpace⟩⟩

/-- The part of a product with the line that lies strictly below the graph of a continuous function
is a copy of the product. -/
noncomputable def belowGraph {X : Type*} [TopologicalSpace X] (d : C(X, ℝ)) :
    {p : X × ℝ | p.2 < d p.1} ≃ₜ X × ℝ where
  toFun p := (p.1.1, Real.log (d p.1.1 - p.1.2))
  invFun p := ⟨(p.1, d p.1 - Real.exp p.2), sub_lt_self _ (Real.exp_pos _)⟩
  left_inv p := Subtype.ext (Prod.ext rfl (by simp [Real.exp_log (sub_pos.2 p.2)]))
  right_inv p := Prod.ext rfl (by simp)
  continuous_toFun := Continuous.prodMk (by fun_prop)
    (Continuous.log (by fun_prop) fun p => (sub_pos.2 p.2).ne')
  continuous_invFun := by fun_prop

/-- The plane without a closed set of points of the real axis has a collar-gluing with two planes
as its pieces and the rest of the real axis as its hypersurface. -/
theorem exists_isCollarGluing_compl_image_ofReal {S : Set ℝ} (hS : IsClosed S)
    (hne : S.Nonempty) : ∃ f : C(↥(((↑) : ℝ → ℂ) '' S)ᶜ, ℝ), IsCollarGluing 2 f ∧
      Nonempty ((f ⁻¹' Ico (-1 : ℝ) 1) ≃ₜ EuclideanSpace ℝ (Fin 2)) ∧
      Nonempty ((f ⁻¹' Ioc (-1 : ℝ) 1) ≃ₜ EuclideanSpace ℝ (Fin 2)) ∧
      Nonempty ((f ⁻¹' {(0 : ℝ)}) ≃ₜ ↥Sᶜ) := by
  let d : ℝ → ℝ := fun x => Metric.infDist x S
  have hdc : Continuous d := Metric.continuous_infDist_pt S
  have hd0 x : 0 ≤ d x := Metric.infDist_nonneg
  have hd x : x ∈ Sᶜ ↔ 0 < d x := hS.notMem_iff_infDist_pos hne
  let m : ℂ → ℝ := fun z => max |z.im| (d z.re)
  have hX (z : ℂ) : z ∈ (((↑) : ℝ → ℂ) '' S)ᶜ ↔ 0 < m z := by
    rw [lt_max_iff, abs_pos, ← hd, ← not_iff_not, notMem_compl_iff, not_or, not_not,
      notMem_compl_iff]
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ ⟨by simp, by simpa⟩,
      fun h => ⟨z.re, h.2, Complex.ext rfl h.1.symm⟩⟩
  let f : C(↥(((↑) : ℝ → ℂ) '' S)ᶜ, ℝ) := ⟨fun z => z.1.im / m z.1,
    Continuous.div (by fun_prop) (by fun_prop) fun z => ((hX _).1 z.2).ne'⟩
  have hIcc z : f z ∈ Icc (-1 : ℝ) 1 := by
    rw [mem_Icc, ← abs_le]
    have h := (hX _).1 z.2
    change |z.1.im / m z.1| ≤ 1
    rw [abs_div, abs_of_pos h, div_le_one h]
    exact le_max_left _ _
  have hlt z : f z < 1 ↔ z.1.im < d z.1.re := by
    refine (div_lt_one ((hX _).1 z.2)).trans (lt_max_iff.trans (or_iff_right_of_imp fun h => ?_))
    exact (not_le.1 fun h' => h.ne (abs_of_nonneg h').symm).trans_le (hd0 _)
  let c : ↥(((↑) : ℝ → ℂ) '' S)ᶜ ≃ₜ ↥(((↑) : ℝ → ℂ) '' S)ᶜ :=
    Complex.conjLIE.toHomeomorph.subtype fun z => by simp [hX, m]
  have hc z : f (c z) = -f z := by
    simp [f, c, m, Homeomorph.subtype, neg_div]
  have hIoo z (hz : f z ∈ Ioo (-1 : ℝ) 1) : |z.1.im| < d z.1.re :=
    abs_lt.2 ⟨neg_lt.1 ((hlt (c z)).1 (by rw [hc]; linarith [hz.1])), (hlt z).1 hz.2⟩
  have hm (t : Ioo (-1 : ℝ) 1) (x : ↥Sᶜ) : m ⟨x, t * d x⟩ = d x := max_eq_right (by
    rw [abs_mul, abs_of_nonneg (hd0 _)]
    exact mul_le_of_le_one_left (hd0 _) (abs_lt.2 t.2).le)
  have hinv (t : Ioo (-1 : ℝ) 1) (x : ↥Sᶜ) : (⟨x, t * d x⟩ : ℂ) ∈ (((↑) : ℝ → ℂ) '' S)ᶜ :=
    (hX _).2 ((hm t x).symm ▸ (hd _).1 x.2)
  have hval (t : Ioo (-1 : ℝ) 1) (x : ↥Sᶜ) : f ⟨_, hinv t x⟩ = t := by
    change (t : ℝ) * d x / m ⟨x, t * d x⟩ = t
    rw [hm, mul_div_cancel_right₀ _ ((hd _).1 x.2).ne']
  let T : (f ⁻¹' Ioo (-1 : ℝ) 1) ≃ₜ Ioo (-1 : ℝ) 1 × ↥Sᶜ :=
    { toFun := fun z => (⟨f z.1, z.2⟩,
        ⟨z.1.1.re, (hd _).2 ((abs_nonneg _).trans_lt (hIoo z.1 z.2))⟩)
      invFun := fun p => ⟨⟨⟨p.2, p.1 * d p.2⟩, hinv p.1 p.2⟩, by
        rw [mem_preimage, hval]
        exact p.1.2⟩
      left_inv := fun z => by
        have h := hIoo z.1 z.2
        have h' : f z.1 = z.1.1.im / d z.1.1.re :=
          congrArg (z.1.1.im / ·) (max_eq_right h.le)
        exact Subtype.ext (Subtype.ext (Complex.ext rfl (by
          simp [h', div_mul_cancel₀ _ ((abs_nonneg _).trans_lt h).ne'])))
      right_inv := fun p => Prod.ext (Subtype.ext (hval p.1 p.2)) rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact Complex.equivRealProdCLM.symm.continuous.comp
          (Continuous.prodMk (by fun_prop) (by fun_prop)) }
  have hf : IsCollarGluing 2 f := isCollarGluing_of_homeomorph_prod f
    (isManifold_of_isOpenEmbedding
      (Complex.orthonormalBasisOneI.repr.toHomeomorph.isOpenEmbedding.comp
        (Complex.isUniformEmbedding_ofReal.isClosedEmbedding.isClosedMap S
          hS).isOpen_compl.isOpenEmbedding_subtypeVal)) hIcc
    (isManifold_of_isOpenEmbedding
      (((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
        (Homeomorph.funUnique (Fin 1) ℝ)).symm.isOpenEmbedding.comp
          hS.isOpen_compl.isOpenEmbedding_subtypeVal)).2.2 T fun _ => rfl
  let e : (f ⁻¹' Ico (-1 : ℝ) 1) ≃ₜ {p : ℝ × ℝ | p.2 < d p.1} :=
    { toFun := fun z => ⟨(z.1.1.re, z.1.1.im), (hlt _).1 z.2.2⟩
      invFun := fun w =>
        have hw : (⟨w.1.1, w.1.2⟩ : ℂ) ∈ (((↑) : ℝ → ℂ) '' S)ᶜ := (hX _).2 (lt_max_iff.2
          ((eq_or_ne w.1.2 0).symm.imp abs_pos.2 fun h => h.symm.trans_lt w.2))
        ⟨⟨_, hw⟩, (hIcc _).1, (hlt _).2 w.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact Complex.equivRealProdCLM.symm.continuous.comp continuous_subtype_val }
  have h0 z : f z = 0 ↔ z.1.im = 0 := div_eq_zero_iff.trans (or_iff_left ((hX _).1 z.2).ne')
  let e' := (belowGraph ⟨d, hdc⟩).trans (Complex.equivRealProdCLM.symm.toHomeomorph.trans
    Complex.orthonormalBasisOneI.repr.toHomeomorph)
  refine ⟨f, hf, ⟨e.trans e'⟩, ⟨Homeomorph.trans (c.subtype fun z => ?_) (e.trans e')⟩, ⟨?_⟩⟩
  · rw [mem_preimage, mem_preimage, hc, mem_Ico, mem_Ioc, neg_le_neg_iff, neg_lt, and_comm]
  · exact
      { toFun := fun z => ⟨z.1.1.re, (hd _).2 ((abs_nonneg _).trans_lt (hIoo z.1 (by
          rw [show f z.1 = 0 from z.2]
          norm_num)))⟩
        invFun := fun x => ⟨⟨(x : ℝ), (hX _).2 (lt_max_of_lt_right ((hd _).1 x.2))⟩,
          (h0 _).2 (by simp)⟩
        left_inv := fun z => Subtype.ext (Subtype.ext (Complex.ext rfl ((h0 _).1 z.2).symm))
        right_inv := fun _ => rfl }

/-- The plane without the integers has a collar-gluing with two planes as its pieces and the real
line without the integers as its hypersurface. -/
theorem exists_isCollarGluing_compl_range_int :
    ∃ f : C(↥(range ((↑) : ℤ → ℂ))ᶜ, ℝ), IsCollarGluing 2 f ∧
      Nonempty ((f ⁻¹' Ico (-1 : ℝ) 1) ≃ₜ EuclideanSpace ℝ (Fin 2)) ∧
      Nonempty ((f ⁻¹' Ioc (-1 : ℝ) 1) ≃ₜ EuclideanSpace ℝ (Fin 2)) ∧
      Nonempty ((f ⁻¹' {(0 : ℝ)}) ≃ₜ ↥(range ((↑) : ℤ → ℝ))ᶜ) := by
  rw [show range ((↑) : ℤ → ℂ) = ((↑) : ℝ → ℂ) '' range ((↑) : ℤ → ℝ) by rw [← range_comp]; rfl]
  exact exists_isCollarGluing_compl_image_ofReal
    Int.isClosedEmbedding_coe_real.isClosed_range (range_nonempty _)

end FurtherTheory.GluedManifold
