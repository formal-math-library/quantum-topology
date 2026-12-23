/-
The part outside the neck of a solution with one point inside.
-/
import Canon.Lemmas.FloerAnalysis.CPT.EnergyStrip
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.OuterPart
import Canon.Lemmas.FurtherProofs.NeckTriangles.NearTimes
import Canon.Lemmas.FurtherProofs.NeckTriangles.SplitSum

/-!
# The outer part of a solution on a long neck

Where one point of a tuple of the model is inside `‖ζ‖ < t ^ 3`, the others outside, and the cut-off
of the torus is one at the point inside, the tuple of the other points of a solution for structures
of a long neck solves the equation of the surface.  Its Dirichlet integral is bounded by the area,
with a constant that depends on a constant of taming alone.  Nothing is asked of the curves but that
their tori split, so that the statements serve the charts of a triangle.

## Main definitions

* `FurtherProofs.NeckTriangles.outerPart`: the tuple of the points outside.

## Main results

* `FurtherProofs.NeckTriangles.isStripSolution_outerPart`: the equation.
* `FurtherProofs.NeckTriangles.exists_lintegral_outerPart_le`: the Dirichlet integral.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer MeasureTheory

open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab FloerAnalysis.Pinch

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {d : ℕ}

/-- The tuple of the points outside, for a tuple with one point inside `‖ζ‖ < t ^ 3`. -/
def outerPart (c c₀ : BoundaryCoordinates X 1) (t : ℝ)
    (y : SymmetricProductSpace (ModelSurface c) (d + 1)) : SymmetricProductSpace X d :=
  ((splitChart (d := d) (outerPiece c c₀ (t ^ 3)) (isOpen_innerSide c c₀ (t ^ 3))
    (disjoint_outerPiece_innerSide c c₀ _)).symm y).1

/-- The point inside, for a tuple with one point inside `‖ζ‖ < t ^ 3`. -/
def innerPoint (c c₀ : BoundaryCoordinates X 1) (t : ℝ)
    (y : SymmetricProductSpace (ModelSurface c) (d + 1)) : ModelSurface c :=
  ((splitChart (d := d) (outerPiece c c₀ (t ^ 3)) (isOpen_innerSide c c₀ (t ^ 3))
    (disjoint_outerPiece_innerSide c c₀ _)).symm y).2

/-- The tuples with one point inside `‖ζ‖ < t ^ 3` and the others outside. -/
def splitTuples (c c₀ : BoundaryCoordinates X 1) (t : ℝ) (d : ℕ) :
    Set (SymmetricProductSpace (ModelSurface c) (d + 1)) :=
  (splitChart (d := d) (outerPiece c c₀ (t ^ 3)) (isOpen_innerSide c c₀ (t ^ 3))
    (disjoint_outerPiece_innerSide c c₀ _)).target

variable {c₀ c : BoundaryCoordinates X 1} {t : ℝ} {β : ℂ → ℝ} {K : ℝ≥0} {χ : AngleTorus → ℝ}
  {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun p : ModelSurface c => TangentSpace 𝓘(ℝ, ℂ) p}

/-- The equation at one time, for the tuple outside and the point inside. -/
theorem split_equation_of_isNeckStructure
    {J : ∀ x : SymmetricProductSpace X d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {J' : ∀ y : SymmetricProductSpace (ModelSurface c) (d + 1),
      TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y}
    (hJ : IsNeckStructure c₀ K χ t c β g' J J')
    (hsq : ∀ x, Scaling.modelMap (J x) * Scaling.modelMap (J x) = -1 ∧
      IsUnit (Scaling.modelMap (J x) + Scaling.mulI (Fin d → ℂ)))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → SymmetricProductSpace (ModelSurface c) (d + 1)} {z : E}
    (hv : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Fin (d + 1) → ℂ) v z)
    (hz : v z ∈ splitTuples c c₀ t d)
    (hone : torusFunction c χ (innerPoint c c₀ t (v z)) = 1) {a b : E}
    (heq : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin (d + 1) → ℂ) v z a +
      J' (v z) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin (d + 1) → ℂ) v z b) = 0) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin d → ℂ) (fun w => outerPart c c₀ t (v w)) z a +
      J (outerPart c c₀ t (v z))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin d → ℂ) (fun w => outerPart c c₀ t (v w)) z b) = 0 ∧
    (show ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun w => innerPoint c c₀ t (v w)) z a) +
      Complex.I * (show ℂ from
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun w => innerPoint c c₀ t (v w)) z b) = 0 := by
  obtain ⟨hf, hf'⟩ := contMDiffOn_outerPiece c c₀ (t ^ 3)
  have h := split_equation _ (isOpen_innerSide c c₀ (t ^ 3)) (disjoint_outerPiece_innerSide c c₀ _)
    hf hf' hv hz (χ := torusFunction c χ) (J := fun _ => J) (s := 0) (A := J' (v z))
    (hJ.eq_split _ hz) heq
  refine ⟨?_, h.2⟩
  have h1 := h.1
  rw [innerPoint] at hone
  rw [hone, Scaling.scaleToI_one (hsq _).1 (hsq _).2] at h1
  exact h1

section Solution

variable {J : ℝ × ℝ → ∀ x : SymmetricProductSpace X d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {J' : ℝ × ℝ → ∀ y : SymmetricProductSpace (ModelSurface c) (d + 1),
    TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y}
  {v : ℝ × ℝ → SymmetricProductSpace (ModelSurface c) (d + 1)} {U : Set (ℝ × ℝ)}
  {T₀ T₁ : Set (SymmetricProductSpace (ModelSurface c) (d + 1))}

/-- **The equation.**  On an open set where one point of a solution is inside and the cut-off is
one there, the tuple outside is a solution for the structures of the surface. -/
theorem isStripSolution_outerPart (hv : IsStripSolution T₀ T₁ J' U v)
    (hJ : ∀ z ∈ U ∩ Ioo (0 : ℝ) 1 ×ˢ univ, IsNeckStructure c₀ K χ t c β g' (J z) (J' z))
    (hsq : ∀ z ∈ U ∩ Ioo (0 : ℝ) 1 ×ˢ univ, ∀ x,
      Scaling.modelMap (J z x) * Scaling.modelMap (J z x) = -1 ∧
        IsUnit (Scaling.modelMap (J z x) + Scaling.mulI (Fin d → ℂ)))
    (hmem : ∀ z ∈ U ∩ Icc (0 : ℝ) 1 ×ˢ univ, v z ∈ splitTuples c c₀ t d)
    (hone : ∀ z ∈ U ∩ Ioo (0 : ℝ) 1 ×ˢ univ, torusFunction c χ (innerPoint c c₀ t (v z)) = 1)
    {R₀ R₁ : Set (SymmetricProductSpace X d)}
    (h₀ : ∀ y ∈ T₀, y ∈ splitTuples c c₀ t d → outerPart c c₀ t y ∈ R₀)
    (h₁ : ∀ y ∈ T₁, y ∈ splitTuples c c₀ t d → outerPart c c₀ t y ∈ R₁) :
    IsStripSolution R₀ R₁ J U (fun z => outerPart c c₀ t (v z)) := by
  obtain ⟨hf, hf'⟩ := contMDiffOn_outerPiece c c₀ (t ^ 3)
  refine ⟨hv.isOpen, contMDiff_fst.comp_contMDiffOn
    ((contMDiffOn_splitChart_symm _ _ _ hf hf').comp hv.contMDiffOn hmem), fun z hz => ?_,
    fun s hs => h₀ _ (hv.edge_zero s hs) (hmem _ ⟨hs, by simp⟩),
    fun s hs => h₁ _ (hv.edge_one s hs) (hmem _ ⟨hs, by simp⟩)⟩
  exact (split_equation_of_isNeckStructure (hJ z hz) (hsq z hz) (hv.mdifferentiableAt hz)
    (hmem z ⟨hz.1, Ioo_subset_Icc_self hz.2.1, hz.2.2⟩) (hone z hz) (hv.equation z hz)).1

/-- The Dirichlet density of a map that solves the equation of a tamed structure at one time is at
most a constant times the density of the area. -/
theorem exists_sq_norm_fderiv_le [CompactSpace X]
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      fun x : SymmetricProductSpace X d => TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {e : SymmetricProductSpace X d → W}
    (he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) ∞ e) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : X => TangentSpace 𝓘(ℝ, ℂ) p}
      {V : Set (SymmetricProductSpace X d)} {C' : ℝ}
      {F : ∀ x : SymmetricProductSpace X d,
        TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
      {u : ℝ × ℝ → SymmetricProductSpace X d} {w : ℂ}, IsTamedField g G V C' F →
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) u (Complex.equivRealProdCLM w) →
      (points (u (Complex.equivRealProdCLM w))).Nodup →
      planeDeriv (u ∘ Complex.equivRealProdCLM) w Complex.I =
        F (u (Complex.equivRealProdCLM w)) (planeDeriv (u ∘ Complex.equivRealProdCLM) w 1) →
      ‖fderiv ℝ (e ∘ u) (Complex.equivRealProdCLM w)‖ ^ 2 ≤
        C * C' * areaDensity g (u ∘ Complex.equivRealProdCLM) w := by
  have : CompactSpace (SymmetricProductSpace X d) :=
    mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨C, hC0, hC⟩ := exists_forall_sq_norm_mfderiv_le G he isCompact_univ
  refine ⟨2 * C, by positivity, fun {g V C' F u w} hF hu hn heq => ?_⟩
  set z := Complex.equivRealProdCLM w
  have hG := (hF.inner_planeDeriv_le g hn heq).2
  have hder : ∀ ζ : ℂ, ‖fderiv ℝ (e ∘ u) z (Complex.equivRealProdCLM ζ)‖ ^ 2 ≤
      C * G.inner (u z) (planeDeriv (u ∘ Complex.equivRealProdCLM) w ζ)
        (planeDeriv (u ∘ Complex.equivRealProdCLM) w ζ) := by
    intro ζ
    refine le_of_eq_of_le ?_ (hC (u z) (mem_univ _)
      (planeDeriv (u ∘ Complex.equivRealProdCLM) w ζ))
    congr 2
    rw [← mfderiv_eq_fderiv, mfderiv_comp z ((he _).mdifferentiableAt (by simp)) hu]
    exact congrArg (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) e (u z))
      (mfderiv_comp_equivRealProd_apply hu ζ).symm
  have h1 := hder 1
  have hI := hder Complex.I
  rw [show Complex.equivRealProdCLM (1 : ℂ) = ((1 : ℝ), (0 : ℝ)) by simp] at h1
  rw [show Complex.equivRealProdCLM Complex.I = ((0 : ℝ), (1 : ℝ)) by simp] at hI
  have key : ∀ n₁ n₂ a b m : ℝ, n₁ ≤ C * a → n₂ ≤ C * b → a + b ≤ C' * m →
      2 * (n₁ + n₂) ≤ 2 * C * C' * m := fun n₁ n₂ a b m h₁ h₂ h₃ => by
    nlinarith [mul_le_mul_of_nonneg_left h₃ hC0]
  exact (sq_norm_le_two_mul _).trans (key _ _ _ _ _ h1 hI hG)

/-- **The Dirichlet integral** of the tuple outside, in a normed space, is at most a constant times
the area; the constant depends on a constant of taming of the structures of the surface alone. -/
theorem exists_lintegral_outerPart_le [CompactSpace X]
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      fun x : SymmetricProductSpace X d => TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {e : SymmetricProductSpace X d → W}
    (he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) ∞ e)
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : X => TangentSpace 𝓘(ℝ, ℂ) p}
    {V : Set (SymmetricProductSpace X d)} {C' : ℝ} (hC' : 0 ≤ C') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {c₀ c : BoundaryCoordinates X 1} {t : ℝ} {β : ℂ → ℝ} {K : ℝ≥0}
      {χ : AngleTorus → ℝ} {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
        fun p : ModelSurface c => TangentSpace 𝓘(ℝ, ℂ) p}
      {J : ℝ × ℝ → ∀ x : SymmetricProductSpace X d,
        TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
      {J' : ℝ × ℝ → ∀ y : SymmetricProductSpace (ModelSurface c) (d + 1),
        TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y}
      {v : ℝ × ℝ → SymmetricProductSpace (ModelSurface c) (d + 1)} {U : Set (ℝ × ℝ)}
      {T₀ T₁ : Set (SymmetricProductSpace (ModelSurface c) (d + 1))},
      (∀ x ∈ (outerPiece c c₀ (t ^ 3)).source, ∀ a b : ℂ,
        g'.inner (oldMap c x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (oldMap c) x a)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (oldMap c) x b) = g.inner x a b) →
      IsStripSolution T₀ T₁ J' U v →
      (∀ z ∈ U ∩ openStrip, IsNeckStructure c₀ K χ t c β g' (J z) (J' z)) →
      (∀ z ∈ U ∩ openStrip, ∀ x, Scaling.modelMap (J z x) * Scaling.modelMap (J z x) = -1 ∧
        IsUnit (Scaling.modelMap (J z x) + Scaling.mulI (Fin d → ℂ))) →
      (∀ z ∈ U ∩ openStrip, IsTamedField g G V C' (J z)) →
      (∀ z ∈ U ∩ openStrip, v z ∈ splitTuples c c₀ t d) →
      (∀ z ∈ U ∩ openStrip, torusFunction c χ (innerPoint c c₀ t (v z)) = 1) →
      {z ∈ U ∩ openStrip | ¬ (points (v z)).Nodup}.Countable →
      ∫⁻ z in openStrip ∩ U, ENNReal.ofReal
          (‖fderiv ℝ (e ∘ fun z => outerPart c c₀ t (v z)) z‖ ^ 2) ≤
        ENNReal.ofReal C * ∫⁻ z in Complex.equivRealProdCLM ⁻¹' openStrip,
          ENNReal.ofReal (areaDensity g' (v ∘ Complex.equivRealProdCLM) z) := by
  obtain ⟨C, hC0, hC⟩ := exists_sq_norm_fderiv_le G he
  refine ⟨C * C', by positivity, fun {c₀ c t β K χ g' J J' v U T₀ T₁} hgg hv hJ hsq hJt hmem hone
    hdiag => ?_⟩
  obtain ⟨hf, hf'⟩ := contMDiffOn_outerPiece c c₀ (t ^ 3)
  have hR : MeasurableSet (Complex.equivRealProdCLM ⁻¹' (openStrip ∩ U)) :=
    (((isOpen_Ioo.prod isOpen_univ).inter hv.isOpen).preimage
      Complex.equivRealProdCLM.continuous).measurableSet
  rw [← Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding]
  refine le_trans ?_ (mul_le_mul' le_rfl (lintegral_mono_set
    (preimage_mono (inter_subset_left (t := U)))))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono_ae' hR ?_
  filter_upwards [(hdiag.preimage Complex.equivRealProdCLM.injective).ae_notMem volume]
    with w hwn hw
  have hzU : Complex.equivRealProdCLM w ∈ U ∩ openStrip := ⟨hw.2, hw.1⟩
  have hn : (points (v (Complex.equivRealProdCLM w))).Nodup := not_not.1 fun h => hwn ⟨hzU, h⟩
  have hz := hmem _ hzU
  have hd := hv.mdifferentiableAt hzU
  have hdC : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ)
      (v ∘ Complex.equivRealProdCLM) w :=
    hd.comp w Complex.equivRealProdCLM.differentiableAt.mdifferentiableAt
  have heq : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) (v ∘ Complex.equivRealProdCLM) w (1 : ℂ) +
      J' (Complex.equivRealProdCLM w) ((v ∘ Complex.equivRealProdCLM) w)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) (v ∘ Complex.equivRealProdCLM) w Complex.I) = 0 := by
    rw [mfderiv_comp_equivRealProd_apply hd, mfderiv_comp_equivRealProd_apply hd,
      show Complex.equivRealProdCLM (1 : ℂ) = ((1 : ℝ), (0 : ℝ)) by simp,
      show Complex.equivRealProdCLM Complex.I = ((0 : ℝ), (1 : ℝ)) by simp]
    exact hv.equation _ hzU
  obtain ⟨hout, hinn⟩ := split_equation_of_isNeckStructure (hJ _ hzU) (hsq _ hzU) hdC hz
    (hone _ hzU) heq
  have hle := areaDensity_split_le _ (isOpen_innerSide c c₀ (t ^ 3))
    (disjoint_outerPiece_innerSide c c₀ _) hf hf' hgg hdC hz hinn
  have hb := hC (hJt _ hzU) (u := fun z => outerPart c c₀ t (v z))
    (mfderiv_eq_splitDeriv _ _ _ hf hf' hd hz).1 ((nodup_split_iff _ _ _ hz).1 hn)
    (eq_apply_of_add_apply_eq_zero (J (Complex.equivRealProdCLM w) _)
      (fun a => DFunLike.congr_fun (hsq _ hzU _).1 a) hout)
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (hb.trans (mul_le_mul_of_nonneg_left hle (by positivity)))

end Solution

section Tori

variable [CompactSpace X] {B : ℝ} (hC : IsNeckCoordinate c₀ B t c β)
include hC

omit [Nonempty X] in
/-- **The tori split.**  The tuple outside of a tuple of a torus of the model is in the old
torus. -/
theorem IsNeckCoordinate.outerPart_mem_torus {γ : Fin d → Circle → X} {δ : Circle → AngleTorus}
    (hγ : ∀ i s, γ i s ∉ (c₀.coord 0).source) (hδ : ∀ s, δ s ∈ (newMap c).source)
    {y : SymmetricProductSpace (ModelSurface c) (d + 1)}
    (hy : y ∈ torus (range ∘ (Fin.snoc (fun i => oldMap c ∘ γ i) (newMap c ∘ δ) :
      Fin (d + 1) → Circle → ModelSurface c))) :
    y ∈ splitTuples c c₀ t d ∧ outerPart c c₀ t y ∈ torus (range ∘ γ) := by
  obtain ⟨p, hp, rfl⟩ := hy
  obtain ⟨s, hs⟩ : ∃ s, newMap c (δ s) = p (Fin.last d) := by simpa using hp (Fin.last d)
  have hold : ∀ i : Fin d, ∃ s, oldMap c (γ i s) = p i.castSucc := fun i => by
    simpa using hp i.castSucc
  choose r hr using hold
  set Φ := splitChart (d := d) (outerPiece c c₀ (t ^ 3)) (isOpen_innerSide c c₀ (t ^ 3))
    (disjoint_outerPiece_innerSide c c₀ _) with hΦ
  set q : SymmetricProductSpace X d × ModelSurface c :=
    (SymmetricProductSpace.mk fun i => γ i (r i), newMap c (δ s)) with hq
  have hqs : q ∈ Φ.source := by
    refine (mem_splitChart_source _ _ _).2 ⟨fun a ha => ?_, Or.inl ((newMap c).map_source (hδ s))⟩
    obtain ⟨i, rfl⟩ := mem_points_mk.1 ha
    exact (hC.shrunk.mem_outerPiece_source hC.four_mul_le_cube
      (by linarith [hC.radii.2.2.2.2])).2 fun h => hγ i _ h.1
  have hΦq : Φ q = SymmetricProductSpace.mk p := SymmetricProductSpace.ext (by
    rw [hΦ, coe_splitChart, points_gluePoint, points_mk, points_mk, ← Fin.univ_val_map,
      ← Fin.univ_val_map, Fin.univ_castSuccEmb, Finset.cons_val, Multiset.map_cons, ← hs,
      Finset.map_val, Multiset.map_map, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun i _ => hr i))
  have hsymm : Φ.symm (SymmetricProductSpace.mk p) = q := by rw [← hΦq, Φ.left_inv hqs]
  refine ⟨hΦq ▸ Φ.map_source hqs, ?_⟩
  rw [outerPart, ← hΦ, hsymm]
  exact ⟨_, fun i => mem_range_self _, rfl⟩

omit [Nonempty X] [CompactSpace X] hC in
/-- The tuple outside depends continuously on the tuple. -/
theorem continuousOn_outerPart : ContinuousOn (outerPart (d := d) c c₀ t) (splitTuples c c₀ t d) :=
  continuous_fst.comp_continuousOn (splitChart (d := d) (outerPiece c c₀ (t ^ 3))
    (isOpen_innerSide c c₀ (t ^ 3)) (disjoint_outerPiece_innerSide c c₀ _)).continuousOn_symm

end Tori

end FurtherProofs.NeckTriangles

end
