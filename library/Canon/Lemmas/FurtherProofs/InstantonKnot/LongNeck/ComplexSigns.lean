/-
Complex signs multiply on long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.PieceWeak
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Exhausting
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Coherent
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexClasses

/-!
# Complex signs on long necks

Let a complex structure of the fibres be given which does not depend on the point.  Then sections on
a four-manifold with a long neck are cut and glued by complex linear maps.  So the complex signs of
operators on the whole manifold are the products of those on the halves.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.isComplex_pieces`: cutting and glueing are complex linear.
* `FurtherProofs.InstantonKnot.LongNeck.isGlued_complexOrientation`: **complex signs multiply**.
-/

open scoped Manifold ContDiff
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (IsAlmostComplex)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Glued

variable {ι : Type*} {l : Filter ι} {E F : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, CompleteSpace (E i)] [∀ i, NormedAddCommGroup (F i)]
  [∀ i, NormedSpace ℝ (F i)] [∀ i, CompleteSpace (F i)] {E₁ F₁ E₂ F₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [CompleteSpace E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂]
  {J : ∀ i, E i →L[ℝ] E i} {J' : ∀ i, F i →L[ℝ] F i} {J₁ : E₁ →L[ℝ] E₁} {J₁' : F₁ →L[ℝ] F₁}
  {J₂ : E₂ →L[ℝ] E₂} {J₂' : F₂ →L[ℝ] F₂} {P : ∀ i, Pieces (E i) (F i) (E₁ × E₂) (F₁ × F₂)}
  {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)] {Z₁ Z₂ : Type*} [TopologicalSpace Z₁]
  [TopologicalSpace Z₂] {D : ∀ i, Z i → E i →L[ℝ] F i} {D₁ : Z₁ → E₁ →L[ℝ] F₁}
  {D₂ : Z₂ → E₂ →L[ℝ] F₂}

/-- **Complex orientations** of glued operators. -/
theorem IsExhausting.isGlued_complexOrientation (hP : IsExhausting l P)
    (hPJ : ∀ᶠ i in l, (P i).IsComplex (J i) (J' i) (J₁.prodMap J₂) (J₁'.prodMap J₂'))
    (hJ : ∀ i, J i ∘L J i = -.id ℝ (E i)) (hJ' : ∀ i, J' i ∘L J' i = -.id ℝ (F i))
    (hJ₁ : J₁ ∘L J₁ = -.id ℝ E₁) (hJ₁' : J₁' ∘L J₁' = -.id ℝ F₁) (hJ₂ : J₂ ∘L J₂ = -.id ℝ E₂)
    (hJ₂' : J₂' ∘L J₂' = -.id ℝ F₂) (h : ∀ i z, IsAlmostComplex (J i) (J' i) (D i z))
    (h₁ : ∀ z, IsAlmostComplex J₁ J₁' (D₁ z)) (h₂ : ∀ z, IsAlmostComplex J₂ J₂' (D₂ z)) :
    Orientation.IsGlued l P (fun _ _ _ => 1) (fun i => complexOrientation (hJ i) (hJ' i) (h i))
      (complexOrientation hJ₁ hJ₁' h₁) (complexOrientation hJ₂ hJ₂' h₂) := by
  intro z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ hS₁ hS₂ i₁ i₂
  obtain ⟨ε, hε, h3⟩ := hP.exists_complexSigns_eq (𝒟 := fun i => range (D i)) (𝒟₁ := range D₁)
    (𝒟₂ := range D₂) hPJ hJ hJ' hJ₁ hJ₁' hJ₂ hJ₂' (fun i => forall_mem_range.2 (h i))
    (forall_mem_range.2 h₁) (forall_mem_range.2 h₂) S₁ S₂ ⟨z₁, hS₁.symm⟩ ⟨z₂, hS₂.symm⟩ i₁ i₂
  rw [hS₁, hS₂] at h3
  refine ⟨ε, hε, h3.mono fun i hi z hz => (hi _ (mem_range_self z) hz).trans ?_⟩
  rw [mul_one, one_mul]
  rfl

end Glued

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I₁ L]
  [SigmaCompactSpace L] [T2Space L] {n : ℕ} {T' : MetricFrame I₁ L n}
  {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F' : MetricBundle T' V} {Y : V →L[ℝ] V} {Y' : W →L[ℝ] W} {J₁ : F'.jets →L[ℝ] F'.jets}
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I₂ R]
  [SigmaCompactSpace R] [T2Space R] {T'' : MetricFrame I₂ R n} {s : L → ℝ} {s' : R → ℝ}
  {F'' : MetricBundle T'' V} {J₂ : F''.jets →L[ℝ] F''.jets}

omit [FiniteDimensional ℝ W] in
/-- Maps of the fibres with the square `-1`. -/
theorem compLpL_comp_self {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (h : Y' ∘L Y' = -.id ℝ W) : Y'.compLpL 2 μ ∘L Y'.compLpL 2 μ = -.id ℝ (Lp W 2 μ) := by
  refine ContinuousLinearMap.ext fun u => Lp.ext ?_
  filter_upwards [Y'.coeFn_compLpL (p := 2) (Y'.compLpL 2 μ u), Y'.coeFn_compLpL (p := 2) u,
    Lp.coeFn_neg u] with x h1 h2 h3
  exact h1.trans ((congrArg Y' h2).trans ((DFunLike.congr_fun h (u x)).trans h3.symm))

/-- Maps of jets which come from them. -/
theorem comp_self_of_jetValue (h : Y ∘L Y = -.id ℝ V)
    (hJ : ∀ u, F'.jetValue (J₁ u) = Y.compLpL 2 T'.volume (F'.jetValue u)) :
    J₁ ∘L J₁ = -.id ℝ F'.jets :=
  ContinuousLinearMap.ext fun u => F'.injective_jetValue <| by
    rw [ContinuousLinearMap.comp_apply, hJ, hJ]
    exact (DFunLike.congr_fun (compLpL_comp_self h) _).trans (map_neg F'.jetValue u).symm

section Whole

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M n} {F : MetricBundle T V} {J : F.jets →L[ℝ] F.jets}

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- Maps of the fibres commute with cutting off. -/
private theorem cutJets_comm {j : OpenPartialHomeomorph L M} {δ : ℝ} {χ : L → ℝ} {χ' : M → ℝ}
    (h : T'.IsSharedCutoff T j δ χ χ') (hF : F'.IsIdentification F j)
    (hJ : ∀ u, F.jetValue (J u) = Y.compLpL 2 T.volume (F.jetValue u))
    (hJ₁ : ∀ u, F'.jetValue (J₁ u) = Y.compLpL 2 T'.volume (F'.jetValue u)) (u : F.jets) :
    h.cutJets hF (J u) = J₁ (h.cutJets hF u) :=
  F'.injective_jetValue <| by
    rw [h.jetValue_cutJets hF, hJ, h.cutLp_compLpL, hJ₁, h.jetValue_cutJets hF]

omit [FiniteDimensional ℝ W] in
/-- **Cutting and glueing are complex linear** for complex structures which do not depend on the
point. -/
theorem LongNeck.isComplex_pieces {r : ℝ} (X : LongNeck T' s T'' s' T r) (Y' : W →L[ℝ] W)
    (hF' : F'.IsIdentification F X.left) (hF'' : F''.IsIdentification F X.right)
    (hJ : ∀ u, F.jetValue (J u) = Y.compLpL 2 T.volume (F.jetValue u))
    (hJ₁ : ∀ u, F'.jetValue (J₁ u) = Y.compLpL 2 T'.volume (F'.jetValue u))
    (hJ₂ : ∀ u, F''.jetValue (J₂ u) = Y.compLpL 2 T''.volume (F''.jetValue u)) :
    (X.pieces W hF' hF'').IsComplex J (Y'.compLpL 2 T.volume) (J₁.prodMap J₂)
      ((Y'.compLpL 2 T'.volume).prodMap (Y'.compLpL 2 T''.volume)) where
  cut_comm u := Prod.ext (cutJets_comm _ hF' hJ hJ₁ u) (cutJets_comm _ hF'' hJ hJ₂ u)
  cutF_comm w := Prod.ext (X.isSharedCutoff.cutLp_compLpL Y' w)
    (X.swap.isSharedCutoff.cutLp_compLpL Y' w)
  glue_comm v := (congrArg₂ (· + ·) (cutJets_comm _ hF'.symm hJ₁ hJ v.1)
    (cutJets_comm _ hF''.symm hJ₂ hJ v.2)).trans (map_add J _ _).symm
  glueF_comm w := (congrArg₂ (· + ·) (X.isSharedCutoff.symm.cutLp_compLpL Y' w.1)
    (X.swap.isSharedCutoff.symm.cutLp_compLpL Y' w.2)).trans (map_add _ _ _).symm

end Whole

variable {ι : Type*} {l : Filter ι}
  {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
  [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)]
  {T : ∀ i, MetricFrame I (M i) n} {F : ∀ i, MetricBundle (T i) V} {r : ι → ℝ}
  {J : ∀ i, (F i).jets →L[ℝ] (F i).jets} {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)]
  {Z₁ Z₂ : Type*} [TopologicalSpace Z₁] [TopologicalSpace Z₂]
  {D : ∀ i, Z i → (F i).jets →L[ℝ] Lp W 2 (T i).volume} {D₁ : Z₁ → F'.jets →L[ℝ] Lp W 2 T'.volume}
  {D₂ : Z₂ → F''.jets →L[ℝ] Lp W 2 T''.volume}

/-- **Complex signs multiply** on long necks. -/
theorem LongNeck.isGlued_complexOrientation [l.NeBot] (X : ∀ i, LongNeck T' s T'' s' (T i) (r i))
    (hr : Tendsto r l atTop) (hF' : ∀ i, F'.IsIdentification (F i) (X i).left)
    (hF'' : ∀ i, F''.IsIdentification (F i) (X i).right)
    (hJ : ∀ i u, (F i).jetValue (J i u) = Y.compLpL 2 (T i).volume ((F i).jetValue u))
    (hJ₁ : ∀ u, F'.jetValue (J₁ u) = Y.compLpL 2 T'.volume (F'.jetValue u))
    (hJ₂ : ∀ u, F''.jetValue (J₂ u) = Y.compLpL 2 T''.volume (F''.jetValue u))
    (hY : Y ∘L Y = -.id ℝ V) (hY' : Y' ∘L Y' = -.id ℝ W)
    (hD : ∀ i z, IsAlmostComplex (J i) (Y'.compLpL 2 (T i).volume) (D i z))
    (hD₁ : ∀ z, IsAlmostComplex J₁ (Y'.compLpL 2 T'.volume) (D₁ z))
    (hD₂ : ∀ z, IsAlmostComplex J₂ (Y'.compLpL 2 T''.volume) (D₂ z)) :
    Orientation.IsGlued l (fun i => (X i).pieces W (hF' i) (hF'' i)) (fun _ _ _ => 1)
      (fun i => complexOrientation (comp_self_of_jetValue hY (hJ i)) (compLpL_comp_self hY') (hD i))
      (complexOrientation (comp_self_of_jetValue hY hJ₁) (compLpL_comp_self hY') hD₁)
      (complexOrientation (comp_self_of_jetValue hY hJ₂) (compLpL_comp_self hY') hD₂) := by
  obtain ⟨i₀⟩ := l.nonempty_of_neBot
  exact (isExhausting_pieces W X hr (X i₀).isNeckTime_left.contMDiff.continuous.measurable
    (X i₀).isNeckTime_right.contMDiff.continuous.measurable hF' hF'').isGlued_complexOrientation
      (.of_forall fun i => (X i).isComplex_pieces Y' (hF' i) (hF'' i) (hJ i) hJ₁ hJ₂) _ _ _ _ _ _
        hD hD₁ hD₂

end FurtherProofs.InstantonKnot
