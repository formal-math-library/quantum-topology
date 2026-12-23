/-
Limits of families of solutions on long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GlueTranslate
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedDensity
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NearPairs
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.SolutionFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ProductParameters

/-!
# Limits of families of solutions on long necks

The solutions on longer and longer necks which have pairs of parameters tend to the pairs of
solutions on the halves with these parameters.  The densities of the volume tend to the products.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.IsSolutionFamily.tendsto_nearPair`: the solutions.
* `FurtherProofs.InstantonKnot.LongNeck.IsSolutionFamily.tendsto_abs_det`: the densities.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold Filter MeasureTheory Metric
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck.IsSolutionFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I₁ L]
  [SigmaCompactSpace L] [T2Space L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I₂ R]
  [SigmaCompactSpace R] [T2Space R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} [Finite η] [Finite κ] [Finite κ']
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')}
  {P' : Perturbation F'} {P'' : Perturbation F''} {P : ∀ i, Perturbation (F i)}


section

variable {hF' : ∀ i, F'.imaginaryForms.IsIdentification (F i).imaginaryForms (X i).left}
  {hF'' : ∀ i, F''.imaginaryForms.IsIdentification (F i).imaginaryForms (X i).right}
  {K₀ : ∀ i, Set (Unit × (M i → FormSpace))} {a a₁ : L → FormSpace} {b b₁ : R → FormSpace}
  {Θ' Θ'' : Type*} [NormedAddCommGroup Θ'] [NormedSpace ℝ Θ'] [NormedAddCommGroup Θ'']
  [NormedSpace ℝ Θ''] {j' : Θ' → F'.imaginaryForms.jets} {j'' : Θ'' → F''.imaginaryForms.jets}
  {Θ : Set (Θ' × Θ'')} {θ : ∀ i, Θ' × Θ'' → (F i).imaginaryForms.jets}
  {γ : ∀ i, Θ' × Θ'' → M i → FormSpace} {p : Θ' × Θ''}

/-- The solutions of the family are sums of each glued pair and of small forms. -/
theorem exists_isTranslate (hS : IsSolutionFamily l X hF' hF'' P K₀ a b j' j'' Θ θ γ)
    (hp : Θ ∈ 𝓝 p) (ha : F'.theory.IsTranslate ((), a) ((), j' p.1) ((), a₁))
    (hb : F''.theory.IsTranslate ((), b) ((), j'' p.2) ((), b₁)) :
    ∃ d : ∀ x : ι × (Θ' × Θ''), (F x.1).imaginaryForms.jets,
      Tendsto (fun x => ‖d x‖) (l ×ˢ 𝓝 p) (𝓝 0) ∧ ∀ᶠ x in l ×ˢ 𝓝 p,
        (F x.1).theory.IsTranslate ((), (X x.1).glue a₁ b₁) ((), d x) ((), γ x.1 x.2) ∧
          (F x.1).theory.IsField (γ x.1 x.2) := by
  refine ⟨_, hS.tendsto p (mem_of_mem_nhds hp), ?_⟩
  filter_upwards [tendsto_fst.eventually hS.mem, tendsto_fst.eventually hS.isTranslate,
    tendsto_snd.eventually hp] with x h1 h2 h3
  exact ⟨((X x.1).isTranslate_glue (hF' x.1) (hF'' x.1) ha hb).sub (h2 x.2 h3),
    (h1 x.2 h3).1.isField⟩

end

variable (h : IsStretching l X W' W'' W (P'.family Unit) (P''.family Unit)
    (fun i => (P i).family (Unit × Unit)) (fun _ _ => ()) (fun _ _ => ()) fun _ _ _ => ((), ()))
  {K₀ : ∀ i, Set (Unit × (M i → FormSpace))} {a a₁ : L → FormSpace} {b b₁ : R → FormSpace}
  {k k' : ℕ} {j' : EuclideanSpace ℝ (Fin k) → F'.imaginaryForms.jets}
  {j'' : EuclideanSpace ℝ (Fin k') → F''.imaginaryForms.jets}
  {Θ : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k'))}
  {θ : ∀ i, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k') → (F i).imaginaryForms.jets}
  {γ : ∀ i, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k') → M i → FormSpace}
  {p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k')}
  (hS : IsSolutionFamily l X (fun i => (h.isGluedProblem i).left.isIdentification_imaginaryForms)
    (fun i => (h.isGluedProblem i).right.isIdentification_imaginaryForms) P K₀ a b j' j'' Θ θ γ)
  (hp : Θ ∈ 𝓝 p) (ha : F'.theory.IsTranslate ((), a) ((), j' p.1) ((), a₁))
  (hb : F''.theory.IsTranslate ((), b) ((), j'' p.2) ((), b₁))
  (ha₁ : P'.problem.IsSolution ((), a₁)) (hb₁ : P''.problem.IsSolution ((), b₁))
  (hab : W'.AreMatched W'' a₁ b₁)
include hS hp ha hb ha₁ hb₁ hab

/-- **The solutions of the family** tend to pairs of solutions on the halves. -/
theorem tendsto_nearPair (hC' : ∃ C, F'.HasGap a₁ C) (hC'' : ∃ C, F''.HasGap b₁ C) :
    Tendsto (fun x => (⟨x.1, γ x.1 x.2⟩ : Σ i, M i → FormSpace)) (l ×ˢ 𝓝 p)
      (nearPair l F X (a₁, b₁)) := by
  have h1 := hS.exists_isTranslate hp ha hb
  obtain ⟨d, hd, h1⟩ := h1
  refine LongNeck.tendsto_nearPair.2 ⟨tendsto_fst, h1.mono fun x hx => hx.2.1, fun δ hδ => ?_⟩
  have h3 := (h.comp (tendsto_fst (f := l) (g := 𝓝 p))).eventually_isClose ha₁ hb₁ hab hC' hC''
    (x := fun x => (((), ()), d x)) ?_ (z := fun x => (((), ()), γ x.1 x.2)) ?_ hδ
  · filter_upwards [h3] with x hx
    exact ⟨1, one_mem _, by rwa [QuaternionBundle.gaugeTransform_one]⟩
  · refine hd.congr fun x => ((Prod.norm_mk _ _).trans (max_eq_right ?_)).symm
    exact (norm_eq_zero.2 (Subsingleton.elim _ _)).trans_le (norm_nonneg _)
  · filter_upwards [h1] with x hx
    obtain ⟨⟨w, hw, h4⟩, h5⟩ := hx
    have h6 : γ x.1 x.2 = (X x.1).glue a₁ b₁ + fun p => toForm (w p) := congrArg Prod.snd h4
    exact ⟨⟨w, hw, Prod.ext (Subsingleton.elim _ _) h6⟩, h5⟩

/-- **The densities of the volume** tend to the products of those on the halves. -/
theorem tendsto_abs_det (hk : P'.IsRegularPoint k a₁) (hk' : P''.IsRegularPoint k' b₁) :
    Tendsto (fun x => |((P x.1).frameCoordinates (k + k') (γ x.1 x.2) ∘L
      fderiv ℝ (θ x.1) x.2 ∘L EuclideanSpace.finAddEquivProd.toContinuousLinearMap).det|)
        (l ×ˢ 𝓝 p) (𝓝 (|(P'.frameCoordinates k a₁ ∘L fderiv ℝ j' p.1).det| *
          |(P''.frameCoordinates k' b₁ ∘L fderiv ℝ j'' p.2).det|)) := by
  have h1 := hS.exists_isTranslate hp ha hb
  obtain ⟨d, hd, h1⟩ := h1
  have h2 := h.comp (tendsto_fst (f := l) (g := 𝓝 p))
  have h3 (v : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k')) :=
    tendsto_cut_of_norm_sub_glueLeft (W := ImaginaryForm 4) h2.tendsto
      (hS.tendsto_fderiv p (mem_of_mem_nhds hp) v)
  exact h2.tendsto_abs_det ha₁ hb₁ hab hk hk' hd h1 EuclideanSpace.finAddEquivProd
    inner_finAddEquivProd (d := fun x => fderiv ℝ (θ x.1) x.2 ∘L
      EuclideanSpace.finAddEquivProd.toContinuousLinearMap)
        fun v => h3 (EuclideanSpace.finAddEquivProd v)

end FurtherProofs.InstantonKnot.LongNeck.IsSolutionFamily
