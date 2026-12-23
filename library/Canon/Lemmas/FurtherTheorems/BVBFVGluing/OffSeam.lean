/-
The state of a glued manifold depends on its forms off the seam.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Variation.SameVariables
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedParts

/-!
# States and forms off the seam

Configurations with a point on the seam of a glued manifold form a null set.  So the state does not
change when the representatives and the propagator change there.

## Main results

* `FurtherTheorems.BVBFVGluing.feynmanState_congr_offSeam`
-/

open MeasureTheory Set
open BVBFV QuantisationTheory.BVBFV
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P) {ι : Type}

/-- Boundary points are off the seam. -/
theorem incl_notMem_seam (z : P.N) : P.incl z ∉ range G.seam := by
  by_cases h : z ∈ joinedBdry G false
  · obtain ⟨x, hx, e⟩ := exists_inl_of_mem_joinedBdry G h
    rw [e]
    exact inl_notMem_preimage_seam G hx
  · have h' : z ∈ joinedBdry G true := by
      rw [mem_joinedBdry_iff] at h ⊢
      simpa using h
    obtain ⟨x, hx, e⟩ := exists_inr_of_mem_joinedBdry G h'
    rw [e]
    exact inr_notMem_preimage_seam G hx

/-- The value of a wedge product is alternating. -/
theorem exists_alternatingMap_wedgeValue {k m q : ℕ}
    (fs : List (HomForm (ConfigurationVector n k m))) :
    ∃ φ : ConfigurationVector n k m [⋀^Fin q]→ₗ[ℝ] ℝ,
      ∀ w : Fin q → ConfigurationVector n k m, wedgeValue fs w = φ w := by
  unfold wedgeValue
  split_ifs with h
  · exact ⟨AlternatingMap.domDomCongr (finCongr h) (ContinuousAlternatingMap.toAlternatingMap _),
      fun w => rfl⟩
  · exact ⟨0, fun w => rfl⟩

/-- The integrand of a graph is alternating. -/
theorem exists_alternatingMap_graphIntegrand (D : GaugeData n P.M P.N) (V : Interaction n P.M ι)
    {k : ℕ} (τ : Fin k → V.Monomial) (l : List (D.variables ι).Point)
    (Γ : HalfEdge V D τ l → HalfEdge V D τ l ⊕ Fin l.length)
    (x : Fin k → P.M) (y : Fin (boundaryCount D l) → P.N) :
    ∃ φ : ConfigurationVector n k (boundaryCount D l)
        [⋀^Fin (k * (n + 1) + boundaryCount D l * n)]→ₗ[ℝ] ℂ,
      ∀ w, graphIntegrand V D τ l Γ x y w = φ w := by
  obtain ⟨φ, hφ⟩ := exists_alternatingMap_wedgeValue
    (q := k * (n + 1) + boundaryCount D l * n) ((graphFactors V D τ l Γ x y).map Prod.fst)
  exact ⟨(((sortingSign (actionOrder V D τ l (HalfEdge.rank Γ)) *
      parameterSign (graphFactors V D τ l Γ x y)
        (k * (n + 1) + boundaryCount D l * n) : ℤˣ) : ℤ) : ℂ) •
      (Algebra.linearMap ℝ ℂ).compAlternatingMap φ,
    fun w => congrArg (fun r : ℝ => (((sortingSign (actionOrder V D τ l (HalfEdge.rank Γ)) *
      parameterSign (graphFactors V D τ l Γ x y)
        (k * (n + 1) + boundaryCount D l * n) : ℤˣ) : ℤ) : ℂ) * (r : ℂ)) (hφ w)⟩

set_option maxHeartbeats 4000000 in
/-- Integrals over configurations of forms that agree almost everywhere. -/
theorem configurationIntegral_congr_ae {k m : ℕ}
    {F F' : (Fin k → P.M) → (Fin m → P.N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ}
    (hF : ∀ x y, ∃ φ : ConfigurationVector n k m [⋀^Fin (k * (n + 1) + m * n)]→ₗ[ℝ] ℂ,
      ∀ w, F x y w = φ w)
    (hF' : ∀ x y, ∃ φ : ConfigurationVector n k m [⋀^Fin (k * (n + 1) + m * n)]→ₗ[ℝ] ℂ,
      ∀ w, F' x y w = φ w)
    (h : ∀ c e, configurationIntegrand P.orientation P.boundaryOrientation F c e
      =ᵐ[volume.restrict (configurationTarget c e)]
        configurationIntegrand P.orientation P.boundaryOrientation F' c e) :
    (IsConfigurationIntegrable P.orientation P.boundaryOrientation F ↔
      IsConfigurationIntegrable P.orientation P.boundaryOrientation F') ∧
    configurationIntegral P.orientation P.boundaryOrientation F =
      configurationIntegral P.orientation P.boundaryOrientation F' := by
  have hiff : IsConfigurationIntegrable P.orientation P.boundaryOrientation F ↔
      IsConfigurationIntegrable P.orientation P.boundaryOrientation F' := by
    have hi : ∀ c e,
        IntegrableOn (configurationIntegrand P.orientation P.boundaryOrientation F c e)
          (configurationTarget c e) ↔
        IntegrableOn (configurationIntegrand P.orientation P.boundaryOrientation F' c e)
          (configurationTarget c e) :=
      fun c e => integrable_congr (h c e)
    first
      | (refine and_congr (iff_of_true ?_ ?_) (forall₂_congr hi)
         · intro x y
           intros
           exact hF x y
         · intro x y
           intros
           exact hF' x y)
      | exact forall₂_congr hi
  have hI : ∀ c e, ∫ u in configurationTarget c e,
        configurationIntegrand P.orientation P.boundaryOrientation F c e u =
      ∫ u in configurationTarget c e,
        configurationIntegrand P.orientation P.boundaryOrientation F' c e u :=
    fun c e => integral_congr_ae (h c e)
  refine ⟨hiff, ?_⟩
  unfold configurationIntegral
  first
    | (simp only [hI]; done)
    | (by_cases hp : IsConfigurationIntegrable P.orientation P.boundaryOrientation F' <;>
        simp [hiff, hp, hI]; done)
    | exact finsum_congr fun ce => hI ce.1 ce.2

variable {G} {D : GaugeData n P.M P.N}
  {eta : (p : P.M × P.M) →
    TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
  {chi : (r : D.Res) → (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (D.deg r)]→L[ℝ] ℝ}
  {chiDual : (r : D.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - D.deg r)]→L[ℝ] ℝ}
  (heta : ∀ x y, x ∉ range G.seam → y ∉ range G.seam → eta (x, y) = D.eta (x, y))
  (hchi : ∀ r x, x ∉ range G.seam → chi r x = D.chi r x)
  (hchiDual : ∀ r x, x ∉ range G.seam → chiDual r x = D.chiDual r x)

include heta hchi hchiDual

/-- The integrand of a graph off the seam. -/
theorem graphIntegrand_congr_offSeam {V : Interaction n P.M ι} {k : ℕ} {τ : Fin k → V.Monomial}
    {l : List (D.variables ι).Point} (Γ : HalfEdge V D τ l → HalfEdge V D τ l ⊕ Fin l.length)
    {x : Fin k → P.M} {y : Fin (boundaryCount D l) → P.N} (hx : ∀ v, x v ∉ range G.seam)
    (hy : ∀ b, D.incl (y b) ∉ range G.seam)
    (w : Fin (k * (n + 1) + boundaryCount D l * n) →
      ConfigurationVector n k (boundaryCount D l)) :
    graphIntegrand V (D.withForms eta chi chiDual) τ l Γ x y w =
      graphIntegrand V D τ l Γ x y w := by
  have horder : actionOrder V (D.withForms eta chi chiDual) τ l
      (HalfEdge.rank (G := D.withForms eta chi chiDual) Γ) =
        actionOrder V D τ l (HalfEdge.rank Γ) :=
    congrArg (fun f : HalfEdge V D τ l → ℤ × ℕ =>
      ((List.finRange k).flatMap fun v => ((V.coeffDegree (τ v) : ℤ), v.1) ::
          (bulkInsertions V D τ l v).map f) ++
        (List.finRange (boundaryCount D l)).flatMap fun b =>
          (compositeDegree n (blockAt D l b).1 (blockAt D l b).2.length, k + b.1) ::
            (boundaryInsertions V D τ l b).map f)
      (funext fun h => congrArg₂ (fun f r => (fieldDegree n f, r))
        (field_withForms eta chi chiDual h) (rank_withForms eta chi chiDual h))
  have hpoint : ∀ h : HalfEdge V D τ l, h.point x y ∉ range G.seam := by
    rintro (⟨v, p⟩ | ⟨b, p⟩)
    · exact hx v
    · exact hy b
  have hres : ∀ (a : Fin l.length) (p : P.M), p ∉ range G.seam →
      residualForm (G := D.withForms eta chi chiDual) a p = residualForm (G := D) a p := by
    intro a p hp
    unfold residualForm
    rcases l.get a with ⟨⟨_ | _, i, r⟩ | _, c⟩
    · exact congrArg (fun φ : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1 - D.deg r)]→L[ℝ] ℝ =>
        (⟨n + 1 - D.deg r, (show ℝ from c) • φ⟩ : HomForm (EuclideanSpace ℝ (Fin (n + 1)))))
          (hchiDual r p hp)
    · exact congrArg (fun φ : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (D.deg r)]→L[ℝ] ℝ =>
        (⟨D.deg r, (show ℝ from c) • φ⟩ : HomForm (EuclideanSpace ℝ (Fin (n + 1)))))
          (hchi r p hp)
    · rfl
  have hp : ∀ h : HalfEdge V D τ l,
      HalfEdge.point (G := D.withForms eta chi chiDual) x y h = h.point x y := by
    rintro (_ | _) <;> rfl
  have hd : ∀ h : HalfEdge V D τ l,
      HalfEdge.pointDeriv (G := D.withForms eta chi chiDual) y h = h.pointDeriv y := by
    rintro (_ | _) <;> rfl
  have hfac : ∀ h : HalfEdge V D τ l, HalfEdge.factor (G := D.withForms eta chi chiDual) Γ x y h =
      HalfEdge.factor Γ x y h := by
    intro h
    unfold HalfEdge.factor
    rw [field_withForms]
    rcases Γ h with h' | a
    · rcases h.field with i | i
      · refine congrArg (fun φ => some (φ, none)) ?_
        unfold HalfEdge.edgeForm
        rw [hp h, hp h', hd h, hd h']
        exact congrArg (fun φ : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
          [⋀^Fin n]→L[ℝ] ℝ => (⟨n, φ.compContinuousLinearMap
            ((h.pointDeriv y).prod (h'.pointDeriv y))⟩ :
              HomForm (ConfigurationVector n k (boundaryCount D l))))
          (heta _ _ (hpoint h) (hpoint h'))
      · rfl
    · dsimp only
      rw [hp h, hd h, hres a _ (hpoint h)]
      rfl
  have hbd : ∀ (a : Fin l.length) (z : P.N),
      boundaryForm (G := D.withForms eta chi chiDual) a z = boundaryForm (G := D) a z := by
    intro a z
    unfold boundaryForm
    rcases l.get a with ⟨_ | _, _⟩ <;> rfl
  have hfs : graphFactors V (D.withForms eta chi chiDual) τ l Γ x y =
      graphFactors V D τ l Γ x y := by
    refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) rfl (List.map_congr_left fun b _ => ?_))
      (List.filterMap_congr fun h _ => hfac h)
    exact congrArg (fun f : HomForm (EuclideanSpace ℝ (Fin n)) =>
      ((⟨f.1, f.2.compContinuousLinearMap ((ContinuousLinearMap.proj b).comp
        (ContinuousLinearMap.snd ℝ _ _))⟩, some ((boundaryPositions D l).get b)) :
        Factor n k (boundaryCount D l) l.length)) (hbd ((boundaryPositions D l).get b) (y b))
  exact congrArg₂ (fun o (fs : List (Factor n k (boundaryCount D l) l.length)) =>
    (((sortingSign o * parameterSign fs (k * (n + 1) + boundaryCount D l * n) : ℤˣ) : ℤ) : ℂ) *
      (wedgeValue (fs.map Prod.fst) w : ℂ)) horder hfs

/-- Almost everywhere the integrand of a graph does not depend on the forms on the seam. -/
theorem ae_configurationIntegrand_congr_offSeam (hincl : D.incl = P.incl) {V : Interaction n P.M ι}
    {k : ℕ} {τ : Fin k → V.Monomial} {l : List (D.variables ι).Point}
    (Γ : HalfEdge V D τ l → HalfEdge V D τ l ⊕ Fin l.length) (c : Fin k → P.M)
    (e : Fin (boundaryCount D l) → P.N) :
    configurationIntegrand P.orientation P.boundaryOrientation
        (graphIntegrand V (D.withForms eta chi chiDual) τ l Γ) c e
      =ᵐ[volume.restrict (configurationTarget c e)]
        configurationIntegrand P.orientation P.boundaryOrientation
          (graphIntegrand V D τ l Γ) c e := by
  filter_upwards [ae_restrict_mem measurableSet_target,
    ae_restrict_of_ae (ae_configurationBulkPoint_notMem_seam G c)] with u hu hus
  refine congrArg (_ * ·) (graphIntegrand_congr_offSeam heta hchi hchiDual Γ
    (fun v => hus v (hu.1 v)) (fun b => ?_) _)
  rw [hincl]
  exact incl_notMem_seam G _

set_option maxHeartbeats 1000000 in
/-- The integral of a graph does not depend on the forms on the seam. -/
theorem configurationIntegral_congr_offSeam (hincl : D.incl = P.incl) {V : Interaction n P.M ι}
    {k : ℕ} {τ : Fin k → V.Monomial} {l : List (D.variables ι).Point}
    (Γ : HalfEdge V D τ l → HalfEdge V D τ l ⊕ Fin l.length) :
    (IsConfigurationIntegrable P.orientation P.boundaryOrientation
        (graphIntegrand V (D.withForms eta chi chiDual) τ l Γ) ↔
      IsConfigurationIntegrable P.orientation P.boundaryOrientation
        (graphIntegrand V D τ l Γ)) ∧
    configurationIntegral P.orientation P.boundaryOrientation
        (graphIntegrand V (D.withForms eta chi chiDual) τ l Γ) =
      configurationIntegral P.orientation P.boundaryOrientation (graphIntegrand V D τ l Γ) :=
  configurationIntegral_congr_ae (m := boundaryCount D l)
    (F := graphIntegrand V (D.withForms eta chi chiDual) τ l Γ) (F' := graphIntegrand V D τ l Γ)
    (exists_alternatingMap_graphIntegrand (D.withForms eta chi chiDual) V τ l Γ)
    (exists_alternatingMap_graphIntegrand D V τ l Γ)
    (ae_configurationIntegrand_congr_offSeam heta hchi hchiDual hincl Γ)

set_option maxHeartbeats 1000000 in
/-- **The state does not depend on the forms on the seam.** -/
theorem feynmanState_congr_offSeam (hincl : D.incl = P.incl) (V : Interaction n P.M ι) :
    (FeynmanStateConverges V D P.orientation P.boundaryOrientation →
      FeynmanStateConverges V (D.withForms eta chi chiDual) P.orientation P.boundaryOrientation) ∧
    feynmanState V (D.withForms eta chi chiDual) P.orientation P.boundaryOrientation =
      feynmanState V D P.orientation P.boundaryOrientation := by
  classical
  constructor
  · intro h k τ l Γ hΓ
    exact (configurationIntegral_congr_offSeam heta hchi hchiDual hincl
      (V := V) (τ := τ) (l := l) Γ).1.2 (h k τ l Γ ((isGraph_withForms eta chi chiDual).1 hΓ))
  · refine funext fun l => PowerSeries.ext fun k => ?_
    rw [feynmanState, feynmanState, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    refine congrArg (_ • ·) (Finset.sum_congr rfl fun τ _ =>
      Finset.sum_congr (Finset.ext fun Γ => Finset.mem_filter.trans ((and_congr_right fun _ =>
        isGraph_withForms eta chi chiDual).trans
          (Finset.mem_filter (p := IsGraph V D τ l) (a := Γ)).symm)) fun Γ _ => ?_)
    refine congrArg (fun I : ℂ => hbarMonomial
      (Complex.I ^ k * (∏ b, blockConstant n (blockAt D l b).1 (blockAt D l b).2.length) *
        ((-1) ^ (n + 1) * Complex.I) ^ edgeCount V D τ l Γ * I)
      ((edgeCount V D τ l Γ : ℤ) - k - ∑ b, ((blockAt D l b).2.length : ℤ))) ?_
    exact (configurationIntegral_congr_offSeam heta hchi hchiDual hincl
      (V := V) (τ := τ) (l := l) Γ).2

end FurtherTheorems.BVBFVGluing

end
