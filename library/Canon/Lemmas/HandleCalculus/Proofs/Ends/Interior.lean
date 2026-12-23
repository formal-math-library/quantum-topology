/-
The interior of a bordism as a manifold with standard ends.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Height
import Canon.Lemmas.Bordism.Proofs.ConnectedHandles.Height
import Canon.Lemmas.Manifold.GluedManifold
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# The interior of a bordism has standard ends

The interior of a bordism is a manifold without boundary.  An adapted Morse function composed
with `s ↦ log s - log (1 - s)` is a proper Morse function on it, so it gives standard ends.  All
collared heights of the bordism agree near the two ends, so for the ends of one of them every
adapted collared height gives a tame Morse function.  The standard field is the coordinate field
of `log s - log (1 - s)` on the two collars, so it is determined near the ends and is carried
along by every diffeomorphism which respects the collars.

## Main results

* `HandleCalculus.isNondegenerateCriticalPoint_comp_of_deriv_ne_zero`: post-composition;
* `BordismB.exists_interior`: the interior as a manifold charted over `ℝ ^ (m + 1)`;
* `BordismB.exists_interior_ends`: its standard ends, for which collared heights are tame and
  whose height and field near the ends are those of the collars (`BordismB.IsCollarField`).
-/

noncomputable section

open Set Filter Function Topology Canon
open scoped Manifold ContDiff

namespace HandleCalculus

/-- The coordinate `log s - log (1 - s)` of the open unit interval. -/
def endCoord (s : ℝ) : ℝ := Real.log s - Real.log (1 - s)

/-- The coordinate of the interval is smooth. -/
theorem contDiffOn_endCoord : ContDiffOn ℝ ∞ endCoord (Ioo 0 1) :=
  (contDiff_id.contDiffOn.log fun _ hs => hs.1.ne').sub
    ((contDiff_const.sub contDiff_id).contDiffOn.log fun _ hs => (sub_pos.2 hs.2).ne')

/-- The coordinate of the interval has non-zero derivative. -/
theorem deriv_endCoord_ne_zero {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : deriv endCoord s ≠ 0 := by
  have h : HasDerivAt endCoord (s⁻¹ + (1 - s)⁻¹) s := by
    refine ((Real.hasDerivAt_log hs.1.ne').sub
      (((hasDerivAt_id s).const_sub 1).log (sub_pos.2 hs.2).ne')).congr_deriv ?_
    simp only [id_eq, neg_div, sub_neg_eq_add, one_div]
  rw [h.deriv]
  have := hs.1
  have := sub_pos.2 hs.2
  positivity

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {f : X → ℝ} {g : ℝ → ℝ} {x : X}

/-- Composing with a function of non-zero derivative keeps the critical points. -/
theorem isCriticalPoint_comp_of_deriv_ne_zero (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (hg : DifferentiableAt ℝ g (f x)) (h' : deriv g (f x) ≠ 0) :
    IsCriticalPoint I (g ∘ f) x ↔ IsCriticalPoint I f x := by
  have h : mfderiv I 𝓘(ℝ, ℝ) (g ∘ f) x =
      (fderiv ℝ g (f x)).comp (mfderiv I 𝓘(ℝ, ℝ) f x) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp x hg.mdifferentiableAt hf
  refine ⟨fun hc => ⟨hf, ?_⟩, fun hc => ⟨hg.mdifferentiableAt.comp x hf, ?_⟩⟩
  · have hw : ∀ w : ℝ, fderiv ℝ g (f x) w = 0 → w = 0 := fun w hw => by
      rw [fderiv_eq_smul_deriv, smul_eq_mul] at hw
      exact (mul_eq_zero.1 hw).resolve_right h'
    exact ContinuousLinearMap.ext fun v =>
      hw _ ((DFunLike.congr_fun h v).symm.trans (DFunLike.congr_fun hc.2 v))
  · rw [h, hc.2]
    exact ContinuousLinearMap.comp_zero _

/-- Composing with a function of non-zero derivative keeps the non-degeneracy. -/
theorem isNondegenerateCriticalPoint_comp_of_deriv_ne_zero
    (hg : ContDiffAt ℝ 2 g (f x)) (h' : deriv g (f x) ≠ 0)
    (hx : IsNondegenerateCriticalPoint I f x) :
    IsNondegenerateCriticalPoint I (g ∘ f) x := by
  obtain ⟨hi, hf, hc, hnd⟩ := hx
  refine ⟨hi, hg.contMDiffAt.comp x hf, (isCriticalPoint_comp_of_deriv_ne_zero
    (hf.mdifferentiableAt (by simp)) (hg.differentiableAt (by simp)) h').2 hc, fun u hu => ?_⟩
  set φ := f ∘ (extChartAt I x).symm
  set p := extChartAt I x x
  have hφp : φ p = f x := by simp [φ, p]
  have hφ : ContDiffAt ℝ 2 φ p := by
    have h := (contMDiffAt_iff.1 hf).2
    simp only [extChartAt_self_eq] at h
    exact h.contDiffAt (range_mem_nhds_isInteriorPoint hi)
  have h0 : fderiv ℝ φ p = 0 :=
    (isCriticalPoint_iff_fderiv_eq_zero hi (hf.mdifferentiableAt (by simp))).1 hc
  have hev : fderiv ℝ (g ∘ φ) =ᶠ[𝓝 p] fun y => deriv g (φ y) • fderiv ℝ φ y := by
    filter_upwards [hφ.eventually (by simp),
      hφ.continuousAt.eventually (hφp ▸ hg.eventually (by simp))] with y hy hgy
    refine (fderiv_comp y (hgy.differentiableAt (by simp)) (hy.differentiableAt (by simp))).trans ?_
    ext v
    rw [ContinuousLinearMap.comp_apply, fderiv_eq_smul_deriv, smul_apply, smul_eq_mul, smul_eq_mul,
      mul_comm]
  have hdg : DifferentiableAt ℝ (fun y => deriv g (φ y)) p :=
    ((((hφp ▸ hg : ContDiffAt ℝ 2 g (φ p)).fderiv_right (m := 1) le_rfl).clm_apply
      (contDiffAt_const (c := (1 : ℝ)))).comp p (hφ.of_le one_le_two)).differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ φ) p :=
    (hφ.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  refine hnd u fun v => ?_
  have huv := hu v
  simp only [chartHessian, Function.comp_assoc] at huv ⊢
  change fderiv ℝ (fderiv ℝ (g ∘ φ)) p u v = 0 at huv
  rw [hev.fderiv_eq, fderiv_fun_smul hdg hd2, h0] at huv
  simp [hφp, h'] at huv
  exact huv

end HandleCalculus

namespace BordismB

open HandleCalculus

variable {m : ℕ} {M N : ClosedOrientedManifold m} (W : BordismB M N)

/-- **The interior.**  The interior of a bordism is a σ-compact manifold charted over
`ℝ ^ (m + 1)`. -/
theorem exists_interior : ∃ (U : Type) (_ : TopologicalSpace U) (_ : T2Space U)
    (_ : SigmaCompactSpace U) (_ : ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) U)
    (_ : IsManifold (𝓡 (m + 1)) ∞ U) (ι : U → W.carrier),
    IsLocalDiffeomorph (𝓡 (m + 1)) (𝓡∂ (m + 1)) ∞ ι ∧ IsOpenEmbedding ι ∧
      range ι = (𝓡∂ (m + 1)).interior W.carrier := by
  obtain ⟨U, _, _, _, _, ι, hι, he, hr⟩ := exists_interiorManifold (𝓡∂ (m + 1)) W.carrier
  have : SecondCountableTopology (EuclideanHalfSpace (m + 1)) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin (m + 1)) // 0 ≤ x 0})
  have : SecondCountableTopology W.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace (m + 1)) W.carrier
  have := he.toIsEmbedding.secondCountableTopology
  have := Manifold.locallyCompact_of_finiteDimensional (I := 𝓡 (m + 1)) (M := U)
  exact ⟨U, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ι, hι, he,
    hr⟩

variable {W} {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) U]
  [IsManifold (𝓡 (m + 1)) ∞ U] {ι : U → W.carrier}

/-- An adapted function has values strictly between the ends at interior points. -/
theorem mem_Ioo_of_isInteriorPoint {f : W.carrier → ℝ} {A B : Set W.carrier}
    (hf : IsAdaptedMorseFunction (𝓡∂ (m + 1)) f A B) {x : W.carrier}
    (hx : (𝓡∂ (m + 1)).IsInteriorPoint x) : f x ∈ Ioo (0 : ℝ) 1 := by
  have hnb : x ∉ A ∪ B := fun h =>
    ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint x).1 hx
      (show x ∈ (𝓡∂ (m + 1)).boundary W.carrier from hf.boundary_eq ▸ h)
  refine ⟨(hf.mem_Icc x).1.lt_of_ne fun h => hnb (.inl ?_),
    (hf.mem_Icc x).2.lt_of_ne fun h => hnb (.inr ?_)⟩
  · exact hf.preimage_zero ▸ (h.symm : f x = 0)
  · exact hf.preimage_one ▸ (h : f x = 1)

/-- An adapted Morse function in the coordinate of the interval is a Morse function on the
interior. -/
theorem isMorseFunction_endCoord_comp (hι : IsLocalDiffeomorph (𝓡 (m + 1)) (𝓡∂ (m + 1)) ∞ ι)
    {f : W.carrier → ℝ} {A B : Set W.carrier}
    (hf : IsAdaptedMorseFunction (𝓡∂ (m + 1)) f A B) :
    IsMorseFunction (𝓡 (m + 1)) fun u => endCoord (f (ι u)) := by
  have hmem : ∀ u, f (ι u) ∈ Ioo (0 : ℝ) 1 := fun u => mem_Ioo_of_isInteriorPoint hf
    (((hι u).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint)
  have hg : ∀ u, ContDiffAt ℝ ∞ endCoord (f (ι u)) := fun u =>
    contDiffOn_endCoord.contDiffAt (isOpen_Ioo.mem_nhds (hmem u))
  have hfι : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ (f ∘ ι) := hf.isMorse.1.comp hι.contMDiff
  refine ⟨fun u => (hg u).contMDiffAt.comp u (hfι u), fun u hu => ?_⟩
  refine isNondegenerateCriticalPoint_comp_of_deriv_ne_zero (f := f ∘ ι) (g := endCoord)
    ((hg u).of_le (WithTop.coe_le_coe.2 le_top)) (deriv_endCoord_ne_zero (hmem u)) ?_
  have hc := (isCriticalPoint_comp_of_deriv_ne_zero (f := f ∘ ι) (hfι.mdifferentiableAt (by simp))
    ((hg u).differentiableAt (by simp)) (deriv_endCoord_ne_zero (hmem u))).1 hu
  exact IsNondegenerateCriticalPoint.comp_isLocalDiffeomorphAt (hι u)
    (hf.isMorse.2 _ ((isCriticalPoint_comp_isLocalDiffeomorphAt_iff (hι u)
      (hf.isMorse.1.mdifferentiableAt (by simp))).1 hc))

omit [IsManifold (𝓡 (m + 1)) ∞ U] in
/-- An adapted Morse function in the coordinate of the interval is proper on the interior and has
no critical point outside a compact set. -/
theorem tendsto_abs_endCoord_comp (hι : IsLocalDiffeomorph (𝓡 (m + 1)) (𝓡∂ (m + 1)) ∞ ι)
    (he : IsOpenEmbedding ι) (hr : range ι = (𝓡∂ (m + 1)).interior W.carrier)
    {f : W.carrier → ℝ} {A B : Set W.carrier}
    (hf : IsAdaptedMorseFunction (𝓡∂ (m + 1)) f A B) :
    Tendsto (fun u => |endCoord (f (ι u))|) (cocompact U) atTop ∧
      ∀ᶠ u in cocompact U, ¬IsCriticalPoint (𝓡 (m + 1)) (fun u => endCoord (f (ι u))) u := by
  have hmem : ∀ u, f (ι u) ∈ Ioo (0 : ℝ) 1 := fun u => mem_Ioo_of_isInteriorPoint hf
    (((hι u).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint)
  have hcpt : ∀ a b : ℝ, 0 < a → b < 1 → IsCompact {u | f (ι u) ∈ Icc a b} := fun a b ha hb => by
    refine he.toIsEmbedding.isInducing.isCompact_preimage'
      (K := f ⁻¹' Icc a b) (isClosed_Icc.preimage hf.isMorse.1.continuous).isCompact ?_
    intro x hx
    rw [hr]
    refine ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint x).2 fun hb' => ?_
    have hb'' : x ∈ A ∪ B := hf.boundary_eq ▸ hb'
    rcases hb'' with h | h
    · have h0 : f x = 0 := (hf.preimage_zero.symm ▸ h :)
      linarith [hx.1]
    · have h1 : f x = 1 := (hf.preimage_one.symm ▸ h :)
      linarith [hx.2]
  constructor
  · refine tendsto_atTop.2 fun c => ?_
    set a := (1 + Real.exp |c|)⁻¹ with ha
    have ha0 : 0 < a := by positivity
    have ha1 : a < 1 := inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 (Real.exp_pos _))
    filter_upwards [(hcpt a (1 - a) ha0 (by linarith)).compl_mem_cocompact] with u hu
    have hs := hmem u
    set s := f (ι u)
    have hle : ∀ {r : ℝ}, 0 < r → r < a → c ≤ Real.log (1 - r) - Real.log r := fun {r} hr hra => by
      rw [← Real.log_div (by linarith) hr.ne']
      refine (le_abs_self c).trans ?_
      rw [← Real.log_exp |c|]
      refine Real.log_le_log (Real.exp_pos _) ?_
      rw [le_div_iff₀ hr]
      have h1 : r * (1 + Real.exp |c|) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hra.le (by positivity : (0 : ℝ) ≤ 1 + Real.exp |c|)
        rwa [ha, inv_mul_cancel₀ (by positivity)] at this
      linarith
    rw [mem_compl_iff, mem_ofPred_eq, mem_Icc, not_and_or, not_le, not_le] at hu
    rcases hu with h | h
    · exact (hle hs.1 h).trans (by rw [endCoord, abs_sub_comm]; exact le_abs_self _)
    · have := hle (r := 1 - s) (by linarith [hs.2]) (by linarith)
      rw [sub_sub_cancel] at this
      exact this.trans (le_abs_self _)
  · obtain ⟨a, b, ha, hb, hab⟩ : ∃ a b : ℝ, 0 < a ∧ b < 1 ∧
        ∀ x, IsCriticalPoint (𝓡∂ (m + 1)) f x → f x ∈ Icc a b := by
      have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ x ∈ {x | IsCriticalPoint (𝓡∂ (m + 1)) f x},
          f x ∈ Icc a (1 - a) :=
        (hf.finite_criticalPoints.eventually_all.2 fun x hx => by
          have h := hf.criticalValue_mem_Ioo hx
          exact ((eventually_le_nhds h.1).and
            ((eventually_le_nhds (show (0 : ℝ) < 1 - f x by linarith [h.2])).mono
              fun a ha => show f x ≤ 1 - a by linarith))).filter_mono nhdsWithin_le_nhds
      obtain ⟨a, ha, ha0⟩ := (hev.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
      exact ⟨a, 1 - a, ha0, by linarith [show (0 : ℝ) < a from ha0], fun x hx => ha x hx⟩
    filter_upwards [(hcpt a b ha hb).compl_mem_cocompact] with u hu hc
    have hfι : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ (f ∘ ι) := hf.isMorse.1.comp hι.contMDiff
    exact hu (hab _ ((isCriticalPoint_comp_isLocalDiffeomorphAt_iff (hι u)
      (hf.isMorse.1.mdifferentiableAt (by simp))).1
        ((isCriticalPoint_comp_of_deriv_ne_zero (f := f ∘ ι) (hfι.mdifferentiableAt (by simp))
          ((contDiffOn_endCoord.contDiffAt (isOpen_Ioo.mem_nhds (hmem u))).differentiableAt
            (by simp)) (deriv_endCoord_ne_zero (hmem u))).1 hc)))

/-- The coordinate of the interval reflected. -/
theorem endCoord_one_sub (s : ℝ) : endCoord (1 - s) = -endCoord s := by
  rw [endCoord, endCoord, sub_sub_cancel, neg_sub]

/-- The logistic function inverts the coordinate of the interval. -/
theorem endCoord_sigmoid (t : ℝ) : endCoord (Real.sigmoid t) = t := by
  have h : 1 - Real.sigmoid t = Real.exp (-t) * Real.sigmoid t := by
    rw [Real.sigmoid_def]
    field_simp
    ring
  rw [endCoord, h, Real.log_mul (Real.exp_pos _).ne' (Real.sigmoid_pos t).ne', Real.log_exp]
  ring

/-- The coordinate of the interval inverts the logistic function. -/
theorem sigmoid_endCoord {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : Real.sigmoid (endCoord s) = s := by
  rw [Real.sigmoid_def, endCoord, neg_sub, Real.exp_sub, Real.exp_log (sub_pos.2 hs.2),
    Real.exp_log hs.1, one_add_div hs.1.ne', add_sub_cancel, inv_div, div_one]

/-- A collar coordinate in the coordinate of the interval, or its reflection, is a local
diffeomorphism at the points with parameter in the open interval. -/
theorem isLocalDiffeomorphAt_endCollarCoord {A : Type} [TopologicalSpace A]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) A] {L : Type} [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) L] [IsManifold (𝓡 m) ∞ L] [Nonempty L]
    {c : EuclideanHalfSpace 1 × L → A}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) (hi : Injective c)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {p : EuclideanHalfSpace 1 × L}
    (hp : Manifold.halfLineCoord p.1 ∈ Ioo (0 : ℝ) 1) :
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓘(ℝ).prod (𝓡 m)) ∞
      (Manifold.collarCoord c fun s => σ * endCoord s) (c p) := by
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h1 := Manifold.isLocalDiffeomorphAt_invFun hc hi p
  have h2 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) (𝓘(ℝ).prod (𝓡 m)) ∞
      (fun q : EuclideanHalfSpace 1 × L => (id (σ * endCoord (Manifold.halfLineCoord q.1)), q.2))
      p :=
    Manifold.isRealCoord_halfLine.isLocalDiffeomorphAt_prod (I := 𝓡 m) (N := L)
      Manifold.isRealCoord_real (U := Ioo 0 1) (V := univ) isOpen_Ioo isOpen_univ
      (φ := fun s => σ * endCoord s) (ψ := fun t => Real.sigmoid (σ * t))
      (contDiffOn_const.mul contDiffOn_endCoord)
      ((contDiff_sigmoid.of_le le_top).comp (contDiff_const.mul contDiff_id)).contDiffOn
      (fun t _ _ => ⟨mem_univ _, mem_univ _⟩)
      (fun t _ _ => ⟨⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩, (Real.sigmoid_pos _).le⟩)
      (fun s hs _ => by rw [← mul_assoc, hσσ, one_mul, sigmoid_endCoord hs])
      (fun t _ _ => by rw [endCoord_sigmoid, ← mul_assoc, hσσ, one_mul]) hp
  have hl : Function.invFun c (c p) = p := Function.leftInverse_invFun hi p
  exact h1.comp _ _ (hl.symm ▸ h2)

/-- The unit field of the line, on the product with a manifold, is smooth. -/
theorem contMDiff_lineField (L : Type) [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) L] [IsManifold (𝓡 m) ∞ L] :
    ContMDiff (𝓘(ℝ).prod (𝓡 m)) (𝓘(ℝ).prod (𝓡 m)).tangent ∞
      fun q : ℝ × L => (⟨q, ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m)))⟩ :
        TangentBundle (𝓘(ℝ).prod (𝓡 m)) (ℝ × L)) := by
  have h1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞ fun t : ℝ => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ) :=
    (contMDiff_vectorSpace_iff_contDiff (V := fun _ : ℝ => (1 : ℝ))).2 contDiff_const
  exact contMDiff_equivTangentBundleProd_symm.comp ((h1.comp contMDiff_fst).prodMk
    ((Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 m) : L → Type _)).comp contMDiff_snd))

/-- The pullback of the unit field of the line along a local diffeomorphism: it is smooth, goes
to the unit field, and a function which is the first coordinate increases along it at rate
one. -/
theorem mpullback_lineField {L : Type} [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) L] [IsManifold (𝓡 m) ∞ L] {ρ : U → ℝ × L}
    {h : U → ℝ} {u : U} (hρ : IsLocalDiffeomorphAt (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m)) ∞ ρ u)
    (hh : h =ᶠ[𝓝 u] fun v => (ρ v).1) :
    ContMDiffAt (𝓡 (m + 1)) (𝓡 (m + 1)).tangent ∞ (fun v =>
        (⟨v, VectorField.mpullback (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m)) ρ
          (fun _ => ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m)))) v⟩ :
            TangentBundle (𝓡 (m + 1)) U)) u ∧
      mfderiv (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m)) ρ u
        (VectorField.mpullback (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m)) ρ
          (fun _ => ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m)))) u) = ((1 : ℝ), 0) ∧
      differential (𝓡 (m + 1)) 𝓘(ℝ, ℝ) h u
        (VectorField.mpullback (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m)) ρ
          (fun _ => ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m)))) u) = 1 := by
  have hinv : (mfderiv (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m)) ρ u).IsInvertible :=
    ⟨hρ.mfderivToContinuousLinearEquiv (by simp),
      IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe hρ (by simp)⟩
  have happ : mfderiv (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m)) ρ u
        (VectorField.mpullback (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m)) ρ
          (fun _ => ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m)))) u) = ((1 : ℝ), 0) :=
    hinv.self_apply_inverse _
  refine ⟨?_, happ, ?_⟩
  · have h1 : ContMDiffWithinAt (𝓘(ℝ).prod (𝓡 m)) (𝓘(ℝ).prod (𝓡 m)).tangent ∞
        (fun q : ℝ × L => (⟨q, ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m)))⟩ :
          TangentBundle (𝓘(ℝ).prod (𝓡 m)) (ℝ × L))) univ (ρ u) :=
      (contMDiff_lineField L _).contMDiffWithinAt
    have h2 := ContMDiffWithinAt.mpullback_vectorField_preimage h1 hρ.contMDiffAt hinv (by simp)
    rw [preimage_univ] at h2
    exact h2
  · rw [differential, hh.mfderiv_eq]
    have hd := hρ.mdifferentiableAt (by simp)
    rw [show (fun v => (ρ v).1) = Prod.fst ∘ ρ from rfl,
      mfderiv_comp u mdifferentiableAt_fst hd, mfderiv_fst]
    exact congrArg Prod.fst happ

/-- Near the ends the field is the coordinate field of the collars, the incoming one read in
`log s - log (1 - s)` and the outgoing one in its negative. -/
def IsCollarField (W : BordismB M N) [Nonempty M.carrier] [Nonempty N.carrier] (ι : U → W.carrier)
    (X : U → EuclideanSpace ℝ (Fin (m + 1))) : Prop :=
  ∀ᶠ u in cocompact U,
    (∀ p, W.inCollar p = ι u → Manifold.halfLineCoord p.1 < 1 / 2 →
      mfderiv (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m))
        (Manifold.collarCoord W.inCollar (fun s => 1 * endCoord s) ∘ ι) u (X u) =
          ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m)))) ∧
    ∀ p, W.outCollar p = ι u → Manifold.halfLineCoord p.1 < 1 / 2 →
      mfderiv (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m))
        (Manifold.collarCoord W.outCollar (fun s => -1 * endCoord s) ∘ ι) u (X u) =
          ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m)))

/-- **Standard ends.**  The interior of a bordism has standard ends whose field is that of the
collars near the ends and for which every adapted collared height, in the coordinate of the
interval, is a tame Morse function. -/
theorem exists_interior_ends [T2Space U] [SigmaCompactSpace U] [Nonempty M.carrier]
    [Nonempty N.carrier] (hι : IsLocalDiffeomorph (𝓡 (m + 1)) (𝓡∂ (m + 1)) ∞ ι)
    (he : IsOpenEmbedding ι) (hr : range ι = (𝓡∂ (m + 1)).interior W.carrier) :
    ∃ E : Ends (m + 1) U, IsCollarField W ι E.field ∧
      ∀ (f : W.carrier → ℝ) (δ : ℝ) (A B : Set W.carrier),
        IsAdaptedMorseFunction (𝓡∂ (m + 1)) f A B → IsCollaredHeight W f δ →
          (∀ᶠ u in cocompact U, endCoord (f (ι u)) = E.height u) ∧
            E.IsMorse fun u => endCoord (f (ι u)) := by
  obtain ⟨f₀, δ₀, hf₀, hh₀, -⟩ := exists_isCollaredHeight (W := W)
  obtain ⟨hp₀, -⟩ := tendsto_abs_endCoord_comp hι he hr hf₀
  have hδ := hh₀.le_eighth
  have hmem : ∀ u, f₀ (ι u) ∈ Ioo (0 : ℝ) 1 := fun u => mem_Ioo_of_isInteriorPoint hf₀
    (((hι u).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint)
  have hc₀ : Continuous fun u => f₀ (ι u) := hf₀.isMorse.1.continuous.comp hι.contMDiff.continuous
  set h : U → ℝ := fun u => endCoord (f₀ (ι u))
  set ρ₁ := Manifold.collarCoord W.inCollar (fun s => 1 * endCoord s) ∘ ι
  set ρ₂ := Manifold.collarCoord W.outCollar (fun s => -1 * endCoord s) ∘ ι
  set Y : U → EuclideanSpace ℝ (Fin (m + 1)) := fun u => if f₀ (ι u) < 1 / 2 then
      VectorField.mpullback (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m)) ρ₁
        (fun _ => ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m)))) u else
      VectorField.mpullback (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m)) ρ₂
        (fun _ => ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m)))) u
  set O₁ : Set U := {u | f₀ (ι u) < δ₀}
  set O₂ : Set U := {u | 1 - δ₀ < f₀ (ι u)}
  -- the collar coordinates on the two parts
  have hat₁ : ∀ u ∈ O₁, IsLocalDiffeomorphAt (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m)) ∞ ρ₁ u ∧
      h =ᶠ[𝓝 u] fun v => (ρ₁ v).1 := fun u hu => by
    constructor
    · obtain ⟨p, hp, hpu⟩ := hh₀.exists_inCollar hu
      refine (hι u).comp _ _ (hpu ▸ isLocalDiffeomorphAt_endCollarCoord
        W.isLocalDiffeomorph_inCollar W.injective_inCollar (Or.inl rfl) (p := p) ?_)
      show p.1.1 0 ∈ Ioo (0 : ℝ) 1
      exact hp ▸ hmem u
    · filter_upwards [(isOpen_lt hc₀ continuous_const).mem_nhds hu] with v hv
      obtain ⟨p, hp, hpv⟩ := hh₀.exists_inCollar hv
      show endCoord (f₀ (ι v)) = (Manifold.collarCoord W.inCollar _ (ι v)).1
      rw [← hp, ← hpv, Manifold.collarCoord_apply W.injective_inCollar]
      exact (one_mul _).symm
  have hat₂ : ∀ u ∈ O₂, IsLocalDiffeomorphAt (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m)) ∞ ρ₂ u ∧
      h =ᶠ[𝓝 u] fun v => (ρ₂ v).1 := fun u hu => by
    constructor
    · obtain ⟨p, hp, hpu⟩ := hh₀.exists_outCollar hu
      refine (hι u).comp _ _ (hpu ▸ isLocalDiffeomorphAt_endCollarCoord
        W.isLocalDiffeomorph_outCollar W.injective_outCollar (Or.inr rfl) (p := p) ?_)
      show p.1.1 0 ∈ Ioo (0 : ℝ) 1
      rw [hp]
      exact ⟨by linarith [(hmem u).2], by linarith [(hmem u).1]⟩
    · filter_upwards [(isOpen_lt continuous_const hc₀).mem_nhds hu] with v hv
      obtain ⟨p, hp, hpv⟩ := hh₀.exists_outCollar hv
      show endCoord (f₀ (ι v)) = (Manifold.collarCoord W.outCollar _ (ι v)).1
      rw [← hpv, Manifold.collarCoord_apply W.injective_outCollar, hpv]
      show endCoord (f₀ (ι v)) = -1 * endCoord (p.1.1 0)
      rw [hp, endCoord_one_sub, neg_mul_neg, one_mul]
  have hY₁ : ∀ u ∈ O₁, ∀ᶠ v in 𝓝 u, Y v = VectorField.mpullback (𝓡 (m + 1))
      (𝓘(ℝ).prod (𝓡 m)) ρ₁ (fun _ => ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m)))) v :=
    fun u hu => by
      filter_upwards [(isOpen_lt hc₀ continuous_const).mem_nhds hu] with v hv
      exact if_pos (hv.trans (by linarith))
  have hY₂ : ∀ u ∈ O₂, ∀ᶠ v in 𝓝 u, Y v = VectorField.mpullback (𝓡 (m + 1))
      (𝓘(ℝ).prod (𝓡 m)) ρ₂ (fun _ => ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m)))) v :=
    fun u hu => by
      filter_upwards [(isOpen_lt continuous_const hc₀).mem_nhds hu] with v hv
      exact if_neg (not_lt.2 (by linarith [show 1 - δ₀ < f₀ (ι v) from hv]))
  have hcpt : IsCompact {u | f₀ (ι u) ∈ Icc δ₀ (1 - δ₀)} := by
    refine he.toIsEmbedding.isInducing.isCompact_preimage'
      (K := f₀ ⁻¹' Icc δ₀ (1 - δ₀)) (isClosed_Icc.preimage hf₀.isMorse.1.continuous).isCompact ?_
    intro x hx
    rw [hr]
    exact hh₀.isInteriorPoint ⟨by linarith [hx.1, hh₀.pos], by linarith [hx.2, hh₀.pos]⟩
  have hOc : O₁ ∪ O₂ ∈ cocompact U := mem_of_superset hcpt.compl_mem_cocompact fun u hu => by
    rw [mem_compl_iff, mem_ofPred_eq, mem_Icc, not_and_or, not_le, not_le] at hu
    exact hu
  obtain ⟨E, hE, hEf⟩ := exists_ends_of_height (isMorseFunction_endCoord_comp hι hf₀).1 hp₀
    ((isOpen_lt hc₀ continuous_const).union (isOpen_lt continuous_const hc₀)) hOc (Y := Y)
    (fun u hu => by
      rcases hu with hu | hu
      · exact ((mpullback_lineField (hat₁ u hu).1 (hat₁ u hu).2).1.congr_of_eventuallyEq
          ((hY₁ u hu).mono fun v hv => by simp only [hv])).contMDiffWithinAt
      · exact ((mpullback_lineField (hat₂ u hu).1 (hat₂ u hu).2).1.congr_of_eventuallyEq
          ((hY₂ u hu).mono fun v hv => by simp only [hv])).contMDiffWithinAt)
    (fun u hu => by
      rcases hu with hu | hu
      · rw [(hY₁ u hu).self_of_nhds]
        exact (mpullback_lineField (hat₁ u hu).1 (hat₁ u hu).2).2.2
      · rw [(hY₂ u hu).self_of_nhds]
        exact (mpullback_lineField (hat₂ u hu).1 (hat₂ u hu).2).2.2)
  refine ⟨E, ?_, fun f δ A B hf hh => ?_⟩
  · filter_upwards [hEf, hOc] with u hu huO
    rw [hu]
    refine ⟨fun p hp hlt => ?_, fun p hp hlt => ?_⟩
    · rcases huO with huO | huO
      · rw [(hY₁ u huO).self_of_nhds]
        exact (mpullback_lineField (hat₁ u huO).1 (hat₁ u huO).2).2.1
      · obtain ⟨q, hq, hqu⟩ := hh₀.exists_outCollar huO
        exact absurd (hp.trans hqu.symm) (W.inCollar_ne_outCollar p q)
    · rcases huO with huO | huO
      · obtain ⟨q, hq, hqu⟩ := hh₀.exists_inCollar huO
        exact absurd (hqu.trans hp.symm) (W.inCollar_ne_outCollar q p)
      · rw [(hY₂ u huO).self_of_nhds]
        exact (mpullback_lineField (hat₂ u huO).1 (hat₂ u huO).2).2.1
  -- near the ends both are the collar coordinate
  suffices heq : ∀ᶠ u in cocompact U, endCoord (f (ι u)) = E.height u from
    ⟨heq, isMorseFunction_endCoord_comp hι hf, E.isTame_height.congr heq⟩
  rw [hE]
  obtain ⟨η, hη, hηδ, hηδ₀⟩ : ∃ η > 0, η ≤ δ ∧ η ≤ δ₀ :=
    ⟨min δ δ₀, lt_min hh.pos hh₀.pos, min_le_left _ _, min_le_right _ _⟩
  have hcN : IsCompact {u | f₀ (ι u) ∈ Icc η (1 - η)} := by
    refine he.toIsEmbedding.isInducing.isCompact_preimage'
      (K := f₀ ⁻¹' Icc η (1 - η)) (isClosed_Icc.preimage hf₀.isMorse.1.continuous).isCompact ?_
    intro x hx
    rw [hr]
    exact hh₀.isInteriorPoint ⟨by linarith [hx.1], by linarith [hx.2]⟩
  filter_upwards [hcN.compl_mem_cocompact] with u hu
  rw [mem_compl_iff, mem_ofPred_eq, mem_Icc, not_and_or, not_le, not_le] at hu
  refine congrArg endCoord ?_
  rcases hu with h | h
  · obtain ⟨p, hp, hpu⟩ := hh₀.exists_inCollar (h.trans_le hηδ₀)
    rw [← hp, ← hpu]
    exact hh.inCollar p (by rw [hp]; exact h.trans_le hηδ)
  · obtain ⟨p, hp, hpu⟩ := hh₀.exists_outCollar (x := ι u) (by linarith)
    have hlt : p.1.1 0 < δ := by rw [hp]; linarith
    rw [← hpu, hh.outCollar p hlt, hp, hpu, sub_sub_cancel]

end BordismB

end
