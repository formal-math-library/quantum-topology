/-
Almost complex structures of two independent fields on a four-manifold.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Geometry.PairModel
import Canon.Lemmas.NegativeDefiniteFilling.LoopSurgery.Positivity
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Topology.VectorBundle.Hom

/-!
# The structures of two independent fields

On an oriented four-manifold with a metric two independent tangent vectors `T`, `v` have exactly
one orthogonal complex structure `J` with `J T = v` that induces the orientation.  It depends
continuously on them, so two fields independent off a set give an almost complex family there, and
homotopies of fields give isotopies of structures.

## Main definitions

* `FloerTheory.NegativeDefinite.SpinC.fieldsStructure oX g x T v`: the structure at a point.

## Main results

* `FloerTheory.NegativeDefinite.SpinC.isAlmostComplexFamilyOn_fieldsStructure`: families of fields.
-/

open Module Set Filter Bundle FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.NegativeDefinite.SpinC

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]

/-- The metrics of a four-manifold with boundary. -/
abbrev Metric4 (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold (𝓡∂ 4) ∞ X] : Type :=
  Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ E4 (fun x : X => TangentSpace (𝓡∂ 4) x)

variable (oX : Manifold.Orientation (𝓡∂ 4) X) (g : Metric4 X)

open Classical in
/-- The sign for which the structure of `T`, `v` and a form induces the orientation. -/
def orientSign (x : X) (B : Form) (T v : E4) : ℝ :=
  if InducesOrientationAt oX x (pairStructure 1 B T v) then 1 else -1

/-- The structure `J` orthogonal for `B` with `J T = v` that induces the orientation. -/
def formStructure (x : X) (B : Form) (T v : TangentSpace (𝓡∂ 4) x) :
    TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x :=
  pairStructure (orientSign oX x B T v) B T v

/-- The orthogonal structure `J` with `J T = v` that induces the orientation. -/
def fieldsStructure (x : X) (T v : TangentSpace (𝓡∂ 4) x) :
    TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x :=
  formStructure oX x (g.inner x) T v

variable {oX} {g}

/-- The form of a metric at a point is positive. -/
theorem isInnerForm_inner (x : X) : IsInnerForm (g.inner x) :=
  ⟨g.symm x, g.pos x⟩

section Point

variable {B : Form} {T v : E4} {σ : ℝ}

/-- The structure squares to minus one. -/
theorem pairStructure_sq (hB : IsInnerForm B) (h : LinearIndependent ℝ ![T, v])
    (hσ : σ = 1 ∨ σ = -1) (y : E4) :
    pairStructure σ B T v (pairStructure σ B T v y) = -y := by
  obtain ⟨b, -, -, hb⟩ := exists_pairStructure_basis hB h
  obtain ⟨h0, h1, h2, h3⟩ := hb σ
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have key : ((pairStructure σ B T v).comp (pairStructure σ B T v)).toLinearMap =
      -LinearMap.id := b.ext fun i => by
    fin_cases i <;> simp [h0, h1, h2, h3, smul_smul, hσ2]
  exact LinearMap.congr_fun key y

/-- The first vector goes to the second. -/
theorem pairStructure_apply_fst (hB : IsInnerForm B) (h : LinearIndependent ℝ ![T, v]) :
    pairStructure σ B T v T = v := by
  obtain ⟨b, hT, hv, hb⟩ := exists_pairStructure_basis hB h
  have e := (hb σ).1
  rwa [hT, hv] at e

/-- **Exactly one sign induces the orientation.** -/
theorem inducesOrientationAt_iff_not (x : X) (hB : IsInnerForm B)
    (h : LinearIndependent ℝ ![T, v]) :
    InducesOrientationAt oX x (pairStructure (-1) B T v) ↔
      ¬InducesOrientationAt oX x (pairStructure 1 B T v) := by
  obtain ⟨b, -, -, hb⟩ := exists_pairStructure_basis hB h
  let b' : Basis (Fin 4) ℝ E4 := b.unitsSMul ![1, 1, 1, -1]
  have hd : b.det b' < 0 := by
    rw [show ⇑b' = fun i => (((![1, 1, 1, -1] : Fin 4 → ℝˣ) i : ℝˣ) : ℝ) • b i from
      funext fun i => Basis.unitsSMul_apply i, AlternatingMap.map_smul_univ, Basis.det_self]
    simp [Fin.prod_univ_four]
  have hne : (b'.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm)).orientation ≠
      (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm)).orientation := by
    rw [ne_comm, Ne, Basis.orientation_eq_iff_det_pos, Basis.det_reindex, not_lt]
    refine le_of_eq_of_le (congrArg b.det (funext fun i => ?_)) hd.le
    simp
  have e₁ : b' 1 = pairStructure (-1) B T v (b' 0) := by
    show b.unitsSMul _ 1 = pairStructure (-1) B T v (b.unitsSMul _ 0)
    simp only [Basis.unitsSMul_apply, Matrix.cons_val, one_smul, (hb (-1)).1]
  have e₃ : b' 3 = pairStructure (-1) B T v (b' 2) := by
    show b.unitsSMul _ 3 = pairStructure (-1) B T v (b.unitsSMul _ 2)
    simp only [Basis.unitsSMul_apply, Matrix.cons_val, one_smul, (hb (-1)).2.2.1, Units.smul_def,
      Units.val_neg, Units.val_one]
  have f₃ : b 3 = pairStructure 1 B T v (b 2) := by rw [(hb 1).2.2.1, one_smul]
  rw [inducesOrientationAt_iff (x := x) (pairStructure_sq hB h (Or.inr rfl)) b' e₁ e₃,
    inducesOrientationAt_iff (x := x) (pairStructure_sq hB h (Or.inl rfl)) b (hb 1).1.symm f₃]
  constructor
  · exact fun e' e => hne (e'.trans e.symm)
  · intro e
    have hflip := (Basis.orientation_ne_iff_eq_neg _ _).1 hne
    rcases Basis.orientation_eq_or_eq_neg
      (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm))
      (oX.toFun x : Orientation ℝ E4 (Fin (finrank ℝ E4))) with h' | h'
    · exact absurd h'.symm e
    · exact hflip.trans h'.symm

/-- The sign is that for which the orientation is induced. -/
theorem orientSign_spec (x : X) (hB : IsInnerForm B) (h : LinearIndependent ℝ ![T, v]) :
    (orientSign oX x B T v = 1 ∨ orientSign oX x B T v = -1) ∧
      InducesOrientationAt oX x (pairStructure (orientSign oX x B T v) B T v) ∧
      ∀ σ, σ = 1 ∨ σ = -1 → InducesOrientationAt oX x (pairStructure σ B T v) →
        σ = orientSign oX x B T v := by
  rw [orientSign]
  by_cases h1 : InducesOrientationAt oX x (pairStructure 1 B T v)
  · rw [if_pos h1]
    refine ⟨Or.inl rfl, h1, ?_⟩
    rintro σ (rfl | rfl) hσ
    · rfl
    · exact absurd h1 ((inducesOrientationAt_iff_not x hB h).1 hσ)
  · rw [if_neg h1]
    refine ⟨Or.inr rfl, (inducesOrientationAt_iff_not x hB h).2 h1, ?_⟩
    rintro σ (rfl | rfl) hσ
    · exact absurd hσ h1
    · rfl

end Point

section Fields

variable {x : X} {T v : TangentSpace (𝓡∂ 4) x}

/-- The structure of two vectors takes the first to the second. -/
theorem fieldsStructure_apply_fst (h : LinearIndependent ℝ ![T, v]) :
    fieldsStructure oX g x T v T = v :=
  pairStructure_apply_fst (isInnerForm_inner x) h

/-- It squares to minus one. -/
theorem fieldsStructure_sq (h : LinearIndependent ℝ ![T, v]) (y : TangentSpace (𝓡∂ 4) x) :
    fieldsStructure oX g x T v (fieldsStructure oX g x T v y) = -y :=
  pairStructure_sq (isInnerForm_inner x) h (orientSign_spec x (isInnerForm_inner x) h).1 y

/-- It induces the orientation. -/
theorem inducesOrientationAt_fieldsStructure (h : LinearIndependent ℝ ![T, v]) :
    InducesOrientationAt oX x (fieldsStructure oX g x T v) :=
  (orientSign_spec x (isInnerForm_inner x) h).2.1

end Fields

/-- A metric is continuous on continuous fields. -/
theorem continuousAt_inner {Z : Type*} [TopologicalSpace Z] {b : Z → X} {z₀ : Z}
    {u w : ∀ z, TangentSpace (𝓡∂ 4) (b z)} (hb : ContinuousAt b z₀)
    (hu : ContinuousAt (fun z => (⟨b z, u z⟩ : TangentBundle (𝓡∂ 4) X)) z₀)
    (hw : ContinuousAt (fun z => (⟨b z, w z⟩ : TangentBundle (𝓡∂ 4) X)) z₀) :
    ContinuousAt (fun z => g.inner (b z) (u z) (w z)) z₀ := by
  have h := ((g.contMDiff.continuous.continuousAt).comp hb).clm_bundle_apply₂
    (F₁ := E4) (F₂ := E4) (F₃ := ℝ) (E₃ := Bundle.Trivial X ℝ) hu hw
  exact ((FiberBundle.continuousAt_totalSpace _ _).1 h).2

/-- **Continuity along continuous forms and fields.** -/
theorem continuousAt_formStructure {Z : Type*} [TopologicalSpace Z] {b : Z → X} {z₀ : Z}
    {T v f : ∀ z, TangentSpace (𝓡∂ 4) (b z)} {B : ∀ _ : Z, Form}
    (hB : ∀ᶠ z in 𝓝 z₀, IsInnerForm (B z))
    (hBc : ∀ u w : ∀ z, TangentSpace (𝓡∂ 4) (b z),
      ContinuousAt (fun z => (⟨b z, u z⟩ : TangentBundle (𝓡∂ 4) X)) z₀ →
      ContinuousAt (fun z => (⟨b z, w z⟩ : TangentBundle (𝓡∂ 4) X)) z₀ →
      ContinuousAt (fun z => B z (u z) (w z)) z₀)
    (hT : ContinuousAt (fun z => (⟨b z, T z⟩ : TangentBundle (𝓡∂ 4) X)) z₀)
    (hv : ContinuousAt (fun z => (⟨b z, v z⟩ : TangentBundle (𝓡∂ 4) X)) z₀)
    (hf : ContinuousAt (fun z => (⟨b z, f z⟩ : TangentBundle (𝓡∂ 4) X)) z₀)
    (hli : ∀ᶠ z in 𝓝 z₀, LinearIndependent ℝ ![T z, v z]) :
    ContinuousAt (fun z => (⟨b z, formStructure oX (b z) (B z) (T z) (v z) (f z)⟩ :
      TangentBundle (𝓡∂ 4) X)) z₀ := by
  have hb : ContinuousAt b z₀ := ((FiberBundle.continuousAt_totalSpace _ _).1 hT).1
  set x₀ := b z₀ with hx₀
  let C : Z → E4 →L[ℝ] E4 := fun z => tangentCoordChange (𝓡∂ 4) (b z) x₀ (b z)
  let C' : Z → E4 →L[ℝ] E4 := fun z => tangentCoordChange (𝓡∂ 4) x₀ (b z) (b z)
  have hsrc : ∀ᶠ z in 𝓝 z₀, b z ∈ (chartAt (EuclideanHalfSpace 4) x₀).source :=
    hb.preimage_mem_nhds ((chartAt _ x₀).open_source.mem_nhds (mem_chart_source _ x₀))
  have hread : ∀ {u : ∀ z, TangentSpace (𝓡∂ 4) (b z)},
      ContinuousAt (fun z => (⟨b z, u z⟩ : TangentBundle (𝓡∂ 4) X)) z₀ →
        ContinuousAt (fun z => C z (u z)) z₀ := fun hu =>
    ((FiberBundle.continuousAt_totalSpace _ _).1 hu).2
  have hwrite : ∀ {u : ∀ z, TangentSpace (𝓡∂ 4) (b z)},
      ContinuousAt (fun z => C z (u z)) z₀ →
        ContinuousAt (fun z => (⟨b z, u z⟩ : TangentBundle (𝓡∂ 4) X)) z₀ := fun hu =>
    (FiberBundle.continuousAt_totalSpace _ _).2 ⟨hb, hu⟩
  have hCC : ∀ᶠ z in 𝓝 z₀, (∀ p, C z (C' z p) = p) ∧ ∀ p, C' z (C z p) = p := by
    filter_upwards [hsrc] with z hz
    exact ⟨(Manifold.tangentCoordChangeEquiv (I := 𝓡∂ 4) hz).apply_symm_apply,
      (Manifold.tangentCoordChangeEquiv (I := 𝓡∂ 4) hz).symm_apply_apply⟩
  let B' : Z → Form := fun z => (B z).bilinearComp (C' z) (C' z)
  have hsec : ∀ p : E4, ContinuousAt (fun z => (⟨b z, C' z p⟩ : TangentBundle (𝓡∂ 4) X)) z₀ :=
    fun p => hwrite (continuousAt_const.congr (hCC.mono fun z hz => (hz.1 p).symm))
  have hB' : ContinuousAt B' z₀ := by
    refine continuousAt_clm_apply.2 fun p => continuousAt_clm_apply.2 fun q => ?_
    exact hBc _ _ (hsec p) (hsec q)
  have hself : ∀ p, C z₀ p = p := fun p => tangentCoordChange_self (mem_extChartAt_source _)
  have hself' : ∀ p, C' z₀ p = p := fun p => tangentCoordChange_self (mem_extChartAt_source _)
  have hli₀ := hli.self_of_nhds
  have hB₀ : B' z₀ = B z₀ := ContinuousLinearMap.ext fun p => ContinuousLinearMap.ext
    fun q => congrArg₂ (fun u w => B z₀ u w) (hself' p) (hself' q)
  set τ := orientSign oX x₀ (B z₀) (T z₀) (v z₀) with hτdef
  obtain ⟨hτ, hτo, -⟩ := orientSign_spec (oX := oX) x₀ hB.self_of_nhds hli₀
  rw [← hτdef] at hτ hτo
  let J₀ : ∀ z, TangentSpace (𝓡∂ 4) (b z) →L[ℝ] TangentSpace (𝓡∂ 4) (b z) := fun z =>
    (C' z).comp ((pairStructure τ (B' z) (C z (T z)) (C z (v z))).comp (C z))
  have hJ₀c : ∀ u : ∀ z, TangentSpace (𝓡∂ 4) (b z),
      ContinuousAt (fun z => (⟨b z, u z⟩ : TangentBundle (𝓡∂ 4) X)) z₀ →
      ContinuousAt (fun z => (⟨b z, J₀ z (u z)⟩ : TangentBundle (𝓡∂ 4) X)) z₀ := fun u hu => by
    refine hwrite (((continuousAt_pairStructure τ hB' (hread hT) (hread hv) ?_ ?_).clm_apply
      (hread hu)).congr (hCC.mono fun z hz => (hz.1 _).symm))
    · rw [hB₀]; exact hB.self_of_nhds
    · have he : (![C z₀ (T z₀), C z₀ (v z₀)] : Fin 2 → E4) = ![T z₀, v z₀] := by
        funext i
        fin_cases i <;> exact hself _
      rw [he]
      exact hli₀
  have hJ₀ : ∀ᶠ z in 𝓝 z₀, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      J₀ z = pairStructure σ (B z) (T z) (v z) := by
    filter_upwards [hCC, hB] with z hz hBz
    let A : E4 ≃L[ℝ] E4 := ContinuousLinearEquiv.equivOfInverse (C z) (C' z) hz.2 hz.1
    set D := LinearMap.det (A : E4 →ₗ[ℝ] E4)
    have hD : D ≠ 0 := by
      have := (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero
      exact this
    refine ⟨τ * (D / |D|), ?_, ContinuousLinearMap.ext fun p => ?_⟩
    · rcases hτ with h | h <;> rcases hD.lt_or_gt with h' | h' <;>
        simp [h, abs_of_neg, abs_of_pos, h', div_neg, div_self hD]
    · show C' z (pairStructure τ (B' z) (C z (T z)) (C z (v z)) (C z p)) = _
      have hc := pairStructure_conj (T := T z) (v := v z) hBz A τ p
      refine (congrArg (C' z) hc).trans (hz.2 _)
  have hJ₀0 : J₀ z₀ = formStructure oX x₀ (B z₀) (T z₀) (v z₀) :=
    ContinuousLinearMap.ext fun p => by
      show C' z₀ (pairStructure τ (B' z₀) (C z₀ (T z₀)) (C z₀ (v z₀)) (C z₀ p)) =
        pairStructure τ (B z₀) (T z₀) (v z₀) p
      rw [hB₀]
      exact (hself' _).trans (congr (congrArg₂
        (fun u w => (pairStructure τ (B z₀) u w : E4 → E4)) (hself _) (hself _)) (hself p))
  have hsq : ∀ᶠ z in 𝓝 z₀, ∀ p, J₀ z (J₀ z p) = -p := by
    filter_upwards [hJ₀, hli, hB] with z ⟨σ, hσ, e⟩ hz hBz p
    rw [e]
    exact pairStructure_sq hBz hz hσ p
  refine (hJ₀c f hf).congr ?_
  filter_upwards [eventually_inducesOrientationAt_iff (oX := oX) hb hsq hJ₀c, hJ₀, hli, hB] with
    z hor ⟨σ, hσ, e⟩ hz hBz
  have hσz : InducesOrientationAt oX (b z) (J₀ z) := hor.2 (by rw [hJ₀0]; exact hτo)
  rw [e] at hσz ⊢
  rw [(orientSign_spec (b z) hBz hz).2.2 σ hσ hσz]
  rfl

/-- **Continuity of the structure along continuous fields.** -/
theorem continuousAt_fieldsStructure {Z : Type*} [TopologicalSpace Z] {b : Z → X} {z₀ : Z}
    {T v f : ∀ z, TangentSpace (𝓡∂ 4) (b z)}
    (hT : ContinuousAt (fun z => (⟨b z, T z⟩ : TangentBundle (𝓡∂ 4) X)) z₀)
    (hv : ContinuousAt (fun z => (⟨b z, v z⟩ : TangentBundle (𝓡∂ 4) X)) z₀)
    (hf : ContinuousAt (fun z => (⟨b z, f z⟩ : TangentBundle (𝓡∂ 4) X)) z₀)
    (hli : ∀ᶠ z in 𝓝 z₀, LinearIndependent ℝ ![T z, v z]) :
    ContinuousAt (fun z => (⟨b z, fieldsStructure oX g (b z) (T z) (v z) (f z)⟩ :
      TangentBundle (𝓡∂ 4) X)) z₀ :=
  continuousAt_formStructure (B := fun z => g.inner (b z))
    (Eventually.of_forall fun z => isInnerForm_inner (b z))
    (fun _ _ hu hw => continuousAt_inner
      ((FiberBundle.continuousAt_totalSpace _ _).1 hT).1 hu hw) hT hv hf hli

/-- **Fields independent on a set give an almost complex family there.** -/
theorem isAlmostComplexFamilyOn_fieldsStructure {U : Set X}
    {T v : ℝ → ∀ x : X, TangentSpace (𝓡∂ 4) x}
    (hT : ContinuousOn (fun q : ℝ × X => (⟨q.2, T q.1 q.2⟩ : TangentBundle (𝓡∂ 4) X))
      (Icc 0 1 ×ˢ U))
    (hv : ContinuousOn (fun q : ℝ × X => (⟨q.2, v q.1 q.2⟩ : TangentBundle (𝓡∂ 4) X))
      (Icc 0 1 ×ˢ U))
    (hli : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, LinearIndependent ℝ ![T t x, v t x]) :
    IsAlmostComplexFamilyOn oX U fun t x => fieldsStructure oX g x (T t x) (v t x) := by
  refine ⟨?_, fun t ht x hx =>
    ⟨fieldsStructure_sq (hli t ht x hx), inducesOrientationAt_fieldsStructure (hli t ht x hx)⟩⟩
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  intro z
  have hπ : Continuous fun z : ↥(Icc (0 : ℝ) 1 ×ˢ (Bundle.TotalSpace.proj ⁻¹' U) :
      Set (ℝ × TangentBundle (𝓡∂ 4) X)) => (z.1.1, z.1.2.proj) :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      ((FiberBundle.continuous_proj E4 _).comp (continuous_snd.comp continuous_subtype_val))
  have h1 := (hT.comp_continuous hπ fun z => ⟨z.2.1, z.2.2⟩).continuousAt (x := z)
  have h2 := (hv.comp_continuous hπ fun z => ⟨z.2.1, z.2.2⟩).continuousAt (x := z)
  have h3 := (continuous_snd.comp continuous_subtype_val : Continuous fun z :
    ↥(Icc (0 : ℝ) 1 ×ˢ (Bundle.TotalSpace.proj ⁻¹' U) :
      Set (ℝ × TangentBundle (𝓡∂ 4) X)) => z.1.2).continuousAt (x := z)
  exact continuousAt_fieldsStructure (g := g) (oX := oX) h1 h2 h3
    (Eventually.of_forall fun z => hli _ z.2.1 _ z.2.2)

end FloerTheory.NegativeDefinite.SpinC

end
