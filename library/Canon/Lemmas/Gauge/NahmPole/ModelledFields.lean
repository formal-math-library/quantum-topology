/-
Fields with smooth coefficients that are close to given ones.
-/
import Canon.Lemmas.Gauge.NahmPole.BlendedFields
import Canon.Lemmas.Gauge.NahmPole.IteratedEdge.Criterion
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.GaugeChange

/-!
# Fields blended from smooth models

Near every boundary point let there be model fields whose multiples by `y` are smooth up to the
boundary, or on the blow-up along a link there.  Then every field can be changed to one whose
multiple by `y` is smooth everywhere, up to the boundary and the faces of the blow-up, keeping the
properties that blending with these models keeps.

## Main definitions

* `ComparisonTheorems.IteratedEdge.ChartSpaces.blowUp K`: the blow-ups of the charts that straighten `K`.
* `ComparisonTheorems.IteratedEdge.modelConnection`, `ComparisonTheorems.IteratedEdge.modelHiggs`: fields of the
  half-space read in a coframe and a gauge.

## Main result

* `ComparisonTheorems.IteratedEdge.exists_extendsNear`: the new fields.
-/

open Set Filter KapustinWitten
open scoped Manifold ContDiff Bundle Topology Matrix Matrix.Norms.Frobenius

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace ComparisonTheorems.IteratedEdge

variable {W : Type*} [TopologicalSpace W] {ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The connection `A₀` of the half-space moved by the gauge `u` with the inverse `v`. -/
def modelConnection (u v : Coord → 𝔸) (A₀ : Coord → Fin 4 → 𝔸) (z : Coord) (μ : Fin 4) : 𝔸 :=
  u z * A₀ z μ * v z + u z * fderiv ℝ v z (Pi.single μ 1)

/-- The one-form `Φ₀` of the half-space, read in the coframe `e` and moved by the gauge `u` with the
inverse `v`. -/
def modelHiggs (u v : Coord → 𝔸) (e : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (Φ₀ : Coord → Fin 4 → 𝔸) (z : Coord) (μ : Fin 4) : 𝔸 :=
  u z * (Fin.snoc (fun b => ∑ a, e (Fin.init z) a b • Φ₀ z a.castSucc) (Φ₀ z 3) : Fin 4 → 𝔸) μ * v z

/-- Moved fields extend where the given ones do. -/
theorem ScaledExtends.modelFields {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β : E → Coord} {S : Set E} (hβ : ContDiff ℝ ∞ β) (hβS : MapsTo β S (domain ψ))
    {u v : Coord → 𝔸} (hu : ContDiffOn ℝ ∞ u (domain ψ)) (hv : ContDiffOn ℝ ∞ v (domain ψ))
    {e : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (he : ∀ a b, ContDiffOn ℝ ∞ (fun x => e x a b) (Fin.init '' domain ψ))
    {A₀ Φ₀ : Coord → Fin 4 → 𝔸} (hA : ScaledExtends β S A₀) (hΦ : ScaledExtends β S Φ₀) :
    ScaledExtends β S (modelConnection u v A₀) ∧ ScaledExtends β S (modelHiggs u v e Φ₀) := by
  obtain ⟨a, ha, haA⟩ := hA
  obtain ⟨f, hf, hfΦ⟩ := hΦ
  have hcomp : ∀ {h : Coord → 𝔸}, ContDiffOn ℝ ∞ h (domain ψ) →
      ContDiffOn ℝ ∞ (fun q => h (β q)) S := fun hh => hh.comp hβ.contDiffOn hβS
  have h3 : ContDiffOn ℝ ∞ (fun q => β q 3) S :=
    ((contDiff_apply ℝ ℝ (3 : Fin 4)).comp hβ).contDiffOn
  refine ⟨⟨fun q μ => u (β q) * a q μ * v (β q) +
      β q 3 • (u (β q) * fderivWithin ℝ v (domain ψ) (β q) (Pi.single μ 1)),
    contDiffOn_pi.2 fun μ => (((hcomp hu).mul (contDiffOn_pi.1 ha μ)).mul (hcomp hv)).add
      (h3.smul ((hcomp hu).mul (hcomp ((hv.fderivWithin (uniqueDiffOn_domain ψ)
        (by simp)).clm_apply contDiffOn_const)))), fun q hq hy => funext fun μ => ?_⟩,
    ⟨fun q μ => u (β q) * (Fin.snoc (fun b => ∑ a, e (Fin.init (β q)) a b • f q a.castSucc)
        (f q 3) : Fin 4 → 𝔸) μ * v (β q),
      contDiffOn_pi.2 fun μ => ((hcomp hu).mul ?_).mul (hcomp hv),
      fun q hq hy => funext fun μ => ?_⟩⟩
  · beta_reduce
    rw [haA q hq hy, fderivWithin_of_mem_nhds (mem_of_superset
      ((isOpen_domain_inter_pos ψ).mem_nhds ⟨hβS hq, hy⟩) inter_subset_left)]
    simp only [modelConnection, Pi.smul_apply, smul_add, mul_smul_comm, smul_mul_assoc]
  · induction μ using Fin.lastCases with
    | last => simpa [Fin.snoc] using contDiffOn_pi.1 hf 3
    | cast b =>
      simp only [Fin.snoc_castSucc]
      exact ContDiffOn.sum fun a _ => (((he a b).comp (contDiff_pi.2 fun k : Fin 3 =>
        contDiff_apply ℝ ℝ k.castSucc).contDiffOn fun w hw => mem_image_of_mem _ hw).comp
          hβ.contDiffOn hβS).smul (contDiffOn_pi.1 hf _)
  · beta_reduce
    rw [hfΦ q hq hy]
    simp only [Pi.smul_apply, modelHiggs]
    rw [← smul_mul_assoc, ← mul_smul_comm]
    refine congrArg (u (β q) * · * v (β q)) ?_
    induction μ using Fin.lastCases with
    | last => simp [Fin.snoc]
    | cast b =>
      simp only [Fin.snoc_castSucc, Finset.smul_sum]
      exact Finset.sum_congr rfl fun a _ => smul_comm _ _ _

/-- Moved fields have values in the Lie algebra. -/
theorem modelFields_mem {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
    (hG : Gauge.IsCompactSimpleUnitaryGroup G) {u v : Coord → Matrix n n ℂ}
    (hv : ContDiffOn ℝ ∞ v (domain ψ))
    (huv : ∀ z ∈ domain ψ, u z ∈ G ∧ v z ∈ G ∧ u z * v z = 1 ∧ v z * u z = 1)
    (e : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) {A₀ Φ₀ : Coord → Fin 4 → Matrix n n ℂ}
    (hm : ∀ z : Coord, 0 < z 3 → ∀ μ, A₀ z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G) ∧
      Φ₀ z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) {z : Coord} (hz : z ∈ domain ψ)
    (hy : 0 < z 3) (μ : Fin 4) :
    modelConnection u v A₀ z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G) ∧
      modelHiggs u v e Φ₀ z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G) := by
  obtain ⟨huG, hvG, huv1, hvu1⟩ := huv z hz
  have hconj : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      u z * X * v z ∈ Submodule.span ℝ (Gauge.lieAlgebra G) := fun X hX =>
    Gauge.units_conj_mem_span_lieAlgebra ⟨u z, v z, huv1, hvu1⟩ huG hvG hX
  refine ⟨add_mem (hconj _ (hm z hy μ).1) (StatementNotions.mul_fderiv_mem_span_lieAlgebra hG
    (isOpen_domain_inter_pos ψ) (fun w hw => (huv w hw.1).2.1) ⟨hz, hy⟩ ((hv.contDiffAt
      (mem_of_superset ((isOpen_domain_inter_pos ψ).mem_nhds ⟨hz, hy⟩)
        inter_subset_left)).differentiableAt (by simp)) huG huv1 _), hconj _ ?_⟩
  induction μ using Fin.lastCases with
  | last => simpa [Fin.snoc] using (hm z hy 3).2
  | cast b =>
    simp only [Fin.snoc_castSucc]
    exact sum_mem fun a _ => Submodule.smul_mem _ _ (hm z hy _).2

/-- The connection `0` and the one-form `y⁻¹ ∑ tₐ dxᵃ` of the half-space extend. -/
theorem ScaledExtends.pole (t : Fin 3 → 𝔸) (S : Set Coord) :
    ScaledExtends id S (fun (_ : Coord) (_ : Fin 4) => (0 : 𝔸)) ∧
      ScaledExtends id S fun z μ => (z 3)⁻¹ • (Fin.snoc t 0 : Fin 4 → 𝔸) μ :=
  ⟨⟨_, contDiffOn_const, fun _ _ _ => (smul_zero _).symm⟩, ⟨_, contDiffOn_const, fun _ _ hy =>
    (smul_inv_smul₀ (ne_of_gt hy) (Fin.snoc t 0 : Fin 4 → 𝔸)).symm⟩⟩

/-- They have values in the Lie algebra. -/
theorem pole_mem {G : Submonoid 𝔸} {t : Fin 3 → 𝔸}
    (ht : ∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) (z : Coord) (μ : Fin 4) :
    (0 : 𝔸) ∈ Submodule.span ℝ (Gauge.lieAlgebra G) ∧
      (z 3)⁻¹ • (Fin.snoc t 0 : Fin 4 → 𝔸) μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G) := by
  refine ⟨zero_mem _, Submodule.smul_mem _ _ ?_⟩
  induction μ using Fin.lastCases with
  | last => exact (Fin.snoc_last (α := fun _ => 𝔸) (0 : 𝔸) t).symm ▸ zero_mem _
  | cast b => exact (Fin.snoc_castSucc (α := fun _ => 𝔸) (0 : 𝔸) t b).symm ▸ ht b

variable [ChartedSpace (EuclideanHalfSpace 4) W] {K : Set W}

/-- The charts in which `K` is the axis, with their blow-ups along it. -/
def ChartSpaces.blowUp (K : Set W) : ChartSpaces W (ℝ × ℝ × (Fin 3 → ℝ)) where
  charts := {φ | φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W ∧ IsStraightAlong φ K}
  toCoord := knotBlowDown
  space := knotBlowUp
  charts_subset _ h := h.1
  contDiff_toCoord := KnotElliptic.contDiff_knotBlowDown
  mapsTo _ _ h := h.2.2.2
  subset_closure _ := KnotElliptic.knotBlowUp_subset_closure
  exists_lift φ hφ ψ hψ q hq hs := by
    obtain ⟨τ, U, hU, hqU, hτ, h⟩ := exists_blowUpLift hφ.1 hψ.1 (fun z hz hzψ => by
      rw [← KnotElliptic.mem_iff_tail_eq_zero hψ.2 hzψ, KnotElliptic.mem_iff_tail_eq_zero hφ.2
        (param_mem_source hz), coords_param hz]) hq hs
    exact ⟨τ, U, hU, hqU, hτ.mono inter_subset_left, h⟩

/-- Off the link an extension to the blow-up is one to the domain of the chart. -/
theorem ScaledExtends.of_blowUp (hψ : ψ ∈ (ChartSpaces.blowUp K).charts) {p : W}
    (hp : p ∈ ψ.source) (hpK : p ∉ K) : ∃ U, IsOpen U ∧ p ∈ U ∧ ∀ f : Coord → Fin 4 → 𝔸,
      ScaledExtends knotBlowDown (knotBlowUp ψ) f →
        ScaledExtends id ((ChartSpaces.plain W).over ψ U) f := by
  obtain ⟨τ, V, hV, hpV, hτ, h⟩ := exists_lift_of_tail_ne_zero hψ.1 hψ.1 contDiff_id
    (mapsTo_id (domain ψ)) (coords_mem_domain hp) (by rwa [id, param_coords hp]) (by
      rw [id, param_coords hp]
      exact fun h => hpK ((KnotElliptic.mem_iff_tail_eq_zero hψ.2 hp).2 h))
  have hVU : ∀ z ∈ (ChartSpaces.plain W).over ψ (ψ.source ∩ coords ψ ⁻¹' V), z ∈ V ∩ domain ψ :=
    fun z hz => ⟨by simpa only [mem_preimage, ChartSpaces.plain, id, coords_param hz.1] using
      hz.2.2, hz.1⟩
  refine ⟨ψ.source ∩ coords ψ ⁻¹' V, ?_, ⟨hp, hpV⟩, fun f ⟨f₁, hf₁, hf⟩ => ⟨f₁ ∘ τ,
    hf₁.comp (hτ.mono fun z hz => (hVU z hz).1) fun z hz => (h z (hVU z hz)).2.1,
      fun z hz hy => ?_⟩⟩
  · exact (contMDiffOn_coords hψ.1).continuousOn.isOpen_inter_preimage ψ.open_source hV
  · obtain ⟨h1, h2, h3⟩ := h z (hVU z hz)
    rw [id, coords_param hz.1] at h3
    rw [Function.comp_apply, hf _ h2 (by rwa [h3]), h3, id]

variable [IsManifold (𝓡∂ 4) ∞ W] {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
  {F : Fields P}

/-- **Fields with smooth coefficients.**  Near every boundary point let there be a model whose
multiple by `y` is smooth, up to the boundary at a point off the closed set `K` and to the faces of
the blow-up in a chart in which `K` is the axis.  Then fields `F` can be changed to ones whose
multiples by `y` extend smoothly to the boundary off `K` and to all these blow-ups, keeping the
properties that blending with the models keeps. -/
theorem exists_extendsNear [CompactSpace W] [T2Space W] [CompleteSpace 𝔸]
    (hspan : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G), X ∈ Gauge.lieAlgebra G)
    (hK : IsClosed K) {Inv : Fields P → Prop} (hF : Inv F)
    (h : ∀ x ∈ (𝓡∂ 4).boundary W, ∃ (ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (j : P.ι)
      (A₁ Φ₁ : Coord → Fin 4 → 𝔸), (x ∈ ψ.source ∧ ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W ∧
        ψ.source ⊆ P.baseSet j) ∧
      (∀ z ∈ domain ψ, 0 < z 3 → ∀ μ, A₁ z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G) ∧
        Φ₁ z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) ∧
      (ScaledExtends id (domain ψ ∩ {z | 0 < z 3}) A₁ ∧
        ScaledExtends id (domain ψ ∩ {z | 0 < z 3}) Φ₁) ∧
      (x ∉ K ∧ ScaledExtends id (domain ψ) A₁ ∧ ScaledExtends id (domain ψ) Φ₁ ∨
        IsStraightAlong ψ K ∧ ScaledExtends knotBlowDown (knotBlowUp ψ) A₁ ∧
          ScaledExtends knotBlowDown (knotBlowUp ψ) Φ₁) ∧
      ∀ (F F' : Fields P) (χ : W → ℝ), Continuous χ → tsupport χ ⊆ ψ.source →
        IsBlend F F' ψ j A₁ Φ₁ χ → Inv F → Inv F') :
    ∃ F₁ : Fields P, Inv F₁ ∧ ∀ p ∈ (𝓡∂ 4).boundary W,
      (p ∉ K → ExtendsNear (.plain W) F₁ p) ∧ ExtendsNear (.blowUp K) F₁ p := by
  have hclosed : IsClosed ((𝓡∂ 4).boundary W) := by
    rw [← ModelWithCorners.compl_interior]
    exact (ModelWithCorners.isOpen_interior (n := ∞) (by simp)).isClosed_compl
  suffices h : ∃ F₁, Inv F₁ ∧ ∀ p ∈ (𝓡∂ 4).boundary W,
      (p ∉ K → ExtendsNear (.plain W) F₁ p) ∧ (p ∈ K → ExtendsNear (.blowUp K) F₁ p) by
    obtain ⟨F₁, h₁, h₂⟩ := h
    exact ⟨F₁, h₁, fun p hp => ⟨(h₂ p hp).1, (em (p ∈ K)).elim (h₂ p hp).2 fun hpK =>
      ((h₂ p hp).1 hpK).of_plain⟩⟩
  refine exists_forall_of_steps hclosed.isCompact (fun x hx => ?_) hF
  obtain ⟨ψ, j, A₁, Φ₁, ⟨hxψ, hψ, hj⟩, hval, hpos, hsm, hInv⟩ := h x hx
  have hinv : ∀ {f : Coord → Fin 4 → 𝔸}, ScaledExtends id (domain ψ ∩ {z | 0 < z 3}) f →
      ContDiffOn ℝ ∞ f (domain ψ ∩ {z | 0 < z 3}) := fun ⟨f₁, hf₁, hf⟩ =>
    (((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn.inv fun z hz => ne_of_gt hz.2).smul hf₁).congr
      fun z hz => (inv_smul_smul₀ (ne_of_gt hz.2) _).symm.trans
        (congrArg ((z 3)⁻¹ • ·) (hf z hz hz.2).symm)
  -- where the model is smooth
  obtain ⟨U₀, hU₀, hxU₀, hU₀ψ, hoff, hon⟩ : ∃ U₀, IsOpen U₀ ∧ x ∈ U₀ ∧ U₀ ⊆ ψ.source ∧
      (∀ p ∈ U₀, p ∉ K → ∃ U, IsOpen U ∧ p ∈ U ∧
        ScaledExtends id ((ChartSpaces.plain W).over ψ U) A₁ ∧
        ScaledExtends id ((ChartSpaces.plain W).over ψ U) Φ₁) ∧
      ∀ p ∈ U₀, p ∈ K → ψ ∈ (ChartSpaces.blowUp K).charts ∧ ∃ U, IsOpen U ∧ p ∈ U ∧
        ScaledExtends knotBlowDown ((ChartSpaces.blowUp K).over ψ U) A₁ ∧
        ScaledExtends knotBlowDown ((ChartSpaces.blowUp K).over ψ U) Φ₁ := by
    rcases hsm with ⟨hxK, hA, hΦ⟩ | ⟨hstr, hA, hΦ⟩
    · exact ⟨ψ.source ∩ Kᶜ, ψ.open_source.inter hK.isOpen_compl, ⟨hxψ, hxK⟩, inter_subset_left,
        fun p _ _ => ⟨univ, isOpen_univ, mem_univ p, hA.mono inter_subset_left,
          hΦ.mono inter_subset_left⟩, fun p hp hpK => absurd hpK hp.2⟩
    · refine ⟨ψ.source, ψ.open_source, hxψ, subset_rfl, fun p hp hpK => ?_, fun p _ _ =>
        ⟨⟨hψ, hstr⟩, univ, isOpen_univ, mem_univ p, hA.mono inter_subset_left,
          hΦ.mono inter_subset_left⟩⟩
      obtain ⟨U, hU, hpU, h⟩ := ScaledExtends.of_blowUp (𝔸 := 𝔸) ⟨hψ, hstr⟩ hp hpK
      exact ⟨U, hU, hpU, h _ hA, h _ hΦ⟩
  obtain ⟨χ, hχ, hχs, V, hV, hxV, hχ1⟩ := exists_cutoff hU₀ hxU₀
  have hχψ := hχs.trans hU₀ψ
  refine ⟨V, hV.mem_nhds hxV, fun F' hF' => ?_⟩
  obtain ⟨F'', hb⟩ := exists_isBlend hspan F' hψ hj (hinv hpos.1) (hinv hpos.2) hval hχ hχψ
  have key : ∀ p, ((p ∉ K → ExtendsNear (.plain W) F' p) ∧
      (p ∈ K → ExtendsNear (.blowUp K) F' p) ∨ ∀ᶠ y in 𝓝 p, χ y = 1) →
      (p ∉ K → ExtendsNear (.plain W) F'' p) ∧ (p ∈ K → ExtendsNear (.blowUp K) F'' p) :=
    fun p hp => ⟨fun hpK => hb.extendsNear hj hχ hχψ (fun hps => ⟨hψ, hoff p (hχs hps) hpK⟩)
      (hp.imp_left fun h => h.1 hpK), fun hpK => hb.extendsNear hj hχ hχψ
        (fun hps => hon p (hχs hps) hpK) (hp.imp_left fun h => h.2 hpK)⟩
  exact ⟨F'', hInv F' F'' χ hχ.continuous hχψ hb hF', fun p _ hp => key p (.inl hp),
    fun p hp => key p (.inr (eventually_of_mem (hV.mem_nhds hp.2) hχ1))⟩

end ComparisonTheorems.IteratedEdge

end
