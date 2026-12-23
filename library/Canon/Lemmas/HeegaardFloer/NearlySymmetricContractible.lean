/-
The space of nearly symmetric almost complex structures is contractible.
-/
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.Lemmas.FloerAnalysis.HS.CompositionLimit
import Canon.Lemmas.FloerAnalysis.Stab.ScaledPath
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Complete
import Mathlib.Topology.Homotopy.Contractible

/-!
# Nearly symmetric structures form a contractible space

Scaling the deviation of a structure from `Sym^d(j)` by `t ∈ [0, 1]` keeps it nearly symmetric for
the same data.  It depends continuously, in the `C^∞` topology, on `t` and on the structure, as
its coefficients in a chart are a smooth function of `t` and of those of the structure.  So the
space of nearly symmetric structures is contracted to `Sym^d(j)`.

## Main results

* `HeegaardFloer.NearlySymmetricContractible.contractibleSpace`: the space is contractible.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric FloerAnalysis FloerAnalysis.Scaling HeegaardFloer.PathCoefficients

noncomputable section

namespace HeegaardFloer.NearlySymmetricContractible

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

/-- The model space of the symmetric product. -/
abbrev Coord (d : ℕ) : Type := Fin d → ℂ

/-- The nearly symmetric structures for the data `(V, g)`. -/
abbrev structures (V : Set (SymmetricProductSpace S d))
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p) :
    Set (EndomorphismField 𝓘(ℝ, Coord d) (SymmetricProductSpace S d)) :=
  {F | IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => F}

/-- The parameters and endomorphisms at which scaling is smooth. -/
def scalingDomain (d : ℕ) : Set (ℝ × ((Coord d) →L[ℝ] (Coord d))) :=
  {w | IsUnit (w.2 + mulI (Coord d))} ∩
    (fun w => 1 + w.1 • deviation w.2) ⁻¹' {A | IsUnit A}

theorem isOpen_scalingDomain : IsOpen (scalingDomain d) := by
  have ho : IsOpen {A : (Coord d) →L[ℝ] (Coord d) | IsUnit A} := Units.isOpen
  have h1 : IsOpen {w : ℝ × ((Coord d) →L[ℝ] (Coord d)) | IsUnit (w.2 + mulI (Coord d))} :=
    ho.preimage (continuous_snd.add continuous_const)
  refine ContinuousOn.isOpen_inter_preimage ?_ h1 ho
  intro w hw
  refine (continuousWithinAt_const.add (continuous_fst.continuousWithinAt.smul ?_))
  exact ((contDiffAt_deviation hw (n := 0)).continuousAt.comp
    continuous_snd.continuousAt).continuousWithinAt

/-- The structure scaled towards the complex structure by `t`. -/
def scale (t : ℝ) (F : EndomorphismField 𝓘(ℝ, Coord d) (SymmetricProductSpace S d)) :
    EndomorphismField 𝓘(ℝ, Coord d) (SymmetricProductSpace S d) :=
  scaledPath (fun _ _ => t) (fun _ => F) 0

/-- The constant path at a structure. -/
def constPath (F : EndomorphismField 𝓘(ℝ, Coord d) (SymmetricProductSpace S d)) :
    EndomorphismPath 𝓘(ℝ, Coord d) (SymmetricProductSpace S d) :=
  fun _ => F

theorem continuous_constPath :
    Continuous (constPath : EndomorphismField 𝓘(ℝ, Coord d) (SymmetricProductSpace S d) → _) :=
  continuous_induced_dom

theorem scaledPath_const (t : ℝ) (F : EndomorphismField 𝓘(ℝ, Coord d) (SymmetricProductSpace S d)) :
    scaledPath (fun _ _ => t) (fun _ => F) = fun _ => scale t F :=
  rfl

/-- When the derivatives of endomorphisms converge at a point and parameters converge, those of
the scaled endomorphisms converge there. -/
theorem tendsto_iteratedFDerivWithin_scaleToI {ι : Type*} {l : Filter ι} {s : Set (ℝ × (Coord d))}
    (hs : UniqueDiffOn ℝ s) {t : ι → ℝ} {t₀ : ℝ} (ht : Tendsto t l (𝓝 t₀))
    {C : ι → ℝ × (Coord d) → (Coord d) →L[ℝ] (Coord d)} {C₀ : ℝ × (Coord d) → (Coord d) →L[ℝ]
        (Coord d)} (hC : ∀ i, ContDiffOn ℝ ∞ (C i) s)
    (hC₀ : ContDiffOn ℝ ∞ C₀ s) (hm : ∀ i, ∀ x ∈ s, (t i, C i x) ∈ scalingDomain d)
    (hm₀ : ∀ x ∈ s, (t₀, C₀ x) ∈ scalingDomain d) {q : ℝ × (Coord d)} (hq : q ∈ s)
    (hl : ∀ j, Tendsto (fun p : ι × (ℝ × (Coord d)) => iteratedFDerivWithin ℝ j (C p.1) s p.2)
      (l ×ˢ 𝓝[s] q) (𝓝 (iteratedFDerivWithin ℝ j C₀ s q))) (k : ℕ) :
    Tendsto (fun p : ι × (ℝ × (Coord d)) =>
        iteratedFDerivWithin ℝ k (fun x => scaleToI (t p.1) (C p.1 x)) s p.2)
      (l ×ˢ 𝓝[s] q) (𝓝 (iteratedFDerivWithin ℝ k (fun x => scaleToI t₀ (C₀ x)) s q)) := by
  have hgs : ContDiffOn ℝ ∞ (fun w : ℝ × ((Coord d) →L[ℝ] (Coord d)) => scaleToI w.1 w.2)
      (scalingDomain d) :=
    fun w hw => (contDiffAt_scaleToI hw.1 hw.2).contDiffWithinAt
  have htl : ∀ j, Tendsto (fun p : ι × (ℝ × (Coord d)) =>
      iteratedFDerivWithin ℝ j (fun _ : ℝ × (Coord d) => t p.1) s p.2) (l ×ˢ 𝓝[s] q)
      (𝓝 (iteratedFDerivWithin ℝ j (fun _ : ℝ × (Coord d) => t₀) s q)) := by
    rintro (_ | j)
    · simp only [iteratedFDerivWithin_zero_eq_comp, Function.comp_apply]
      exact ((continuousMultilinearCurryFin0 ℝ (ℝ × (Coord d)) ℝ).symm.continuous.tendsto t₀).comp
        (ht.comp tendsto_fst)
    · simp only [iteratedFDerivWithin_succ_const, Pi.zero_apply]
      exact tendsto_const_nhds
  exact tendsto_iteratedFDerivWithin_comp hs isOpen_scalingDomain.uniqueDiffOn
    (f := fun i x => (t i, C i x)) (g := fun _ w => scaleToI w.1 w.2)
    (f₀ := fun x => (t₀, C₀ x)) (g₀ := fun w => scaleToI w.1 w.2)
    (fun i => contDiffOn_const.prodMk (hC i)) (contDiffOn_const.prodMk hC₀) (fun _ => hgs) hgs
    hm hm₀ hq
    (fun j => tendsto_iteratedFDerivWithin_prodMk hs (fun _ => contDiffOn_const) contDiffOn_const
      hC hC₀ hq (htl j) (hl j))
    (fun j => tendsto_iteratedFDerivWithin_self isOpen_scalingDomain.uniqueDiffOn hgs
      (hm₀ q hq) j) k

variable (hV : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Function.Injective p} ⊆ V)
  (hg : ∀ (p : S) (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)

include hV hg

theorem isUnit_scaling {F : EndomorphismField 𝓘(ℝ, Coord d) (SymmetricProductSpace S d)}
    (hF : F ∈ structures V g) (x : SymmetricProductSpace S d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsUnit (modelMap (F x) + mulI (Coord d)) ∧ IsUnit (1 + t • deviation (modelMap (F x))) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  by_cases hx : x ∈ V
  · rw [show modelMap (F x) = mulI (Coord d) from ContinuousLinearMap.ext (hF.2.1 0 h0 x hx),
      deviation_mulI, smul_zero, add_zero]
    refine ⟨isUnit_of_injective ((injective_iff_map_eq_zero _).2 fun v hv => ?_), isUnit_one⟩
    have h2 : (2 * Complex.I) • v = 0 := by rw [mul_smul, two_smul]; exact hv
    exact (smul_eq_zero.1 h2).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  · obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    obtain ⟨B, h1, h2, h3, h4, -⟩ := exists_form hV hg hF h0 hx
    exact ⟨isUnit_add_mulI_of_pos B h3 h4.2,
      isUnit_one_add_smul_deviation B h1 h2 h3 h4.1 h4.2 ht⟩

theorem scale_mem {F : EndomorphismField 𝓘(ℝ, Coord d) (SymmetricProductSpace S d)}
    (hF : F ∈ structures V g) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : scale t F ∈ structures V g := by
  show IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => scale t F
  rw [← scaledPath_const]
  exact isNearlySymmetricPathFor_scaledPath hV hg hF contMDiffOn_const fun _ _ _ => ht

/-- The coefficients of a scaled structure are the scaled coefficients. -/
theorem coefficients_scale {F : EndomorphismField 𝓘(ℝ, Coord d) (SymmetricProductSpace S d)}
    (hF : F ∈ structures V g) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (x₀ : SymmetricProductSpace S d) {q : ℝ × (Coord d)} (hq : q.2 ∈
        (extChartAt 𝓘(ℝ, Coord d) x₀).target) :
    (t, coefficients (fun _ => F) x₀ q) ∈ scalingDomain d ∧
      coefficients (fun _ => scale t F) x₀ q = scaleToI t (coefficients (fun _ => F) x₀ q) := by
  obtain ⟨s, y⟩ := q
  obtain ⟨h1, h2⟩ := isUnit_scaling hV hg hF ((extChartAt 𝓘(ℝ, Coord d) x₀).symm y) ht
  obtain ⟨h3, h4, h5⟩ := coefficients_scaledPath (ρ := fun _ _ => t) (J := fun _ => F) x₀
    (s := s) hq h1 h2
  exact ⟨⟨h3, h4⟩, h5⟩

/-- Scaling is continuous in the parameter and the structure together. -/
theorem continuous_scale :
    Continuous fun p : ↥(Icc (0 : ℝ) 1) × ↥(structures V g) => scale p.1.1 p.2.1 := by
  suffices h : Continuous fun p : ↥(Icc (0 : ℝ) 1) × ↥(structures V g) =>
      constPath (scale p.1.1 p.2.1) from continuous_induced_rng.2 h
  refine continuous_iff_continuousAt.2 fun a₀ => ?_
  refine PathSpace.tendsto_nhds_iff.2 fun x₀ k K hK hKs => ?_
  set s : Set (ℝ × (Coord d)) := Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Coord d) x₀).target with hsdef
  have hs : UniqueDiffOn ℝ s :=
    (uniqueDiffOn_Icc zero_lt_one).prod (isOpen_extChartAt_target x₀).uniqueDiffOn
  have hk : ∀ j : ℕ, ((j : ℕ∞) : ℕ∞ω) ≤ (∞ : ℕ∞ω) := fun j => by exact_mod_cast le_top
  let c : EndomorphismField 𝓘(ℝ, Coord d) (SymmetricProductSpace S d) → ℝ × (Coord d) →
      (Coord d) →L[ℝ] (Coord d) :=
    fun F => coefficients (fun _ => F) x₀
  have hc : ∀ F ∈ structures V g, ContDiffOn ℝ ∞ (c F) s := fun F hF =>
    contDiffOn_coefficients hF.1.2 x₀
  have hval : ∀ p : ↥(Icc (0 : ℝ) 1) × ↥(structures V g),
      EqOn (c (scale p.1.1 p.2.1)) (fun x => scaleToI p.1.1 (c p.2.1 x)) s := fun p x hx =>
    (coefficients_scale hV hg p.2.2 p.1.2 x₀ hx.2).2
  refine tendstoUniformlyOn_of_tendsto_prod_nhdsWithin hK hKs
    ((hc _ (scale_mem hV hg a₀.2.2 a₀.1.2)).continuousOn_iteratedFDerivWithin (hk k) hs)
    fun q hq => ?_
  have hqs : q ∈ s := hKs hq
  have hfl : ∀ j, Tendsto (fun p : (↥(Icc (0 : ℝ) 1) × ↥(structures V g)) × (ℝ × (Coord d)) =>
      iteratedFDerivWithin ℝ j (c p.1.2.1) s p.2) (𝓝 a₀ ×ˢ 𝓝[s] q)
      (𝓝 (iteratedFDerivWithin ℝ j (c a₀.2.1) s q)) := by
    intro j
    obtain ⟨ε, hε, hεT⟩ := nhds_basis_closedBall.mem_iff.1
      ((isOpen_extChartAt_target x₀).mem_nhds hqs.2)
    have hK' : IsCompact (Icc (0 : ℝ) 1 ×ˢ closedBall q.2 ε) :=
      isCompact_Icc.prod (isCompact_closedBall _ _)
    have hK's : Icc (0 : ℝ) 1 ×ˢ closedBall q.2 ε ⊆ s := prod_mono_right hεT
    have hmem : Icc (0 : ℝ) 1 ×ˢ closedBall q.2 ε ∈ 𝓝[s] q := by
      refine mem_of_superset (inter_mem_nhdsWithin s
        ((continuous_snd.tendsto q).eventually (closedBall_mem_nhds q.2 hε))) ?_
      exact fun r hr => ⟨hr.1.1, hr.2⟩
    have hcont : Tendsto (fun p : ↥(Icc (0 : ℝ) 1) × ↥(structures V g) => constPath p.2.1) (𝓝 a₀)
        (𝓝 (constPath a₀.2.1)) :=
      ((continuous_constPath.comp continuous_subtype_val).comp continuous_snd).tendsto a₀
    exact tendsto_prod_nhdsWithin_of_tendstoUniformlyOn hmem
      ((hc _ a₀.2.2).continuousOn_iteratedFDerivWithin (hk j) hs q hqs)
      (PathSpace.tendsto_nhds_iff.1 hcont x₀ j _ hK' hK's)
  have h := tendsto_iteratedFDerivWithin_scaleToI hs
    (t := fun p : ↥(Icc (0 : ℝ) 1) × ↥(structures V g) => (p.1 : ℝ))
    ((continuous_subtype_val.comp continuous_fst).tendsto a₀) (fun p => hc _ p.2.2)
    (hc _ a₀.2.2) (fun p x hx => (coefficients_scale hV hg p.2.2 p.1.2 x₀ hx.2).1)
    (fun x hx => (coefficients_scale hV hg a₀.2.2 a₀.1.2 x₀ hx.2).1) hqs hfl k
  simp only [Function.comp_apply] at h
  rw [← iteratedFDerivWithin_congr (hval a₀) hqs k] at h
  refine h.congr' ?_
  filter_upwards [tendsto_snd.eventually eventually_mem_nhdsWithin] with p hp
  exact (iteratedFDerivWithin_congr (hval p.1) hp k).symm

/-- The space of nearly symmetric structures is contractible, when it is not empty. -/
theorem contractibleSpace (h : (structures V g).Nonempty) :
    ContractibleSpace ↥(structures V g) := by
  have : Nonempty ↥(structures V g) := h.to_subtype
  obtain ⟨F₀, hF₀⟩ := h
  let i₀ : ↥(structures V g) := ⟨scale 0 F₀, scale_mem hV hg hF₀ (left_mem_Icc.2 zero_le_one)⟩
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨i₀, ⟨⟨⟨fun p => ⟨scale (unitInterval.symm p.1).1 p.2.1,
      scale_mem hV hg p.2.2 (unitInterval.symm p.1).2⟩, ?_⟩, fun F => ?_, fun F => ?_⟩⟩⟩
  · exact ((continuous_scale hV hg).comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)).subtype_mk _
  · refine Subtype.ext (funext fun x => ?_)
    show scaleToI (unitInterval.symm 0).1 (modelMap (F.1 x)) = F.1 x
    rw [unitInterval.symm_zero]
    refine scaleToI_one ?_ (isUnit_scaling hV hg F.2 x (left_mem_Icc.2 zero_le_one)).1
    exact ContinuousLinearMap.ext fun v => F.2.1.1 0 (left_mem_Icc.2 zero_le_one) x v
  · refine Subtype.ext (funext fun x => ?_)
    show scaleToI (unitInterval.symm 1).1 (modelMap (F.1 x)) =
      scaleToI (0 : ℝ) (modelMap (F₀ x))
    rw [unitInterval.symm_one]
    exact (scaleToI_zero _).trans (scaleToI_zero _).symm

end HeegaardFloer.NearlySymmetricContractible
