/-
The pairing of regular differentials with functions with simple poles.
-/
import Canon.Geometry.Manifold.RiemannSurface.RegularForms
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PolarDimension

/-!
# Residues of regular differentials

The residues of a differential with simple poles add up to zero over every closed and open part of
a compact Riemann surface.  So the residues of a function with simple poles on a glued surface are
orthogonal to the values of the regular differentials at the poles.

## Main definitions

* `RiemannSurface.nodeResidues`: the residues of a regular differential at the nodes.
* `RiemannSurface.regularValues`: its values at given points.

## Main results

* `RiemannSurface.sum_residue_eq_zero`: the residue theorem.
* `RiemannSurface.sum_residueMap_mul_regularValues_eq_zero`: the pairing.
-/

open Filter Set Topology Metric StableMappingClass.Moduli
open scoped Manifold ContDiff Real

noncomputable section

namespace RiemannSurface

/-- A small circle integral round a simple pole is `2πi` times the residue. -/
theorem eventually_circleIntegral_eq {f : ℂ → ℂ} {c r : ℂ}
    (hf : ∀ᶠ z in 𝓝[≠] c, DifferentiableAt ℂ f z)
    (hr : Tendsto (fun z => (z - c) * f z) (𝓝[≠] c) (𝓝 r)) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (∮ z in C(c, ρ), f z) = 2 * π * Complex.I * r := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 hf)
  filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)]
    with ρ hρ hρδ
  have hd : ∀ z ∈ closedBall c ρ \ {c}, DifferentiableAt ℂ (fun z => (z - c) * f z) z :=
    fun z hz => (differentiableAt_id.sub_const c).mul
      (hball z (closedBall_subset_ball hρδ hz.1) hz.2)
  have h := Complex.circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable_of_tendsto
    hρ countable_empty (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => hd z ⟨ball_subset_closedBall hz.1.1, hz.1.2⟩) hr
  rw [smul_eq_mul] at h
  rw [← h]
  refine circleIntegral.integral_congr (le_of_lt hρ) fun z hz => ?_
  simp only [smul_eq_mul]
  rw [inv_mul_cancel_left₀ (sub_ne_zero.2 (ne_of_mem_sphere hz (ne_of_gt hρ)))]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- **The residue theorem for simple poles.**  The residues in a closed and open part of a compact
surface add up to zero. -/
theorem sum_residue_eq_zero [RiemannSurface X] [CompactSpace X] {σ : Type*} [Fintype σ] {b : σ → X}
    (hb : Function.Injective b) {S : Set X} (hS : IsClopen S) [DecidablePred fun s => b s ∈ S]
    {θ : atlas ℂ X → ℂ → ℂ}
    (hθ : ∀ e : atlas ℂ X, ∀ z ∈ e.1.target, e.1.symm z ∉ range b → DifferentiableAt ℂ (θ e) z)
    (hθt : ∀ e e' : atlas ℂ X, ∀ z ∈ (e'.1.symm.trans e.1).source, e'.1.symm z ∉ range b →
      θ e' z = θ e ((e'.1.symm.trans e.1) z) * deriv (e'.1.symm.trans e.1) z)
    {r : σ → ℂ} (hr : ∀ s, HasSimpleResidue θ (b s) (r s)) : ∑ s with b s ∈ S, r s = 0 := by
  classical
  -- the form cut off outside the part
  set η : atlas ℂ X → ℂ → ℂ := fun e => (e.1.symm ⁻¹' S).indicator (θ e)
  have hloc : ∀ e : atlas ℂ X, ∀ z ∈ e.1.target,
      (e.1.symm z ∈ S → η e =ᶠ[𝓝 z] θ e) ∧ (e.1.symm z ∉ S → η e =ᶠ[𝓝 z] fun _ => (0 : ℂ)) :=
    fun e z hz => ⟨fun h => by
      filter_upwards [(e.1.continuousAt_symm hz).preimage_mem_nhds (hS.isOpen.mem_nhds h)] with w hw
      exact indicator_of_mem (show w ∈ e.1.symm ⁻¹' S from hw) (θ e), fun h => by
      filter_upwards [(e.1.continuousAt_symm hz).preimage_mem_nhds
        (hS.isClosed.isOpen_compl.mem_nhds h)] with w hw
      exact indicator_of_notMem (show w ∉ e.1.symm ⁻¹' S from hw) (θ e)⟩
  have hd : ∀ e : atlas ℂ X, ∀ z ∈ e.1.target, e.1.symm z ∉ range b →
      DifferentiableAt ℂ (η e) z := fun e z hz hzb => by
    by_cases h : e.1.symm z ∈ S
    · exact (hθ e z hz hzb).congr_of_eventuallyEq ((hloc e z hz).1 h)
    · exact (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq ((hloc e z hz).2 h)
  have hfin : (range b).Finite := finite_range b
  have hnear : ∀ e : atlas ℂ X, ∀ z ∈ e.1.target, ∀ᶠ w in 𝓝[≠] z, DifferentiableAt ℂ (η e) w := by
    intro e z hz
    have h1 : (range b \ {e.1.symm z})ᶜ ∈ 𝓝 (e.1.symm z) :=
      (hfin.sdiff).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((e.1.continuousAt_symm hz).preimage_mem_nhds h1),
      mem_nhdsWithin_of_mem_nhds (e.1.open_target.mem_nhds hz), self_mem_nhdsWithin]
      with w hw hwt hne
    exact hd e w hwt fun hwb => hw ⟨hwb, fun he => hne (e.1.symm.injOn hwt hz he)⟩
  have hmain := sum_circleIntegral_eq_zero (Finset.univ.image b) (θ := η)
    (fun e z hz hzb => by
      rw [Complex.analyticAt_iff_eventually_differentiableAt]
      have h2 : (range b)ᶜ ∈ 𝓝 (e.1.symm z) :=
        hfin.isClosed.isOpen_compl.mem_nhds (by simpa using hzb)
      filter_upwards [(e.1.continuousAt_symm hz).preimage_mem_nhds h2, e.1.open_target.mem_nhds hz]
        with w hw hwt
      exact hd e w hwt hw)
    fun e e' z hz hzb => by
      have h1 := symm_transition e e' hz
      by_cases h : e'.1.symm z ∈ S
      · simp only [η]
        rw [indicator_of_mem (show z ∈ e'.1.symm ⁻¹' S from h), indicator_of_mem
          (show (e'.1.symm.trans e.1) z ∈ e.1.symm ⁻¹' S by rwa [mem_preimage, h1])]
        exact hθt e e' z hz (by simpa using hzb)
      · simp only [η]
        rw [indicator_of_notMem (show z ∉ e'.1.symm ⁻¹' S from h), indicator_of_notMem
          (show (e'.1.symm.trans e.1) z ∉ e.1.symm ⁻¹' S by rwa [mem_preimage, h1]), zero_mul]
  have hterm : ∀ s, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (∮ z in C(chartAt ℂ (b s) (b s), ρ),
      η ⟨chartAt ℂ (b s), chart_mem_atlas ℂ (b s)⟩ z) =
        2 * π * Complex.I * if b s ∈ S then r s else 0 := fun s => by
    have ht : chartAt ℂ (b s) (b s) ∈ (chartAt ℂ (b s)).target := mem_chart_target ℂ (b s)
    have hs : (chartAt ℂ (b s)).symm (chartAt ℂ (b s) (b s)) = b s :=
      (chartAt ℂ (b s)).left_inv (mem_chart_source ℂ (b s))
    refine eventually_circleIntegral_eq (hnear ⟨_, chart_mem_atlas ℂ (b s)⟩ _ ht) ?_
    split_ifs with h
    · refine (hr s).congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((hloc ⟨_, chart_mem_atlas ℂ (b s)⟩ _ ht).1 (by simpa only [hs] using h))] with z hz
      rw [hz]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((hloc ⟨_, chart_mem_atlas ℂ (b s)⟩ _ ht).2 (by simpa only [hs] using h))] with z hz
      rw [hz, mul_zero]
  obtain ⟨ρ, h1, h2⟩ := (hmain.and (eventually_all.2 hterm)).exists
  rw [Finset.sum_image fun i _ j _ h => hb h, Finset.sum_congr rfl fun s _ => h2 s,
    ← Finset.mul_sum, mul_eq_zero] at h1
  rw [Finset.sum_filter]
  exact h1.resolve_left (by simp [Real.pi_ne_zero, Complex.I_ne_zero])

/-! ### Residues and values of regular differentials -/

variable {ι κ : Type*} {node : κ → X × X} {p : ι → X}

/-- A residue is unique. -/
theorem HasSimpleResidue.unique {θ : atlas ℂ X → ℂ → ℂ} {x : X} {r s : ℂ}
    (hr : HasSimpleResidue θ x r) (hs : HasSimpleResidue θ x s) : r = s :=
  tendsto_nhds_unique hr hs

variable [RiemannSurface X]

/-- The residues of a regular differential at the first points over the nodes. -/
def nodeResidues (node : κ → X × X) : regularOneForms node →ₗ[ℂ] κ → ℂ where
  toFun θ k := (θ.2.2 k).choose
  map_add' θ η := funext fun k => ((θ + η).2.2 k).choose_spec.1.unique
    ((((θ.2.2 k).choose_spec.1).add ((η.2.2 k).choose_spec.1)).congr fun z => by simp [mul_add])
  map_smul' c θ := funext fun k => ((c • θ).2.2 k).choose_spec.1.unique
    ((((θ.2.2 k).choose_spec.1).const_mul c).congr fun z => by simp [mul_left_comm])

/-- A regular differential has opposite residues at the two points over a node. -/
theorem hasSimpleResidue_nodeResidues (θ : regularOneForms node) (k : κ) :
    HasSimpleResidue (θ : atlas ℂ X → ℂ → ℂ) (node k).1 (nodeResidues node θ k) ∧
      HasSimpleResidue (θ : atlas ℂ X → ℂ → ℂ) (node k).2 (-nodeResidues node θ k) :=
  (θ.2.2 k).choose_spec

/-- The values of the regular differentials at points, in the charts there. -/
def regularValues (node : κ → X × X) (p : ι → X) : regularOneForms node →ₗ[ℂ] ι → ℂ where
  toFun θ j := (θ : atlas ℂ X → ℂ → ℂ) ⟨chartAt ℂ (p j), chart_mem_atlas ℂ (p j)⟩
    (chartAt ℂ (p j) (p j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A regular differential is holomorphic off the points over the nodes. -/
theorem differentiableAt_of_mem_regularOneForms [Finite κ] {θ : atlas ℂ X → ℂ → ℂ}
    (hθ : θ ∈ regularOneForms node) (e : atlas ℂ X) {z : ℂ} (hz : z ∈ e.1.target)
    (hzb : e.1.symm z ∉ branches node) : DifferentiableAt ℂ (θ e) z := by
  have hfin : (branches node).Finite := (finite_range _).union (finite_range _)
  exact (hθ.1 e e).1.differentiableAt
    ((e.1.isOpen_inter_preimage_symm hfin.isClosed.isOpen_compl).mem_nhds ⟨hz, hzb⟩)

variable [CompactSpace X] [Fintype ι] [Fintype κ]

/-- **The residue theorem for the product** of a function with simple poles and a regular
differential. -/
theorem sum_residueMap_mul_regularValues_add
    (hinj : Function.Injective (Sum.elim p fun s : κ × Bool =>
      if s.2 then (node s.1).2 else (node s.1).1))
    (F : polarFunctions (κ := Empty) Empty.elim p) (θ : regularOneForms node) :
    ∑ j, residueMap Empty.elim p F j * regularValues node p θ j +
      ∑ k, nodeResidues node θ k * ((F : X → ℂ) (node k).1 - (F : X → ℂ) (node k).2) = 0 := by
  classical
  set b : ι ⊕ κ × Bool → X := Sum.elim p fun s => if s.2 then (node s.1).2 else (node s.1).1
  have hbr : ∀ {x}, x ∉ range b → x ∉ branches node := by
    rintro x hx (⟨k, hk⟩ | ⟨k, hk⟩)
    exacts [hx ⟨.inr (k, false), by simpa [b] using hk⟩, hx ⟨.inr (k, true), by simpa [b] using hk⟩]
  have hpr : ∀ {x}, x ∉ range b → x ∉ range p := fun {x} hx ⟨j, hj⟩ => hx ⟨.inl j, hj⟩
  have hpb : ∀ s : κ × Bool, b (.inr s) ∉ range p := fun s ⟨j, hj⟩ => by
    have := hinj (a₁ := .inl j) (a₂ := .inr s) hj
    simp at this
  have hbp : ∀ j, p j ∉ branches node := by
    rintro j (⟨k, hk⟩ | ⟨k, hk⟩)
    exacts [hpb (k, false) ⟨j, by simpa [b] using hk.symm⟩,
      hpb (k, true) ⟨j, by simpa [b] using hk.symm⟩]
  have hF : ∀ e : atlas ℂ X, ∀ z ∈ e.1.target, e.1.symm z ∉ range p →
      DifferentiableAt ℂ (fun z => (F : X → ℂ) (e.1.symm z)) z := fun e z hz hzp =>
    (polarFunctions.analyticAt_comp_symm F.2 (IsManifold.subset_maximalAtlas e.2) hz
      hzp).differentiableAt
  have hsum := sum_residue_eq_zero (b := b) hinj isClopen_univ
    (θ := fun e z => (F : X → ℂ) (e.1.symm z) * (θ : atlas ℂ X → ℂ → ℂ) e z)
    (fun e z hz hzb => (hF e z hz (hpr hzb)).mul
      (differentiableAt_of_mem_regularOneForms θ.2 e hz (hbr hzb)))
    (fun e e' z hz _ => by
      rw [(θ.2.1 e e').2.2 z hz, symm_transition e e' hz]
      ring)
    (r := Sum.elim (fun j => residueMap Empty.elim p F j * regularValues node p θ j) fun s =>
      if s.2 then -(nodeResidues node θ s.1 * (F : X → ℂ) (node s.1).2)
        else nodeResidues node θ s.1 * (F : X → ℂ) (node s.1).1) ?_
  · simp only [mem_univ, Finset.filter_true, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Fintype.sum_prod_type, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false] at hsum
    rw [← hsum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  have hnode : ∀ x, x ∉ range p → ∀ c, HasSimpleResidue (θ : atlas ℂ X → ℂ → ℂ) x c →
      HasSimpleResidue (fun e z => (F : X → ℂ) (e.1.symm z) * (θ : atlas ℂ X → ℂ → ℂ) e z) x
        (c * (F : X → ℂ) x) := fun x hx c hc => by
    have h1 := (hF ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩ _ (mem_chart_target ℂ x) (by
      simpa only [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)] using hx)).continuousAt.tendsto
    simp only [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)] at h1
    exact (hc.mul (h1.mono_left nhdsWithin_le_nhds)).congr fun z => by ring
  rintro (j | ⟨k, _ | _⟩)
  · obtain ⟨g, hg, hFg⟩ := residueMap_apply F j
    have h1 := tendsto_mul_of_principalPart hg.continuousAt hFg
    have h2 := (differentiableAt_of_mem_regularOneForms θ.2
      ⟨chartAt ℂ (p j), chart_mem_atlas ℂ (p j)⟩ (mem_chart_target ℂ (p j)) (by
        simpa only [(chartAt ℂ (p j)).left_inv (mem_chart_source ℂ (p j))] using
          hbp j)).continuousAt.tendsto
    exact (h1.mul (h2.mono_left nhdsWithin_le_nhds)).congr fun z => by
      simp only [Function.comp_apply]
      exact mul_assoc _ _ _
  · simpa [b] using hnode (node k).1 (hpb (k, false)) _ (hasSimpleResidue_nodeResidues θ k).1
  · simpa [b] using hnode (node k).2 (hpb (k, true)) _ (hasSimpleResidue_nodeResidues θ k).2

/-- **The pairing.**  The residues of a function with simple poles on the glued surface are
orthogonal to the values of the regular differentials at the poles. -/
theorem sum_residueMap_mul_regularValues_eq_zero
    (hinj : Function.Injective (Sum.elim p fun s : κ × Bool =>
      if s.2 then (node s.1).2 else (node s.1).1))
    (F : polarFunctions node p) (θ : regularOneForms node) :
    ∑ j, residueMap node p F j * regularValues node p θ j = 0 := by
  have h := sum_residueMap_mul_regularValues_add hinj ⟨F, polarFunctions_le_unglued F.2⟩ θ
  rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun k => nodeResidues node θ k * _) fun k _ => by
    rw [show (F : X → ℂ) (node k).1 = (F : X → ℂ) (node k).2 from F.2.2.2.2 k, sub_self, mul_zero],
    add_zero] at h
  exact h

end RiemannSurface
