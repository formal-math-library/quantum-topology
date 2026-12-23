/-
The map of a braid cobordism depends on the homotopy class of the braid only.
-/
import Canon.Lemmas.Lasagna.CableBraid.Reduction.StrandShift
import Canon.Lasagna.Theory
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The values of braids

In a lasagna algebra, braid paths that are joined by a continuous homotopy through tuples of
points that do not meet give the same maps, whatever diagrams are drawn for them.

## Main definitions and results

* `Lasagna.Theory.diagramValue`: the value of a diagram from a cable to itself on a class.
* `Lasagna.strandConfigurations k`: the tuples of points of the strands that do not meet.
* `Lasagna.Theory.SameBraidValue`: two paths give equal maps.
* `Lasagna.Theory.sameBraidValue_of_homotopy`: homotopic braids.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Filter Function

noncomputable section

namespace Lasagna

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {σ : CablePerm k} {γ γ' : Strand k → ℝ → ℂ}

/-- The tuples of points of the open disc for the strands that do not meet on one component. -/
def strandConfigurations (k : (Fin m → ℕ) × (Fin m → ℕ)) : Set (Strand k → ℂ) :=
  {Q | (∀ a, ‖Q a‖ < 1) ∧ ∀ a b, a.1 = b.1 → Q a = Q b → a = b}

theorem isOpen_strandConfigurations (k : (Fin m → ℕ) × (Fin m → ℕ)) :
    IsOpen (strandConfigurations k) := by
  have e : strandConfigurations k = (⋂ a, {Q : Strand k → ℂ | ‖Q a‖ < 1}) ∩
      ⋂ (a : Strand k) (b : Strand k) (_ : a.1 = b.1) (_ : a ≠ b),
        {Q : Strand k → ℂ | Q a ≠ Q b} := by
    ext Q
    simp only [strandConfigurations, mem_inter_iff, mem_iInter, ne_eq]
    exact ⟨fun h => ⟨h.1, fun a b hi hne e => hne (h.2 a b hi e)⟩,
      fun h => ⟨h.1, fun a b hi e => by_contra fun hne => h.2 a b hi hne e⟩⟩
  rw [e]
  exact (isOpen_iInter_of_finite fun a => isOpen_lt (continuous_apply a).norm continuous_const).inter
    (isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
      isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
        isOpen_ne_fun (continuous_apply a) (continuous_apply b))

theorem IsBraidPath.mem_strandConfigurations (h : IsBraidPath σ γ) {r : ℝ}
    (hr : r ∈ Icc (1 / 2 : ℝ) 1) : (fun a => γ a r) ∈ strandConfigurations k :=
  ⟨fun a => h.2.2.1 a r hr, fun _ _ hi e => h.eq_of_meet hr hi e⟩

theorem isBraidPath_of_mem (hc : ∀ a, ContDiff ℝ ∞ (γ a))
    (he : ∀ a, γ a (1 / 2) = a.point ∧ γ a 1 = (σ.onStrands a).point)
    (hm : ∀ r ∈ Icc (1 / 2 : ℝ) 1, (fun a => γ a r) ∈ strandConfigurations k) :
    IsBraidPath σ γ :=
  ⟨hc, he, fun a r hr => (hm r hr).1 a, fun a b r hr => (hm r hr).2 a b⟩

/-- The diagram of a path is that of any path equal to it at the times of the shell. -/
theorem IsBraidDiagram.congr {T : Knot.Tube L}
    {E : Diagram (fun _ : Unit => cable T k) (cable T k)} (hE : IsBraidDiagram T γ E)
    (hc : ∀ a, ContDiff ℝ ∞ (γ a)) (hc' : ∀ a, ContDiff ℝ ∞ (γ' a))
    (h : ∀ a, EqOn (γ a) (γ' a) (Icc (1 / 2) 1)) : IsBraidDiagram T γ' E := by
  have hd : ∀ a, ∀ r ∈ Icc (1 / 2 : ℝ) 1, deriv (γ a) r = deriv (γ' a) r := fun a r hr => by
    have hu := uniqueDiffOn_Icc (show (1 / 2 : ℝ) < 1 by norm_num) r hr
    rw [← ((hc a).differentiable (by simp) r).derivWithin hu,
      ← ((hc' a).differentiable (by simp) r).derivWithin hu]
    exact derivWithin_congr (h a) (h a hr)
  have hf : ∀ a, ∀ r ∈ Icc (1 / 2 : ℝ) 1, ∀ θ v, fderiv ℝ (strandSheet T γ a) (r, θ) v =
      fderiv ℝ (strandSheet T γ' a) (r, θ) v := fun a r hr θ v => by
    rw [fderiv_strandSheet T a (hc a), fderiv_strandSheet T a (hc' a), h a hr, hd a r hr]
  refine ⟨hE.1, hE.2.1.trans ?_, hE.2.2.1.trans ?_, hE.2.2.2.trans ?_⟩
  · ext x
    constructor <;> rintro ⟨a, t, r, hr, rfl⟩ <;> exact ⟨a, t, r, hr, by rw [h a hr]⟩
  · ext x
    constructor <;> rintro ⟨a, r, θ, u, v, hr, huv, rfl⟩ <;>
      refine ⟨a, r, θ, u, v, hr, huv, Prod.ext (Bundle.TotalSpace.ext ?_ (heq_of_eq ?_))
        (Bundle.TotalSpace.ext ?_ (heq_of_eq ?_))⟩ <;>
      first
      | exact (hf a r hr θ _)
      | exact (hf a r hr θ _).symm
      | simp [strandSheet, h a hr]
  · ext x
    constructor <;> rintro ⟨a, t, r, hr, rfl⟩ <;> exact ⟨a, t, r, hr, by rw [h a hr]⟩

namespace Theory

variable (A : Theory.{v} R N) (T : Knot.Tube L)

/-- The value of a diagram from a cable to itself on a class, with its bidegree. -/
def diagramValue (E : Diagram (fun _ : Unit => cable T k) (cable T k)) (d : ℤ × ℤ)
    (v : A.space (cable T k) d) : ⨁ p, A.space (cable T k) p :=
  DirectSum.of (fun p => A.space (cable T k) p) (E.surface.degree N fun _ => d)
    (A.evaluate E (fun _ => d) fun _ => v)

/-- Two paths give equal maps: all their diagrams have equal values. -/
def SameBraidValue (γ γ' : Strand k → ℝ → ℂ) : Prop :=
  ∀ E E' : Diagram (fun _ : Unit => cable T k) (cable T k),
    IsBraidDiagram T γ E → IsBraidDiagram T γ' E' →
      A.diagramValue T E = A.diagramValue T E'

variable {A T}

theorem diagramValue_eq_of_isIsotopicRel {E E' : Diagram (fun _ : Unit => cable T k) (cable T k)}
    (h : E.IsIsotopicRel E') : A.diagramValue T E = A.diagramValue T E' :=
  funext fun d => funext fun v => (A.evaluate_isotopic' E E' h (fun _ => d) fun _ => v).symm

theorem sameBraidValue_refl (h : IsBraidPath σ γ) : A.SameBraidValue T γ γ := by
  obtain ⟨ε, hε, hiso⟩ := h.exists_forall_isIsotopicRel_add (Δ := fun _ _ => 0)
    (fun _ => contDiff_const) (fun _ => ⟨rfl, rfl⟩) T
  intro E E' hE hE'
  exact diagramValue_eq_of_isIsotopicRel (hiso 0 (by simpa using hε) E E' hE (by simpa using hE'))

theorem SameBraidValue.symm (h : A.SameBraidValue T γ γ') : A.SameBraidValue T γ' γ :=
  fun E E' hE hE' => (h E' E hE' hE).symm

/-- Paths joined by segments of configurations give equal maps. -/
theorem sameBraidValue_of_segment (h : IsBraidPath σ γ) (h' : IsBraidPath σ γ')
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (1 / 2 : ℝ) 1,
      (fun a => γ a r + s • (γ' a r - γ a r)) ∈ strandConfigurations k) :
    A.SameBraidValue T γ γ' := by
  let Δ : Strand k → ℝ → ℂ := fun a r => γ' a r - γ a r
  have hΔ : ∀ a, ContDiff ℝ ∞ (Δ a) := fun a => (h'.1 a).sub (h.1 a)
  have hΔ0 : ∀ a, Δ a (1 / 2) = 0 ∧ Δ a 1 = 0 := fun a => by
    simp only [Δ, (h.2.1 a).1, (h'.2.1 a).1, (h.2.1 a).2, (h'.2.1 a).2, sub_self, and_self]
  let p : unitInterval → Strand k → ℝ → ℂ := fun s a r => γ a r + (s : ℝ) • Δ a r
  have hp : ∀ s, IsBraidPath σ (p s) := fun s =>
    isBraidPath_of_mem (fun a => (h.1 a).add ((hΔ a).const_smul (s : ℝ)))
      (fun a => ⟨show γ a (1 / 2) + (s : ℝ) • Δ a (1 / 2) = a.point by
          rw [(hΔ0 a).1, smul_zero, add_zero, (h.2.1 a).1],
        show γ a 1 + (s : ℝ) • Δ a 1 = (σ.onStrands a).point by
          rw [(hΔ0 a).2, smul_zero, add_zero, (h.2.1 a).2]⟩)
      (hseg s s.2)
  choose E hE using fun s => (hp s).exists_isBraidDiagram T
  have hlc : IsLocallyConstant fun s => A.diagramValue T (E s) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun s₀ => ?_
    obtain ⟨ε, hε, hiso⟩ := (hp s₀).exists_forall_isIsotopicRel_add hΔ hΔ0 T
    filter_upwards [Metric.ball_mem_nhds s₀ hε] with s hs
    refine (diagramValue_eq_of_isIsotopicRel (hiso ((s : ℝ) - s₀) ?_ _ _ (hE s₀) ?_)).symm
    · simpa [Subtype.dist_eq, Real.dist_eq] using hs
    · convert hE s using 1
      funext a r
      simp only [p, add_assoc, ← add_smul, add_sub_cancel]
  have hzero : ∀ a, EqOn (p 0 a) (γ a) (Icc (1 / 2) 1) := fun a r _ => by simp [p]
  have hone : ∀ a, EqOn (p 1 a) (γ' a) (Icc (1 / 2) 1) := fun a r _ => by simp [p, Δ]
  intro D D' hD hD'
  rw [sameBraidValue_refl h D (E 0) hD ((hE 0).congr (hp 0).1 h.1 hzero),
    sameBraidValue_refl h' D' (E 1) hD' ((hE 1).congr (hp 1).1 h'.1 hone)]
  exact hlc.apply_eq_of_preconnectedSpace 0 1

/-- **Homotopic braids give equal maps.** -/
theorem sameBraidValue_of_homotopy (h : IsBraidPath σ γ) (h' : IsBraidPath σ γ')
    (H : ℝ → ℝ → Strand k → ℂ) (hH : Continuous (uncurry H))
    (hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (1 / 2 : ℝ) 1, H s r ∈ strandConfigurations k)
    (hends : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a, H s (1 / 2) a = a.point ∧ H s 1 a = (σ.onStrands a).point)
    (h0 : ∀ r ∈ Icc (1 / 2 : ℝ) 1, ∀ a, H 0 r a = γ a r)
    (h1 : ∀ r ∈ Icc (1 / 2 : ℝ) 1, ∀ a, H 1 r a = γ' a r) :
    A.SameBraidValue T γ γ' := by
  -- a margin along the homotopy
  obtain ⟨ε, hε, hsub⟩ := ((isCompact_Icc.prod isCompact_Icc).image hH).exists_thickening_subset_open
    (isOpen_strandConfigurations k)
    (image_subset_iff.2 fun q (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (1 / 2 : ℝ) 1) =>
      hmem q.1 hq.1 q.2 hq.2)
  have hnear : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (1 / 2 : ℝ) 1, ∀ Q, dist Q (H s r) < ε →
      Q ∈ strandConfigurations k := fun s hs r hr Q hQ =>
    hsub (mem_thickening_iff.2 ⟨H s r, ⟨(s, r), ⟨hs, hr⟩, rfl⟩, hQ⟩)
  -- smooth paths near every stage
  have happ : ∀ s : unitInterval, ∃ p : Strand k → ℝ → ℂ, (∀ a, ContDiff ℝ ∞ (p a)) ∧
      (∀ a, p a (1 / 2) = a.point ∧ p a 1 = (σ.onStrands a).point) ∧
      ∀ r ∈ Icc (1 / 2 : ℝ) 1, dist (fun a => p a r) (H s r) < ε / 3 := by
    intro s
    have hc : Continuous (H s) := hH.comp (Continuous.prodMk_right (s : ℝ))
    obtain ⟨g, hg, hga, -⟩ := hc.exists_contDiff_approx (⊤ : ℕ∞) (ε := fun _ => ε / 12)
      continuous_const fun _ => by positivity
    let c₀ := H s (1 / 2) - g (1 / 2)
    let c₁ := H s 1 - g 1
    refine ⟨fun a r => g r a + (2 * (1 - r)) • c₀ a + (2 * (r - 1 / 2)) • c₁ a, fun a => ?_,
      fun a => ?_, fun r hr => ?_⟩
    · exact (((contDiff_apply ℝ ℂ a).comp (hg.of_le (by simp))).add
        ((contDiff_const.mul (contDiff_const.sub contDiff_id)).smul contDiff_const)).add
        ((contDiff_const.mul (contDiff_id.sub contDiff_const)).smul contDiff_const)
    · constructor <;> norm_num [c₀, c₁, (hends s s.2 a).1, (hends s s.2 a).2]
    · rw [show (fun a => g r a + (2 * (1 - r)) • c₀ a + (2 * (r - 1 / 2)) • c₁ a) =
        g r + (2 * (1 - r)) • c₀ + (2 * (r - 1 / 2)) • c₁ from rfl, dist_eq_norm,
        show g r + (2 * (1 - r)) • c₀ + (2 * (r - 1 / 2)) • c₁ - H s r =
          (g r - H s r) + ((2 * (1 - r)) • c₀ + (2 * (r - 1 / 2)) • c₁) by abel]
      have e1 : ‖g r - H s r‖ < ε / 12 := by simpa [dist_eq_norm] using hga r
      have e2 : ‖c₀‖ < ε / 12 := by simpa [c₀, dist_eq_norm, norm_sub_rev] using hga (1 / 2)
      have e3 : ‖c₁‖ < ε / 12 := by simpa [c₁, dist_eq_norm, norm_sub_rev] using hga 1
      have e4 : ‖(2 * (1 - r)) • c₀‖ ≤ ε / 12 := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [hr.2])]
        nlinarith [hr.1, norm_nonneg c₀]
      have e5 : ‖(2 * (r - 1 / 2)) • c₁‖ ≤ ε / 12 := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [hr.1])]
        nlinarith [hr.2, norm_nonneg c₁]
      calc _ ≤ ‖g r - H s r‖ + (‖(2 * (1 - r)) • c₀‖ + ‖(2 * (r - 1 / 2)) • c₁‖) :=
            (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
        _ < ε / 3 := by linarith
  choose p hpc hpe hpd using happ
  have hpath : ∀ s, IsBraidPath σ (p s) := fun s => isBraidPath_of_mem (hpc s) (hpe s)
    fun r hr => hnear s s.2 r hr _ ((hpd s r hr).trans (by linarith))
  have hseg : ∀ (s : unitInterval) (q q' : Strand k → ℝ → ℂ), IsBraidPath σ q → IsBraidPath σ q' →
      (∀ r ∈ Icc (1 / 2 : ℝ) 1, dist (fun a => q a r) (H s r) < ε) →
      (∀ r ∈ Icc (1 / 2 : ℝ) 1, dist (fun a => q' a r) (H s r) < ε) →
        A.SameBraidValue T q q' := fun s q q' hq hq' hd hd' =>
    sameBraidValue_of_segment hq hq' fun u hu r hr => hnear s s.2 r hr _
      ((convex_ball (H s r) ε).add_smul_sub_mem (hd r hr) (hd' r hr) hu)
  choose E hE using fun s => (hpath s).exists_isBraidDiagram T
  have hlc : IsLocallyConstant fun s => A.diagramValue T (E s) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun s₀ => ?_
    have hev : ∀ᶠ s : unitInterval in 𝓝 s₀, ∀ r ∈ Icc (1 / 2 : ℝ) 1, dist (H s r) (H s₀ r) < ε / 3 := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun r _ => ?_
      have hc : Continuous fun q : unitInterval × ℝ => dist (H q.1 q.2) (H s₀ q.2) :=
        (hH.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).dist
          (hH.comp (continuous_const.prodMk continuous_snd))
      exact hc.continuousAt.eventually (Iio_mem_nhds (by simp only [dist_self]; positivity))
    filter_upwards [hev] with s hs
    refine (hseg s₀ (p s) (p s₀) (hpath s) (hpath s₀) (fun r hr => ?_) (fun r hr =>
      (hpd s₀ r hr).trans (by linarith))) _ _ (hE s) (hE s₀)
    linarith [dist_triangle (fun a => p s a r) (H s r) (H s₀ r), hpd s r hr, hs r hr]
  intro D D' hD hD'
  have e0 := hseg 0 γ (p 0) h (hpath 0) (fun r hr => by
    rw [show (fun a => γ a r) = H (0 : unitInterval) r from funext fun a => (h0 r hr a).symm, dist_self]
    exact hε) (fun r hr => (hpd 0 r hr).trans (by linarith)) D (E 0) hD (hE 0)
  have e1 := hseg 1 γ' (p 1) h' (hpath 1) (fun r hr => by
    rw [show (fun a => γ' a r) = H (1 : unitInterval) r from funext fun a => (h1 r hr a).symm, dist_self]
    exact hε) (fun r hr => (hpd 1 r hr).trans (by linarith)) D' (E 1) hD' (hE 1)
  rw [e0, e1]
  exact hlc.apply_eq_of_preconnectedSpace 0 1

end Theory

end Lasagna

end
