/-
The multiplicity functions on the punctured torus of the surgery triangle are two-chains.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TorusModel
import Canon.Lemmas.Links2.Domains.OrientedCharts
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Domains in the punctured torus of the surgery triangle

The proofs of the surgery exact triangle describe a domain in the punctured torus by a function on
the plane that is periodic in both coordinates and constant on the connected sets off three families
of lines.  These functions come from the torus `ℝ² / ℤ²`, and there they are the two-chains of the
punctured torus cut along its three curves.

## Main definitions

* `Published2.Links.PuncturedTorus.surface η`: the punctured torus.
* `Published2.Links.PuncturedTorus.curves c`: the three curves on the torus.

## Main results

* `Published2.Links.PuncturedTorus.isDomain_iff`: the two notions agree.
-/

open Set Topology FloerAnalysis.Surgery

noncomputable section

namespace Published2.Links.PuncturedTorus

/-- The torus `ℝ² / ℤ²` without a closed square: in the coordinates `u` and `v`, the points with
`u` or `v` at distance less than `1 / 2 - η` from zero. -/
def surface (η : ℝ) : Set (UnitAddCircle × UnitAddCircle) :=
  {t | ‖t.1‖ < 1 / 2 - η ∨ ‖t.2‖ < 1 / 2 - η}

/-- The three curves `u = 0`, `v = 0` and `u + v = c` on the torus. -/
def curves (c : ℝ) : Set (UnitAddCircle × UnitAddCircle) :=
  {t | t.1 = 0 ∨ t.2 = 0 ∨ t.1 + t.2 = c}

/-- The projection of the plane to the torus. -/
def proj (p : ℝ × ℝ) : UnitAddCircle × UnitAddCircle := (p.1, p.2)

/-- The projection to the torus is continuous. -/
theorem continuous_proj : Continuous proj :=
  ((AddCircle.continuous_mk' 1).comp continuous_fst).prodMk
    ((AddCircle.continuous_mk' 1).comp continuous_snd)

/-- The projection to the torus is open. -/
theorem isOpenMap_proj : IsOpenMap proj :=
  QuotientAddGroup.isOpenMap_coe.prodMap QuotientAddGroup.isOpenMap_coe

/-- Two numbers have the same image in the circle when they differ by an integer. -/
theorem coe_eq_coe_iff {x y : ℝ} : (x : UnitAddCircle) = y ↔ ∃ m : ℤ, x = y + m := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, mul_one, eq_comm (b := x - y), sub_eq_iff_eq_add']

variable {η c : ℝ} {p : ℝ × ℝ}

/-- The punctured torus is the image of the bands. -/
theorem proj_mem_surface_iff : proj p ∈ surface η ↔ p ∈ TorusModel.bands η := by
  have h : ∀ x : ℝ, ‖(x : UnitAddCircle)‖ < 1 / 2 - η ↔ ∃ m : ℤ, |x - m| < 1 / 2 - η := fun x => by
    rw [UnitAddCircle.norm_eq]
    exact ⟨fun h => ⟨_, h⟩, fun ⟨m, h⟩ => (round_le x m).trans_lt h⟩
  exact or_congr (h p.1) (h p.2)

/-- The curves on the torus are the images of the lines. -/
theorem proj_mem_curves_iff : proj p ∈ curves c ↔ p ∈ TorusModel.curves c := by
  have h : ∀ x : ℝ, (x : UnitAddCircle) = 0 ↔ ∃ m : ℤ, x = m := fun x => by
    rw [← AddCircle.coe_zero, coe_eq_coe_iff]
    simp only [zero_add]
  simp only [TorusModel.curves, mem_ofPred_eq, exists_or]
  exact or_congr (h p.1) (or_congr (h p.2) (coe_eq_coe_iff (x := p.1 + p.2)))

/-- The bands without the lines are open. -/
theorem isOpen_bands_diff_curves : IsOpen (TorusModel.bands η \ TorusModel.curves c) := by
  have h : IsOpen (surface η) := (isOpen_lt continuous_fst.norm continuous_const).union
    (isOpen_lt continuous_snd.norm continuous_const)
  have h' : IsClosed (curves c) := (isClosed_eq continuous_fst continuous_const).union
    ((isClosed_eq continuous_snd continuous_const).union
      (isClosed_eq (continuous_fst.add continuous_snd) continuous_const))
  have e : TorusModel.bands η \ TorusModel.curves c = proj ⁻¹' (surface η \ curves c) :=
    Set.ext fun _ => (and_congr proj_mem_surface_iff (not_congr proj_mem_curves_iff)).symm
  exact e ▸ (h.sdiff h').preimage continuous_proj

/-- **The multiplicity functions agree**: a function on the plane is a domain of the proofs exactly
when it comes from a function on the torus whose restriction to the punctured torus is a two-chain
of the punctured torus cut along the three curves.  The two-chain has the value zero on the curves,
where the values of the function do not matter. -/
theorem isDomain_iff {F : ℝ × ℝ → ℤ} :
    TorusModel.IsDomain η c F ↔ ∃ f : UnitAddCircle × UnitAddCircle → ℤ,
      (∀ u v : ℝ, F (u, v) = f (u, v)) ∧
        Published2.Domains.IsTwoChain {t : surface η | t.1 ∈ curves c}
          ({t : surface η | t.1 ∈ curves c}ᶜ.indicator fun t => f t) := by
  have hsurj : Function.Surjective proj :=
    QuotientAddGroup.mk_surjective.prodMap QuotientAddGroup.mk_surjective
  constructor
  · intro h
    obtain ⟨f, rfl⟩ : ∃ f, F = f ∘ proj := (Function.factorsThrough_iff F).1 fun p q hpq => by
      obtain ⟨m, hm⟩ := coe_eq_coe_iff.1 (congrArg Prod.fst hpq)
      obtain ⟨n, hn⟩ := coe_eq_coe_iff.1 (congrArg Prod.snd hpq)
      rw [show p = (q.1 + m, q.2 + n) from Prod.ext hm hn, h.periodic_snd (q.1 + m, q.2) n,
        h.periodic_fst]
    refine ⟨f, fun _ _ => rfl, Published2.Domains.isTwoChain_indicator_iff.2 fun p hp q hq => ?_⟩
    refine IsPreconnected.constant (f := fun t : surface η => f t)
      isPreconnected_connectedComponentIn (fun t ht => ?_) hq (mem_connectedComponentIn hp)
    have ht' : t.1 ∉ curves c := connectedComponentIn_subset _ _ ht
    obtain ⟨x, hx⟩ := hsurj t.1
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_bands_diff_curves x
      ⟨proj_mem_surface_iff.1 (hx ▸ t.2), fun hx' => ht' (hx ▸ proj_mem_curves_iff.2 hx')⟩
    refine (continuousAt_const (y := f t).congr ?_).continuousWithinAt
    have hn : proj '' Metric.ball x ε ∈ 𝓝 t.1 :=
      (isOpenMap_proj _ Metric.isOpen_ball).mem_nhds ⟨x, Metric.mem_ball_self hε, hx⟩
    filter_upwards [continuous_subtype_val.continuousAt hn]
    rintro s ⟨z, hz, hzs⟩
    have e := h.constant _ (convex_ball x ε).isPreconnected hball x (Metric.mem_ball_self hε) z hz
    exact (congrArg f hx).symm.trans (e.trans (congrArg f hzs))
  · rintro ⟨f, hF, hf⟩
    obtain rfl : F = f ∘ proj := funext fun p => hF p.1 p.2
    refine ⟨fun p m => ?_, fun p m => ?_, fun s hs hsub p hp q hq => ?_⟩
    · exact congrArg f (Prod.ext (coe_eq_coe_iff.2 ⟨m, rfl⟩) rfl)
    · exact congrArg f (Prod.ext rfl (coe_eq_coe_iff.2 ⟨m, rfl⟩))
    · have := isPreconnected_iff_preconnectedSpace.1 hs
      let g : s → surface η := fun x => ⟨proj x, proj_mem_surface_iff.2 (hsub x.2).1⟩
      have hg : Continuous g := (continuous_proj.comp continuous_subtype_val).subtype_mk _
      have hC : range g ⊆ {t : surface η | t.1 ∈ curves c}ᶜ := by
        rintro _ ⟨x, rfl⟩ hx
        exact (hsub x.2).2 (proj_mem_curves_iff.1 hx)
      exact (Published2.Domains.isTwoChain_indicator_iff.1 hf _ (hC ⟨⟨p, hp⟩, rfl⟩) _
        ((isPreconnected_range hg).subset_connectedComponentIn ⟨⟨p, hp⟩, rfl⟩ hC
          ⟨⟨q, hq⟩, rfl⟩)).symm

end Published2.Links.PuncturedTorus
