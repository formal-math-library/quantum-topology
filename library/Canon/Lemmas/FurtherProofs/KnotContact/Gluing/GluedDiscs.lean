/-
Discs near buildings of framed discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.CurvesOfPieces
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.DiscMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NormalStar
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.StarConvergence
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.StarEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.StarPieces

/-!
# Glued discs

For all targets with long necks there is a disc near a given building of framed discs.  It is
normalised near all discs of the building, and these discs converge to the building when the necks
get longer.

## Main results

* `KnotContact.Gluing.StarMap.exists_isNearCurve`: curves near the glued maps.
* `KnotContact.Gluing.StarMap.eventually_isNormal`: they are normalised.
* `KnotContact.Gluing.IsStar.exists_glued`: glued discs exist.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target Cylinders IsSetting IsConfined IsEndDisc TendstoStar)

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase}

/-- Curves near a map are near it with all larger bounds. -/
theorem Piece.IsNearCurve.mono {U Q : Type*} {P : Piece U Q} {ε ε' : ℝ} {v : ℂ → Vec} {q : U → ℝ}
    {g : ℂ → Phase} (h : P.IsNearCurve L N ε v q g) (hε : ε ≤ ε') : P.IsNearCurve L N ε' v q g :=
  { h with
    norm_le := fun z hz => (h.norm_le z hz).trans hε
    norm_part_le := fun z => (h.norm_part_le z).trans hε }

variable {R : ℝ} {ι ν : Type} {V : Cylinders ν} {δ δ₀ : ℝ} {k n : ℕ} {k' n' : ι → ℕ}
  {D : MarkedDisc k n} {E : ∀ i, MarkedDisc (k' i) (n' i)} {p : ι → Fin k} {c : ν} {e : Fin k → ν}
  {e' : ∀ i, Fin (k' i) → ν} {T : ℝ → Target}

section Maps

variable [Fintype ι] [DecidableEq ι] (M : StarMap 𝒯 L N V δ δ₀ D E p e T)
  (h : IsStar 𝒯 L R V N δ D E p c e e' T) (hV : IsSetting 𝒯 L R V) (hN : IsRetraction L N)
include h hV hN

/-- **Curves near the glued maps** for all lengths of the necks, nearer and nearer for long ones. -/
theorem StarMap.exists_isNearCurve (hδ : 0 ≤ δ) :
    ∃ (v : ℝ → ℂ → Vec) (q : ℝ → StarParameter k k' → ℝ) (g : ℝ → ℂ → Phase),
      (∀ s i, |q s (.inl (.inl (p i, 1)))| < 1) ∧ ∀ ε > 0, ∀ᶠ s in atTop,
        (starPiece D E p δ (M.scale s) (T s) (M.map s)).IsNearCurve L N ε (v s) (q s) (g s) := by
  obtain ⟨m, C, K, hF⟩ := M.exists_isFramed
  have hD := h.isSpread.1
  have hl : ∀ᶠ s in atTop, ∀ i, 2 * (M.size * M.scale s i) ≤ M.radius :=
    eventually_all.2 fun i => Tendsto.eventually_le_const M.radius_pos.1
      (by simpa using ((M.tendsto_scale i).const_mul M.size).const_mul 2)
  let β := {x : (ℂ → Vec) × (StarParameter k k' → ℝ) × (ℂ → Phase) //
    ∀ i, |x.2.1 (.inl (.inl (p i, 1)))| < 1}
  have : Nonempty β := ⟨⟨0, fun i => by simp⟩⟩
  obtain ⟨x, hx⟩ := exists_forall_eventually (β := β) (P := fun ε s x =>
    (starPiece D E p δ (M.scale s) (T s) (M.map s)).IsNearCurve L N ε x.1.1 x.1.2.1 x.1.2.2)
    (fun ε ε' s x hε hx => hx.mono hε) fun ε hε => by
      obtain ⟨s₀, hs₀, hcurve⟩ := Gluing.exists_isNearCurve
        (U := StarParameter k k') (Q := Fin n ⊕ Σ i, Fin (n' i)) hV.isFamily hV.isLagrangianCone hN
        m C K hδ (show 0 < min ε (1 / 4) by positivity)
      filter_upwards [hF, M.defect_le s₀ hs₀, hl] with s h1 h2 hl
      obtain ⟨v, q, g, hg⟩ := hcurve _ h1 (Piece.mem_marks_glue.2 (.inl
        ⟨Finset.mem_insert_self _ _, fun i h2 => by simpa using congrArg Complex.im h2⟩)) h2
      have h3 := (M.isNest.norm_part_le M.radius_pos.1 (fun i => ⟨M.scale_pos s i, hl i⟩)
        (by norm_num) fun z => (hg.norm_part_le z).trans (min_le_right _ _)).1
      refine ⟨⟨(v, q, g), fun i => ?_⟩, hg.mono (min_le_left _ _)⟩
      exact ((norm_le_pi_norm _ (.inl (p i, 1))).trans (norm_le_of_discMotion hD.radius_pos hD.apart
        (inv_pos.2 hD.radius_pos) hD.abs_lt (by norm_num) h3)).trans_lt
          (by norm_num : (1 / 4 : ℝ) < 1)
  exact ⟨fun s => (x s).1.1, fun s => (x s).1.2.1, fun s => (x s).1.2.2, fun s => (x s).2, hx⟩

/-- **Curves near the glued maps are normalised** near all discs of the building. -/
theorem StarMap.eventually_isNormal {v : ℝ → ℂ → Vec} {q : ℝ → StarParameter k k' → ℝ}
    {g : ℝ → ℂ → Phase} (hq : ∀ s i, |q s (.inl (.inl (p i, 1)))| < 1)
    (hg : ∀ ε > 0, ∀ᶠ s in atTop,
      (starPiece D E p δ (M.scale s) (T s) (M.map s)).IsNearCurve L N ε (v s) (q s) (g s))
    {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) : ∀ᶠ s in atTop, D.IsNormal N ρ ε (g s) ∧ ∀ i,
      (E i).IsNormal N ρ ε fun z => scaleFibre (Real.exp s)
        (g s (starPlace D (q s) (p i) + starUnit p (M.scale s) (q s) (p i) * z)) := by
  obtain ⟨r₀, hr₀, h1⟩ := M.exists_form_eq_zero h hV hN
  have h2 : ∀ᶠ s in atTop, (∀ z : ℂ, ‖z‖ ≤ ε⁻¹ → ε ≤ z.im → ‖g s z - D.map z‖ < ε) ∧
      ∀ j ∈ range p, ∀ z : ℂ, ‖z‖ ≤ ε⁻¹ → ε ≤ z.im → ‖scaleFibre (Real.exp s) (g s
        (starPlace D (q s) j + starUnit p (M.scale s) (q s) j * z)) - lowerMap p E j z‖ < ε := by
    refine eventually_iff_seq_eventually.2 fun s hs => ?_
    refine (M.tendstoStar h hV hN hs (fun m => hq (s m)) fun ε hε =>
      hs.eventually (hg ε hε)).eventually_norm_sub_lt ?_ ?_ hε
    · exact ⟨h.isEndDisc.2.contDiffOn.1.continuousOn, h.isEndDisc.2.contDiffOn.2⟩
    · rintro _ ⟨i, rfl⟩
      rw [lowerMap, h.injective.extend_apply]
      have h2 := (h.isEndDisc_lower i).2.contDiffOn
      exact ⟨h2.1.continuousOn, h2.2⟩
  filter_upwards [h1, h2, hg (min r₀ ρ) (lt_min hr₀ hρ)] with s h1 h2 h3
  obtain ⟨⟨w, hw, hw'⟩, h4⟩ := h1 _ (min_le_left _ _) _ _ _ h3
  refine ⟨⟨h2.1, w, fun j z hz => ⟨(hw j z hz).1.trans (min_le_right _ _), (hw j z hz).2⟩, hw'⟩,
    fun i => ⟨fun z hz hz' => ?_, ?_⟩⟩
  · have h5 := h2.2 (p i) (mem_range_self i) z hz hz'
    rwa [lowerMap, h.injective.extend_apply] at h5
  · obtain ⟨w, hw, hw'⟩ := h4 i
    exact ⟨w, fun j z hz => ⟨(hw j z hz).1.trans (min_le_right _ _), (hw j z hz).2⟩, hw'⟩

end Maps

/-- **Glued discs exist** for all long necks.  They are normalised near all discs of the building,
with the length of the neck as the logarithm of the quotient of the scalings. -/
theorem IsStar.exists_glued [Finite ι] (h : IsStar 𝒯 L R V N δ D E p c e e' T)
    (hV : IsSetting 𝒯 L R V) (hR : IsConfined 𝒯 L R V) (hN : IsRetraction L N) (hδ : 0 < δ)
    (hδ₀ : δ < δ₀) (hr : HasRate 𝒯 L R V δ₀) :
    ∃ (g : ℝ → ℂ → Phase) (a : ℝ → StarIndex p k' → ℝ) (q t : ℝ → Fin k → ℝ),
      (∀ᶠ s in atTop, IsEndDisc (T s) L R V (a s) c (starEnds p e e') (g s)) ∧
      (∀ ρ > 0, ∀ ε > 0, ∀ᶠ s in atTop, D.IsNormal N ρ ε (g s) ∧ ∀ i,
        (E i).IsNormal N ρ ε fun z => scaleFibre (Real.exp s) (g s (q s (p i) + t s (p i) * z))) ∧
      ∀ s : ℕ → ℝ, Tendsto s atTop atTop → ∃ r, TendstoStar (source p k') (range p)
        (fun m => a (s m)) (fun m => g (s m)) D.point D.map (starPoint p E) (lowerMap p E)
        (fun m => q (s m)) (fun m => t (s m)) (fun m _ => Real.exp (s m)) r := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨M⟩ := h.nonempty_starMap hV hN hδ hδ₀ hr
  obtain ⟨v, q, g, hq, hg⟩ := M.exists_isNearCurve h hV hN hδ.le
  obtain ⟨ε, hε, hdisc⟩ := M.exists_isEndDisc h hV hR hN
  exact ⟨g, fun s => starPuncture D E p δ (M.scale s) (q s), fun s => starPlace D (q s),
    fun s => starUnit p (M.scale s) (q s), (hdisc.and (hg ε hε)).mono fun s hs => hs.1 _ _ _ hs.2,
    fun ρ hρ ε hε => M.eventually_isNormal h hV hN hq hg hρ hε, fun s hs => ⟨_, M.tendstoStar h hV
      hN hs (fun m => hq (s m)) fun ε hε => hs.eventually (hg ε hε)⟩⟩

end KnotContact.Gluing

end
