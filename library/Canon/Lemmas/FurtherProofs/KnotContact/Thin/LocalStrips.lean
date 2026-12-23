/-
The shortest words of thin knots have the expected integers.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.LongSigns
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.OddCounts
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.RestUnits
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.StepStrips

/-!
# The shortest words of thin knots

The strips of thin knots have unit numbers, and after a change of signs all half turns have the same
number.  It is not zero, because one of the words closes up to an unknot.

## Main result

* `KnotContact.Thin.KnotFamily.exists_hasLocalStrips`
-/

open Filter Set Topology

noncomputable section

namespace KnotContact.Thin.KnotFamily

open NgDGA

/-- **The shortest words of thin knots** have the expected integers. -/
theorem exists_hasLocalStrips {n M : ℕ} (hn : 2 ≤ n) (hM : n < M) {δ : ℝ}
    (hδ : δ ∈ Icc (1 / 2) (3 / 2)) : ∃ b₀ : ℝ, ∀ b ≥ b₀, ∀ᶠ q : ℕ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ T : KnotFamily n M q, T.IsThin δ b ε → T.IsGeneral → T.HasLocalStrips := by
  have hM0 : 0 < M := by omega
  have hodd {z : ℤ} (h : IsUnit z) : Odd z := by
    obtain rfl | rfl := Int.isUnit_iff.1 h <;> decide
  obtain ⟨cap, hcap⟩ := exists_isUniformCapping
  obtain ⟨b₁, h1⟩ := exists_longSigns n hM0 hδ
  obtain ⟨b₂, h2⟩ := exists_isUnit_letter n hM0 hδ
  refine ⟨max b₁ b₂, fun b hb => ?_⟩
  obtain ⟨β₀, hβ₀, _, _, _, hd₀, hdeg, h3⟩ := exists_unknotted (by omega) hM hδ b
  filter_upwards [h1 b ((le_max_left _ _).trans hb), h2 b ((le_max_right _ _).trans hb), h3,
    eventually_exists_strip_rest n hM hδ b, eventually_hasFamilyWords n hM0 hδ b,
    eventually_ge_atTop 2] with q h1 h2 h3 h4 h5 hq
  filter_upwards [h1, h2, h3, h4, h5] with ε h1 h2 h3 h4 h5 T hT hg
  have hR (β : Blocks n) (hβ : β.IsClosed M) (s : ℝ) : ‖T.knot β 0 s‖ ≤ 3 :=
    ((hg β hβ).2.2 s).le.trans (by norm_num)
  obtain ⟨J, flat, half, hJ, h6⟩ := h1 T hT hg cap hcap
  obtain ⟨e, he, -⟩ := h4 T hT hg cap hcap ⟨J, flat, half, hJ, (h6.mono fun j hj β hβ => by
    obtain ⟨hl, k, hk, -⟩ := hj
    refine ⟨fun s i i' => hl β hβ s i i' false, fun σ i => ?_⟩
    obtain ⟨κ, hκ⟩ := hk β hβ σ i
    rw [hκ, hκ]).frequently⟩
  replace he := he J flat half hJ
  refine ⟨_, J, flat, half, hcap.isCapping isCylindrical_modelStructure fun β hβ => (hg β hβ).1, hJ,
    (h6.and (he.and ((h2 T hT hR hJ (he.mono fun j hj β hβ s p v hs =>
      hj β hβ s p v hs ▸ (e p v).isUnit)).and (h5 T hT hR hJ)))).frequently.mono fun j hj => ?_⟩
  obtain ⟨⟨hl, k, hk, hS⟩, he, hu, hlist, hw⟩ := hj
  -- the half turns have an odd number, since one of the knots is trivial
  have h7 := fun D x y hx hy (_ : ConeDisc.IsRigid D) => hlist β₀ hβ₀ D x y hx hy
  obtain ⟨σ, υ, i, h8⟩ := hw.exists_odd hn (by positivity) hβ₀
    ((hJ.isDifferential j).isSemifree hT hβ₀ h7) (fun s p v => by
      rcases hs : β₀.letter q s with _ | g
      · exact he β₀ hβ₀ s p v hs ▸ hodd (e p v).isUnit
      · exact hβ₀.flatClass_b hq hM0 hs p _ ▸ hodd (hu β₀ hβ₀ s g p v hs))
    (fun s i i' v => hodd (hl β₀ hβ₀ s i i' v)) hd₀ hdeg (h3 T hT (hJ.isDifferential j) h7)
  obtain ⟨κ, hκ⟩ := hk β₀ hβ₀ σ i
  obtain ⟨S, hS, hS1, hS2⟩ := hS (by
    rintro rfl
    simp [hκ] at h8)
  exact ⟨S, _, hS, hasFamilyStrips_changeSigns (fun β _ => hS1 β) he hu
    (ε' := fun v => if v then -1 else 1) (fun β hβ s i i' v => ((hS2 β hβ).1 s i i' v).trans (by
      cases v <;> simp)) ⟨k, fun β hβ => (hS2 β hβ).2⟩⟩

end KnotContact.Thin.KnotFamily

end
