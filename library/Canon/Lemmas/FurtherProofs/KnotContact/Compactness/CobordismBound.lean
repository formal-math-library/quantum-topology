/-
The discs of a cobordism stay in a ball.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CobordismCone
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.DiscEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.PulledBackCurves

/-!
# Bounds of the discs of a cobordism

Outside a ball the diffeomorphism of a cobordism is the identity and its structure the standard one.
If the ball contains the lower knot and point, it contains the discs.

## Main result

* `KnotContact.Cobordism.norm_disc_le`
-/

open Set Filter Topology Bornology
open scoped ContDiff Manifold

noncomputable section

namespace KnotContact

open Compactness

/-- The inverse of a diffeomorphism that is the identity outside a ball keeps the ball. -/
theorem norm_symm_le_iff {φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space} {R : ℝ}
    (h : ∀ q, R < ‖q‖ → φ q = q) {q : Space} : ‖φ.symm q‖ ≤ R ↔ ‖q‖ ≤ R := by
  rw [← not_iff_not, not_le, not_le]
  constructor <;> intro hq
  · have h1 := h _ hq
    rwa [← h1, φ.apply_symm_apply] at hq
  · rwa [← h q hq, φ.symm_apply_apply]

/-- Near an end a map stays in a ball that is slightly larger than that of the cylinder. -/
theorem IsAsymptoticToCylinder.eventually_norm_le {u U : ℂ → Phase} {a σ R : ℝ}
    (h : IsAsymptoticToCylinder u a σ U) (hU : ∀ w ∈ endStrip, ‖(U w).1‖ ≤ R) {l : Filter ℂ}
    (hl : Tendsto (fun z => Complex.log (z - a)) l (stripEnd σ)) (hl' : ∀ᶠ z in l, z ≠ (a : ℂ))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ z in l, ‖(u z).1‖ ≤ R + ε := by
  obtain ⟨s, -, hg⟩ := h
  have h1 := hg.tendsto.1.fst_nhds.norm
  rw [Prod.fst_zero, norm_zero] at h1
  filter_upwards [hl.eventually (h1.eventually_lt_const hε),
    hl.eventually (mem_inf_of_right (mem_principal_self _)), hl'] with z h2 h3 h4
  rw [Complex.exp_log (sub_ne_zero.2 h4), add_sub_cancel] at h2
  linarith [hU _ h3, norm_sub_norm_le (u z).1 (U (Complex.log (z - a))).1]

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}

/-- **The discs of a cobordism** stay in a ball that contains the lower knot and point and outside
which nothing changes. -/
theorem Cobordism.norm_disc_le (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) {R : ℝ} (hR : 0 ≤ R)
    (hfar : ∀ x : Phase, x.2 ≠ 0 → R < ‖x.1‖ → C.map x.1 = x.1 ∧
      ∀ v : Phase, C.acs x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1)))
    (hL : ∀ x ∈ conormalCone K₀ ∪ fibreCone p₀, ‖x.1‖ ≤ R) (D : C.Disc) {z : ℂ}
    (hz : z ∈ puncturedHalf D.puncture) : ‖(D.toFun z).1‖ ≤ R := by
  obtain ⟨e, he⟩ := exists_ne (0 : Space)
  have hφ {q : Space} : ‖C.map.symm q‖ ≤ R ↔ ‖q‖ ≤ R :=
    norm_symm_le_iff fun q hq => (hfar (q, e) he hq).1
  have hL₁ : ∀ x ∈ conormalCone K₁ ∪ fibreCone p₁, ‖x.1‖ ≤ R := fun x hx => hφ.1 <|
    hL (cotangentLift C.map.symm x) <| by
      rwa [← C.preimage_union, mem_preimage, cotangentLift_apply_symm]
  have hup (c : LinkChord K₁ p₁) (b : Bool) : ∀ w ∈ endStrip, ‖(C.upperCylinder c b w).1‖ ≤ R :=
    fun w hw => hφ.2 (norm_stripCylinder_le hL₁ (.ofLinkChord c, b) hw)
  have hZ (z : ℂ) : (∀ a ∈ Finset.univ.image D.puncture, z ≠ (a : ℂ)) ↔
    ∀ i, z ≠ (D.puncture i : ℂ) := by simp
  refine norm_le_of_standard (T := ⟨C.acs, 0⟩) hR hL (fun x hx hxR => (hfar x hx hxR).2)
    (Z := Finset.univ.image D.puncture) (by simpa only [hZ] using D.isDisc.isCurve)
    (fun ε hε => ?_) (fun a ha ε hε => ?_) z hz.1 ((hZ z).2 hz.2)
  · exact D.isDisc.asymptotic_top.eventually_norm_le (hup _ _) (by simpa using tendsto_log_infinity)
      ((eventually_ne_cobounded _).filter_mono inf_le_left) hε
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    refine (D.isDisc.asymptotic i).eventually_norm_le (fun w hw => ?_) (tendsto_log_sub _)
      (eventually_mem_nhdsWithin.mono fun z hz => hz.2) hε
    rcases D.chord i with c | c
    exacts [norm_stripCylinder_le hL (.ofLinkChord c, false) hw, hup c true w hw]

end KnotContact

end
