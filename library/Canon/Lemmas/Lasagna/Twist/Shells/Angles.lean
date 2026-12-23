/-
Angles of functions on surfaces made of annuli and discs.
-/
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Lifting

/-!
# Angles relative to a boundary

A set has angles relative to a part of it if each of its points is joined within it to the part
and every nowhere zero function on it that is `1` on the part has a continuous angle.  So it is
for a union of annuli and discs with ends in the part: for finitely many periodic maps of strips
that meet nowhere else.

## Main definitions and results

* `Lasagna.HasAngles C B`: the property.
* `Lasagna.HasAngles.image`: it passes to homeomorphic images.
* `Lasagna.hasAngles_of_periodic`: unions of periodic strips have it.
-/

open Set Function
open scoped Topology

noncomputable section

namespace Lasagna

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The set `C` has angles relative to `B`: every point of `C` lies in a connected part of it that
meets `B`, and every continuous function on `C` without zeros that is `1` on `B` has a continuous
angle. -/
structure HasAngles (C B : Set X) : Prop where
  /-- Every point is joined to `B`. -/
  meets : ∀ x ∈ C, ∃ P ⊆ C, IsPreconnected P ∧ x ∈ P ∧ (P ∩ B).Nonempty
  /-- Functions without zeros have angles. -/
  exists_angle : ∀ f : X → ℂ, ContinuousOn f C → (∀ x ∈ C, f x ≠ 0) → (∀ x ∈ B, f x = 1) →
    ∃ θ : X → ℝ, ContinuousOn θ C ∧ ∀ x ∈ C,
      (f x).re = ‖f x‖ * Real.cos (θ x) ∧ (f x).im = ‖f x‖ * Real.sin (θ x)

/-- Angles pass to the image of a compact set under a continuous injection. -/
theorem HasAngles.image [T2Space Y] [Nonempty X] {C B : Set X} (h : HasAngles C B)
    (hC : IsCompact C) {g : X → Y} (hg : ContinuousOn g C) (hi : InjOn g C) :
    HasAngles (g '' C) (g '' B) := by
  refine ⟨?_, fun f hf h0 h1 => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨P, hPC, hP, hxP, y, hy, hyB⟩ := h.meets x hx
    exact ⟨g '' P, image_mono hPC, hP.image g (hg.mono hPC), mem_image_of_mem g hxP, g y,
      mem_image_of_mem g hy, mem_image_of_mem g hyB⟩
  · obtain ⟨θ, hθ, hfθ⟩ := h.exists_angle (f ∘ g) (hf.comp hg (mapsTo_image g C))
      (fun x hx => h0 _ (mem_image_of_mem g hx)) fun x hx => h1 _ (mem_image_of_mem g hx)
    have hinv : ∀ x ∈ C, invFunOn g C (g x) = x := hi.leftInvOn_invFunOn
    have hinvc : ContinuousOn (invFunOn g C) (g '' C) := by
      refine (continuousOn_iff_isClosed).2 fun F hF => ⟨g '' (C ∩ F),
        ((hC.inter_right hF).image_of_continuousOn (hg.mono inter_subset_left)).isClosed, ?_⟩
      ext y
      constructor
      · rintro ⟨hy, x, hx, rfl⟩
        rw [mem_preimage, hinv x hx] at hy
        exact ⟨mem_image_of_mem g ⟨hx, hy⟩, mem_image_of_mem g hx⟩
      · rintro ⟨⟨x, ⟨hx, hxF⟩, rfl⟩, hy⟩
        exact ⟨by rw [mem_preimage, hinv x hx]; exact hxF, hy⟩
    refine ⟨θ ∘ invFunOn g C, hθ.comp hinvc fun y hy => invFunOn_mem hy, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    simp only [comp_apply, hinv x hx]
    exact hfθ x hx

/-- A function without zeros on the plane has a continuous angle. -/
theorem exists_angle_plane {f : ℝ × ℝ → ℂ} (hf : Continuous f) (h0 : ∀ p, f p ≠ 0) :
    ∃ θ : ℝ × ℝ → ℝ, Continuous θ ∧ ∀ p,
      (f p).re = ‖f p‖ * Real.cos (θ p) ∧ (f p).im = ‖f p‖ * Real.sin (θ p) := by
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨f, hf⟩ (a₀ := (0, 0)) (e₀ := Complex.log (f (0, 0))) (Complex.exp_log (h0 _)) fun p => h0 p
  refine ⟨fun p => (F p).im, Complex.continuous_im.comp F.continuous, fun p => ?_⟩
  have h1 : Complex.exp (F p) = f p := congrFun hF p
  rw [← h1, Complex.norm_exp, Complex.exp_re, Complex.exp_im]
  exact ⟨rfl, rfl⟩

/-- The angle of a product of a positive number with `1` is a multiple of `2π`. -/
theorem cos_eq_one_of_eq_one {z : ℂ} {a : ℝ} (hz : z = 1) (h : z.re = ‖z‖ * Real.cos a) :
    Real.cos a = 1 := by
  simpa [hz] using h.symm

/-- A continuous function whose values have cosine `1` is constant on the line. -/
theorem eq_of_cos_eq_one {φ : ℝ → ℝ} (hφ : Continuous φ) (h : ∀ t, Real.cos (φ t) = 1) (s t : ℝ) :
    φ s = φ t := by
  have hk : ∀ t, ∃ k : ℤ, (k : ℝ) * (2 * Real.pi) = φ t := fun t =>
    (Real.cos_eq_one_iff (φ t)).1 (h t)
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  by_contra hne
  obtain ⟨a, ha⟩ := hk s
  obtain ⟨b, hb⟩ := hk t
  -- between two values lies a number with another cosine
  have key : ∀ x y : ℝ, ∀ i j : ℤ, (i : ℝ) * (2 * Real.pi) = φ x → (j : ℝ) * (2 * Real.pi) = φ y →
      i < j → False := fun x y i j hi hj hij => by
    have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    have hmem : φ x + Real.pi ∈ uIcc (φ x) (φ y) := by
      refine Icc_subset_uIcc ⟨by linarith [Real.pi_pos], ?_⟩
      rw [← hi, ← hj]
      nlinarith [Real.pi_pos]
    obtain ⟨r, -, hr⟩ := intermediate_value_uIcc hφ.continuousOn hmem
    have := h r
    rw [hr, Real.cos_add_pi, ← hi, Real.cos_int_mul_two_pi] at this
    norm_num at this
  rcases lt_trichotomy a b with h' | h' | h'
  · exact key s t a b ha hb h'
  · exact hne (by rw [← ha, ← hb, h'])
  · exact key t s b a hb ha h'

variable [T2Space X] {κ : Type*} [Finite κ] {P : κ → ℝ × ℝ → X} {a b T : ℝ} {C B : Set X}

/-- **Periodic strips have angles.**  A set is made of finitely many continuous maps of the strip
`ℝ × [a, b]` of period `T`, which identify only the parameters that differ by periods; each has a
line in `B`. -/
theorem hasAngles_of_periodic (hab : a ≤ b) (hT : 0 < T)
    (hP : ∀ α, ContinuousOn (P α) (univ ×ˢ Icc a b))
    (hper : ∀ α t, ∀ u ∈ Icc a b, P α (t + T, u) = P α (t, u))
    (hC : C = ⋃ α, P α '' (univ ×ˢ Icc a b))
    (hinj : ∀ α β t s, ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, P α (t, u) = P β (s, v) →
      α = β ∧ u = v ∧ ∃ k : ℤ, t = s + k * T)
    (hB : ∀ α, ∃ u₀ ∈ Icc a b, ∀ t, P α (t, u₀) ∈ B) : HasAngles C B := by
  classical
  have hPC : ∀ α t, ∀ u ∈ Icc a b, P α (t, u) ∈ C := fun α t u hu => by
    rw [hC]
    exact mem_iUnion.2 ⟨α, mem_image_of_mem _ ⟨mem_univ t, hu⟩⟩
  refine ⟨fun x hx => ?_, fun f hf h0 h1 => ?_⟩
  · rw [hC] at hx
    obtain ⟨α, ⟨t, u⟩, hu, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨u₀, hu₀, hu₀B⟩ := hB α
    refine ⟨P α '' (univ ×ˢ Icc a b), hC ▸ subset_iUnion (fun α => P α '' (univ ×ˢ Icc a b)) α,
      (isPreconnected_univ.prod isPreconnected_Icc).image _ (hP α), mem_image_of_mem _ hu,
      P α (t, u₀), mem_image_of_mem _ ⟨mem_univ t, hu₀⟩, hu₀B t⟩
  -- an angle on each strip
  let cl : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, (projIcc a b hab p.2 : ℝ))
  have hcl : ∀ p, cl p ∈ (univ : Set ℝ) ×ˢ Icc a b := fun p => ⟨mem_univ _, Subtype.coe_prop _⟩
  have hclc : Continuous cl :=
    continuous_fst.prodMk (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
  have hPcl : ∀ α, Continuous fun p => P α (cl p) := fun α => (hP α).comp_continuous hclc hcl
  have hmem : ∀ α p, P α (cl p) ∈ C := fun α p => hPC α _ _ (hcl p).2
  choose g hg hfg using fun α => exists_angle_plane (f := fun p => f (P α (cl p)))
    (hf.comp_continuous (hPcl α) (hmem α)) fun p => h0 _ (hmem α p)
  have hclu : ∀ t, ∀ u ∈ Icc a b, cl (t, u) = (t, u) := fun t u hu => by
    simp [cl, projIcc_of_mem hab hu]
  -- it is periodic
  have hper' : ∀ α t, ∀ u ∈ Icc a b, g α (t + T, u) = g α (t, u) := fun α t u hu => by
    obtain ⟨u₀, hu₀, hu₀B⟩ := hB α
    have hline : ∀ s s', g α (s, u₀) = g α (s', u₀) := fun s s' =>
      eq_of_cos_eq_one (φ := fun s => g α (s, u₀))
        ((hg α).comp (continuous_id.prodMk continuous_const))
        (fun s => cos_eq_one_of_eq_one (h1 _ (hu₀B s)) (by
          simpa [hclu s u₀ hu₀] using (hfg α (s, u₀)).1)) s s'
    have hdiff : ∀ v, Real.cos (g α (t + T, (projIcc a b hab v : ℝ)) -
        g α (t, (projIcc a b hab v : ℝ))) = 1 := fun v => by
      set w : ℝ := (projIcc a b hab v : ℝ)
      have hw : w ∈ Icc a b := Subtype.coe_prop _
      have e : P α (cl (t + T, w)) = P α (cl (t, w)) := by
        rw [hclu _ _ hw, hclu _ _ hw, hper α t w hw]
      have h₁ := hfg α (t + T, w)
      have h₂ := hfg α (t, w)
      simp only [e] at h₁
      have hn : ‖f (P α (cl (t, w)))‖ ≠ 0 := norm_ne_zero_iff.2 (h0 _ (hmem α _))
      rw [Real.cos_sub, mul_left_cancel₀ hn (h₁.1.symm.trans h₂.1),
        mul_left_cancel₀ hn (h₁.2.symm.trans h₂.2)]
      linarith [Real.cos_sq_add_sin_sq (g α (t, w))]
    have hc : Continuous fun v : ℝ => g α (t + T, (projIcc a b hab v : ℝ)) -
        g α (t, (projIcc a b hab v : ℝ)) :=
      ((hg α).comp (continuous_const.prodMk (continuous_subtype_val.comp continuous_projIcc))).sub
        ((hg α).comp (continuous_const.prodMk (continuous_subtype_val.comp continuous_projIcc)))
    have h := eq_of_cos_eq_one hc hdiff u u₀
    simp only [projIcc_of_mem hab hu, projIcc_of_mem hab hu₀] at h
    linarith [hline (t + T) t]
  have hint : ∀ α, ∀ k : ℤ, ∀ t, ∀ u ∈ Icc a b, g α (t + k * T, u) = g α (t, u) := by
    intro α k t u hu
    exact (Function.Periodic.int_mul (f := fun s => g α (s, u)) (fun s => hper' α s u hu) k) t
  -- the angle on the set
  have hex : ∀ x ∈ C, ∃ r, ∀ α t, ∀ u ∈ Icc a b, P α (t, u) = x → g α (t, u) = r := fun x hx => by
    rw [hC] at hx
    obtain ⟨α, ⟨t, u⟩, hu, rfl⟩ := mem_iUnion.1 hx
    refine ⟨g α (t, u), fun β s v hv e => ?_⟩
    obtain ⟨rfl, rfl, k, rfl⟩ := hinj β α s t v hv u hu.2 e
    exact hint β k t v hv
  choose! θ hθ using hex
  refine ⟨θ, ?_, fun x hx => ?_⟩
  · rw [hC]
    have hK : ∀ α, IsCompact (P α '' (univ ×ˢ Icc a b)) ∧
        P α '' (univ ×ˢ Icc a b) = P α '' (Icc 0 T ×ˢ Icc a b) := fun α => by
      have e : P α '' (univ ×ˢ Icc a b) = P α '' (Icc 0 T ×ˢ Icc a b) := by
        refine Subset.antisymm ?_ (image_mono (prod_mono (subset_univ _) le_rfl))
        rintro _ ⟨⟨t, u⟩, ⟨-, hu⟩, rfl⟩
        obtain ⟨s, hs, he⟩ := (show Function.Periodic (fun t => P α (t, u)) T from
          fun t => hper α t u hu).exists_mem_Ico₀ hT t
        exact ⟨(s, u), ⟨Ico_subset_Icc_self hs, hu⟩, he.symm⟩
      exact ⟨e ▸ (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        ((hP α).mono (prod_mono (subset_univ _) le_rfl)), e⟩
    have hcl' : ∀ α, ContinuousOn θ (P α '' (univ ×ˢ Icc a b)) := fun α => by
      rw [(hK α).2, continuousOn_iff_continuous_domRestrict]
      let D : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc a b
      have : CompactSpace D := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
      let q : D → P α '' D := fun p => ⟨P α p, mem_image_of_mem _ p.2⟩
      have hq : Continuous q :=
        (((hP α).mono (prod_mono (subset_univ _) le_rfl)).domRestrict).subtype_mk _
      have hqs : Surjective q := fun ⟨y, p, hp, e⟩ => ⟨⟨p, hp⟩, Subtype.ext e⟩
      rw [(hq.isClosedMap.isQuotientMap hq hqs).continuous_iff]
      refine ((hg α).comp continuous_subtype_val).congr fun p => ?_
      exact hθ _ (hPC α _ _ p.2.2) α p.1.1 p.1.2 p.2.2 rfl
    exact LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _)
      (fun α => (hK α).1.isClosed) hcl'
  · rw [hC] at hx
    obtain ⟨α, ⟨t, u⟩, ⟨-, hu⟩, rfl⟩ := mem_iUnion.1 hx
    rw [← hθ _ (hPC α t u hu) α t u hu rfl]
    simpa [hclu t u hu] using hfg α (t, u)

end Lasagna

end
