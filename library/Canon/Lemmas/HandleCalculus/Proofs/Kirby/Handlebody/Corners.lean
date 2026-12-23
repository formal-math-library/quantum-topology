/-
Coordinates at the tori where two faces of the handlebody meet.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Handlebody.Body
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Handlebody.CornerMove

/-!
# The corners of the handlebody

The corners of the body of a thickening are one torus for each handle and one for each dot.  With
a radius `δ` that is good for the body, the coordinates with the two radii pushed by the factor
`δ` towards `1` are disjoint local diffeomorphisms of the boxes about the tori, in which the body
is `1 ≤ ‖a‖ ∨ ‖b‖ ≤ 1` for a handle and `‖a‖ ≤ 1 ≤ ‖b‖` for a dot.

## Main definitions

* `Handlebody.cornerStretch`: the change of the radii.
* `Handlebody.Thickening.cornerCoords`, `Handlebody.cornerSign`: the coordinates and the side of
  the body.

## Main results

* `Handlebody.Thickening.cornerCoords_spec`: the coordinates are local diffeomorphisms, disjoint,
  and
  show the body.
* `Handlebody.roundCorner_sign_iff`: the side after rounding.
-/

noncomputable section

open Set Metric Filter Function Module
open scoped Manifold ContDiff Topology

open Kirby

namespace HandleCalculus.Handlebody

/-- A map of a vector space with a smooth left inverse near a point, into a space of the same
dimension, is a local diffeomorphism there. -/
theorem isLocalDiffeomorphAt_of_leftInverse {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
    (hV : finrank ℝ V = finrank ℝ V') {F : V → V'} {G : V' → V} {q : V}
    (hF : ∀ᶠ y in 𝓝 q, ContDiffAt ℝ ∞ F y) (hG : ContDiffAt ℝ ∞ G (F q))
    (hGF : G ∘ F =ᶠ[𝓝 q] id) : IsLocalDiffeomorphAt 𝓘(ℝ, V) 𝓘(ℝ, V') ∞ F q := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  have : CompleteSpace V' := FiniteDimensional.complete ℝ V'
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (hF.mono fun y hy => hy.contMDiffAt) ?_
  have hid := ((hG.differentiableAt (by simp)).hasFDerivAt.comp q
    (hF.self_of_nhds.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hGF.symm
  have hinj : Injective (fderiv ℝ F q) := fun v w e => by
    have h1 := hid.unique (hasFDerivAt_id q)
    rw [← ContinuousLinearMap.id_apply (R₁ := ℝ) v, ← ContinuousLinearMap.id_apply (R₁ := ℝ) w,
      ← h1]
    exact congrArg (fderiv ℝ G (F q)) e
  rw [mfderiv_eq_fderiv]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ F q).toLinearMap) hV).1 hinj⟩

/-- The radius of a complex number pushed by the factor `δ` towards `1`. -/
def radialStretch (δ : ℝ) (a : ℂ) : ℂ := ((1 + δ * (‖a‖ - 1)) * ‖a‖⁻¹) • a

/-- Both radii pushed by the factor `δ` towards `1`. -/
def cornerStretch (δ : ℝ) (q : ℂ × ℂ) : ℂ × ℂ := (radialStretch δ q.1, radialStretch δ q.2)

/-- The new radius. -/
theorem norm_radialStretch {δ : ℝ} {a : ℂ} (ha : a ≠ 0) (h : 0 ≤ 1 + δ * (‖a‖ - 1)) :
    ‖radialStretch δ a‖ = 1 + δ * (‖a‖ - 1) := by
  rw [radialStretch, norm_smul, norm_mul, norm_inv, norm_norm, Real.norm_of_nonneg h, mul_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 ha), mul_one]

/-- The change of the radius is smooth off `0`. -/
theorem contDiffAt_radialStretch (δ : ℝ) {a : ℂ} (ha : a ≠ 0) :
    ContDiffAt ℝ ∞ (radialStretch δ) a :=
  ((contDiffAt_const.add (contDiffAt_const.mul ((contDiffAt_norm ℝ ha).sub
    contDiffAt_const))).mul ((contDiffAt_norm ℝ ha).inv (norm_ne_zero_iff.2 ha))).smul
      contDiffAt_id

/-- The inverse factor undoes the change. -/
theorem radialStretch_inv {δ : ℝ} (hδ : δ ≠ 0) {a : ℂ} (ha : a ≠ 0)
    (h : 0 < 1 + δ * (‖a‖ - 1)) : radialStretch δ⁻¹ (radialStretch δ a) = a := by
  rw [radialStretch, norm_radialStretch ha h.le, add_sub_cancel_left, inv_mul_cancel_left₀ hδ,
    add_sub_cancel, radialStretch, smul_smul]
  rw [show ‖a‖ * (1 + δ * (‖a‖ - 1))⁻¹ * ((1 + δ * (‖a‖ - 1)) * ‖a‖⁻¹) = 1 by
    have := norm_ne_zero_iff.2 ha
    field_simp, one_smul]

/-- In a box about the torus the radii come within `δ` of `1`, and stay on their side of it. -/
theorem cornerStretch_mem {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {q : ℂ × ℂ}
    (hq : q ∈ torusBox) :
    (|‖(cornerStretch δ q).1‖ - 1| < δ ∧ |‖(cornerStretch δ q).2‖ - 1| < δ) ∧
      (‖(cornerStretch δ q).1‖ ≤ 1 ↔ ‖q.1‖ ≤ 1) ∧ (1 ≤ ‖(cornerStretch δ q).1‖ ↔ 1 ≤ ‖q.1‖) ∧
      (‖(cornerStretch δ q).2‖ ≤ 1 ↔ ‖q.2‖ ≤ 1) ∧ (1 ≤ ‖(cornerStretch δ q).2‖ ↔ 1 ≤ ‖q.2‖) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_torusBox_iff.1 hq
  have key : ∀ a : ℂ, 1 / 2 < ‖a‖ → ‖a‖ < 3 / 2 →
      |‖radialStretch δ a‖ - 1| < δ ∧ (‖radialStretch δ a‖ ≤ 1 ↔ ‖a‖ ≤ 1) ∧
        (1 ≤ ‖radialStretch δ a‖ ↔ 1 ≤ ‖a‖) := fun a ha hb => by
    rw [norm_radialStretch (norm_pos_iff.1 (by linarith)) (by nlinarith), add_sub_cancel_left,
      abs_mul, abs_of_pos hδ]
    exact ⟨mul_lt_of_lt_one_right hδ (abs_lt.2 ⟨by linarith, by linarith⟩),
      ⟨fun h => by nlinarith, fun h => by nlinarith⟩, fun h => by nlinarith, fun h => by nlinarith⟩
  exact ⟨⟨(key _ h1 h2).1, (key _ h3 h4).1⟩, (key _ h1 h2).2.1, (key _ h1 h2).2.2,
    (key _ h3 h4).2⟩

/-- The change of the radii is injective in a box about the torus and a local diffeomorphism. -/
theorem cornerStretch_spec {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    InjOn (cornerStretch δ) torusBox ∧ ∀ q ∈ torusBox,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (cornerStretch δ) q := by
  have hpos : ∀ q ∈ torusBox, (q.1 ≠ 0 ∧ q.2 ≠ 0) ∧
      0 < 1 + δ * (‖q.1‖ - 1) ∧ 0 < 1 + δ * (‖q.2‖ - 1) := fun q hq => by
    obtain ⟨⟨h1, -⟩, h3, -⟩ := mem_torusBox_iff.1 hq
    exact ⟨⟨norm_pos_iff.1 (by linarith), norm_pos_iff.1 (by linarith)⟩, by nlinarith,
      by nlinarith⟩
  have hinv : ∀ q ∈ torusBox, cornerStretch δ⁻¹ (cornerStretch δ q) = q :=
    fun q hq => Prod.ext (radialStretch_inv hδ.ne' (hpos q hq).1.1 (hpos q hq).2.1)
      (radialStretch_inv hδ.ne' (hpos q hq).1.2 (hpos q hq).2.2)
  refine ⟨fun q hq q' hq' e => by rw [← hinv q hq, e, hinv q' hq'], fun q hq => ?_⟩
  have hsm : ∀ (δ : ℝ) (p : ℂ × ℂ), p.1 ≠ 0 → p.2 ≠ 0 → ContDiffAt ℝ ∞ (cornerStretch δ) p :=
    fun δ p h1 h2 => ((contDiffAt_radialStretch δ h1).comp p contDiffAt_fst).prodMk
      ((contDiffAt_radialStretch δ h2).comp p contDiffAt_snd)
  have hne : ∀ a : ℂ, a ≠ 0 → 0 < 1 + δ * (‖a‖ - 1) → radialStretch δ a ≠ 0 := fun a ha h =>
    norm_pos_iff.1 (by rwa [norm_radialStretch ha h.le])
  refine isLocalDiffeomorphAt_of_leftInverse rfl ?_ (hsm δ⁻¹ _
    (hne _ (hpos q hq).1.1 (hpos q hq).2.1) (hne _ (hpos q hq).1.2 (hpos q hq).2.2)) ?_
  · filter_upwards [isOpen_torusBox.mem_nhds hq] with p hp
    exact hsm δ p (hpos p hp).1.1 (hpos p hp).1.2
  · filter_upwards [isOpen_torusBox.mem_nhds hq] with p hp using hinv p hp

/-- The coordinates of a dot are a local diffeomorphism over the open unit disc. -/
theorem isLocalDiffeomorphAt_dotCoords {a : ℂ} {ε : ℝ} (hε : 0 < ε) {q : ℂ × ℂ}
    (hw : ‖a + ε * q.2‖ < 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ (dotCoords a ε) q := by
  let G : EuclideanSpace ℝ (Fin 4) → ℂ × ℂ := fun p =>
    (((√(1 - ‖secondCoord p‖ ^ 2))⁻¹ : ℝ) • firstCoord p,
      ((ε⁻¹ : ℝ) : ℂ) * (secondCoord p - a))
  have ho : IsOpen {y : ℂ × ℂ | ‖a + ε * y.2‖ < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have hpos : ∀ y : ℂ × ℂ, ‖a + ε * y.2‖ < 1 → (0 : ℝ) < 1 - ‖a + ε * y.2‖ ^ 2 := fun y hy => by
    nlinarith [norm_nonneg (a + ε * y.2)]
  refine isLocalDiffeomorphAt_of_leftInverse
    (by rw [finrank_prod, Complex.finrank_real_complex, finrank_euclideanSpace_fin]) (G := G)
    ?_ ?_ ?_
  · filter_upwards [ho.mem_nhds hw] with y hy
    exact (contDiffAt_overDisc (q := (y.1, a + ε * y.2)) hy).comp y
      (contDiffAt_fst.prodMk (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_snd)))
  · have hs : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 4) => √(1 - ‖secondCoord p‖ ^ 2))
        (dotCoords a ε q) :=
      (contDiffAt_const.sub (Straightening.contDiff_secondCoord.contDiffAt.norm_sq ℝ)).sqrt
        (hpos q hw).ne'
    exact ((hs.inv (Real.sqrt_pos.2 (hpos q hw)).ne').smul
      Straightening.contDiff_firstCoord.contDiffAt).prodMk
        (contDiffAt_const.mul (Straightening.contDiff_secondCoord.contDiffAt.sub contDiffAt_const))
  · filter_upwards [ho.mem_nhds hw] with y hy
    refine Prod.ext ?_ ?_
    · simp only [comp_apply, G, id, dotCoords, secondCoord_overDisc, firstCoord_overDisc]
      rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
        inv_mul_cancel₀ (Real.sqrt_pos.2 (hpos y hy)).ne', Complex.ofReal_one, one_mul]
    · simp only [comp_apply, G, id, secondCoord_dotCoords, add_sub_cancel_left]
      rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hε.ne', Complex.ofReal_one, one_mul]

/-- `1` for the torus of a handle and `-1` for that of a dot. -/
def cornerSign {ι κ : Type*} : ι ⊕ κ → ℝ := Sum.elim (fun _ => 1) fun _ => -1

/-- After rounding the side of the body is given by the profile. -/
theorem roundCorner_sign_iff {ι κ : Type*} (i : ι ⊕ κ) (q : ℂ × ℂ) :
    0 ≤ cornerSign i * (HandleRounding.wCoord (HandleRounding.roundCorner q) +
        CornerRounding.profile (HandleRounding.uCoord (HandleRounding.roundCorner q))) ↔
      0 ≤ cornerSign i * (HandleRounding.wCoord q + |HandleRounding.uCoord q|) := by
  rw [HandleRounding.wCoord_roundCorner, HandleRounding.uCoord_roundCorner]
  set u := HandleRounding.uCoord q
  set w := HandleRounding.wCoord q
  rcases i with i | i
  · simp only [cornerSign, Sum.elim_inl, one_mul]
    exact CornerRounding.zero_le_lift_add_profile_iff u w
  · simp only [cornerSign, Sum.elim_inr, neg_mul, one_mul, neg_nonneg]
    have h1 := CornerRounding.lift_neg_abs u
    have h2 := (CornerRounding.strictMono_lift u).le_iff_le (a := w) (b := -|u|)
    rw [h1] at h2
    constructor
    · intro h
      linarith [h2.1 (by linarith)]
    · intro h
      linarith [h2.2 (by linarith)]

/-- The corner of a handle in the two radii and the corner of a dot in the two radii. -/
theorem cornerSign_iff {ι κ : Type*} (q : ℂ × ℂ) :
    (∀ i : ι, 0 ≤ cornerSign (Sum.inl i : ι ⊕ κ) * (HandleRounding.wCoord q +
        |HandleRounding.uCoord q|) ↔ 1 ≤ ‖q.1‖ ∨ ‖q.2‖ ≤ 1) ∧
      ∀ i : κ, 0 ≤ cornerSign (Sum.inr i : ι ⊕ κ) * (HandleRounding.wCoord q +
        |HandleRounding.uCoord q|) ↔ ‖q.1‖ ≤ 1 ∧ 1 ≤ ‖q.2‖ := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · simp only [cornerSign, Sum.elim_inl, one_mul]
    exact HandleRounding.zero_le_wCoord_add_abs_iff q
  · simp only [cornerSign, Sum.elim_inr, neg_mul, one_mul, neg_nonneg]
    unfold HandleRounding.wCoord HandleRounding.uCoord
    rcases abs_cases (‖q.1‖ + ‖q.2‖ - 2) with ⟨e, he⟩ | ⟨e, he⟩ <;> rw [e] <;>
      exact ⟨fun h => ⟨by linarith, by linarith⟩, fun h => by linarith [h.1, h.2]⟩

variable {n m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {T : Knot.Tube L} {f : Fin m ↪ Fin n} {S : Set ℂ} {ε δ : ℝ}

namespace Thickening

variable (Θ : Thickening T f)

/-- The coordinates at the corners: one torus for each handle and one for each centre of a dot. -/
def cornerCoords (S : Set ℂ) (ε δ : ℝ) : Fin m ⊕ S → ℂ × ℂ → Θ.space.carrier :=
  Sum.elim (fun j q => Θ.handle j (cornerStretch δ q))
    fun a q => Θ.ball (dotCoords a ε (cornerStretch δ q))

/-- The coordinates at the corners are local diffeomorphisms with disjoint images, and show the
body. -/
theorem cornerCoords_spec (h : IsHollowData T f S ε) (hr : IsHollowRadius T f S ε δ) :
    (∀ i, ∀ q ∈ torusBox,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ (Θ.cornerCoords S ε δ i) q) ∧
    (∀ i i', ∀ q ∈ torusBox, ∀ q' ∈ torusBox,
      Θ.cornerCoords S ε δ i q = Θ.cornerCoords S ε δ i' q' → i = i' ∧ q = q') ∧
    ∀ i, ∀ q ∈ torusBox, Θ.cornerCoords S ε δ i q ∈ Θ.body S ε ↔
      0 ≤ cornerSign i * (HandleRounding.wCoord q + |HandleRounding.uCoord q|) := by
  have hδ1 : δ ≤ 1 := hr.le.trans (by norm_num)
  obtain ⟨hinj, hld⟩ := cornerStretch_spec hr.pos hδ1
  have hbox : ∀ q ∈ torusBox, cornerStretch δ q ∈ handleBox := fun q hq => by
    obtain ⟨⟨h1, h2⟩, -⟩ := cornerStretch_mem hr.pos hδ1 hq
    constructor <;> rw [mem_ball_zero_iff] <;>
      linarith [(abs_lt.1 h1).2, (abs_lt.1 h2).2, hr.le]
  have hdot : ∀ a ∈ S, ∀ q ∈ torusBox,
      dotCoords a ε (cornerStretch δ q) ∈ Metric.ball 0 (5 / 4) ∧
        ‖secondCoord (dotCoords a ε (cornerStretch δ q)) - a‖ < ε + δ ∧
        ‖a + ε * (cornerStretch δ q).2‖ < 1 := fun a ha q hq => by
    obtain ⟨⟨h1, h2⟩, -⟩ := cornerStretch_mem hr.pos hδ1 hq
    obtain ⟨-, hε, hin, -⟩ := h.isDotConfiguration
    have hw : ‖(ε : ℂ) * (cornerStretch δ q).2‖ < ε + δ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
      nlinarith [mul_lt_mul_of_pos_left (abs_lt.1 h2).2 hε,
        mul_le_of_le_one_left hr.pos.le (show ε ≤ 1 by linarith [hin a ha, norm_nonneg a])]
    refine ⟨(Θ.ball_dotCoords_mem_body_iff hr h ha h1 h2).1, ?_, ?_⟩
    · rwa [secondCoord_dotCoords, add_sub_cancel_left]
    · linarith [norm_add_le a (ε * (cornerStretch δ q).2), hr.inside a ha]
  have hmix : ∀ j (a : S), ∀ q ∈ torusBox, ∀ q' ∈ torusBox,
      Θ.handle j (cornerStretch δ q) ≠ Θ.ball (dotCoords a ε (cornerStretch δ q')) := by
    intro j a q hq q' hq' e
    obtain ⟨-, e'⟩ := (Θ.ball_eq_handle_iff j _ (hdot a a.2 q' hq').1 _ (hbox q hq)).1 e.symm
    obtain ⟨⟨h1, h2⟩, -⟩ := cornerStretch_mem hr.pos hδ1 hq
    have := hr.collar j _ h1 (by linarith [(abs_lt.1 h2).2, hr.le]) a a.2
    rw [e'] at this
    linarith [(hdot a a.2 q' hq').2.1]
  refine ⟨?_, ?_, ?_⟩
  · rintro (j | a) q hq
    · exact (hld q hq).comp (𝓡 4) _ (Θ.isLocalDiffeomorphAt_handle j _ (hbox q hq))
    · exact ((hld q hq).comp (𝓡 4) _ (isLocalDiffeomorphAt_dotCoords h.isDotConfiguration.2.1
        (hdot a a.2 q hq).2.2)).comp (𝓡 4) _
          (Θ.isLocalDiffeomorphAt_ball _ (hdot a a.2 q hq).1)
  · rintro (j | a) (j' | a') q hq q' hq' e
    · obtain ⟨rfl, e'⟩ := Θ.handle_eq j j' _ (hbox q hq) _ (hbox q' hq') e
      exact ⟨rfl, hinj hq hq' e'⟩
    · exact absurd e (hmix j a' q hq q' hq')
    · exact absurd e.symm (hmix j' a q' hq' q hq)
    · have e' := Θ.injOn_ball (hdot a a.2 q hq).1 (hdot a' a'.2 q' hq').1 e
      obtain rfl : a = a' := Subtype.ext (by
        by_contra hne
        have htri := norm_sub_le_norm_sub_add_norm_sub (a : ℂ)
          (secondCoord (dotCoords a ε (cornerStretch δ q))) (a' : ℂ)
        rw [norm_sub_rev (a : ℂ) (secondCoord _)] at htri
        nth_rw 2 [e'] at htri
        linarith [(hdot a a.2 q hq).2.1, (hdot a' a'.2 q' hq').2.1,
          hr.separated a a.2 a' a'.2 hne])
      refine ⟨rfl, hinj hq hq' ?_⟩
      have e'' := overDisc_injOn (q := ((cornerStretch δ q).1, a + ε * (cornerStretch δ q).2))
        (hdot a a.2 q hq).2.2 e'
      rw [Prod.mk.injEq] at e''
      exact Prod.ext e''.1 (mul_left_cancel₀ (Complex.ofReal_ne_zero.2
        h.isDotConfiguration.2.1.ne') (add_left_cancel e''.2))
  · rintro (j | a) q hq <;> obtain ⟨⟨h1, h2⟩, hl1, hg1, hl2, hg2⟩ :=
      cornerStretch_mem hr.pos hδ1 hq
    · rw [(cornerSign_iff q).1 j, ← hg1, ← hl2]
      exact Θ.handle_mem_body_iff hr (hbox q hq)
        (Or.inr ⟨h1, by linarith [(abs_lt.1 h2).2, hr.le]⟩)
    · rw [(cornerSign_iff q).2 a, ← hl1, ← hg2]
      exact (Θ.ball_dotCoords_mem_body_iff hr h a.2 h1 h2).2

end Thickening

end HandleCalculus.Handlebody

end
