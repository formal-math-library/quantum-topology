/-
Marked 3-manifolds that are glued again along a surface with a connected fibre of the grading.
-/
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CircleMapCover
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.MiddleCircle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.ReglueJoined
import Canon.Lemmas.Topology.CircleDegree

/-!
# Regluing along a connected fibre of the grading

Let the grading have a connected fibre on the surface of a marked 3-manifold, and let the manifold
be cut along the surface and glued again after a diffeomorphism that fixes this fibre.  The label
that makes up for the difference of the curves must cross the fibre an odd number of times.  If it
does not, the manifold is glued twice, the second time along a thin collar, with two labels that do.

## Main results

* `InstantonKnot.toFun_circleLoop_eq_neg_one_zpow`: the double cover of a map to the circle on a
  loop.
* `InstantonKnot.exists_isLabel_odd`: labels that cross the fibre an odd number of times.
* `InstantonKnot.IsSmoothlyReglued.joined_of_isConnected`: regluing with some labels.
-/

open scoped Manifold ContDiff
open Set Topology Function
open InstantonFloer.Admissible
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The value of the double cover of a map to the circle on a loop is the parity of the degree. -/
theorem toFun_circleLoop_eq_neg_one_zpow {Y : Type*} [TopologicalSpace Y] {θ : Y → ℂ}
    {δ : PathTransport Y ℤˣ}
    (hδ : ∀ (x y : Y) (p : Path x y) (φ : ℝ → ℝ), Continuous φ →
      (∀ t : unitInterval, θ (p t) = Complex.exp (2 * Real.pi * φ t * .I)) →
        δ.toFun p = (-1) ^ (⌊φ 1⌋ - ⌊φ 0⌋))
    {c : C(Circle, Y)} {E : C(Circle, Circle)} (hE : ∀ z, (E z : ℂ) = θ (c z)) :
    δ.toFun (FundamentalGroup.circleLoop c) = (-1) ^ Circle.degree E := by
  obtain ⟨F, hF⟩ := Circle.exists_lift E
  have h1 := Circle.lift_add_two_pi F.continuous hF 0
  rw [hδ _ _ _ (fun t => F (2 * Real.pi * t) / (2 * Real.pi)) (by fun_prop) fun t => ?_]
  · rw [mul_one, mul_zero, ← zero_add (2 * Real.pi), h1, zero_add, add_div,
      mul_div_cancel_right₀ _ Real.two_pi_pos.ne', Int.floor_add_intCast, add_sub_cancel_left]
  · refine (hE _).symm.trans ?_
    rw [← hF, Circle.coe_exp]
    congr 1
    push_cast
    field_simp

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {P : Set S}
  {e : S → ℂ}

section Label

variable {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [T2Space Z]
  {v : S × ℝ → Z} {θ : Z → ℂ} {δ : PathTransport Z ℤˣ}

/-- A label on which the double cover of a map to the circle is not trivial crosses the fibre an odd
number of times. -/
theorem IsLabel.odd_ncard {η : Circle → S × ℝ} (hη : IsLabel P e η) (hv : IsOpenEmbedding v)
    (hs : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ v) (hθ : IsCircleMap θ)
    (hθv : ∀ p t, θ (v (p, t)) = e p)
    (hδ : ∀ w, IsTransverseCurve (𝓡 3) θ w → HasSign δ w ((-1) ^ (w ∩ {z | θ z = 1}).ncard))
    (h : HasSign δ (v '' range η) (-1)) : Odd {z | e (η z).1 = 1}.ncard := by
  have h1 : IsTransverseCurve (𝓡 3) θ (v '' range η) := hη.isTransverseCurve hv hs fun t ht => by
    have h2 := hη.deriv_ne_zero t ((hθv _ _).symm.trans ht)
    refine angularForm_ne_zero_of_hasDerivAt_im (γ := fun s => v (η (Circle.exp s))) h2
      ((hs.contMDiff.comp (hη.contMDiff.comp contMDiff_circleExp)).mdifferentiableAt (by simp))
      (hθ.contMDiff.mdifferentiableAt (by simp)) ht ?_
    simp only [hθv]
    exact (differentiableAt_of_deriv_ne_zero h2).hasDerivAt
  have h2 : {z | e (η z).1 = 1} = v ∘ η ⁻¹' {z | θ z = 1} := ext fun z =>
    Eq.congr_left (hθv _ _).symm
  rw [h2, ← ncard_image_of_injective _ (hv.injective.comp hη.injective),
    image_preimage_eq_inter_range, range_comp, inter_comm]
  exact (neg_one_pow_eq_neg_one_iff_odd (R := ℤˣ) (by decide)).1 ((hδ _ h1).unique h)

variable [IsManifold (𝓡 2) ∞ S]

/-- A character of the double covers that is trivial where they are trivial on a surface, but not on
the double cover of a map to the circle, is the value on a label that crosses the fibre an odd
number of times. -/
theorem exists_isLabel_odd [CompactSpace S] [T2Space S] [ConnectedSpace S] (hv : IsOpenEmbedding v)
    (hs : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ v) (hθ : IsCircleMap θ)
    (hθv : ∀ p t, θ (v (p, t)) = e p)
    (hδ : ∀ w, IsTransverseCurve (𝓡 3) θ w → HasSign δ w ((-1) ^ (w ∩ {z | θ z = 1}).ncard))
    {j : C(S, Z)} (hj : ∀ p, j p = v (p, 0)) {χ : PathTransport Z ℤˣ → ℤˣ}
    (hχ : ∀ ρ ρ', χ (ρ.mul ρ') = χ ρ * χ ρ')
    (h1 : ∀ ρ, (∀ c : C(Circle, S), ρ.toFun (FundamentalGroup.circleLoop (j.comp c)) = 1) →
      χ ρ = 1) (h2 : χ δ = -1) (hP : P.Finite) (he : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ e)
    (hreg : ∀ p, e p = 1 → mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e p ≠ 0) :
    ∃ η, IsLabel P e η ∧ (∀ ρ, HasSign ρ (v '' range η) (χ ρ)) ∧
      Odd {z | e (η z).1 = 1}.ncard := by
  obtain ⟨η, hη, h3⟩ := exists_isLabel j hχ h1 hP he (fun p => hθv p 0 ▸ hθ.norm_eq_one _) hreg
  have h4 : ∀ ρ, HasSign ρ (v '' range η) (χ ρ) := fun ρ =>
    h3 ρ ⟨fun z => (η z).1, continuous_fst.comp hη.contMDiff.continuous⟩ (fun _ => rfl) ▸
      hη.hasSign hv ρ (fun _ => rfl) hj
  exact ⟨η, hη, h4, hη.odd_ncard hv hs hθ hθv hδ (h2 ▸ h4 δ)⟩

omit [T2Space Z] in
/-- A collar contains a thin collar with the same middle. -/
theorem exists_thin [IsManifold (𝓡 3) ∞ Z] {oS : Manifold.Orientation (𝓡 2) S}
    {oZ : Manifold.Orientation (𝓡 3) Z} (hv : IsOpenEmbedding v)
    (hs : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ v)
    (ho : (oS.prod Manifold3.realLine).Preserves oZ v) :
    ∃ a : ℝ → ℝ, a 0 = 0 ∧ (∀ t, |a t| < 1 / 4) ∧
      IsOpenEmbedding (fun x : S × ℝ => v (x.1, a x.2)) ∧
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (fun x : S × ℝ => v (x.1, a x.2)) ∧
      (oS.prod Manifold3.realLine).Preserves oZ (fun x => v (x.1, a x.2)) ∧
      ∀ θ, IsDual θ v → IsDual θ fun x => v (x.1, a x.2) := by
  obtain ⟨a, ha, had, ha0, has⟩ := exists_short
  have ham : StrictMono a := strictMono_of_deriv_pos had
  have h1 : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ fun x : S × ℝ => v (x.1, a x.2) :=
    isLocalDiffeomorph_comp_stretch hs (.refl _ _ _) ha had
  exact ⟨a, ha0, has, h1.isLocalHomeomorph.isOpenEmbedding_of_injective
    (hv.injective.comp (injective_id.prodMap ham.injective)), h1, fun x => (ho _).comp
    (preserves_stretch (.id oS) (f := .refl _ _ _) ha had x) ((hs _).mdifferentiableAt (by simp))
    ((isLocalDiffeomorph_stretch (.refl _ _ _) ha had x).mdifferentiableAt (by simp)),
    fun θ h => h.stretch ha.continuous ham ha0⟩

end Label

variable [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S] [ConnectedSpace S]
  {oS : Manifold.Orientation (𝓡 2) S} {f : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S} {A B : Marked} {u : S × ℝ → A.Y}
  {v : S × ℝ → B.Y} {Ψ : A.Y ≃ B.Y} {g : ℕ} {θ : B.Y → ℂ}

/-- Regluing with one label, for a character of the double covers that is not trivial on the double
cover of the grading. -/
theorem IsSmoothlyReglued.joined_of_character (hS : Surface.IsOfType S g 0 0) (hg : 0 < g)
    (hA : A.genus = g) (hB : B.genus = g)
    (h : IsSmoothlyReglued A.orientation B.orientation u v f Ψ)
    (hu : (oS.prod Manifold3.realLine).Preserves A.orientation u) (hf : oS.Preserves oS f)
    (hdu : IsDual A.surface u) (hdv : IsDual θ v) (hθ : SameClassOn univ B.surface θ)
    (hP : u ⁻¹' A.curve = P ×ˢ univ) (hfP : ∀ p ∈ P, f p = p)
    (he : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ e) (hef : ∀ p, e (f p) = e p)
    (hgu : ∀ p t, A.grading (u (p, t)) = e p)
    (hgr : SameClassOn univ B.grading (A.grading ∘ Ψ.symm)) (hc : IsConnected {p | e p = 1})
    (hs : ∀ p, e p = 1 → p ∉ P ∧ f p = p ∧ mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e p ≠ 0)
    {δ : PathTransport B.Y ℤˣ} (hδ : ∀ w, IsTransverseCurve (𝓡 3) (A.grading ∘ Ψ.symm) w →
      HasSign δ w ((-1) ^ (w ∩ {z | (A.grading ∘ Ψ.symm) z = 1}).ncard))
    {j : C(S, B.Y)} (hj : ∀ p, j p = v (p, 0)) {χ : PathTransport B.Y ℤˣ → ℤˣ}
    (hχ : ∀ ρ ρ', χ (ρ.mul ρ') = χ ρ * χ ρ')
    (hχj : ∀ ρ, (∀ c : C(Circle, S), ρ.toFun (FundamentalGroup.circleLoop (j.comp c)) = 1) →
      χ ρ = 1) (hχδ : χ δ = -1)
    (hw : ∀ ρ ε, HasSign ρ (Ψ '' A.curve) ε → HasSign ρ B.curve (ε * χ ρ)) : A.Joined B := by
  have hv := h.isOpenEmbedding_target
  have hsv := h.isLocalDiffeomorph_target
  obtain ⟨θ', h1, h2, h3, -⟩ := exists_isDual hv hsv one_pos
  obtain ⟨h4, h5, -⟩ := h.isTransverseCurve h2 h3 hdu h1 A.isTransverseCurve hP hfP
  obtain ⟨η, hη, h6, h7⟩ := exists_isLabel_odd hv hsv
    (h.isCircleMap_comp_symm ⟨A.contMDiff_grading, A.norm_grading⟩ hef hgu)
    (h.comp_symm_apply hef hgu) hδ hj hχ hχj hχδ
    (finite_of_preimage_curve hdu h.isOpenEmbedding_source.injective hP) he
    fun p hp => (hs p hp).2.2
  refine h.joined_of_isLabel hS hg hA hB hu hf hdu hdv hθ hP hfP he hef hgu hgr hη
    (.inr ⟨hc, hs, h7⟩) fun ρ ε hε => ?_
  obtain ⟨ε', hε'⟩ := exists_hasSign h4 ρ
  rw [hε.unique (hε'.union (h6 ρ) (hη.isTransverseCurve_union hv hsv h1 h4 h5).2.2)]
  exact hw ρ ε' hε'

/-- **Regluing along a connected fibre of the grading.**  The curves need to agree only for the
double covers that are trivial on the surface. -/
theorem IsSmoothlyReglued.joined_of_isConnected (hS : Surface.IsOfType S g 0 0) (hg : 0 < g)
    (hA : A.genus = g) (hB : B.genus = g)
    (h : IsSmoothlyReglued A.orientation B.orientation u v f Ψ)
    (hu : (oS.prod Manifold3.realLine).Preserves A.orientation u) (hf : oS.Preserves oS f)
    (hdu : IsDual A.surface u) (hdv : IsDual θ v) (hθ : SameClassOn univ B.surface θ)
    (hP : u ⁻¹' A.curve = P ×ˢ univ) (hfP : ∀ p ∈ P, f p = p)
    (he : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ e) (hef : ∀ p, e (f p) = e p)
    (hgu : ∀ p t, A.grading (u (p, t)) = e p)
    (hgr : SameClassOn univ B.grading (A.grading ∘ Ψ.symm)) (hc : IsConnected {p | e p = 1})
    (hs : ∀ p, e p = 1 → p ∉ P ∧ f p = p ∧ mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e p ≠ 0)
    {m : C(Circle, S)} {E : C(Circle, Circle)} (hE : ∀ z, (E z : ℂ) = e (m z))
    (hm : Odd (Circle.degree E)) {j : C(S, B.Y)} (hj : ∀ p, j p = v (p, 0))
    (hχ : ∀ ρ, (∀ c : C(Circle, S), ρ.toFun (FundamentalGroup.circleLoop (j.comp c)) = 1) →
      ∀ ε, HasSign ρ (Ψ '' A.curve) ε → HasSign ρ B.curve ε) : A.Joined B := by
  have hv := h.isOpenEmbedding_target
  have hsv := h.isLocalDiffeomorph_target
  have hG := h.isCircleMap_comp_symm ⟨A.contMDiff_grading, A.norm_grading⟩ hef hgu
  have hGv := h.comp_symm_apply hef hgu
  obtain ⟨θ', h1, h2, h3, -⟩ := exists_isDual hv hsv one_pos
  obtain ⟨h4, h5, h6⟩ := h.isTransverseCurve h2 h3 hdu h1 A.isTransverseCurve hP hfP
  obtain ⟨χ, h7, h8⟩ := exists_character h4 B.isTransverseCurve
  have h9 : ∀ ρ, (∀ c : C(Circle, S), ρ.toFun (FundamentalGroup.circleLoop (j.comp c)) = 1) →
      χ ρ = 1 := fun ρ hρ => by
    obtain ⟨ε, hε⟩ := exists_hasSign h4 ρ
    simpa using (h8 ρ ε hε).unique (hχ ρ hρ ε hε)
  obtain ⟨δ, hδ, hδ'⟩ := exists_pathTransport_of_isCircleMap hG
  rcases (Int.units_eq_one_or (χ δ)).symm with h10 | h10
  · exact h.joined_of_character hS hg hA hB hu hf hdu hdv hθ hP hfP he hef hgu hgr hc hs hδ hj h7 h9
      h10 h8
  -- a label in the class of the loop `m`
  have h11 : δ.toFun (FundamentalGroup.circleLoop (j.comp m)) = -1 := by
    rw [toFun_circleLoop_eq_neg_one_zpow hδ' (c := j.comp m) (E := E) fun z => by
      rw [hE, ContinuousMap.comp_apply, hj, hGv], hm.neg_one_zpow]
  obtain ⟨η, hη, h12, h13⟩ := exists_isLabel_odd hv hsv hG hGv hδ hj
    (χ := fun ρ => ρ.toFun (FundamentalGroup.circleLoop (j.comp m))) (fun _ _ => rfl)
    (fun _ hρ => hρ m) h11 (finite_of_preimage_curve hdu h.isOpenEmbedding_source.injective hP) he
    fun p hp => (hs p hp).2.2
  obtain ⟨h14, h15, h16⟩ := hη.isTransverseCurve_union hv hsv h1 h4 h5
  have h17 : Odd ((Ψ '' A.curve ∪ v '' range η) ∩ {z | θ' z = 1}).ncard := by
    rw [h15, h6]
    exact A.odd_ncard
  refine .trans _ (B.change h2 h3 hG h14 h17) _ (h.joined_of_isLabel
    (B := B.change h2 h3 hG h14 h17) hS hg hA hB hu hf hdu h1 (.refl _ _) hP hfP he hef hgu
    (.refl _ _) hη (.inr ⟨hc, hs, h13⟩) fun _ _ hε => hε) ?_
  -- a thin collar does not meet this label
  obtain ⟨a, ha0, has, h18, h19, h20, h21⟩ := exists_thin hv hsv fun x =>
    (h.preservesAt_target hu hf x.1 one_pos).of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
      (by simp) isPreconnected_univ (fun y _ => hsv y) (mem_univ _) (mem_univ _)
  refine IsSmoothlyReglued.joined_of_character (A := B.change h2 h3 hG h14 h17) hS hg hB hB
    (.refl _ h18 h19) h20 (.id oS) (h21 _ h1) (h21 _ hdv) hθ ?_ (fun _ _ => rfl) he (fun _ => rfl)
    (fun p t => hGv _ _) hgr hc (fun p hp => ⟨(hs p hp).1, rfl, (hs p hp).2.2⟩) hδ
    (fun p => (hj p).trans (by rw [ha0]))
    (χ := fun ρ => χ ρ * ρ.toFun (FundamentalGroup.circleLoop (j.comp m)))
    (fun ρ ρ' => (congrArg (· * _) (h7 ρ ρ')).trans (mul_mul_mul_comm _ _ _ _))
    (fun ρ hρ => by rw [h9 ρ hρ, hρ m, mul_one]) (by rw [h10, h11, one_mul]) fun ρ ε hε => ?_
  · ext ⟨p, t⟩
    have h22 : v (p, a t) ∈ Ψ '' A.curve ↔ p ∈ P := by
      rw [← mem_preimage, h5, mem_prod, and_iff_left (mem_univ _)]
    have h23 : v (p, a t) ∉ v '' range η := by
      rw [hv.injective.mem_set_image]
      rintro ⟨z, hz⟩
      have h24 := (hη.snd_mem z).1
      rw [hz] at h24
      exact h24.not_gt (abs_lt.1 (has t)).2
    rw [mem_prod, and_iff_left (mem_univ _)]
    exact (or_iff_left h23).trans h22
  · obtain ⟨ε', hε'⟩ := exists_hasSign h4 ρ
    have h22 : HasSign ρ (id '' (Ψ '' A.curve ∪ v '' range η)) ε := hε
    rw [image_id] at h22
    rw [h22.unique (hε'.union (h12 ρ) h16), mul_mul_mul_comm, Int.units_mul_self, mul_one]
    exact h8 ρ ε' hε'

end FurtherProofs.InstantonKnot
