/-
The linearised equations of strips of cobordisms near the trivial one.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.NearJets
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.ConvergentStructures
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.ChordCylinders
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.NormalStrips
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.StripWindows
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ChordCylinder
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ConvergentProblems
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.StaticEnds

/-!
# Strips near cylinders

If cobordisms tend to the trivial one, their strips from a chord to itself tend to translates of the
cylinder over this chord, uniformly on half annuli.  As the equation is elliptic, they do so with
their derivatives.  So their linearised equations tend to that of the cylinder.

## Main results

* `KnotContact.eventually_jetDist_of_isNearTranslate`: near translates are near with derivatives.
* `KnotContact.Cobordism.target_eq`: the target of a cobordism with the identity as diffeomorphism.
* `KnotContact.IsNearTrivial.eventually_isClose_cylinder`: the linearised equations of strips.
-/

open Set Filter Topology Metric
open scoped ContDiff Manifold

noncomputable section

namespace KnotContact

open Compactness
open Gluing (jetDist)

section Curves

variable {𝒯 : Set Target} {L : Set Phase} {R C : ℝ}

/-- Curves that are near translates of a cylinder on short pieces are near these with their
derivatives. -/
theorem eventually_jetDist_of_isNearTranslate (h𝒯 : IsFamily 𝒯) (hL : IsLagrangianCone L)
    {T : ℕ → Target} {T' : Target} (hT : ∀ n, T n ∈ 𝒯) (hT' : T' ∈ 𝒯) {V : ℂ → Phase}
    (hV : IsBoundedCurve T' L R upperHalf {0}ᶜ V)
    (hVC : ∀ z ∈ upperHalf, z ≠ 0 → ‖z‖ * gradientSize upperHalf V z ≤ C) {u : ℕ → ℂ → Phase}
    (hu : ∀ n, IsBoundedCurve (T n) L R upperHalf {0}ᶜ (u n))
    (h : ∀ η > 0, ∀ᶠ n in atTop, ∀ t > 0, IsNearTranslate V η (u n) 0 t (2 * t)) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ n in atTop, ∀ z ∈ upperHalf, z ≠ 0 → ∃ s : ℝ, 0 < s ∧
      jetDist ‖z‖ (fun y => scaleFibre s (V y)) (u n) z ≤ η := by
  obtain ⟨δ, hδ, h1⟩ := h𝒯.exists_jetDist_le hL R C (ε := η / 4) (by positivity)
  filter_upwards [h δ hδ] with n hn z hz h0
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 h0
  obtain ⟨s, hs, h2⟩ := hn (3 / 4 * ‖z‖) (by positivity)
  have hb {y : ℂ} (hy : y ∈ ball z (‖z‖ / 4)) : 3 / 4 * ‖z‖ ≤ ‖y‖ ∧ ‖y‖ ≤ 5 / 4 * ‖z‖ := by
    have h3 : ‖y - z‖ < ‖z‖ / 4 := mem_ball_iff_norm.1 hy
    have h4 := norm_sub_norm_le z y
    have h5 := norm_sub_norm_le y z
    rw [norm_sub_rev] at h4
    exact ⟨by linarith, by linarith⟩
  have hb' : ball z (‖z‖ / 4) ⊆ {0}ᶜ := fun y hy h => by
    have h3 := (hb hy).1
    rw [mem_singleton_iff.1 h, norm_zero] at h3
    linarith
  have h3 := h1 _ (h𝒯.scale_mem T' hT' s⁻¹ (inv_pos.2 hs)) _ (hT n) (fun y => scaleFibre s (V y))
    (u n) (‖z‖ / 4) (by positivity) z hz ((hV.scale uniqueDiffOn_upperHalf hs fun x hx =>
      hL.scale_mem x hx s hs).mono isOpen_ball hb') ((hu n).mono isOpen_ball hb') fun y hy => ?_
  · refine ⟨s, hs, ?_⟩
    have h4 : jetDist ‖z‖ (fun y => scaleFibre s (V y)) (u n) z ≤
        4 * jetDist (‖z‖ / 4) (fun y => scaleFibre s (V y)) (u n) z := by
      have h5 : 0 ≤ relDist (u n z) (scaleFibre s (V z)) :=
        add_nonneg (norm_nonneg _) (by positivity)
      simp only [jetDist]
      linarith
    linarith
  · obtain ⟨h4, h5⟩ := hb hy.1
    have h6 : y ≠ 0 := fun h => hb' hy.1 h
    constructor
    · rw [gradientSize_scale uniqueDiffOn_upperHalf hs hy.2]
      refine (mul_le_mul_of_nonneg_right ?_ ?_).trans (hVC y hy.2 h6)
      · linarith
      · unfold gradientSize
        positivity
    · simpa using h2 y hy.2 (by simpa using h4) (by
        simp only [Complex.ofReal_zero, sub_zero]
        linarith)

/-- A map is near itself. -/
theorem isNearTranslate_self (V : ℂ → Phase) {η : ℝ} (hη : 0 ≤ η) (r r' : ℝ) :
    IsNearTranslate V η V 0 r r' :=
  ⟨1, one_pos, fun z _ _ _ => by simpa [relDist, scaleFibre] using hη⟩

end Curves

variable {K : SpaceKnot} {p : Space} {J J' : ℕ → Phase → Phase →L[ℝ] Phase}
  {J₀ : Phase → Phase →L[ℝ] Phase} {C : ∀ n, Cobordism K p (J n) K p (J' n)} {R R' : ℝ}
  {c : LinkChord K p}

/-- The target of a cobordism with the identity as its diffeomorphism is that of the link. -/
theorem Cobordism.target_eq {J J' : Phase → Phase →L[ℝ] Phase} (C : Cobordism K p J K p J')
    (h : C.map = Diffeomorph.refl 𝓘(ℝ, Space) Space ∞) : C.target = linkTarget K p C.acs := by
  have h1 : cotangentLift C.map = id := by
    rw [h]
    exact cotangentLift_id
  have h2 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (A : V →L[ℝ] Phase) (x : Phase) :
      C.joined A A x = A := by
    rw [joined, h1]
    ext1 v
    simp [← add_smul]
  refine congrArg₂ (FramedTarget.mk C.acs) (funext fun x => ?_) (funext fun x => ?_)
  · rw [h2, h2]
    rfl
  · rw [h1]
    exact h2 _ x

/-- The linearised equations of curves that are near translates of the cylinder over a chord tend to
that of this cylinder. -/
theorem eventually_isClose_cylinder {𝒯 : Set Target} (h𝒯 : IsFamily 𝒯) (hp : ∀ s, K 0 s ≠ p)
    (hJ₀ : IsCylindrical J₀) {T : ℕ → Target} (hT : ∀ n, T n ∈ 𝒯)
    (hT₀ : ⟨J₀, fun x => ‖x.2‖⁻¹⟩ ∈ 𝒯) (hlim : ∀ s : ℕ → ℝ, (∀ n, 0 < s n) →
      TendstoTarget (fun n => (T n).scale (s n)) ⟨J₀, fun x => ‖x.2‖⁻¹⟩) {u : ℕ → ℂ → Phase}
    (hu : ∀ n, IsBoundedCurve (T n) (conormalCone K ∪ fibreCone p) R upperHalf {0}ᶜ (u n))
    (h : ∀ η > 0, ∀ᶠ n in atTop, ∀ t > 0,
      IsNearTranslate (fun z => c.cylinder false (halfLog z)) η (u n) 0 t (2 * t)) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, IsClose {0} univ ε
      ((linkTarget K p J₀).boundaryFrame fun z => c.cylinder false (halfLog z))
      ((linkTarget K p (T n).acs).boundaryFrame (u n))
      ((linkTarget K p J₀).potential fun z => c.cylinder false (halfLog z))
      ((linkTarget K p (T n).acs).potential (u n)) := by
  have hL := isLagrangianCone_union hp
  obtain ⟨R₀, hR₀⟩ := exists_norm_fst_le K p
  obtain ⟨A, hA⟩ := c.exists_isBoundedMap hJ₀ hp
  have hV : IsBoundedCurve ⟨J₀, fun x => ‖x.2‖⁻¹⟩ (conormalCone K ∪ fibreCone p) (max R R₀)
      upperHalf {0}ᶜ fun z => c.cylinder false (halfLog z) :=
    isBoundedCurve_chordCylinders hJ₀ hL (fun x hx => (hR₀ x hx).trans (le_max_right _ _))
      (Chord.ofLinkChord c, false) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hu' (n) : IsBoundedCurve (T n) (conormalCone K ∪ fibreCone p) (max R R₀) upperHalf {0}ᶜ
      (u n) := ⟨(hu n).1, fun z hz => ((hu n).2 z hz).trans (le_max_left _ _)⟩
  have h0 : (({0} : Finset ℂ) : Set ℂ)ᶜ = {0}ᶜ := by simp
  refine eventually_isClose_linkTarget h𝒯 hp hT hT₀ hlim hA (h0 ▸ hV.toIsCurve)
    (fun n => h0 ▸ (hu n).toIsCurve) (fun η hη => ?_) hε
  filter_upwards [eventually_jetDist_of_isNearTranslate h𝒯 hL hT hT₀ hV (fun z hz hz0 => by
    simpa [ScaledHalfPlane.scale_singleton] using hA.gradient_le z ⟨hz, by simpa using hz0⟩)
      hu' h hη] with n hn z hz
  simpa [ScaledHalfPlane.scale_singleton] using hn z hz.1 (by simpa using hz.2)

/-- If an operator is a capping operator of a chord for structures that converge, then the cylinder
over its end has the linearised equation of the cylinder over the chord also for the limit. -/
theorem StructureTendsto.cylinder_eq (h : StructureTendsto R J J₀) (hJ : ∀ n, IsCylindrical (J n))
    (hJ₀ : IsCylindrical J₀) (hp : ∀ s, K 0 s ≠ p) {E : EndOperator}
    (hE : ∀ n, ∃ r, E.IsStaticBeyond (J n) (c.cylinder false) (linkCondition K p (J n) c.start)
      (linkCondition K p (J n) c.finish) r) {ρ : ℝ} (hρ : E.IsStatic ρ) (r : Vec) :
    (∀ s : ℝ, s ≠ 0 → (E.cylinder ρ r).frame s =
      (linkTarget K p J₀).boundaryFrame (fun z => c.cylinder false (halfLog z)) s) ∧
    EqOn (E.cylinder ρ r).potential
      ((linkTarget K p J₀).potential fun z => c.cylinder false (halfLog z)) (upperHalf \ {0}) := by
  obtain ⟨R₀, hR₀⟩ := exists_norm_fst_le K p
  have key (ε : ℝ) (hε : 0 < ε) := (eventually_isClose_cylinder (c := c)
    (T := fun n => ⟨J n, fun x => ‖x.2‖⁻¹⟩) (u := fun _ z => c.cylinder false (halfLog z))
    (h.isFamily hJ hJ₀) hp hJ₀ (fun n => .inr ⟨n, eqOn_refl _ _, eqOn_refl _ _⟩)
    (.inl ⟨eqOn_refl _ _, eqOn_refl _ _⟩)
    (fun s hs => h.tendstoTarget (fun n => (isFamily_cylindricalTargets (hJ n)).scale_mem _
      ⟨eqOn_refl _ _, eqOn_refl _ _⟩ _ (hs n)) ⟨eqOn_refl _ _, eqOn_refl _ _⟩)
    (fun n => isBoundedCurve_chordCylinders (hJ n) (isLagrangianCone_union hp) hR₀
      (Chord.ofLinkChord c, false) ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
    (fun η hη => .of_forall fun n t ht => isNearTranslate_self _ hη.le _ _) hε).exists
  have hc (n) : (∀ s : ℝ, s ≠ 0 → (E.cylinder ρ r).frame s =
      (linkTarget K p (J n)).boundaryFrame (fun z => c.cylinder false (halfLog z)) s) ∧
      EqOn (E.cylinder ρ r).potential
        ((linkTarget K p (J n)).potential fun z => c.cylinder false (halfLog z))
          (upperHalf \ {0}) := by
    obtain ⟨ρ', hρ'⟩ := hE n
    obtain ⟨h1, h2⟩ := hρ'.cylinder_eq (hJ n) hp r
    obtain ⟨h3, h4⟩ := hρ.cylinder_congr hρ'.isStatic r
    exact ⟨fun s hs => h3 ▸ h1 s hs, h4.trans h2⟩
  refine ⟨fun s hs => ?_, fun z hz => ?_⟩
  · refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    obtain ⟨n, hn⟩ := key ε hε
    rw [(hc n).1 s hs, zero_add]
    exact hn.frame s ⟨mem_univ _, by simpa using hs⟩
  · have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (by simpa using hz.2)
    refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    obtain ⟨n, hn⟩ := key (‖z‖ * ε) (mul_pos hz0 hε)
    rw [(hc n).2 hz, zero_add]
    have := hn.potential z ⟨⟨mem_univ _, hz.1⟩, by simpa using hz.2⟩
    rw [ScaledHalfPlane.scale_singleton, sub_zero] at this
    exact le_of_mul_le_mul_left this hz0

/-- **Strips of cobordisms near the trivial one** have nearly the linearised equation of the
cylinder over the end of an operator at their chord. -/
theorem IsNearTrivial.eventually_isClose_cylinder (h : IsNearTrivial C R J₀)
    (hmap : ∀ n, (C n).map = Diffeomorph.refl 𝓘(ℝ, Space) Space ∞) (hp : ∀ s, K 0 s ≠ p)
    [hfin : Finite (LinkChord K p)] (hlim : StructureTendsto R' J J₀)
    (hJ : ∀ n, IsCylindrical (J n)) (hJ' : ∀ n, IsCylindrical (J' n)) (hJ₀ : IsCylindrical J₀)
    {E : EndOperator} (hE : ∀ n, ∃ r, E.IsStaticBeyond (J n) (c.cylinder false)
      (linkCondition K p (J n) c.start) (linkCondition K p (J n) c.finish) r) {ρ : ℝ}
    (hρ : E.IsStatic ρ) (r : Vec) {D : ∀ n, (C n).Disc} (hD : ∀ n, (D n).IsStrip c c)
    (h0 : ∀ n i, (D n).puncture i = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, IsClose {0} univ ε (E.cylinder ρ r).frame
      ((C n).target.boundaryFrame (D n).toFun) (E.cylinder ρ r).potential
        ((C n).target.potential (D n).toFun) := by
  obtain ⟨N, f, κ, 𝒯, hC⟩ := h.exists_isLimitFamily_of (K₀ := K) (p₀ := p) hJ hJ' hJ₀
    (φ := fun _ => Diffeomorph.refl 𝓘(ℝ, Space) Space ∞) (Rφ := 0) (fun _ _ _ => rfl)
    (fun m U hU x _ => ⟨univ, univ_mem, .of_forall fun n y _ => refl_mem_uniformity hU⟩)
    (.of_forall fun n => ⟨fun s => rfl, rfl⟩)
  have hN := h.comp_add N
  have hT (n) : (limitTarget (fun n => C (n + N))
      (fun _ => Diffeomorph.refl 𝓘(ℝ, Space) Space ∞) f n).acs = (C (n + N)).acs := by
    simp only [limitTarget, Target.pullBack]
    have h1 : ⇑(Diffeomorph.refl 𝓘(ℝ, Space) Space ∞) = id := rfl
    rw [h1, cotangentLift_id, pullBack_id]
  obtain ⟨R₁, hR₁⟩ := hN.exists_isBoundedCurve hC
  obtain ⟨h1, h2⟩ := hlim.cylinder_eq hJ hJ₀ hp hE hρ r
  have key := KnotContact.eventually_isClose_cylinder (c := c) (R := R₁)
    (u := fun n => (D (n + N)).toFun) hC.isFamily hp hJ₀ hC.mem hC.mem_limit hC.tendsto
    (fun n => ?_) (fun η hη => ?_) hε
  · rw [← map_add_atTop_eq_nat N, eventually_map]
    filter_upwards [key] with n hn
    rw [hT] at hn
    rw [(C (n + N)).target_eq (hmap _)]
    refine ⟨fun s hs => ?_, fun s hs => ?_, fun z hz => ?_⟩
    · exact (congrArg (fun A => ‖_ - A‖) (h1 s (by simpa using hs.2))).trans_le (hn.frame s hs)
    · have hs0 : s ≠ 0 := by simpa using hs.2
      have h3 : (E.cylinder ρ r).frame =ᶠ[𝓝 s] (linkTarget K p J₀).boundaryFrame
          fun z => c.cylinder false (halfLog z) := by
        filter_upwards [isOpen_ne.mem_nhds hs0] with t ht using h1 t ht
      rw [h3.deriv_eq]
      exact hn.deriv s hs
    · exact (congrArg (fun A => ScaledHalfPlane.scale {0} z * ‖_ - A‖)
        (h2 ⟨hz.1.2, by simpa using hz.2⟩)).trans_le (hn.potential z hz)
  · have := hR₁ n (D (n + N))
    have h3 : {z : ℂ | ∀ i, z ≠ (D (n + N)).puncture i} = {0}ᶜ := by
      obtain ⟨i, -⟩ := (hD (n + N)).exists_puncture
      ext z
      exact ⟨fun h => by simpa [h0] using h i, fun h j => by simpa [h0] using h⟩
    have h4 : ⇑(Diffeomorph.refl 𝓘(ℝ, Space) Space ∞).symm = id := rfl
    simpa only [h3, h4, cotangentLift_id, id] using this
  · filter_upwards [hN.eventually_isNearTranslate_cylinder hC hp hfin hJ₀ tendsto_const_nhds
      tendsto_const_nhds tendsto_const_nhds (D := fun n => D (n + N)) (fun n => hD _) hη]
      with n hn t ht
    obtain ⟨i, -⟩ := (hD (n + N)).exists_puncture
    have := hn i t ht
    rwa [h0] at this

end KnotContact

end
