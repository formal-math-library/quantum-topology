/-
Marked connections over a cobordism of an excision with other limits.
-/
import Canon.Lemmas.FurtherProofs.Excision.EndSigns
import Canon.Lemmas.FurtherProofs.Excision.StaticIso
import Canon.Lemmas.FurtherProofs.FoamMaps.ChangedLimits

/-!
# Changes of limits

A marked connection over a cobordism tends to marked connections at the two ends.  These may be
replaced by isomorphic ones if the connection is replaced by an isomorphic one.  The isomorphisms
need not lift to determinant one if their obstructions are restrictions of one class.

## Main results

* `FarTopology.Excision.CobordismData.exists_of_isRestriction`: **other limits**.
* `FarTopology.Excision.CobordismData.exists_isTwistedIso`: the first limit in the enlarged gauge
  group.
* `FarTopology.Excision.CobordismData.exists_isIso`: both limits.
-/

open scoped Manifold ContDiff Topology
open Set Function InstantonWeb GaugeAnalysis GaugeAnalysis.BifoldConnection
open FurtherProofs.Orbifold.Official
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation)
open FurtherProofs.FoamMaps (isExpSmall_conj)

namespace FarTopology.Excision

section End

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  {S₄ w₄ : Set W} {A : BifoldAtlas 4 (𝓡 4) W S₄} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S w : Set M} {A₃ : BifoldAtlas 3 (𝓡 3) M S}
  {g : BifoldMetric A} {g₃ : BifoldMetric A₃} {collar : ℝ × M → W} {T T₁ : Set ℝ}

/-- Isomorphisms which are static on a piece carry pull-backs to pull-backs. -/
private theorem isPullBack_of_isBundleIso {k : A₃.Index → A.Index} (h : IsPiece g g₃ T collar k)
    {P P' : BifoldBundle A} {Q Q' : BifoldBundle A₃} (hP : IsPullBack P Q T k)
    {τ : FrameZeroForm A} (hτ : P.IsBundleIso P' τ) {σ : FrameZeroForm A₃}
    (hσ : Q.IsBundleIso Q' σ)
    (hτσ : ∀ i, ∀ t ∈ T, ∀ x ∈ A₃.domain i, τ (k i) (timeCons t x) = σ i x) :
    IsPullBack P' Q' T k := fun i j x y hx hy e t ht => by
  have h1 := hτ.2.2 (k i) (k j) (timeCons t x) (timeCons t y)
    (h.isRegularPoint_iff.2 ⟨ht, hx⟩) (h.isRegularPoint_iff.2 ⟨ht, hy⟩)
    (by rw [h.chart_timeCons i ht hx.1, h.chart_timeCons j ht hy.1, e])
  rw [hτσ i t ht x hx.1, hτσ j t ht y hy.1, hP i j x y hx hy e t ht, ← hσ.2.2 i j x y hx hy e] at h1
  have h2 := congrArg (· * star (σ i x)) h1
  simpa only [mul_assoc, mul_star_of_isRotation (hσ.2.1 i x hx.1), mul_one] using h2

/-- **Limits are carried** along isomorphisms which are static on the end. -/
private theorem isAsymptotic_of_isBundleIso (e : CylindricalEnd g g₃ collar T) (hT₁ : IsClosed T₁)
    (hT : T₁ ⊆ T) {c c' : MarkedConnection A univ w₄} {α α' : MarkedConnection A₃ univ w}
    (h : e.IsAsymptotic c α T₁) {τ : FrameZeroForm A} (hτ : c.bundle.IsBundleIso c'.bundle τ)
    (hτ' : Carries τ c.form c'.form) {σ : FrameZeroForm A₃}
    (hσ : α.bundle.IsBundleIso α'.bundle σ) (hσ' : Carries σ α.form α'.form)
    (hτσ : ∀ i, ∀ t ∈ T, ∀ x ∈ A₃.domain i, τ (e.index i) (timeCons t x) = σ i x)
    (hL : IsLiftPullBack c'.spin α'.spin T e.index) : e.IsAsymptotic c' α' T₁ := by
  have hP := e.isPiece
  refine ⟨isPullBack_of_isBundleIso hP h.1 hτ hσ hτσ, hL.1, hL.2, isExpSmall_conj hP.isOpen hT₁ hT
    hσ.1 (fun i => ?_) h.2.2.2 fun t ht i x hx => ?_⟩
  · have h4 (μ) : ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => c.form (e.index i) (timeCons p.1 p.2) μ)
        (T ×ˢ A₃.domain i) :=
      (c.isConnection.1 (e.index i) μ).comp timeEquiv.contDiff.contDiffOn
        fun p hp => hP.timeCons_mem hp.1 hp.2
    exact ⟨(h4 0).sub contDiffOn_const, fun μ =>
      (h4 μ.succ).sub ((α.isConnection.1 i μ).comp contDiffOn_snd fun p hp => hp.2)⟩
  · have hz := hP.timeCons_mem ht hx
    have h4 : τ (e.index i) =ᶠ[𝓝 (timeCons t x)] fun z => σ i (spacePart z) := by
      filter_upwards [(A.isOpen_domain _).mem_nhds hz] with z hz
      rw [e.domain_index] at hz
      exact (congrArg _ (timeEquiv.apply_symm_apply z)).symm.trans (hτσ i _ hz.1 _ hz.2)
    have h5 := pderiv_comp_spacePart (((hσ.1 i).contDiffAt
      ((A₃.isOpen_domain i).mem_nhds hx)).differentiableAt (by simp)) t
    have h6 (μ) : c'.form (e.index i) (timeCons t x) μ * σ i x = σ i x * c.form (e.index i)
        (timeCons t x) μ - pderiv μ (fun z => σ i (spacePart z)) (timeCons t x) := by
      have := hτ' (e.index i) _ hz μ
      rwa [hτσ i t ht x hx, pderiv, h4.fderiv_eq] at this
    have h7 {a b : End3} (h : b * σ i x = σ i x * a) : b = σ i x * a * star (σ i x) := by
      rw [← h, mul_assoc, mul_star_of_isRotation (hσ.2.1 i x hx), mul_one]
    refine ⟨h7 ?_, fun μ => h7 ?_⟩
    · show (c'.form (e.index i) (timeCons t x) 0 - 0) * _ = _ * (c.form _ _ 0 - 0)
      rw [sub_zero, sub_zero, h6, h5.1, sub_zero]
    · show (c'.form (e.index i) (timeCons t x) μ.succ - α'.form i x μ) * _ =
        _ * (c.form _ _ μ.succ - α.form i x μ)
      rw [sub_mul, h6, h5.2, hσ' i x hx, mul_sub, sub_sub_sub_cancel_right]

/-- **Lifts may be given the pieces of a pull-back** over an end, if the obstructions fit. -/
private theorem exists_isLiftPullBack [T2Space W] [T2Space M] (e : CylindricalEnd g g₃ collar T)
    (hT : Convex ℝ T) {t : ℝ} (ht : t ∈ T) {c c' : MarkedConnection A univ w₄}
    {α α' : MarkedConnection A₃ univ w} (h : e.IsAsymptotic c α T₁) {τ : FrameZeroForm A}
    (hτ : c.bundle.IsBundleIso c'.bundle τ) {σ : FrameZeroForm A₃}
    (hσ : α.bundle.IsBundleIso α'.bundle σ)
    (hτσ : ∀ i, ∀ t ∈ T, ∀ x ∈ A₃.domain i, τ (e.index i) (timeCons t x) = σ i x)
    {s : signClasses W} {s₀ : signClasses M} (hs : HasObstruction c.spin c'.spin τ s)
    (hs₀ : HasObstruction α.spin α'.spin σ s₀)
    (h₀ : CobordismData.IsRestriction (fun y => collar (t, y)) s s₀) :
    ∃ L : SpinLift c'.bundle (univ \ (S₄ ∪ w₄)), HasObstruction c.spin L τ s ∧
      IsLiftPullBack L α'.spin T e.index ∧
        ∀ p ∈ c'.spin.pieces \ pullPiece T e.index '' α'.spin.pieces, p ∈ L.pieces ∧
          ∀ q ∈ c'.spin.pieces \ pullPiece T e.index '' α'.spin.pieces,
            L.lift p q = c'.spin.lift p q := by
  have hP := isPullBack_of_isBundleIso e.isPiece h.1 hτ hσ hτσ
  obtain ⟨L₀, hL₀, hL₀'⟩ := e.isPiece.exists_isLiftPullBack hP ⟨t, ht⟩ (l := α'.spin)
    fun p hp q hq e₁ e₂ x hx => by
      obtain rfl : p = q := Prod.ext (e.index_injective e₁) e₂
      exact lift_self α'.spin hp hx
  have h1 := isCompatible_of_isRestriction e.isPiece hT ht hP ⟨h.2.1, h.2.2.1⟩ hL₀' hτ
    (fun i => hτσ i t ht) hs hs₀ h₀
  have h2 : collar '' (T ×ˢ (univ \ (S ∪ w))) ⊆ univ \ (S₄ ∪ w₄) :=
    image_subset_of_isLiftPullBack e.isPiece ⟨h.2.1, h.2.2.1⟩
  obtain ⟨L, hL, hL₁, hL₂⟩ := SpinLift.exists_union h2 h1
  refine ⟨L, ?_, ⟨fun p hp => (hL₁ _ (hL₀'.1 p hp)).1, fun p hp q hq x hx y hy e₁ t ht => ?_⟩,
    hL₀ ▸ hL₂⟩
  · have h3 : HasObstruction c'.spin L (fun _ _ => 1) 0 := fun N hN hNU => ⟨fun _ _ _ _ => rfl,
      fun _ => isCompatible_mono hNU (by
        simpa only [star_one] using isCompatible_symm (isBundleIso_refl _) hL)⟩
    simpa only [one_mul, add_zero] using hasObstruction_trans hτ (isBundleIso_refl _) hs h3
  · rw [(hL₁ _ (hL₀'.1 p hp)).2 _ (hL₀'.1 q hq)]
    exact hL₀'.2 p hp q hq x hx y hy e₁ t ht

end End

namespace CobordismData

variable {X X' : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'} {left : ℝ × X.Y → W}
  {right : ℝ × X'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  {E : CobordismData a b left right S₄ w₄ φ₄} {α α' : MarkedConnection a.atlas univ X.curve}
  {β β' : MarkedConnection b.atlas univ X'.curve} {c : MarkedConnection E.atlas univ w₄}

variable (E) in
/-- **Rotations of the frames** which are given on the two ends. -/
private theorem exists_isStatic {σ : FrameZeroForm a.atlas} {ρ : FrameZeroForm b.atlas}
    (hσ : ∀ i, ContDiffOn ℝ ∞ (σ i) (a.atlas.domain i))
    (hσ' : ∀ i, ∀ x ∈ a.atlas.domain i, IsRotation (σ i x))
    (hρ : ∀ i, ContDiffOn ℝ ∞ (ρ i) (b.atlas.domain i))
    (hρ' : ∀ i, ∀ x ∈ b.atlas.domain i, IsRotation (ρ i x)) :
    ∃ τ : FrameZeroForm E.atlas, (∀ j, ContDiffOn ℝ ∞ (τ j) (E.atlas.domain j)) ∧
      (∀ j, ∀ z ∈ E.atlas.domain j, IsRotation (τ j z)) ∧ E.IsStatic τ σ ρ := by
  have hs {f : Coord 3 → End3} {D} (hf : ContDiffOn ℝ ∞ f D) {T : Set ℝ} :
      ContDiffOn ℝ ∞ (fun z => f (spacePart z)) {z | z 0 ∈ T ∧ spacePart z ∈ D} :=
    (hf.comp (contDiff_snd.comp timeEquiv.symm.contDiff).contDiffOn fun z hz => hz.2)
  let υ : FrameZeroForm E.atlas :=
    extend E.rightEnd.index (fun i z => ρ i (spacePart z)) fun _ _ => 1
  let τ : FrameZeroForm E.atlas := extend E.leftEnd.index (fun i z => σ i (spacePart z)) υ
  have hυ (i) : υ (E.rightEnd.index i) = fun z => ρ i (spacePart z) :=
    E.rightEnd.index_injective.extend_apply _ _ _
  have hτ (i) : τ (E.leftEnd.index i) = fun z => σ i (spacePart z) :=
    E.leftEnd.index_injective.extend_apply _ _ _
  have hτ' (j) (hj : ¬ ∃ i, E.leftEnd.index i = j) : τ j = υ j := extend_apply' _ _ _ hj
  have hυ' (j) (hj : ¬ ∃ i, E.rightEnd.index i = j) : υ j = fun _ => 1 := extend_apply' _ _ _ hj
  refine ⟨τ, fun j => ?_, fun j z hz => ?_, fun i t ht x hx => congrFun (hτ i) _,
    fun i t ht x hx => ?_⟩
  · by_cases hj : ∃ i, E.leftEnd.index i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [hτ, E.leftEnd.domain_index]
      exact hs (hσ i)
    rw [hτ' j hj]
    by_cases hj : ∃ i, E.rightEnd.index i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [hυ, E.rightEnd.domain_index]
      exact hs (hρ i)
    rw [hυ' j hj]
    exact contDiffOn_const
  · by_cases hj : ∃ i, E.leftEnd.index i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [E.leftEnd.domain_index] at hz
      rw [hτ]
      exact hσ' i _ hz.2
    rw [hτ' j hj]
    by_cases hj : ∃ i, E.rightEnd.index i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [E.rightEnd.domain_index] at hz
      rw [hυ]
      exact hρ' i _ hz.2
    rw [hυ' j hj]
    exact FlatModel.isRotation_one
  · refine congrFun ((hτ' _ fun ⟨j, hj⟩ => ?_).trans (hυ i)) _
    have h1 := E.rightEnd.isPiece.timeCons_mem ht hx
    rw [← hj, E.leftEnd.domain_index] at h1
    have h2 : t < -1 := h1.1
    linarith

variable (hα : E.leftEnd.IsAsymptotic c α (Iic (-2))) (hβ : E.rightEnd.IsAsymptotic c β (Ici 2))
include hα hβ

/-- **The limits of a marked connection** may be replaced by isomorphic ones, if the obstructions of
the isomorphisms are restrictions of one class. -/
theorem exists_of_isRestriction {σ : FrameZeroForm a.atlas} {ρ : FrameZeroForm b.atlas}
    (hσ : α.bundle.IsBundleIso α'.bundle σ) (hσ' : Carries σ α.form α'.form)
    (hρ : β.bundle.IsBundleIso β'.bundle ρ) (hρ' : Carries ρ β.form β'.form)
    {s : signClasses W} {s₀ : signClasses X.Y} {s₁ : signClasses X'.Y}
    (hs₀ : HasObstruction α.spin α'.spin σ s₀) (hs₁ : HasObstruction β.spin β'.spin ρ s₁)
    (h₀ : IsRestriction (fun y => left (-2, y)) s s₀)
    (h₁ : IsRestriction (fun y => right (2, y)) s s₁) :
    ∃ (c' : MarkedConnection E.atlas univ w₄) (τ : FrameZeroForm E.atlas),
      c.bundle.IsBundleIso c'.bundle τ ∧ Carries τ c.form c'.form ∧
        HasObstruction c.spin c'.spin τ s ∧ E.IsStatic τ σ ρ ∧
          E.leftEnd.IsAsymptotic c' α' (Iic (-2)) ∧ E.rightEnd.IsAsymptotic c' β' (Ici 2) := by
  obtain ⟨τ, hs, hr, hτ⟩ := exists_isStatic E hσ.1 hσ.2.1 hρ.1 hρ.2.1
  obtain ⟨⟨Q, B, hB, L, hL⟩, -, hc⟩ := exists_isIso_carried c (c.bundle.isBundleIso_turn hs hr)
  -- the lift is twisted by the class, then it gets the pieces of the new limits
  obtain ⟨L₁, hL₁⟩ := exists_hasObstruction_one L s
  have h1 : HasObstruction c.spin L τ 0 := fun N _ hNU =>
    ⟨fun _ _ _ _ => rfl, fun _ => isCompatible_mono hNU hc.2.2⟩
  have h2 := hasObstruction_trans hc.1 (isBundleIso_refl Q) h1 hL₁
  simp only [one_mul, zero_add] at h2
  let c₁ (L : SpinLift Q (univ \ (S₄ ∪ w₄))) (h : HasObstruction c.spin L τ s) :
      MarkedConnection E.atlas univ w₄ :=
    ⟨Q, B, hB, L, isMarking_of_hasObstruction hc.1 h c.isMarking⟩
  obtain ⟨L₂, h3, h4, -⟩ := exists_isLiftPullBack E.leftEnd (convex_Iio _) (t := -2) (by norm_num)
    (c' := c₁ L₁ h2) hα hc.1 hσ hτ.1 h2 hs₀ h₀
  obtain ⟨L₃, h5, h6, h7⟩ := exists_isLiftPullBack E.rightEnd (convex_Ioi _) (t := 2) (by norm_num)
    (c' := c₁ L₂ h3) hβ hc.1 hρ hτ.2 h3 hs₁ h₁
  refine ⟨c₁ L₃ h5, τ, hc.1, hc.2.1, h5, hτ, isAsymptotic_of_isBundleIso E.leftEnd isClosed_Iic
    (Iic_subset_Iio.2 (by norm_num)) hα hc.1 hc.2.1 hσ hσ' hτ.1 ?_,
      isAsymptotic_of_isBundleIso E.rightEnd isClosed_Ici (Ici_subset_Ioi.2 one_lt_two) hβ hc.1
        hc.2.1 hρ hρ' hτ.2 h6⟩
  have h8 {p} {x} (hx : x ∈ p.2) : pullPiece (Iio (-1)) E.leftEnd.index p ∉
      pullPiece (Ioi 1) E.rightEnd.index '' β'.spin.pieces := by
    rintro ⟨q, -, h⟩
    have h9 : timeCons (-2) x ∈ (pullPiece (Iio (-1)) E.leftEnd.index p).2 :=
      ⟨show (-2 : ℝ) < -1 by norm_num, hx⟩
    rw [← h] at h9
    have h10 : (1 : ℝ) < -2 := h9.1
    norm_num at h10
  refine ⟨fun p hp => ?_, fun p hp q hq x hx y hy e t ht =>
    (congrFun₂ ((h7 _ ⟨h4.1 p hp, h8 hx⟩).2 _ ⟨h4.1 q hq, h8 hy⟩) _ _).trans
      (h4.2 p hp q hq x hx y hy e t ht)⟩
  by_cases h9 : pullPiece (Iio (-1)) E.leftEnd.index p ∈
    pullPiece (Ioi 1) E.rightEnd.index '' β'.spin.pieces
  · obtain ⟨q, hq, h⟩ := h9
    exact h.subst (motive := (· ∈ L₃.pieces)) (h6.1 q hq)
  · exact (h7 _ ⟨h4.1 p hp, h9⟩).1

/-- **The first limit** may be replaced by one which is isomorphic in the enlarged gauge group. -/
theorem exists_isTwistedIso {σ : FrameZeroForm a.atlas} (hσ : IsTwistedIso φ α α' σ) :
    ∃ (c' : MarkedConnection E.atlas univ w₄) (β' : MarkedConnection b.atlas univ X'.curve)
      (τ : FrameZeroForm E.atlas) (ρ : FrameZeroForm b.atlas), IsTwistedIso φ₄ c c' τ ∧
        IsTwistedIso φ' β β' ρ ∧ E.IsStatic τ σ ρ ∧
          E.leftEnd.IsAsymptotic c' α' (Iic (-2)) ∧ E.rightEnd.IsAsymptotic c' β' (Ici 2) := by
  obtain ⟨h1, h2, s₀, hs₀, h3⟩ := hσ
  obtain ⟨s, hs, h₀⟩ := E.surjective_left s₀ hs₀
  obtain ⟨s₁, hs₁, h₁⟩ := E.classes_right s hs
  obtain ⟨L, hL⟩ := exists_hasObstruction_one β.spin s₁
  let β' : MarkedConnection b.atlas univ X'.curve := ⟨β.bundle, β.form, β.isConnection, L,
    isMarking_of_hasObstruction (isBundleIso_refl _) hL β.isMarking⟩
  obtain ⟨c', τ, h4, h5, h6, h7, h8, h9⟩ := exists_of_isRestriction hα hβ (β' := β') h1 h2
    (isBundleIso_refl _) (carries_refl _) h3 hL h₀ h₁
  exact ⟨c', β', τ, _, ⟨h4, h5, s, hs, h6⟩, ⟨isBundleIso_refl _, carries_refl _, s₁, hs₁, hL⟩, h7,
    h8, h9⟩

/-- **Both limits** may be replaced by isomorphic ones. -/
theorem exists_isIso {σ : FrameZeroForm a.atlas} (hσ : α.IsIso α' σ) {ρ : FrameZeroForm b.atlas}
    (hρ : β.IsIso β' ρ) : ∃ (c' : MarkedConnection E.atlas univ w₄) (τ : FrameZeroForm E.atlas),
      c.IsIso c' τ ∧ E.IsStatic τ σ ρ ∧
      E.leftEnd.IsAsymptotic c' α' (Iic (-2)) ∧ E.rightEnd.IsAsymptotic c' β' (Ici 2) := by
  obtain ⟨c', τ, h1, h2, h3, h4⟩ := exists_of_isRestriction hα hβ (s := 0) (s₀ := 0) (s₁ := 0) hσ.1
    hσ.2.1 hρ.1 hρ.2.1 (fun N _ hN => ⟨fun _ _ _ _ => rfl, fun _ => isCompatible_mono hN hσ.2.2⟩)
    (fun N _ hN => ⟨fun _ _ _ _ => rfl, fun _ => isCompatible_mono hN hρ.2.2⟩)
    (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl
  exact ⟨c', τ, ⟨h1, h2, (h3 _ (isOpen_of_spinLift c.spin) Subset.rfl).2 fun _ _ _ => rfl⟩, h4⟩

end CobordismData

end FarTopology.Excision
