/-
The windings that die in two handlebodies before and after an exchange of one circle.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.ExchangeTops
import Canon.Lemmas.FurtherProofs.FloerNaturality.LoopClasses.Proofs.CirclePairing
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.LoopAction

/-!
# Windings of a circle exchange

In a complete system of a handlebody one circle is exchanged for a dual one.  If a winding that dies
in this handlebody and in another one does not die after the exchange, then the exchange is a
surgery and no winding that dies on both sides is new.

## Main results

* `FurtherProofs.FloerNaturality.pairing_curveMap`,
  `FurtherProofs.FloerNaturality.Body.IsCompleteSystem.exists_pairing`: the intersection form;
* `FurtherProofs.FloerNaturality.Body.IsOfSystem.pairing_eq_zero`: it vanishes on a handlebody;
* `FurtherProofs.FloerNaturality.IsCircleExchange.exists_windings`: the windings before and after;
* `FurtherProofs.FloerNaturality.IsCircleExchange.isSurgery`: the exchange is a surgery;
* `FurtherProofs.FloerNaturality.IsCircleExchange.inf_windings_le`: no new windings.
-/

noncomputable section

open Set Topology Canon Bruschlinsky FloerAnalysis FloerAnalysis.BDC HeegaardFloer
open FloerTheory
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface} {g : ℕ}

/-- The windings along the circles with given images are combinations of those along the curves. -/
theorem windingSpan_range {ι : Type*} (a : ι → SimpleClosedCurve (𝓡 2) F) :
    windingSpan (range fun i => (a i).range) =
      Submodule.span ℤ (range fun i => degree (curveMap (a i))) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨γ, hγ, ⟨i, hi⟩, rfl⟩
    obtain ⟨ε, hε⟩ := exists_degree_eq_smul hγ (isEmbedding_curveMap (a i))
      (hi.symm.trans (range_curveMap _).symm)
    exact hε ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    exact degree_mem_windingSpan (isEmbedding_curveMap _) ⟨i, (range_curveMap _).symm⟩

/-- **An intersection form, read on a based surface.**  Disjoint curves pair to zero, and curves
that cross once to `±1`. -/
theorem pairing_curveMap {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [CompactSpace S] [Nonempty S] (d : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F)
    {Q : (H1 S →ₗ[ℤ] ℤ) →ₗ[ℤ] (H1 S →ₗ[ℤ] ℤ) →ₗ[ℤ] ℤ}
    (hQ : ∀ γ δ (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ)
      (hδ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ δ),
      (∀ s t, γ s = δ t → crossingSign γ δ s t ≠ 0) →
        Q (degree (AbsoluteGrading.circleMap hγ)) (degree (AbsoluteGrading.circleMap hδ)) =
          algebraicIntersection γ δ) (α β : SimpleClosedCurve (𝓡 2) F) :
    (Disjoint α.range β.range →
      Q ((degree (curveMap α)).comp (pullback (d.symm.toHomeomorph : C(F, S))))
        ((degree (curveMap β)).comp (pullback (d.symm.toHomeomorph : C(F, S)))) = 0) ∧
    (α.IsTransverse β → (∃ x, α.range ∩ β.range = {x}) →
      IsUnit (Q ((degree (curveMap α)).comp (pullback (d.symm.toHomeomorph : C(F, S))))
        ((degree (curveMap β)).comp (pullback (d.symm.toHomeomorph : C(F, S)))))) := by
  choose c hc hcr using fun α => Sutured.Slides.exists_circle_of_curve d α
  have hr : ∀ α, range (c α) = d.symm '' α.range := fun α => by
    rw [← hcr, ← image_comp]
    simp
  have hp : ∀ α, (degree (curveMap α)).comp (pullback (d.symm.toHomeomorph : C(F, S))) =
      degree ((d.symm.toHomeomorph : C(F, S)).comp (curveMap α)) := fun α =>
    LinearMap.ext fun u => degree_pullback _ _ u
  have he : ∀ α, IsEmbedding ((d.symm.toHomeomorph : C(F, S)).comp (curveMap α)) := fun α =>
    d.symm.toHomeomorph.isEmbedding.comp (isEmbedding_curveMap α)
  have hrange : ∀ α, range ((d.symm.toHomeomorph : C(F, S)).comp (curveMap α)) = range (c α) :=
    fun α => (range_comp d.symm (curveMap α)).trans (by rw [range_curveMap, hr])
  rw [hp, hp]
  refine ⟨fun hαβ => ?_, fun hαβ ⟨x, hx⟩ => ?_⟩
  · obtain ⟨m, hm⟩ := exists_degree_eq_smul (γ' := AbsoluteGrading.circleMap (hc α)) (he α)
      (hc α).isEmbedding (hrange α)
    obtain ⟨n, hn⟩ := exists_degree_eq_smul (γ' := AbsoluteGrading.circleMap (hc β)) (he β)
      (hc β).isEmbedding (hrange β)
    have hd' : Disjoint (range (c α)) (range (c β)) := by
      rw [hr, hr]
      exact (disjoint_image_iff d.symm.injective).2 hαβ
    have h1 := hQ _ _ (hc α) (hc β) fun s t hst =>
      absurd ⟨t, hst.symm⟩ (disjoint_left.1 hd' (mem_range_self s))
    rw [AbsoluteGrading.algebraicIntersection_eq_zero_of_disjoint hd'] at h1
    rw [hm, hn, map_smul, map_smul, LinearMap.smul_apply, h1, smul_zero, smul_zero]
  · obtain ⟨m, hm⟩ := exists_degree_eq_smul (γ := AbsoluteGrading.circleMap (hc α))
      (hc α).isEmbedding (he α) (hrange α).symm
    obtain ⟨n, hn⟩ := exists_degree_eq_smul (γ := AbsoluteGrading.circleMap (hc β))
      (hc β).isEmbedding (he β) (hrange β).symm
    let C : MinusParity.Target := { Surface := S }
    have htr : ∀ s t, c α s = c β t → crossingSign (c α) (c β) s t ≠ 0 := fun s t =>
      GradingAgreement.crossingSign_ne_zero_of_isTransverse (C := C) d.symm (hc α) (hc β) (hr α)
        (hr β) hαβ
    have h1 := AbsoluteGrading.algebraicIntersection_mul_self_of_meet_once (p := d.symm x)
      (hc α).isEmbedding.injective (hc β).isEmbedding.injective (by
        rw [hr, hr]
        exact (image_inter (f := d.symm) d.symm.injective).symm.trans
          ((congrArg _ hx).trans image_singleton)) htr
    rw [← hQ _ _ (hc α) (hc β) htr, hm, hn, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
      smul_eq_mul, ← mul_assoc] at h1
    exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right (h1 ▸ isUnit_one))

/-- **The intersection form of a based surface.**  Disjoint curves pair to zero, and curves that
cross once do not. -/
theorem Body.IsCompleteSystem.exists_pairing {V : Body F} {a : Fin g → SimpleClosedCurve (𝓡 2) F}
    (h : V.IsCompleteSystem a) :
    ∃ Q : (H1 F →ₗ[ℤ] ℤ) →ₗ[ℤ] (H1 F →ₗ[ℤ] ℤ) →ₗ[ℤ] ℤ, (∀ L, Q L L = 0) ∧
      ∀ α β : SimpleClosedCurve (𝓡 2) F,
        (Disjoint α.range β.range → Q (degree (curveMap α)) (degree (curveMap β)) = 0) ∧
        (α.IsTransverse β → (∃ x, α.range ∩ β.range = {x}) →
          Q (degree (curveMap α)) (degree (curveMap β)) ≠ 0) := by
  obtain ⟨S, _, _, _, w, d, hS, hd⟩ := BasedSurface.exists_reading h.isOfType
  have := hS.compactSpace
  have := hS.connectedSpace
  have : Nonempty S := ⟨w⟩
  have hw : d.symm F.point = w := by rw [← hd.map_point, d.symm_apply_apply]
  choose c hc hcr using fun i => Sutured.Slides.exists_circle_of_curve d (a i)
  have hsys : MOV.IsSystem {w} c := hw ▸ h.isOfSystem.isSystem d.symm hc fun i => by
    rw [← hcr, ← image_comp]
    simp
  obtain ⟨Q, hQ, hQ'⟩ := exists_circlePairing hS (b := c) (z := w)
    ⟨hsys.isSmoothEmbedding, hsys.disjoint, hsys.isPreconnected_compl, fun hm => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      exact disjoint_left.1 (hsys.disjoint_avoid i) hi rfl⟩
  let p := LinearMap.lcomp ℤ ℤ (pullback (d.symm.toHomeomorph : C(F, S)))
  exact ⟨Q.compl₁₂ p p, fun L => hQ _, fun α β => ⟨(pairing_curveMap d hQ' α β).1, fun hαβ hx =>
    ((pairing_curveMap d hQ' α β).2 hαβ hx).ne_zero⟩⟩

/-- A form that vanishes on two sets vanishes on their spans. -/
private theorem eq_zero_of_mem_span {H : Type*} [AddCommGroup H] {Q : H →ₗ[ℤ] H →ₗ[ℤ] ℤ}
    {A B : Set H} (hQ : ∀ x ∈ A, ∀ y ∈ B, Q x y = 0) {x y : H} (hx : x ∈ Submodule.span ℤ A)
    (hy : y ∈ Submodule.span ℤ B) : Q x y = 0 := by
  have h : ∀ x ∈ A, Submodule.span ℤ B ≤ LinearMap.ker (Q x) := fun x hx =>
    Submodule.span_le.2 fun y hy => hQ x hx y hy
  exact (Submodule.span_le (p := LinearMap.ker (Q.flip y))).2 (fun x hx => h x hx hy) hx

variable {V X X' : Body F} {γ : SimpleClosedCurve (𝓡 2) F}

/-- An alternating form for which disjoint curves pair to zero vanishes on the windings of a
handlebody. -/
theorem Body.IsOfSystem.pairing_eq_zero {a : Fin g → SimpleClosedCurve (𝓡 2) F}
    (ha : V.IsOfSystem a) {Q : (H1 F →ₗ[ℤ] ℤ) →ₗ[ℤ] (H1 F →ₗ[ℤ] ℤ) →ₗ[ℤ] ℤ} (hQ : ∀ L, Q L L = 0)
    (hQ' : ∀ α β : SimpleClosedCurve (𝓡 2) F, Disjoint α.range β.range →
      Q (degree (curveMap α)) (degree (curveMap β)) = 0) {L L' : H1 F →ₗ[ℤ] ℤ}
    (hL : L ∈ V.windings) (hL' : L' ∈ V.windings) : Q L L' = 0 := by
  rw [ha.windings_eq, windingSpan_range] at hL hL'
  refine eq_zero_of_mem_span ?_ hL hL'
  rintro _ ⟨i, rfl⟩ _ ⟨l, rfl⟩
  by_cases hil : i = l
  · rw [hil]
    exact hQ _
  · exact hQ' _ _ (ha.1 hil)

/-- **The windings before and after an exchange** are spanned by those along the old or the new
circle and along the other circles, which stay. -/
theorem IsCircleExchange.exists_windings (h : IsCircleExchange X X' γ) :
    ∃ (β : SimpleClosedCurve (𝓡 2) F) (A : Set (SimpleClosedCurve (𝓡 2) F)),
      β.IsTransverse γ ∧ (∃ x, β.range ∩ γ.range = {x}) ∧
      (∀ α ∈ A, Disjoint α.range β.range ∧ Disjoint α.range γ.range ∧
        ∀ α' ∈ A, α' ≠ α → Disjoint α.range α'.range) ∧
      X.windings = Submodule.span ℤ
        (insert (degree (curveMap β)) ((fun α => degree (curveMap α)) '' A)) ∧
      X'.windings = Submodule.span ℤ
        (insert (degree (curveMap γ)) ((fun α => degree (curveMap α)) '' A)) := by
  obtain ⟨g, b, b', j, rfl, hb, hj, htr, hx⟩ := h
  have hne : ∀ {c i}, i ≠ j → Function.update b j c i = b i := fun hi =>
    Function.update_of_ne hi _ _
  have key : ∀ c : SimpleClosedCurve (𝓡 2) F,
      range (fun i => degree (curveMap (Function.update b j c i))) =
        insert (degree (curveMap c)) ((fun α => degree (curveMap α)) '' (b '' {j}ᶜ)) := fun c => by
    ext L
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi : i = j
      · subst hi
        exact .inl (by simp only [Function.update_self])
      · exact .inr ⟨_, ⟨i, hi, rfl⟩, by simp only [hne hi]⟩
    · rintro (rfl | ⟨_, ⟨i, hi, rfl⟩, rfl⟩)
      · exact ⟨j, by simp only [Function.update_self]⟩
      · exact ⟨i, by simp only [hne hi]⟩
  refine ⟨b j, b '' {j}ᶜ, htr, hx, ?_, ?_, ?_⟩
  · rintro _ ⟨i, hi, rfl⟩
    refine ⟨hb.left.isOfSystem.1 hi, hb.disjoint i j hi, ?_⟩
    rintro _ ⟨l, -, rfl⟩ hl
    exact hb.left.isOfSystem.1 fun e => hl (e ▸ rfl)
  · rw [hb.left.isOfSystem.windings_eq, windingSpan_range, ← key, Function.update_eq_self]
  · rw [hb.right.isOfSystem.windings_eq, ← key, ← windingSpan_range]
    refine congrArg (fun f => windingSpan (range f)) (funext fun i => ?_)
    by_cases hi : i = j
    · rw [hi, Function.update_self]
    · rw [hne hi, hj i hi]

/-- **The exchange is a surgery** if some winding that dies in both handlebodies before it does not
die after it. -/
theorem IsCircleExchange.isSurgery (h : IsCircleExchange X X' γ)
    (hV : ¬ V.windings ⊓ X.windings ≤ X'.windings) : IsSurgery V X X' := by
  obtain ⟨β, A, -, -, -, hX, hX'⟩ := h.exists_windings
  have hA : Submodule.span ℤ ((fun α => degree (curveMap α)) '' A) ≤ X.windings ⊓ X'.windings :=
    le_inf (hX ▸ Submodule.span_mono (subset_insert _ _))
      (hX' ▸ Submodule.span_mono (subset_insert _ _))
  obtain ⟨L₀, ⟨h₀, h₁⟩, h₂⟩ := SetLike.not_le_iff_exists.1 hV
  obtain ⟨k, u, hu, rfl⟩ := Submodule.mem_span_insert.1 (hX ▸ h₁)
  refine ⟨?_, fun L hL L' _ _ => ⟨k, ?_, ?_⟩⟩
  · obtain ⟨g, b, b', j, -, hb, -⟩ := h
    exact ⟨g, b, b', hb⟩
  · rintro rfl
    exact h₂ (by rw [zero_smul, zero_add]; exact (hA hu).2)
  · obtain ⟨l, v, hv, rfl⟩ := Submodule.mem_span_insert.1 (hX ▸ hL)
    refine ⟨l • u - k • v, hA (sub_mem (Submodule.smul_mem _ _ hu) (Submodule.smul_mem _ _ hv)), ?_⟩
    convert Submodule.smul_mem _ l h₀ using 1
    module

/-- **No winding that dies on both sides is new** after the exchange, if some old one is gone. -/
theorem IsCircleExchange.inf_windings_le (h : IsCircleExchange X X' γ)
    (hVs : ∃ (g : ℕ) (a : Fin g → SimpleClosedCurve (𝓡 2) F), V.IsCompleteSystem a)
    (hV : ¬ V.windings ⊓ X.windings ≤ X'.windings) :
    V.windings ⊓ X'.windings ≤ X.windings := by
  obtain ⟨β, A, htr, hx, hA, hX, hX'⟩ := h.exists_windings
  obtain ⟨g, a, ha⟩ := hVs
  obtain ⟨Q, hQ, hQ'⟩ := ha.exists_pairing
  obtain ⟨L₀, ⟨h₀, h₁⟩, h₂⟩ := SetLike.not_le_iff_exists.1 hV
  obtain ⟨k, u, hu, rfl⟩ := Submodule.mem_span_insert.1 (hX ▸ h₁)
  rintro L ⟨hL, hL'⟩
  obtain ⟨l, v, hv, rfl⟩ := Submodule.mem_span_insert.1 (hX' ▸ hL')
  have hβ : Q (degree (curveMap β)) v = 0 := by
    refine eq_zero_of_mem_span (A := {degree (curveMap β)}) ?_ (Submodule.subset_span rfl) hv
    rintro _ rfl _ ⟨α, hα, rfl⟩
    exact (hQ' _ _).1 (hA α hα).1.symm
  have hγ : Q u (degree (curveMap γ)) = 0 := by
    refine eq_zero_of_mem_span (B := {degree (curveMap γ)}) ?_ hu (Submodule.subset_span rfl)
    rintro _ ⟨α, hα, rfl⟩ _ rfl
    exact (hQ' _ _).1 (hA α hα).2.1
  have huv : Q u v = 0 := by
    refine eq_zero_of_mem_span ?_ hu hv
    rintro _ ⟨α, hα, rfl⟩ _ ⟨α', hα', rfl⟩
    by_cases e : α' = α
    · rw [e]
      exact hQ _
    · exact (hQ' _ _).1 ((hA α hα).2.2 α' hα' e)
  have hkl := ha.isOfSystem.pairing_eq_zero hQ (fun α β => (hQ' α β).1) h₀ hL
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hβ, hγ, huv, smul_eq_mul,
    mul_zero, add_zero, mul_eq_zero, (hQ' β γ).2 htr hx, or_false] at hkl
  have hmem : ∀ {w}, w ∈ Submodule.span ℤ ((fun α => degree (curveMap α)) '' A) →
      w ∈ X.windings ∧ w ∈ X'.windings := fun hw =>
    ⟨hX ▸ Submodule.span_mono (subset_insert _ _) hw,
      hX' ▸ Submodule.span_mono (subset_insert _ _) hw⟩
  obtain rfl | rfl := hkl
  · rw [zero_smul, zero_add]
    exact (hmem hv).1
  · exact absurd (by rw [zero_smul, zero_add]; exact (hmem hu).2) h₂

end FurtherProofs.FloerNaturality

end
