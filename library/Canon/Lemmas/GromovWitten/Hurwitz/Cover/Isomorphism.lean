/-
Isomorphic framed covers.
-/
import Canon.Lemmas.GromovWitten.Hurwitz.Cover.Monodromy
import Canon.Lemmas.StableMappingClass.Moduli.Basic.Isomorphism

/-!
# Framed covers with the same factorisation

Two framed covers are isomorphic exactly when they have the same factorisation, and the isomorphism
is unique.

## Main results

* `GromovWitten.FramedCover.IsIso.factorisation_eq`
* `GromovWitten.FramedCover.exists_isIso`
* `GromovWitten.FramedCover.IsIso.eq`
-/

open Set Function Metric Topology Filter
open StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

variable {r n : ℕ} {b : Fin r → ℂ} {w : Fin n → ℕ}

namespace FramedCover

variable {C D : FramedCover b w} {B : Anchor b w}

/-- The coordinate does not vanish at an end. -/
theorem scale_ne_zero (C : FramedCover b w) (B : Anchor b w) (i : Fin n) : B.scale i ≠ 0 := by
  intro h
  have := B.scale_pow i
  rw [h, zero_pow (C.isSimpleCover.pos i).ne', mul_zero] at this
  exact zero_ne_one this

/-- The parameter of a disc round a pole is small near the pole. -/
theorem IsPoleEnd.exists_param {R c : ℂ} (hR : R ≠ 0) {i : Fin n} {A : ℂ → C.body}
    (hA : C.IsPoleEnd R c i A)
    (hAx : ∀ᶠ x in 𝓝[≠] C.pole i, ∃ u ∈ ring 0 1, (A u : C.carrier) = x) :
    ∃ p : C.carrier → ℂ, Tendsto p (𝓝[≠] C.pole i) (𝓝[≠] 0) ∧
      ∀ᶠ x in 𝓝[≠] C.pole i, (A (p x) : C.carrier) = x := by
  choose! p hp hpx using fun (x : C.carrier) (hx : ∃ u ∈ ring 0 1, (A u : C.carrier) = x) => hx
  refine ⟨p, tendsto_nhdsWithin_iff.2 ⟨Metric.tendsto_nhds.2 fun ε hε => ?_, ?_⟩, hAx.mono hpx⟩
  · have h := (tendsto_inv₀_cobounded.comp (C.tendsto_toFun i)).const_mul R
    rw [mul_zero] at h
    filter_upwards [hAx, Metric.tendsto_nhds.1 h (ε ^ w i) (by positivity)] with x hx hxε
    have h1 := hA.apply _ (hp x hx)
    rw [hpx x hx] at h1
    rw [comp_apply, h1, inv_div, mul_div_cancel₀ _ hR, dist_zero_right, norm_pow] at hxε
    rw [dist_zero_right]
    exact lt_of_pow_lt_pow_left₀ (w i) hε.le hxε
  · filter_upwards [hAx] with x hx using ne_zero_of_mem_ring le_rfl (hp x hx)

namespace IsIso

variable {e : RiemannSurface.Biholomorph C.carrier D.carrier} (h : C.IsIso D e)
include h

/-- An isomorphism carries points without pole to such points. -/
theorem notMem {x : C.carrier} (hx : x ∉ range C.pole) : e.toEquiv x ∉ range D.pole := by
  rintro ⟨i, hi⟩
  exact hx ⟨i, e.toEquiv.injective ((h.pole i).trans hi)⟩

/-- An isomorphism over the values that are not critical. -/
def bodyMap (x : C.body) : D.body :=
  ⟨e.toEquiv x, h.notMem x.2.1, by rw [mem_preimage, h.apply x x.2.1]; exact x.2.2⟩

theorem continuous_bodyMap : Continuous h.bodyMap :=
  ((biholHomeomorph e).continuous.comp continuous_subtype_val).subtype_mk _

theorem proj_bodyMap (x : C.body) : D.proj (h.bodyMap x) = C.proj x :=
  Subtype.ext (h.apply x x.2.1)

/-- The discs round the poles correspond. -/
theorem isPoleEnd {R c : ℂ} {i : Fin n} {A : ℂ → C.body} (hc : c ≠ 0) (hA : C.IsPoleEnd R c i A) :
    D.IsPoleEnd R c i fun u => h.bodyMap (A u) := by
  refine ⟨h.continuous_bodyMap.comp_continuousOn hA.continuousOn, fun u hu => ?_, ?_, ?_⟩
  · exact (h.apply _ (A u).2.1).trans (hA.apply u hu)
  · rw [← h.pole]
    exact ((biholHomeomorph e).continuous.tendsto _).comp hA.tendsto
  · have hlim : Tendsto (fun u => (A u : C.carrier)) (𝓝[≠] 0) (𝓝[≠] C.pole i) :=
      tendsto_nhdsWithin_iff.2 ⟨hA.tendsto, Eventually.of_forall fun u hu => (A u).2.1 ⟨i, hu.symm⟩⟩
    have h1 := ((h.coord i).comp hlim).mul hA.tendsto_coord
    rw [one_mul] at h1
    refine h1.congr' ?_
    filter_upwards [hA.tendsto_coord.eventually_ne hc] with u hu
    have hu' : C.coord i (A u) ≠ 0 := fun h0 => hu (by rw [h0, zero_div])
    exact div_mul_div_cancel₀ hu'

/-- The labels correspond. -/
theorem bodyMap_label (s : Σ i, Fin (w i)) : h.bodyMap (C.label B s) = D.label B s := by
  obtain ⟨i, m⟩ := s
  obtain ⟨A, -, hA⟩ := C.exists_isPoleEnd B.radius_pos B.norm_lt B.scale_pow
  rw [(hA i).1.label_eq, (h.isPoleEnd (C.scale_ne_zero B i) (hA i).1).label_eq]

/-- Isomorphic covers have the same permutations. -/
theorem monodromyHom_eq : C.monodromyHom B = D.monodromyHom B := by
  refine MonoidHom.ext fun γ => Equiv.ext fun s => (D.label B).injective (Subtype.ext ?_)
  rw [← h.bodyMap_label, label_monodromyHom, label_monodromyHom,
    C.isCoveringMap_proj.map_monodromy D.isCoveringMap_proj h.continuous_bodyMap h.proj_bodyMap]
  exact congrArg (fun x => (D.isCoveringMap_proj.monodromy γ x : D.body))
    (Subtype.ext (h.bodyMap_label s))

/-- **Isomorphic covers have the same factorisation.** -/
theorem factorisation_eq (B : Anchor b w) : C.factorisation B = D.factorisation B :=
  funext fun k => congrArg (fun φ => φ (B.loop (B.order k))) h.monodromyHom_eq

/-- **The isomorphism is unique.** -/
theorem eq (B : Anchor b w) (hn : 0 < n) {e' : RiemannSurface.Biholomorph C.carrier D.carrier}
    (h' : C.IsIso D e') : e = e' := by
  have hs : h.bodyMap = h'.bodyMap := by
    refine D.isCoveringMap_proj.eq_of_comp_eq h.continuous_bodyMap h'.continuous_bodyMap
      (funext fun x => (h.proj_bodyMap x).trans (h'.proj_bodyMap x).symm)
      (C.label B ⟨⟨0, hn⟩, ⟨0, C.isSimpleCover.pos _⟩⟩) ?_
    rw [h.bodyMap_label, h'.bodyMap_label]
  refine biholomorph_toEquiv_injective (DFunLike.coe_injective (Continuous.ext_on C.dense_body
    (biholHomeomorph e).continuous (biholHomeomorph e').continuous fun x hx => ?_))
  exact congrArg Subtype.val (congrFun hs ⟨x, hx⟩)

end IsIso

/-- A map over the plane is holomorphic. -/
theorem mdifferentiableAt_of_proj {F : C.body → D.body} (hF : Continuous F)
    (hFp : ∀ x, D.proj (F x) = C.proj x) {F' : C.carrier → D.carrier} (h : ∀ x : C.body, F' x = F x)
    {x : C.carrier} (hx : x ∈ C.body) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F' x := by
  have hc : ContinuousAt F' x := by
    refine (C.body.isOpenEmbedding'.continuousAt_iff (x := ⟨x, hx⟩)).1 ?_
    rw [show F' ∘ Subtype.val = Subtype.val ∘ F from funext h]
    exact (continuous_subtype_val.comp hF).continuousAt
  have hq : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω D.toFun (F' x) := by
    rw [h ⟨x, hx⟩]
    exact D.isLocalDiffeomorphAt (F _).2.1 (F _).2.2
  have hfF : ∀ y ∈ C.body, D.toFun (F' y) = C.toFun y := fun y hy => by
    rw [h ⟨y, hy⟩]
    exact congrArg Subtype.val (hFp ⟨y, hy⟩)
  refine MDifferentiableAt.congr_of_eventuallyEq (f := hq.localInverse ∘ C.toFun)
    ((hq.localInverse_mdifferentiableAt (by simp)).comp_of_eq x (C.mdifferentiableAt hx.1)
      (hfF x hx).symm) ?_
  filter_upwards [hc.eventually hq.localInverse_eventuallyEq_left, C.body.2.mem_nhds hx]
    with y hy hyb
  rw [comp_apply, ← hfF y hyb]
  exact hy.symm

/-- The permutations of the loops determine all others. -/
theorem monodromyHom_eq_of_factorisation_eq (h : C.factorisation B = D.factorisation B) :
    C.monodromyHom B = D.monodromyHom B := by
  have h1 : (C.monodromyHom B).comp (FreeGroup.lift B.loop) =
      (D.monodromyHom B).comp (FreeGroup.lift B.loop) := by
    refine FreeGroup.ext_hom _ _ fun j => ?_
    simpa [factorisation] using congrFun h (B.order.symm j)
  exact (MonoidHom.cancel_right B.bijective_lift.surjective).1 h1

/-- **Covers with the same factorisation are isomorphic.** -/
theorem exists_isIso (hn : 0 < n) (h : C.factorisation B = D.factorisation B) :
    ∃ e, C.IsIso D e := by
  classical
  have hhom := monodromyHom_eq_of_factorisation_eq h
  have : Nonempty (Σ i, Fin (w i)) := ⟨⟨⟨0, hn⟩, ⟨0, C.isSimpleCover.pos _⟩⟩⟩
  obtain ⟨F, hF, hFl⟩ := C.isCoveringMap_proj.exists_homeomorph_of_monodromy D.isCoveringMap_proj
    (C.label B) (D.label B) fun γ s => by
      rw [← label_monodromyHom, ← label_monodromyHom, hhom, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply]
  set F' : C.carrier → D.carrier :=
    extend Subtype.val (fun x : C.body => (F x : D.carrier)) fun _ => D.pole ⟨0, hn⟩
  set G' : D.carrier → C.carrier :=
    extend Subtype.val (fun x : D.body => (F.symm x : C.carrier)) fun _ => C.pole ⟨0, hn⟩
  have hF' : ∀ x : C.body, F' x = F x := fun x => Subtype.val_injective.extend_apply _ _ x
  have hG' : ∀ y : D.body, G' y = F.symm y := fun y => Subtype.val_injective.extend_apply _ _ y
  obtain ⟨e, he, -⟩ := exists_biholomorph_extend (F := F') (G := G') C.finite_compl_body
    D.finite_compl_body
    (fun x hx => mdifferentiableAt_of_proj F.continuous hF hF' (not_not.1 hx))
    (fun y hy => mdifferentiableAt_of_proj F.symm.continuous (fun y => by
      rw [← hF, F.apply_symm_apply]) hG' (not_not.1 hy))
    (fun x hx => by
      rw [hF' ⟨x, not_not.1 hx⟩]
      exact not_not.2 (F _).2)
    (fun y hy => by
      rw [hG' ⟨y, not_not.1 hy⟩]
      exact not_not.2 (F.symm _).2)
    (fun x hx => by rw [hF' ⟨x, not_not.1 hx⟩, hG', F.symm_apply_apply])
    (fun y hy => by rw [hG' ⟨y, not_not.1 hy⟩, hF', F.apply_symm_apply])
  have heF : ∀ x : C.body, e.toEquiv x = F x := fun x => (he (not_not.2 x.2)).trans (hF' x)
  have hec : Continuous e.toEquiv := (biholHomeomorph e).continuous
  obtain ⟨A, PA, hA⟩ := C.exists_isPoleEnd B.radius_pos B.norm_lt B.scale_pow
  obtain ⟨A', -, hA'⟩ := D.exists_isPoleEnd B.radius_pos B.norm_lt B.scale_pow
  have hFA : ∀ i, EqOn (fun u => F (A i u)) (A' i) (ring 0 1) := fun i => by
    refine D.isCoveringMap_proj.eqOn_of_comp_eqOn isPreconnected_ring
      (F.continuous.comp_continuousOn (hA i).1.continuousOn) (hA' i).1.continuousOn
      (fun u hu => ?_) (a := B.start i) ?_ ?_
    · refine (hF _).trans (Subtype.ext ?_)
      exact ((hA i).1.apply u hu).trans ((hA' i).1.apply u hu).symm
    · rw [← pow_mem_ring_iff (C.isSimpleCover.pos i), B.start_pow]
      exact B.radius_div_base_mem_ring
    · have h1 := (hA i).1.label_eq (B := B) ⟨0, C.isSimpleCover.pos i⟩
      have h2 := (hA' i).1.label_eq (B := B) ⟨0, C.isSimpleCover.pos i⟩
      rw [pow_zero, mul_one] at h1 h2
      rw [← h1, ← h2, hFl]
  have hpole : ∀ i, e.toEquiv (C.pole i) = D.pole i := fun i => by
    refine tendsto_nhds_unique ((hec.tendsto _).comp (hA i).1.tendsto)
      ((hA' i).1.tendsto.congr' ?_)
    filter_upwards [ring_mem_nhdsNE] with u hu
    rw [comp_apply, heF, ← hFA i hu]
  refine ⟨e, hpole, fun x hx => ?_, fun i => ?_⟩
  · have hex : e.toEquiv x ∉ range D.pole := by
      rintro ⟨i, hi⟩
      exact hx ⟨i, e.toEquiv.injective ((hpole i).trans hi)⟩
    have : (𝓝[(C.body : Set C.carrier)] x).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (C.dense_body x)
    refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[(C.body : Set C.carrier)] x)
      (((D.mdifferentiableAt hex).continuousAt.comp hec.continuousAt).mono_left nhdsWithin_le_nhds)
      ((C.mdifferentiableAt hx).continuousAt.mono_left nhdsWithin_le_nhds)
      (eventually_of_mem self_mem_nhdsWithin fun y hy => ?_)
    rw [comp_apply, heF ⟨y, hy⟩]
    exact congrArg Subtype.val (hF ⟨y, hy⟩)
  · obtain ⟨p, hp, hpx⟩ :=
      (hA i).1.exists_param (Complex.ofReal_ne_zero.2 B.radius_pos.ne') (hA i).2
    have h1 := ((hA' i).1.tendsto_coord.comp hp).div ((hA i).1.tendsto_coord.comp hp)
      (C.scale_ne_zero B i)
    rw [div_self (C.scale_ne_zero B i)] at h1
    refine h1.congr' ?_
    filter_upwards [hpx, hp.eventually ring_mem_nhdsNE] with x hx hxr
    have hx0 := ne_zero_of_mem_ring le_rfl hxr
    simp only [Pi.div_apply, comp_apply]
    rw [← hFA i hxr, ← heF, hx, div_div_div_cancel_right₀ hx0]

end FramedCover

end GromovWitten
