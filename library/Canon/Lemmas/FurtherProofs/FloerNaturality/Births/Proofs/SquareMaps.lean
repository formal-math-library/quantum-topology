/-
Diffeomorphisms that carry two disjoint circles along, after surgery on either circle.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BasedGroupoid
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CutInduces

/-!
# Diffeomorphisms and squares of cuts

Two disjoint circles are cut one after the other in both orders. A diffeomorphism that induces one
after surgery on the first circle, and then after surgery on both, also induces one after surgery on
the second circle: near the centres of the caps it is the diffeomorphism after surgery on both.

## Main results

* `FurtherProofs.FloerNaturality.Cut.exists_induces_of_both`: a diffeomorphism that extends over
  the caps of both circles extends over those of one;
* `FurtherProofs.FloerNaturality.Cut.IsSquare.exists_induces`: the other two sides of a square.
-/

noncomputable section

open Set Filter Canon Canon.SimpleClosedCurve
open scoped Manifold ContDiff Topology

namespace FurtherProofs.FloerNaturality.Cut

open BasedSurface

variable {F F' : BasedSurface}

/-- Near the centres of the caps there are only points near the circle. -/
theorem compl_image_toFun_mem_nhds (K : Cut F) {U : Set F} (hU : IsOpen U)
    (hKU : K.curve.range ⊆ U) {z : K.base} (hz : z ∈ K.cap.centres) :
    (K.cap.toFun '' Uᶜ)ᶜ ∈ 𝓝 z := by
  have hc : IsCompact (K.cap.toFun '' Uᶜ) := hU.isClosed_compl.isCompact.image_of_continuousOn
    (K.cap.contMDiffOn_toFun.continuousOn.mono (compl_subset_compl.2 hKU))
  refine hc.isClosed.isOpen_compl.mem_nhds ?_
  rintro ⟨x, hx, rfl⟩
  exact K.cap.mapsTo_toFun (fun h => hx (hKU h)) hz

variable {K : Cut F} {K' : Cut F'} {L : Cut K.base} {L' : Cut K'.base} {g : Diffeo F F'}
  {h : Diffeo L.base L'.base} {A : Set F}

/-- The centres of the caps of the first circle do not go to those of the second one. -/
private theorem apply_centre_notMem (hA : IsCompact A) (hAK : Disjoint A K.curve.range)
    (hL : K.cap.toFun '' A = L.curve.range) (hL' : K'.cap.toFun '' (g '' A) = L'.curve.range)
    (hg : g '' K.curve.range = K'.curve.range)
    (hh : ∀ x ∉ A ∪ K.curve.range,
      h (L.cap.toFun (K.cap.toFun x)) = L'.cap.toFun (K'.cap.toFun (g x)))
    {z : K.base} (hz : z ∈ K.cap.centres) : h (L.cap.toFun z) ∉ L'.cap.centres := by
  intro hw
  have hgK : ∀ x ∉ K.curve.range, g x ∉ K'.curve.range := fun x hx h => by
    rw [← hg] at h
    exact hx (g.toDiffeomorph.injective.mem_set_image.1 h)
  have hinv : ∀ x ∉ K.curve.range,
      g.toDiffeomorph.symm (K'.cap.invFun (K'.cap.toFun (g x))) = x := fun x hx =>
    (congrArg g.toDiffeomorph.symm (K'.cap.leftInvOn (hgK x hx))).trans
      (g.toDiffeomorph.symm_apply_apply x)
  obtain ⟨V, U, hV, hU, hAV, hKU, hVU⟩ :=
    SeparatedNhds.of_isCompact_isCompact hA K.curve.isCompact_range hAK
  have hW := K'.cap.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage
    CutAndCap.isOpen_compl_centres (hV.preimage g.toDiffeomorph.symm.continuous)
  have hLW : L'.curve.range ⊆
      K'.cap.centresᶜ ∩ K'.cap.invFun ⁻¹' (g.toDiffeomorph.symm ⁻¹' V) := by
    rw [← hL']
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    have haK := disjoint_left.1 hAK ha
    exact ⟨K'.cap.mapsTo_toFun (hgK a haK), show _ ∈ V from mem_of_eq_of_mem (hinv a haK) (hAV ha)⟩
  have hzL : z ∉ L.curve.range := by
    rw [← hL]
    rintro ⟨a, ha, rfl⟩
    exact K.cap.mapsTo_toFun (disjoint_left.1 hAK ha) hz
  have h1 : ∀ᶠ y in 𝓝 z, h (L.cap.toFun y) ∉ L'.cap.toFun ''
      (K'.cap.centresᶜ ∩ K'.cap.invFun ⁻¹' (g.toDiffeomorph.symm ⁻¹' V))ᶜ :=
    (h.toDiffeomorph.continuous.continuousAt.comp
      (CutAndCap.contMDiffAt_toFun hzL).continuousAt).eventually
      (L'.compl_image_toFun_mem_nhds hW hLW hw)
  have h2 : ∀ᶠ y in 𝓝 z, y ∉ K.cap.toFun '' Uᶜ := K.compl_image_toFun_mem_nhds hU hKU hz
  have h3 : ∀ᶠ y in 𝓝 z, y ∉ L.curve.range :=
    L.curve.isCompact_range.isClosed.isOpen_compl.mem_nhds hzL
  obtain ⟨y, hy, hy1, hy2, hy3⟩ := ((mem_closure_iff_frequently.1
    (dense_compl_of_finite (EuclideanSpace ℝ (Fin 2)) CutAndCap.finite_centres z)).and_eventually
    (h1.and (h2.and h3))).exists
  have hx : K.cap.invFun y ∉ K.curve.range := K.cap.mapsTo_invFun hy
  have hxy : K.cap.toFun (K.cap.invFun y) = y := K.cap.rightInvOn hy
  have h4 := hh _ fun h => h.elim (fun h => hy3 (hL ▸ ⟨_, h, hxy⟩)) hx
  rw [hxy] at h4
  have h5 : K'.cap.toFun (g (K.cap.invFun y)) ∈
      K'.cap.centresᶜ ∩ K'.cap.invFun ⁻¹' (g.toDiffeomorph.symm ⁻¹' V) := by
    by_contra h
    exact hy1 ⟨_, h, h4.symm⟩
  refine disjoint_left.1 hVU (mem_of_eq_of_mem (hinv _ hx).symm h5.2) ?_
  by_contra h
  exact hy2 ⟨_, h, hxy⟩

/-- The smooth map after surgery on the first circle. -/
private theorem exists_contMDiff_of_both (hA : IsCompact A) (hAK : Disjoint A K.curve.range)
    (hL : K.cap.toFun '' A = L.curve.range) (hL' : K'.cap.toFun '' (g '' A) = L'.curve.range)
    (hg : g '' K.curve.range = K'.curve.range)
    (hh : ∀ x ∉ A ∪ K.curve.range,
      h (L.cap.toFun (K.cap.toFun x)) = L'.cap.toFun (K'.cap.toFun (g x))) :
    ∃ Φ : K.base → K'.base, ContMDiff (𝓡 2) (𝓡 2) ∞ Φ ∧
      (∀ x ∉ K.curve.range, Φ (K.cap.toFun x) = K'.cap.toFun (g x)) ∧
      ∀ y ∉ L.curve.range, h (L.cap.toFun y) = L'.cap.toFun (Φ y) := by
  classical
  have hgK : ∀ x ∉ K.curve.range, g x ∉ K'.curve.range := fun x hx h => by
    rw [← hg] at h
    exact hx (g.toDiffeomorph.injective.mem_set_image.1 h)
  have hKL : ∀ x ∉ A ∪ K.curve.range, K'.cap.toFun (g x) ∉ L'.curve.range := fun x hx h => by
    rw [← hL'] at h
    obtain ⟨_, ⟨a, ha, rfl⟩, hax⟩ := h
    exact hx (.inl (g.toDiffeomorph.injective (K'.cap.leftInvOn.injOn
      (hgK _ (disjoint_left.1 hAK ha)) (hgK _ fun h => hx (.inr h)) hax) ▸ ha))
  have hoff : ∀ y ∉ K.cap.centres, y ∉ L.curve.range → K.cap.invFun y ∉ A ∪ K.curve.range :=
    fun y hy hyL h => h.elim (fun h => hyL (hL ▸ ⟨_, h, K.cap.rightInvOn hy⟩))
      (K.cap.mapsTo_invFun hy)
  let φ : K.base → K'.base := fun y => K'.cap.toFun (g (K.cap.invFun y))
  let ψ : K.base → K'.base := fun y => L'.cap.invFun (h (L.cap.toFun y))
  have hφ : ∀ y ∉ K.cap.centres, ContMDiffAt (𝓡 2) (𝓡 2) ∞ φ y := fun y hy =>
    (CutAndCap.contMDiffAt_toFun (hgK _ (K.cap.mapsTo_invFun hy))).comp y
      (g.toDiffeomorph.contMDiff.contMDiffAt.comp y (CutAndCap.contMDiffAt_invFun hy))
  have hφL : ∀ y ∉ K.cap.centres, y ∉ L.curve.range → h (L.cap.toFun y) = L'.cap.toFun (φ y) :=
    fun y hy hyL => by
      have h1 := hh _ (hoff y hy hyL)
      rwa [K.cap.rightInvOn hy] at h1
  have hmem : ∀ y ∉ L.curve.range, h (L.cap.toFun y) ∉ L'.cap.centres := fun y hy => by
    by_cases hyK : y ∈ K.cap.centres
    · exact apply_centre_notMem hA hAK hL hL' hg hh hyK
    · rw [hφL y hyK hy]
      exact L'.cap.mapsTo_toFun (hKL _ (hoff y hyK hy))
  have hψ : ∀ y ∉ L.curve.range, ContMDiffAt (𝓡 2) (𝓡 2) ∞ ψ y := fun y hy =>
    (CutAndCap.contMDiffAt_invFun (hmem y hy)).comp y
      (h.toDiffeomorph.contMDiff.contMDiffAt.comp y (CutAndCap.contMDiffAt_toFun hy))
  have heq : ∀ y ∉ K.cap.centres, y ∉ L.curve.range → ψ y = φ y := fun y hy hyL => by
    show L'.cap.invFun _ = _
    rw [hφL y hy hyL, L'.cap.leftInvOn (hKL _ (hoff y hy hyL))]
  have hzL : ∀ z ∈ K.cap.centres, z ∉ L.curve.range := fun z hz => by
    rw [← hL]
    rintro ⟨a, ha, rfl⟩
    exact K.cap.mapsTo_toFun (disjoint_left.1 hAK ha) hz
  let Φ : K.base → K'.base := K.cap.centres.piecewise ψ φ
  have h1 : ∀ y ∉ K.cap.centres, Φ y = φ y := fun y hy => piecewise_eq_of_notMem _ _ _ hy
  have h2 : ∀ y ∉ L.curve.range, Φ y = ψ y := fun y hy => by
    by_cases hyK : y ∈ K.cap.centres
    · exact piecewise_eq_of_mem _ _ _ hyK
    · rw [h1 y hyK, heq y hyK hy]
  refine ⟨Φ, fun y => ?_, fun x hx => ?_, fun y hy => ?_⟩
  · by_cases hyK : y ∈ K.cap.centres
    · exact (hψ y (hzL y hyK)).congr_of_eventuallyEq (eventually_of_mem
        (L.curve.isCompact_range.isClosed.isOpen_compl.mem_nhds (hzL y hyK)) h2)
    · exact (hφ y hyK).congr_of_eventuallyEq (eventually_of_mem
        (CutAndCap.isOpen_compl_centres.mem_nhds hyK) h1)
  · rw [h1 _ (K.cap.mapsTo_toFun hx)]
    exact congrArg (fun x => K'.cap.toFun (g x)) (K.cap.leftInvOn hx)
  · rw [h2 y hy]
    exact (L'.cap.rightInvOn (hmem y hy)).symm

/-- Smooth maps after surgery that extend a diffeomorphism and its inverse are inverse. -/
private theorem apply_apply_of_extends (hg : g '' K.curve.range = K'.curve.range)
    {Φ : K.base → K'.base} {Ψ : K'.base → K.base} (hΦ : Continuous Φ) (hΨ : Continuous Ψ)
    (hΦK : ∀ x ∉ K.curve.range, Φ (K.cap.toFun x) = K'.cap.toFun (g x))
    (hΨK : ∀ x ∉ K'.curve.range, Ψ (K'.cap.toFun x) = K.cap.toFun (g.symm x)) (y : K.base) :
    Ψ (Φ y) = y := by
  refine congrFun ((hΨ.comp hΦ).ext_on (dense_compl_of_finite (EuclideanSpace ℝ (Fin 2))
    CutAndCap.finite_centres) continuous_id fun y hy => ?_) y
  have hx : K.cap.invFun y ∉ K.curve.range := K.cap.mapsTo_invFun hy
  have hgx : g (K.cap.invFun y) ∉ K'.curve.range := fun h => by
    rw [← hg] at h
    exact hx (g.toDiffeomorph.injective.mem_set_image.1 h)
  have h1 := hΦK _ hx
  rw [K.cap.rightInvOn hy] at h1
  exact (congrArg Ψ h1).trans ((hΨK _ hgx).trans ((congrArg K.cap.toFun
    (g.toDiffeomorph.symm_apply_apply _)).trans (K.cap.rightInvOn hy)))

/-- **A diffeomorphism that extends over the caps of two disjoint circles** extends over those of
the first one. -/
theorem exists_induces_of_both (hA : IsCompact A) (hAK : Disjoint A K.curve.range)
    (hL : K.cap.toFun '' A = L.curve.range) (hL' : K'.cap.toFun '' (g '' A) = L'.curve.range)
    (hg : g '' K.curve.range = K'.curve.range)
    (hh : ∀ x ∉ A ∪ K.curve.range,
      h (L.cap.toFun (K.cap.toFun x)) = L'.cap.toFun (K'.cap.toFun (g x))) :
    ∃ k : Diffeo K.base K'.base, K.Induces K' g k ∧ L.Induces L' k h := by
  have hgs : ∀ B : Set F, g.symm '' (g '' B) = B := fun B =>
    g.toDiffeomorph.toEquiv.symm_image_image B
  obtain ⟨Φ, hΦ, hΦK, hΦL⟩ := exists_contMDiff_of_both hA hAK hL hL' hg hh
  obtain ⟨Ψ, hΨ, hΨK, -⟩ := exists_contMDiff_of_both (g := g.symm) (h := h.symm)
    (hA.image g.toDiffeomorph.continuous)
    (hg ▸ (disjoint_image_iff g.toDiffeomorph.injective).2 hAK) hL' ((hgs A).symm ▸ hL)
    (hg ▸ hgs _) (fun x hx => by
      obtain ⟨x, rfl⟩ := g.toDiffeomorph.surjective x
      have h1 := hh x fun h => hx (h.imp (mem_image_of_mem g) fun h => hg ▸ mem_image_of_mem g h)
      exact (congrArg h.symm h1.symm).trans ((h.toDiffeomorph.symm_apply_apply _).trans (congrArg
        (fun x => L.cap.toFun (K.cap.toFun x)) (g.toDiffeomorph.symm_apply_apply x).symm)))
  have hgK : g F.point ∉ K'.curve.range := g.map_point.symm ▸ K'.notMem
  have ho : PreservesOrientationAt K.base.surface.orientation K'.base.surface.orientation Φ
      (K.cap.toFun F.point) := by
    have h1 : PreservesOrientationAt F.surface.orientation K.base.surface.orientation K.cap.toFun
        F.point := K.cap.preservesOrientationAt _ K.notMem
    have h2 : PreservesOrientationAt F.surface.orientation K'.base.surface.orientation
        (K'.cap.toFun ∘ g) F.point :=
      PreservesOrientationAt.comp (K'.cap.preservesOrientationAt _ hgK)
        (g.isOrientationPreserving _)
        ((CutAndCap.contMDiffAt_toFun hgK).mdifferentiableAt (by simp))
        (g.toDiffeomorph.contMDiff.mdifferentiable (by simp) _)
    exact h1.of_comp_right (h2.congr (eventually_of_mem
      (K.curve.isCompact_range.isClosed.isOpen_compl.mem_nhds K.notMem) hΦK))
      (hΦ.mdifferentiable (by simp) _)
      ((CutAndCap.contMDiffAt_toFun K.notMem).mdifferentiableAt (by simp))
  obtain ⟨k, hk⟩ := BasedSurface.exists_diffeo (F := K.base) (F' := K'.base)
    ⟨⟨Φ, Ψ, apply_apply_of_extends hg hΦ.continuous hΨ.continuous hΦK hΨK,
      apply_apply_of_extends (g := g.symm) (hg ▸ hgs _) hΨ.continuous hΦ.continuous hΨK hΦK⟩,
      hΦ, hΨ⟩ ((hΦK _ K.notMem).trans (congrArg K'.cap.toFun g.map_point)) ho
  have hkΦ : ∀ y, k y = Φ y := fun y => congrArg (fun e : K.base ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ K'.base => e y) hk
  refine ⟨k, ⟨hg, fun x hx => (hkΦ _).trans (hΦK x hx)⟩, ?_, fun y hy => ?_⟩
  · rw [← hL, ← hL']
    exact (image_image k K.cap.toFun A).trans ((image_congr fun a ha =>
      (hkΦ _).trans (hΦK a (disjoint_left.1 hAK ha))).trans (image_image K'.cap.toFun g A).symm)
  · rw [hΦL y hy, hkΦ]

/-- **The other two sides of a square**: a diffeomorphism that carries two disjoint circles along,
one after the other, carries them along in the other order. -/
theorem IsSquare.exists_induces {F₁ F₂ : BasedSurface} {K₁ K₁' : Cut F₁} {L₁' : Cut K₁.base}
    {L₁ : Cut K₁'.base} {h₁ : Diffeo L₁'.base L₁.base} (hs₁ : K₁.IsSquare K₁' L₁' L₁ h₁)
    {K₂ K₂' : Cut F₂} {L₂' : Cut K₂.base} {L₂ : Cut K₂'.base} {h₂ : Diffeo L₂'.base L₂.base}
    (hs₂ : K₂.IsSquare K₂' L₂' L₂ h₂) {g : Diffeo F₁ F₂} {k : Diffeo K₁.base K₂.base}
    {m : Diffeo L₁'.base L₂'.base} (hg : K₁.Induces K₂ g k) (hk : L₁'.Induces L₂' k m) :
    ∃ k' : Diffeo K₁'.base K₂'.base, K₁'.Induces K₂' g k' ∧
      L₁.Induces L₂ k' (h₁.symm.trans (m.trans h₂)) := by
  have hoff : ∀ x ∉ K₁.curve.range, g x ∉ K₂.curve.range := fun x hx h => by
    rw [← hg.image_curve] at h
    exact hx (g.toDiffeomorph.injective.mem_set_image.1 h)
  have hd := disjoint_left.1 hs₁.disjoint.symm
  have hg' : g '' K₁'.curve.range = K₂'.curve.range := by
    refine (K₂.cap.leftInvOn.injOn.image_eq_image_iff ?_ fun x hx =>
      disjoint_left.1 hs₂.disjoint.symm hx).1 ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact hoff x (hd hx)
    · rw [hs₂.image_curve', ← hk.image_curve, ← hs₁.image_curve']
      exact (image_image K₂.cap.toFun g _).trans ((image_congr fun x hx =>
        (hg.apply_toFun x (hd hx)).symm).trans (image_image k K₁.cap.toFun _).symm)
  refine exists_induces_of_both K₁.curve.isCompact_range hs₁.disjoint hs₁.image_curve
    (hg.image_curve.symm ▸ hs₂.image_curve) hg' fun x hx => ?_
  have hxK : x ∉ K₁.curve.range := fun h => hx (.inl h)
  have hxL : K₁.cap.toFun x ∉ L₁'.curve.range := fun h => by
    rw [← hs₁.image_curve'] at h
    obtain ⟨y, hy, hyx⟩ := h
    exact hx (.inr (K₁.cap.leftInvOn.injOn (hd hy) hxK hyx ▸ hy))
  have hgx : g x ∉ K₂.curve.range ∪ K₂'.curve.range := fun h => h.elim (hoff x hxK) fun h => by
    rw [← hg'] at h
    exact hx (.inr (g.toDiffeomorph.injective.mem_set_image.1 h))
  rw [← hs₁.apply_toFun x hx, ← hs₂.apply_toFun _ hgx, ← hg.apply_toFun x hxK,
    ← hk.apply_toFun _ hxL]
  exact congrArg (fun y => h₂ (m y)) (h₁.toDiffeomorph.symm_apply_apply _)

end FurtherProofs.FloerNaturality.Cut

end
