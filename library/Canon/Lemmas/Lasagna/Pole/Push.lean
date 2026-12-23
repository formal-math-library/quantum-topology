/-
Link cobordisms carried by a diffeomorphism of open sets of space.
-/
import Canon.Lemmas.Knot.Cobordism.Symm
import Canon.Lemmas.Lasagna.Pole.Image
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Pushed cobordisms

A diffeomorphism `f` of open sets of `ℝ³` carries the link cobordisms over its source to link
cobordisms over its target, height by height.  An ambient isotopy of a cobordism that moves only
points over a compact set of the source is carried along.

* `Lasagna.Pole.IsPushed f S T`: the cobordism `T` is the image of `S`.
* `Lasagna.Pole.exists_pushed_isotopy`: the isotopy of the target space-time.
* `Lasagna.Pole.IsPushed.exists_moved`: isotopies over the source are carried along.
-/

open Knot Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Lasagna.Pole

variable {n₀ n₁ m₀ m₁ : ℕ}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {M₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m₀}
  {M₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m₁}

/-- A diffeomorphism of open sets of `ℝ³`. -/
structure SpaceChange where
  /-- The map with its inverse. -/
  toOpenPartialHomeomorph :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
  /-- The map is smooth. -/
  contDiffOn' : ContDiffOn ℝ ∞ toOpenPartialHomeomorph toOpenPartialHomeomorph.source
  /-- The inverse is smooth. -/
  contDiffOn_symm' :
    ContDiffOn ℝ ∞ toOpenPartialHomeomorph.symm toOpenPartialHomeomorph.target

namespace SpaceChange

variable (f : SpaceChange)

/-- The map of space-time: the change at every height. -/
def timed : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3) × ℝ)
    (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  f.toOpenPartialHomeomorph.prod (OpenPartialHomeomorph.refl ℝ)

theorem timed_apply (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    f.timed p = (f.toOpenPartialHomeomorph p.1, p.2) := rfl

theorem timed_symm_apply (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    f.timed.symm p = (f.toOpenPartialHomeomorph.symm p.1, p.2) := rfl

theorem mem_timed_source {p : EuclideanSpace ℝ (Fin 3) × ℝ} :
    p ∈ f.timed.source ↔ p.1 ∈ f.toOpenPartialHomeomorph.source := by
  simp [timed]

theorem mem_timed_target {p : EuclideanSpace ℝ (Fin 3) × ℝ} :
    p ∈ f.timed.target ↔ p.1 ∈ f.toOpenPartialHomeomorph.target := by
  simp [timed]

theorem contDiffOn_timed : ContDiffOn ℝ ∞ f.timed f.timed.source :=
  (f.contDiffOn'.comp contDiffOn_fst fun _ hp => f.mem_timed_source.1 hp).prodMk contDiffOn_snd

theorem contDiffOn_timed_symm : ContDiffOn ℝ ∞ f.timed.symm f.timed.target :=
  (f.contDiffOn_symm'.comp contDiffOn_fst fun _ hp => f.mem_timed_target.1 hp).prodMk
    contDiffOn_snd

theorem differentiableAt_timed {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : p ∈ f.timed.source) :
    DifferentiableAt ℝ f.timed p :=
  (f.contDiffOn_timed.contDiffAt (f.timed.open_source.mem_nhds hp)).differentiableAt (by simp)

/-- A map of space-time that rests off a set of lines, carried to the target: it rests off the
target. -/
def pushMap (F : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ)
    (p : EuclideanSpace ℝ (Fin 3) × ℝ) : EuclideanSpace ℝ (Fin 3) × ℝ := by
  classical exact if p ∈ f.timed.target then f.timed (F (f.timed.symm p)) else p

theorem pushMap_timed (F : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ)
    {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : p ∈ f.timed.source) :
    f.pushMap F (f.timed p) = f.timed (F p) := by
  simp [pushMap, f.timed.map_source hp, f.timed.left_inv hp]

theorem pushMap_of_notMem (F : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ)
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hF : ∀ p, p.1 ∉ K → F p = p)
    {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : p.1 ∉ f.toOpenPartialHomeomorph '' K) :
    f.pushMap F p = p := by
  classical
  by_cases h : p ∈ f.timed.target
  · rw [pushMap, if_pos h, hF, f.timed.right_inv h]
    exact fun hK => hp ⟨_, hK, congrArg Prod.fst (f.timed.right_inv h)⟩
  · rw [pushMap, if_neg h]

/-- A bijection that rests off lines over the source keeps the source. -/
theorem mapsTo_source {F : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ}
    (hinj : Function.Injective F) {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : K ⊆ f.toOpenPartialHomeomorph.source) (hF : ∀ p, p.1 ∉ K → F p = p) :
    MapsTo F f.timed.source f.timed.source := fun p hp => by
  rw [f.mem_timed_source]
  by_contra h
  have he : F p = p := hinj (hF _ fun hc => h (hK hc))
  exact h (he.symm ▸ f.mem_timed_source.1 hp)

theorem pushMap_pushMap {F G : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ}
    (hG : MapsTo G f.timed.source f.timed.source) (hFG : ∀ p, F (G p) = p)
    (p : EuclideanSpace ℝ (Fin 3) × ℝ) : f.pushMap F (f.pushMap G p) = p := by
  classical
  by_cases h : p ∈ f.timed.target
  · have hs := hG (f.timed.map_target h)
    rw [show f.pushMap G p = f.timed (G (f.timed.symm p)) by simp [pushMap, h],
      f.pushMap_timed _ hs, hFG, f.timed.right_inv h]
  · simp [pushMap, h]

/-- A smooth family of maps that rest off lines over a compact set of the source is carried to a
smooth family. -/
theorem contDiff_pushMap {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : P → EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ}
    (hF : ContDiff ℝ ∞ fun q : P × (EuclideanSpace ℝ (Fin 3) × ℝ) => F q.1 q.2)
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hKc : IsCompact K)
    (hK : K ⊆ f.toOpenPartialHomeomorph.source)
    (hinj : ∀ s, Function.Injective (F s)) (hfix : ∀ s p, p.1 ∉ K → F s p = p) :
    ContDiff ℝ ∞ fun q : P × (EuclideanSpace ℝ (Fin 3) × ℝ) => f.pushMap (F q.1) q.2 := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  by_cases h : q.2 ∈ f.timed.target
  · have hin : ContDiffAt ℝ ∞ (fun z : P × (EuclideanSpace ℝ (Fin 3) × ℝ) =>
        F z.1 (f.timed.symm z.2)) q :=
      hF.contDiffAt.comp q (contDiffAt_fst.prodMk
        ((f.contDiffOn_timed_symm.contDiffAt (f.timed.open_target.mem_nhds h)).comp q
          contDiffAt_snd))
    have hsrc := f.mapsTo_source (hinj q.1) hK (hfix q.1) (f.timed.map_target h)
    refine ((f.contDiffOn_timed.contDiffAt (f.timed.open_source.mem_nhds hsrc)).comp q
      hin).congr_of_eventuallyEq ?_
    filter_upwards [(f.timed.open_target.preimage continuous_snd).mem_nhds h] with z hz
    simp [pushMap, show z.2 ∈ f.timed.target from hz]
  · have hcl : IsClosed (f.toOpenPartialHomeomorph '' K) :=
      (hKc.image_of_continuousOn (f.toOpenPartialHomeomorph.continuousOn.mono hK)).isClosed
    have hq : q.2.1 ∉ f.toOpenPartialHomeomorph '' K := fun ⟨x, hx, hxq⟩ =>
      h (f.mem_timed_target.2 (hxq ▸ f.toOpenPartialHomeomorph.map_source (hK hx)))
    refine contDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [(hcl.isOpen_compl.preimage (continuous_fst.comp continuous_snd)).mem_nhds hq]
      with z hz
    exact f.pushMap_of_notMem _ (hfix z.1) hz

end SpaceChange

/-- The cobordism `T` is the image of `S` under the change of space, orientation included. -/
def IsPushed (f : SpaceChange) (S : LinkCobordism L₀ L₁) (T : LinkCobordism M₀ M₁) : Prop :=
  S.carrier ⊆ f.timed.source ∧ T.carrier = f.timed '' S.carrier ∧
    ∀ V φ, IsPositiveChart S.carrier S.coframe V φ →
      IsPositiveChart T.carrier T.coframe V (f.timed ∘ φ)

/-- An isotopy of space-time over a compact set of the source gives one of the target. -/
theorem exists_pushed_isotopy (f : SpaceChange)
    (ψ : ℝ → (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯ (EuclideanSpace ℝ (Fin 3) × ℝ))
    (hs : ContDiff ℝ ∞ fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => ψ p.1 p.2)
    (h0 : ∀ p, ψ 0 p = p) {δ : ℝ}
    (hfix : ∀ u p, p.2 < δ ∨ 1 - δ < p.2 → ψ u p = p)
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hKc : IsCompact K)
    (hK : K ⊆ f.toOpenPartialHomeomorph.source) (hψK : ∀ u p, p.1 ∉ K → ψ u p = p) :
    ∃ Ψ : ℝ → (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ),
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯ (EuclideanSpace ℝ (Fin 3) × ℝ),
      ContDiff ℝ ∞ (fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => Ψ p.1 p.2) ∧
      (∀ p, Ψ 0 p = p) ∧ (∀ u p, p.2 < δ ∨ 1 - δ < p.2 → Ψ u p = p) ∧
      (∀ u, MapsTo (ψ u) f.timed.source f.timed.source) ∧
      ∀ u, ∀ p ∈ f.timed.source, Ψ u (f.timed p) = f.timed (ψ u p) := by
  classical
  have hψK' : ∀ u p, p.1 ∉ K → (ψ u).symm p = p := fun u p hp => by
    conv_lhs => rw [← hψK u p hp]
    exact (ψ u).symm_apply_apply p
  have hms : ∀ u, MapsTo (ψ u) f.timed.source f.timed.source := fun u =>
    f.mapsTo_source (ψ u).injective hK (hψK u)
  have hms' : ∀ u, MapsTo (ψ u).symm f.timed.source f.timed.source := fun u =>
    f.mapsTo_source (ψ u).symm.injective hK (hψK' u)
  have hsm := f.contDiff_pushMap hs hKc hK (fun u => (ψ u).injective) hψK
  have hsm' : ∀ u, ContDiff ℝ ∞ (f.pushMap (ψ u).symm) := fun u =>
    (f.contDiff_pushMap (P := ℝ) (F := fun _ => (ψ u).symm)
      ((ψ u).symm.contMDiff.contDiff.comp contDiff_snd) hKc hK (fun _ => (ψ u).symm.injective)
      fun _ => hψK' u).comp (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id)
  refine ⟨fun u =>
    { toFun := f.pushMap (ψ u)
      invFun := f.pushMap (ψ u).symm
      left_inv := f.pushMap_pushMap (hms u) (ψ u).symm_apply_apply
      right_inv := f.pushMap_pushMap (hms' u) (ψ u).apply_symm_apply
      contMDiff_toFun :=
        contMDiff_iff_contDiff.2 (hsm.comp (contDiff_const.prodMk contDiff_id))
      contMDiff_invFun := contMDiff_iff_contDiff.2 (hsm' u) },
    hsm, fun p => ?_, fun u p hp => ?_, hms, fun u p hp => f.pushMap_timed _ hp⟩
  · show f.pushMap (ψ 0) p = p
    by_cases h : p ∈ f.timed.target <;> simp [SpaceChange.pushMap, h, h0]
  · show f.pushMap (ψ u) p = p
    by_cases h : p ∈ f.timed.target
    · have e : ψ u (f.timed.symm p) = f.timed.symm p := hfix u _ hp
      simp [SpaceChange.pushMap, h, e]
    · simp [SpaceChange.pushMap, h]

/-- A linear map keeps the comparison of two bases of one plane. -/
theorem wedge_pos_of_combination {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (D : E →L[ℝ] E')
    {c : (E' →L[ℝ] ℝ) × (E' →L[ℝ] ℝ)} {u w u' w' : E} {a b c' d : ℝ}
    (hdet : 0 < a * d - b * c') (hu : u = a • u' + c' • w') (hw : w = b • u' + d • w')
    (hpos : 0 < wedge c (D u') (D w')) : 0 < wedge c (D u) (D w) := by
  have he : wedge c (D u) (D w) = (a * d - b * c') * wedge c (D u') (D w') := by
    simp only [hu, hw, wedge, map_add, map_smul, smul_eq_mul]
    ring
  rw [he]
  exact mul_pos hdet hpos

/-- Parametrizations that a change of space-time carries to positive ones through every point
decide for all of them. -/
theorem isPositiveChart_timed_comp (f : SpaceChange) {S : LinkCobordism L₀ L₁}
    {T : LinkCobordism M₀ M₁} (hsub : S.carrier ⊆ f.timed.source)
    (hcar : T.carrier = f.timed '' S.carrier)
    (hcov : ∀ p ∈ S.carrier, ∃ W ξ r, IsPositiveChart S.carrier S.coframe W ξ ∧ r ∈ W ∧
      ξ r = p ∧ IsPositiveChart T.carrier T.coframe W (f.timed ∘ ξ))
    {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ}
    (hφ : IsPositiveChart S.carrier S.coframe V φ) :
    IsPositiveChart T.carrier T.coframe V (f.timed ∘ φ) := by
  have hmem : MapsTo φ V f.timed.source := fun q hq => hsub (hφ.mapsTo hq)
  refine ⟨hφ.isOpen, f.contDiffOn_timed.comp hφ.contDiffOn hmem,
    f.timed.injOn.comp hφ.injOn hmem, fun V' hV' ho => ?_, fun q hq => ?_⟩
  · obtain ⟨O, hO, hOe⟩ := hφ.exists_isOpen_image hV' ho
    refine ⟨f.timed '' (f.timed.source ∩ O), f.timed.isOpen_image_source_inter hO, ?_⟩
    rw [image_comp, hOe, hcar]
    ext y
    constructor
    · rintro ⟨x, ⟨hxS, hxO⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hxS, mem_image_of_mem _ ⟨hsub hxS, hxO⟩⟩
    · rintro ⟨⟨x, hxS, rfl⟩, ⟨z, ⟨hzs, hzO⟩, hzx⟩⟩
      exact ⟨x, ⟨hxS, f.timed.injOn hzs (hsub hxS) hzx ▸ hzO⟩, rfl⟩
  obtain ⟨W, ξ, r, hξ, hr, hrp, hTξ⟩ := hcov _ (hφ.mapsTo hq)
  obtain ⟨a, b, c', d, hdet, h1, h2⟩ := hφ.exists_fderiv_eq hξ hq hr hrp.symm
  have hTr := hTξ.wedge_pos hr
  rw [fderiv_comp r (f.differentiableAt_timed (hsub (hξ.mapsTo hr))) (hξ.differentiableAt hr),
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
    hrp] at hTr
  rw [fderiv_comp q (f.differentiableAt_timed (hmem hq)) (hφ.differentiableAt hq),
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, Function.comp_apply]
  exact wedge_pos_of_combination _ hdet h1 h2 hTr

/-- An isotopy over a compact set of the source is carried to the image. -/
theorem IsPushed.exists_moved {f : SpaceChange} {S : LinkCobordism L₀ L₁}
    {T : LinkCobordism M₀ M₁} (h : IsPushed f S T) {S' : LinkCobordism L₀ L₁}
    (ψ : ℝ → (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯ (EuclideanSpace ℝ (Fin 3) × ℝ))
    (hs : ContDiff ℝ ∞ fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => ψ p.1 p.2)
    (h0 : ∀ p, ψ 0 p = p) {δ : ℝ} (hδ : 0 < δ)
    (hfix : ∀ u p, p.2 < δ ∨ 1 - δ < p.2 → ψ u p = p)
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hKc : IsCompact K)
    (hK : K ⊆ f.toOpenPartialHomeomorph.source) (hψK : ∀ u p, p.1 ∉ K → ψ u p = p)
    (hcar : S'.carrier = ψ 1 '' S.carrier)
    (hch : ∀ V φ, IsPositiveChart S.carrier S.coframe V φ →
      IsPositiveChart S'.carrier S'.coframe V (ψ 1 ∘ φ)) :
    ∃ T' : LinkCobordism M₀ M₁, T.IsotopicB T' ∧ IsPushed f S' T' := by
  obtain ⟨hsub, hTc, hTch⟩ := h
  obtain ⟨Ψ, hΨs, hΨ0, hΨfix, hms, hΨ⟩ :=
    exists_pushed_isotopy f ψ hs h0 hfix hKc hK hψK
  obtain ⟨T', hT', hT'ch, hiso⟩ := T.exists_isotopic_image Ψ hΨs hΨ0 hδ hΨfix
  have hsub' : S'.carrier ⊆ f.timed.source := by
    rw [hcar]
    exact image_subset_iff.2 fun p hp => hms 1 (hsub hp)
  have hcar' : T'.carrier = f.timed '' S'.carrier := by
    rw [hT', hTc, hcar, image_image, image_image]
    exact image_congr fun p hp => hΨ 1 p (hsub hp)
  refine ⟨T', hiso, hsub', hcar', fun V φ hφ => isPositiveChart_timed_comp f hsub' hcar'
    (fun p hp => ?_) hφ⟩
  obtain ⟨x, hx, rfl⟩ : p ∈ ψ 1 '' S.carrier := hcar ▸ hp
  obtain ⟨W, ξ, hξ, r, hr, hrx⟩ := S.exists_chart' x hx
  refine ⟨W, ψ 1 ∘ ξ, r, hch W ξ hξ, hr, congrArg (ψ 1) hrx, ?_⟩
  have hT := hT'ch W _ (hTch W ξ hξ)
  have he : ∀ z ∈ W, f.timed (ψ 1 (ξ z)) = Ψ 1 (f.timed (ξ z)) := fun z hz =>
    (hΨ 1 _ (hsub (hξ.mapsTo hz))).symm
  refine ⟨hT.isOpen, hT.contDiffOn.congr he, fun a ha b hb e => hT.injOn ha hb ?_,
    fun V' hV' ho => ?_, fun q hq => ?_⟩
  · simpa [he a ha, he b hb] using e
  · obtain ⟨O, hO, hOe⟩ := hT.exists_isOpen_image hV' ho
    exact ⟨O, hO, (image_congr fun z hz => he z (hV' hz)).trans hOe⟩
  · have hev : (f.timed ∘ (ψ 1 ∘ ξ)) =ᶠ[𝓝 q] (Ψ 1 ∘ (f.timed ∘ ξ)) :=
      Filter.eventually_of_mem (hT.isOpen.mem_nhds hq) he
    rw [hev.fderiv_eq, show (f.timed ∘ (ψ 1 ∘ ξ)) q = (Ψ 1 ∘ (f.timed ∘ ξ)) q from he q hq]
    exact hT.wedge_pos hq

end Lasagna.Pole
