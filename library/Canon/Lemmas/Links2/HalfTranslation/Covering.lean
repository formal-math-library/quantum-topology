/-
Flat structures on universal coverings and foliations of the surface below.
-/
import Canon.Published2.HalfTranslation.Covering
import Canon.Lemmas.Links2.HalfTranslation.Basic
import Canon.Lemmas.Surface.PuncturedType
import Canon.Lemmas.Covering.DeckLifts
import Canon.Lemmas.Surface.KernelCovering

/-!
# Flat structures on universal coverings and on the surface below

A flat structure on the universal covering of a surface of finite type is the lift of a transverse
pair of measured foliations of the surface.

## Main results

* `Published2.Links.HalfTranslation.exists_foliations`: the pair of foliations below.
* `Published2.Links.HalfTranslation.exists_isPseudoAnosovMap`: a lift of a stretch by more than one
  belongs to a pseudo-Anosov map.
* `Published2.Links.HalfTranslation.exists_mulAut`: the lift of a map of the surface normalises the
  deck transformations.
-/

open Filter Set Complex
open Published2.HalfTranslation
open scoped Topology

namespace Published2.Links.HalfTranslation

variable {X S Sbar : Type*} [TopologicalSpace X] [TopologicalSpace S] [TopologicalSpace Sbar]
  {ι : S → Sbar} {π : X → S}

/-- The universal covering is onto. -/
theorem surjective (F : FlatCovering ι π) : Function.Surjective π := by
  obtain ⟨g, n, hS⟩ := F.isPuncturedSurface
  have := (Surface.IsPuncturedSurface.isOfType hS).connectedSpace
  have := F.simplyConnectedSpace
  rw [← range_eq_univ]
  refine IsClopen.eq_univ ⟨isClosed_of_closure_subset fun x hx => ?_,
    F.isCoveringMap.isOpenMap.isOpen_range⟩ (range_nonempty π)
  obtain ⟨-, U, hxU, hU, -, H, hH⟩ := F.isCoveringMap x
  obtain ⟨_, hyU, y, rfl⟩ := mem_closure_iff.1 hx U hU hxU
  refine ⟨H.symm (⟨x, hxU⟩, (H ⟨y, hyU⟩).2), ?_⟩
  rw [← hH, H.apply_symm_apply]

/-- Two points over the same point of the surface differ by a deck transformation. -/
theorem exists_deck (F : FlatCovering ι π) {x y : X} (h : π x = π y) :
    ∃ g : deckTransformations π, g.1 x = y := by
  obtain ⟨g, n, hS⟩ := F.isPuncturedSurface
  have := (Surface.IsPuncturedSurface.isOfType hS).locallyPathConnectedSpace
  have := F.isCoveringMap.isLocalHomeomorph.locallyPathConnectedSpace
  have := F.simplyConnectedSpace
  exact (F.isCoveringMap.existsUnique_deck h).exists

/-- Over a point of the surface all points are cone points or none is. -/
theorem mem_singular_iff (F : FlatCovering ι π) {x : X} :
    π x ∈ π '' F.singular ↔ x ∈ F.singular := by
  refine ⟨?_, mem_image_of_mem π⟩
  rintro ⟨y, hy, h⟩
  obtain ⟨g, rfl⟩ := exists_deck F h
  exact (F.isStretch_deck g.1 g.2).1 ▸ mem_image_of_mem _ hy

/-- Two natural charts after local inverses of the covering differ by `z ↦ ± z + c`. -/
theorem eventually_chart (F : FlatCovering ι π) {e e' : OpenPartialHomeomorph X ℂ}
    (he : e ∈ F.charts) (he' : e' ∈ F.charts) {x x' : X} (hx : x ∈ e.source) (hx' : x' ∈ e'.source)
    (h : π x = π x') {Z : Type*} [TopologicalSpace Z] {z : Z} {u u' : Z → X}
    (hu : ContinuousAt u z) (hu' : ContinuousAt u' z) (hz : u z = x) (hz' : u' z = x')
    (huu' : ∀ᶠ w in 𝓝 z, π (u w) = π (u' w)) :
    ∃ (σ : ℤˣ) (c : ℂ), ∀ᶠ w in 𝓝 z, e' (u' w) = ((σ : ℤ) : ℂ) * e (u w) + c := by
  subst hz hz'
  obtain ⟨g, hg⟩ := exists_deck F h
  obtain ⟨σ, c, hev⟩ := (F.isStretch_deck g.1 g.2).2 e he e' he' (u z) hx (hg ▸ hx')
  obtain ⟨s, hs, hsπ⟩ := F.isCoveringMap.isLocalHomeomorph (u' z)
  refine ⟨σ, c, ?_⟩
  have hgu : ContinuousAt (fun w => g.1 (u w)) z := g.1.continuous.continuousAt.comp hu
  filter_upwards [hu.eventually hev, huu', hu'.eventually (s.open_source.mem_nhds hs),
    hgu.eventually (s.open_source.mem_nhds (hg ▸ hs : g.1 (u z) ∈ s.source))] with w h1 h2 h3 h4
  have : g.1 (u w) = u' w := s.injOn h4 h3 <| by
    rw [← hsπ, ← h2]
    exact congrFun g.2 (u w)
  rw [← this, h1]
  simp

/-- At a puncture there is at least one prong. -/
theorem one_le_of_hasProngs (F : FlatCovering ι π) {q : Sbar} {p : ℕ}
    (h : HasProngs F.charts (ι ∘ π) q p) : 1 ≤ p := by
  obtain ⟨g, n, hS, hι, hfin, -⟩ := F.isPuncturedSurface
  obtain ⟨h, hq, -, hpr⟩ := h
  have hinf : h.source.Infinite := by
    have := infinite_of_mem_nhds (h q) (h.open_target.mem_nhds (h.map_source hq))
    rw [← h.symm_image_target_eq_source]
    exact this.image h.symm.injOn
  obtain ⟨z, hz, hz'⟩ := (hinf.sdiff (hfin.union (F.finite_image_singular.image ι))).nonempty
  rw [mem_union, not_or, notMem_compl_iff] at hz'
  obtain ⟨⟨y, rfl⟩, hy⟩ := hz'
  obtain ⟨x, rfl⟩ := surjective F y
  obtain ⟨e, he, hxe⟩ := F.exists_chart x fun hx => hy (mem_image_of_mem _ (mem_image_of_mem _ hx))
  obtain ⟨a, ha⟩ := hpr e he x hxe hz
  refine Nat.one_le_iff_ne_zero.2 ?_
  rintro rfl
  have hev : ∀ᶠ v in 𝓝 (e x), (v - a) ^ 2 = 1 := by
    filter_upwards [(e.tendsto_symm hxe).eventually ha,
      e.open_target.mem_nhds (e.map_source hxe)] with v hv hvt
    rw [e.right_inv hvt] at hv
    simpa using hv
  refine infinite_of_mem_nhds (e x) hev (Set.Finite.subset (toFinite {a + 1, a - 1}) fun v hv => ?_)
  rcases mul_self_eq_one_iff.1 ((pow_two _).symm.trans hv) with h | h
  · exact Or.inl (by linear_combination h)
  · exact Or.inr (show v = a - 1 by linear_combination h)

/-- Every flat structure on the universal covering is the lift of a transverse pair of measured
foliations, up to the choice of natural charts. -/
theorem exists_foliations (F : FlatCovering ι π) :
    ∃ G : Surface.TransverseMeasuredFoliations ι, G.singular = π '' F.singular ∧ G.charts =
      {d | ∃ e ∈ F.charts, ∃ s : OpenPartialHomeomorph X S, ⇑s = π ∧ d = s.symm.trans e} := by
  obtain ⟨g, n, hS, hι, hfin, -⟩ := F.isPuncturedSurface
  have hdis : ∀ e ∈ F.charts, ∀ s : OpenPartialHomeomorph X S, ⇑s = π →
      ∀ x ∈ (s.symm.trans e).source, x ∉ π '' F.singular := by
    rintro e he s hs x hx h
    rw [← s.right_inv hx.1, hs, mem_singular_iff] at h
    exact disjoint_left.1 (disjoint_singular _ e he) hx.2 h
  have hπs : ∀ (s : OpenPartialHomeomorph X S), ⇑s = π → ∀ x ∈ s.target, π (s.symm x) = x :=
    fun s hs x hx => by rw [← hs, s.right_inv hx]
  refine ⟨{
    t2Space := hS.t2Space
    isOpenEmbedding := hι
    finite_punctures := hfin
    singular := π '' F.singular
    charts := {d | ∃ e ∈ F.charts, ∃ s : OpenPartialHomeomorph X S, ⇑s = π ∧ d = s.symm.trans e}
    finite_singular := F.finite_image_singular
    disjoint_singular := ?_
    exists_chart := ?_
    compatible := ?_
    prongs := ?_ }, rfl, rfl⟩
  · rintro _ ⟨e, he, s, hs, rfl⟩
    exact disjoint_left.2 (hdis e he s hs)
  · intro x hx
    obtain ⟨y, rfl⟩ := surjective F x
    obtain ⟨e, he, hye⟩ := F.exists_chart y fun hy => hx (mem_image_of_mem _ hy)
    obtain ⟨s, hys, hs⟩ := F.isCoveringMap.isLocalHomeomorph y
    refine ⟨_, ⟨e, he, s, hs.symm, rfl⟩, hs ▸ s.map_source hys, ?_⟩
    show s.symm (π y) ∈ e.source
    rwa [hs, s.left_inv hys]
  · rintro _ ⟨e, he, s, hs, rfl⟩ _ ⟨e', he', s', hs', rfl⟩ x ⟨hx, hx'⟩
    refine eventually_chart F he he' hx.2 hx'.2 (u := s.symm) (u' := s'.symm) ?_
      (s.continuousAt_symm hx.1) (s'.continuousAt_symm hx'.1) rfl rfl ?_
    · show π (s.symm x) = π (s'.symm x)
      rw [hπs s hs x hx.1, hπs s' hs' x hx'.1]
    · filter_upwards [s.open_target.mem_nhds hx.1, s'.open_target.mem_nhds hx'.1] with w hw hw'
      rw [hπs s hs w hw, hπs s' hs' w hw']
  · rintro q (⟨_, ⟨y, hy, rfl⟩, rfl⟩ | hq)
    · have : Nonempty S := ⟨π y⟩
      obtain ⟨p, hp, h, hyh, h0, hpr⟩ := F.prongs y hy
      obtain ⟨s, hys, hs⟩ := F.isCoveringMap.isLocalHomeomorph y
      have hsy : s.symm (π y) = y := by rw [hs, s.left_inv hys]
      let k := hι.toOpenPartialHomeomorph ι
      have hk : ∀ x, k.symm (ι x) = x := fun x => k.left_inv (mem_univ x)
      refine ⟨p, k.symm.trans (s.symm.trans h), by omega, fun _ => hp, ?_, ?_, ?_⟩
      · refine ⟨k.map_source (mem_univ _), ?_, ?_⟩
        · show k.symm (ι (π y)) ∈ s.target
          rw [hk, hs]
          exact s.map_source hys
        · show s.symm (k.symm (ι (π y))) ∈ h.source
          rwa [hk, hsy]
      · show h (s.symm (k.symm (ι (π y)))) = 0
        rw [hk, hsy, h0]
      · rintro _ ⟨e, he, t, ht, rfl⟩ x hx hxh
        have hxs : x ∈ s.target := hk x ▸ hxh.2.1
        have hxh' : s.symm x ∈ h.source := by
          have : s.symm (k.symm (ι x)) ∈ h.source := hxh.2.2
          rwa [hk] at this
        obtain ⟨e₁, he₁, hxe₁⟩ := F.exists_chart (s.symm x) fun hsx => by
          refine hdis e he t ht x hx ?_
          rw [← hπs s hs.symm x hxs]
          exact mem_image_of_mem π hsx
        obtain ⟨a, ha⟩ := hpr e₁ he₁ _ hxe₁ hxh'
        obtain ⟨σ, c, hσ⟩ := eventually_chart F he₁ he hxe₁ hx.2 (u := s.symm) (u' := t.symm)
          ((hπs s hs.symm x hxs).trans (hπs t ht x hx.1).symm) (s.continuousAt_symm hxs)
          (t.continuousAt_symm hx.1) rfl rfl <| by
            filter_upwards [s.open_target.mem_nhds hxs, t.open_target.mem_nhds hx.1] with w hw hw'
            rw [hπs s hs.symm w hw, hπs t ht w hw']
        refine ⟨((σ : ℤ) : ℂ) * a + c, ?_⟩
        filter_upwards [hσ, (s.continuousAt_symm hxs).eventually ha] with w h1 h2
        show (e (t.symm w) - _) ^ 2 = h (s.symm (k.symm (ι w))) ^ p
        rw [id_eq] at h2
        rw [hk, h1, ← h2]
        rcases Int.units_eq_one_or σ with rfl | rfl <;> push_cast <;> ring
    · obtain ⟨p, hp⟩ := F.cusps q hq
      have hp1 := one_le_of_hasProngs F hp
      obtain ⟨h, hqh, h0, hpr⟩ := hp
      refine ⟨p, h, hp1, fun ⟨y, _, hy⟩ => absurd ⟨y, hy⟩ hq, hqh, h0, ?_⟩
      rintro _ ⟨e, he, s, hs, rfl⟩ x hx hxh
      obtain ⟨a, ha⟩ := hpr e he (s.symm x) hx.2 (by
        show ι (π (s.symm x)) ∈ h.source
        rwa [hπs s hs x hx.1])
      refine ⟨a, ?_⟩
      filter_upwards [(s.continuousAt_symm hx.1).eventually ha, s.open_target.mem_nhds hx.1]
        with w hw hwt
      rw [Function.comp_apply, hπs s hs w hwt] at hw
      exact hw

/-- A lift of a stretch by more than one belongs to a pseudo-Anosov map of the surface. -/
theorem exists_isPseudoAnosovMap (F : FlatCovering ι π) {θ : MulAut (deckTransformations π)}
    {Φ : X ≃ₜ X} {c : ℝ} (h : F.IsStretchLift θ Φ c) (hc : 1 < c) :
    ∃ φ : S ≃ₜ S, (∀ x, φ (π x) = π (Φ x)) ∧ Surface.IsPseudoAnosovMap ι φ := by
  have hq := F.isCoveringMap.isQuotientMap (surjective F)
  have hdeck : ∀ (g : deckTransformations π) x, π (g.1 x) = π x := fun g x => congrFun g.2 x
  let π' : C(X, S) := ⟨π, hq.continuous⟩
  have h1 : ∀ ⦃x y⦄, π x = π y → π (Φ x) = π (Φ y) := fun x y hxy => by
    obtain ⟨g, rfl⟩ := exists_deck F hxy
    rw [h.2, hdeck]
  have h2 : ∀ ⦃x y⦄, π x = π y → π (Φ.symm x) = π (Φ.symm y) := fun x y hxy => by
    obtain ⟨g, rfl⟩ := exists_deck F hxy
    have := h.2 (θ.symm g) (Φ.symm x)
    rw [Φ.apply_symm_apply, MulEquiv.apply_symm_apply] at this
    rw [← this, Φ.symm_apply_apply, hdeck]
  have hq' : Topology.IsQuotientMap π' := hq
  let f : C(S, S) := hq'.lift (π'.comp ⟨Φ, Φ.continuous⟩) h1
  let f' : C(S, S) := hq'.lift (π'.comp ⟨Φ.symm, Φ.symm.continuous⟩) h2
  have hf : ∀ x, f (π x) = π (Φ x) :=
    DFunLike.congr_fun (hq'.lift_comp (π'.comp ⟨Φ, Φ.continuous⟩) h1)
  have hf' : ∀ x, f' (π x) = π (Φ.symm x) :=
    DFunLike.congr_fun (hq'.lift_comp (π'.comp ⟨Φ.symm, Φ.symm.continuous⟩) h2)
  let φ : S ≃ₜ S :=
    { toFun := f
      invFun := f'
      left_inv := (surjective F).forall.2 fun x => by rw [hf, hf', Φ.symm_apply_apply]
      right_inv := (surjective F).forall.2 fun x => by rw [hf', hf, Φ.apply_symm_apply]
      continuous_toFun := f.continuous
      continuous_invFun := f'.continuous }
  have hφ : ∀ x, φ (π x) = π (Φ x) := hf
  obtain ⟨G, hG, hG'⟩ := exists_foliations F
  refine ⟨φ, hφ, F.isPuncturedSurface, c, G, hc, ?_, ?_⟩
  · rw [hG, image_image]
    simp only [hφ]
    rw [← image_image π Φ, h.1.1]
  · rw [hG']
    rintro _ ⟨e, he, s, hs, rfl⟩ _ ⟨e', he', s', hs', rfl⟩ x hx hx'
    have hπs : ∀ w ∈ s.target, π (s.symm w) = w := fun w hw => by rw [← hs, s.right_inv hw]
    have hπs' : ∀ w ∈ s'.target, π (s'.symm w) = w := fun w hw => by rw [← hs', s'.right_inv hw]
    obtain ⟨e₁, he₁, hxe₁⟩ := F.exists_chart (Φ (s.symm x)) fun hsx => by
      rw [← h.1.1, Φ.injective.mem_set_image] at hsx
      exact disjoint_left.1 (disjoint_singular _ e he) hx.2 hsx
    obtain ⟨σ, b, hσ⟩ := h.1.2 e he e₁ he₁ (s.symm x) hx.2 hxe₁
    obtain ⟨τ, d, hτ⟩ := eventually_chart F he₁ he' hxe₁ hx'.2 (u := fun w => Φ (s.symm w))
      (u' := fun w => s'.symm (φ w)) (z := x)
      (by
        show π (Φ (s.symm x)) = π (s'.symm (φ x))
        rw [← hφ, hπs x hx.1, hπs' _ hx'.1])
      (Φ.continuous.continuousAt.comp (s.continuousAt_symm hx.1))
      (ContinuousAt.comp (s'.continuousAt_symm hx'.1) φ.continuous.continuousAt) rfl rfl (by
        filter_upwards [s.open_target.mem_nhds hx.1,
          φ.continuous.continuousAt.eventually (s'.open_target.mem_nhds hx'.1)] with w hw hw'
        rw [← hφ, hπs w hw, hπs' _ hw'])
    refine ⟨τ * σ, τ * σ, (((τ : ℤ) : ℂ) * b + d).re, (((τ : ℤ) : ℂ) * b + d).im, ?_⟩
    filter_upwards [hτ, (s.continuousAt_symm hx.1).eventually hσ] with w h3 h4
    have h5 : (s'.symm.trans e') (φ w) = ((τ : ℤ) : ℂ) * (((σ : ℤ) : ℂ) *
        ⟨c * ((s.symm.trans e) w).re, c⁻¹ * ((s.symm.trans e) w).im⟩ + b) + d :=
      h3.trans (by rw [h4]; rfl)
    rw [h5]
    rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or τ with rfl | rfl <;>
      simp <;> constructor <;> ring

/-- A lift of a map of the surface normalises the deck transformations. -/
theorem exists_mulAut {φ : S ≃ₜ S} {Φ : X ≃ₜ X} (h : ∀ x, φ (π x) = π (Φ x)) :
    ∃ θ : MulAut (deckTransformations π), ∀ g x, Φ ((g : deckTransformations π).1 x) =
      (θ g).1 (Φ x) := by
  have h' : ∀ x, φ.symm (π x) = π (Φ.symm x) := fun x => by
    rw [φ.symm_apply_eq, h, Φ.apply_symm_apply]
  refine ⟨
    { toFun := fun g => ⟨Φ * g.1 * Φ⁻¹, funext fun x => ?_⟩
      invFun := fun g => ⟨Φ⁻¹ * g.1 * Φ, funext fun x => ?_⟩
      left_inv := fun g => Subtype.ext (by group)
      right_inv := fun g => Subtype.ext (by group)
      map_mul' := fun g k => Subtype.ext (by simp [mul_assoc]) }, fun g x => ?_⟩
  · show π (Φ (g.1 (Φ.symm x))) = π x
    rw [← h, show π (g.1 (Φ.symm x)) = π (Φ.symm x) from congrFun g.2 _, h, Φ.apply_symm_apply]
  · show π (Φ.symm (g.1 (Φ x))) = π x
    rw [← h', show π (g.1 (Φ x)) = π (Φ x) from congrFun g.2 _, h', Φ.symm_apply_apply]
  · show Φ (g.1 x) = Φ (g.1 (Φ.symm (Φ x)))
    rw [Φ.symm_apply_apply]

end Published2.Links.HalfTranslation
