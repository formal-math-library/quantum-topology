/-
Lemmas only: upper families of two handlebodies on marked surfaces.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerMaps.Proofs.SideMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.ExchangeSetting
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.TopExistence

/-!
# Upper families of two handlebodies on marked surfaces

Lower families with upper ones of two handlebodies stay such on every marked surface.  One top
generator of a first and a second upper family, over one marked surface, gives top generators of all
such pairs over all marked surfaces.  So the triangle maps with such a generator in the corner are a
rule.

## Main results

* `FurtherProofs.FloerNaturality.IsExchangeSetting.marked`: the setting on marked surfaces.
* `FurtherProofs.FloerNaturality.IsExchangeSetting.haveTops_marked`: top generators.
* `FurtherProofs.FloerNaturality.IsExchangeSetting.isTopCorner`: what the rule needs.
-/

open Set Function HeegaardFloer FloerAnalysis Bruschlinsky FurtherTheory.FloerNaturality
open scoped Manifold ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

section Windings

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] (e : S ≃ₜ S') {n : ℕ}
  (c : Fin n → Circle → S)

/-- Windings along circles are windings along their images under a homeomorphism. -/
theorem comp_pullback_mem_windingSpan {L : H1 S →ₗ[ℤ] ℤ}
    (hL : L ∈ windingSpan (range (range ∘ c))) :
    L.comp (pullback (e : C(S, S'))) ∈ windingSpan (range (range ∘ fun k => e ∘ c k)) := by
  refine comp_pullback_mem _ (fun γ hγ hr => ?_) hL
  obtain ⟨k, hk⟩ := hr
  refine degree_mem_windingSpan (γ := (e : C(S, S')).comp γ) (e.isEmbedding.comp hγ) ⟨k, ?_⟩
  exact (range_comp e (c k)).trans ((congrArg (e '' ·) hk).trans (range_comp e γ).symm)

/-- **The windings along the images** of circles under a homeomorphism. -/
theorem windingSpan_comp : windingSpan (range (range ∘ fun k => e ∘ c k)) =
    (windingSpan (range (range ∘ c))).map (pullbackEquiv e).dualMap.toLinearMap := by
  refine le_antisymm (fun L hL => ?_) ?_
  · have h := comp_pullback_mem_windingSpan e.symm _ hL
    have hc : (fun k => e.symm ∘ (e ∘ c k)) = c :=
      funext fun k => funext fun t => e.symm_apply_apply _
    rw [hc] at h
    exact ⟨_, h, LinearMap.ext fun v => congrArg L ((pullbackEquiv e).symm_apply_apply v)⟩
  · rintro _ ⟨L, hL, rfl⟩
    exact comp_pullback_mem_windingSpan e c hL

/-- Isomorphisms keep pure submodules. -/
theorem IsPureIn.map {M M' : Type*} [AddCommGroup M] [AddCommGroup M'] {W : Submodule ℤ M}
    (h : IsPureIn W) (e : M ≃ₗ[ℤ] M') : IsPureIn (W.map e.toLinearMap) := by
  rintro L n hn ⟨L', hL', e'⟩
  refine ⟨e.symm L, h _ n hn ?_, e.apply_symm_apply L⟩
  rwa [← map_zsmul, ← e', LinearEquiv.coe_coe, e.symm_apply_apply]

end Windings

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {f : Flavour} {T T' T'' : Set (Fin N)}
  {S S' : ∀ a b : Fin N, Set (D.Generator a b)} {i j l : Fin N}

/-- A setting depends on the sets of generators of a lower and an upper family only. -/
theorem IsSideSetting.congr (H : IsSideSetting D m f T T' S)
    (h : ∀ a ∈ T, ∀ b ∈ T', S a b = S' a b) : IsSideSetting D m f T T' S' where
  one := H.one
  ne := H.ne
  lower := H.lower
  upper := H.upper
  closed a ha b hb := h a ha b hb ▸ H.closed a ha b hb
  guard a ha b hb := h a ha b hb ▸ H.guard a ha b hb
  strong hf a ha b hb := h a ha b hb ▸ H.strong hf a ha b hb
  mem_lower a' ha' a ha b hb := h a ha b hb ▸ h a' ha' b hb ▸ H.mem_lower a' ha' a ha b hb
  mem_upper a ha b hb b' hb' := h a ha b hb ▸ h a ha b' hb' ▸ H.mem_upper a ha b hb b' hb'

/-- The windings along a family on the marked surface. -/
theorem familySpan_marked (Z : MarkedSurface D.Surface) (i : Fin N) :
    familySpan (markedMulti D Z) i =
      (familySpan D i).map (pullbackEquiv Z.map.toHomeomorph).dualMap.toLinearMap :=
  windingSpan_comp Z.map.toHomeomorph (D.curve i)

/-- **Upper families of two handlebodies** on the marked surface. -/
theorem IsExchangeSetting.marked (H : IsExchangeSetting D m f T T' T'' S)
    (Z : MarkedSurface D.Surface) : IsExchangeSetting (markedMulti D Z) m f T T' T''
      fun a b => markedPoint D Z a b '' S a b := by
  have hB : ∀ P ∈ blockDomains (markedMulti D Z) T ⊔ blockDomains (markedMulti D Z) (T' ∪ T''),
      P ∘ Z.map ∈ blockDomains D T ⊔ blockDomains D (T' ∪ T'') := fun P hP =>
    sup_le ((blockDomains_marked_le Z T).trans (AddSubgroup.comap_mono le_sup_left))
      ((blockDomains_marked_le Z (T' ∪ T'')).trans (AddSubgroup.comap_mono le_sup_right)) hP
  exact {
    fst := H.fst.marked Z
    snd := H.snd.marked Z
    turn := (H.turn.marked Z).congr fun a ha b hb =>
      image_markedPoint_torsionGenerators m (H.turn.ne a ha b hb) Z
    span := fun a ha b hb b' hb' => by
      rw [familySpan_marked, familySpan_marked, familySpan_marked, ← Submodule.map_sup,
        ← Submodule.map_inf _ (LinearEquiv.injective _)]
      exact Submodule.map_mono (H.span a ha b hb b' hb')
    pure := fun b hb b' hb' => by
      rw [familySpan_marked, familySpan_marked, ← Submodule.map_sup]
      exact (H.pure b hb b' hb').map _
    guard := fun a ha b hb => by
      have h := HasDomainGuard.marked Z hB (H.snd.ne a ha b hb) (H.guard a ha b hb)
      rwa [← range_comp] at h
    strong := fun hf a ha b hb => by
      have h := HasDomainGuard.marked Z hB (H.snd.ne a ha b hb) (H.strong hf a ha b hb)
      rwa [image_empty] at h }

section Tops

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ : MultiAnalyticData D}

/-- **Top generators of one regular path** give such of every other one. -/
theorem exists_isTopGenerator_of_isRegularPath {a b : Fin N} {hab : a ≠ b} (hk : D.k = 1)
    (h : IsDiscSetting (D.pair a b hab) .minus (torsionGenerators D m a b)) {P Q : D.PathOn}
    (hP : Δ.IsRegularPath 3 a b hab P) (hQ : Δ.IsRegularPath 3 a b hab Q)
    (hθ : ∃ θ, IsTopGenerator (range ∘ D.curve a) (range ∘ D.curve b) (D.w m) P θ) :
    ∃ θ, IsTopGenerator (range ∘ D.curve a) (range ∘ D.curve b) (D.w m) Q θ := by
  obtain ⟨K, hK⟩ := exists_joining (torsionGenerators D m a b) hP hQ
  exact HasTop.of_joining (D := D.pair a b hab) hk rfl h hK hθ

/-- **One top generator** of a first and a second upper family gives those of all such pairs. -/
theorem IsExchangeSetting.haveTops (H : IsExchangeSetting D m f T T' T'' S) (hj : j ∈ T')
    (hl : l ∈ T'') {hjl : j ≠ l} {P : D.PathOn} (hP : Δ.IsRegularPath 3 j l hjl P)
    (hθ : ∃ θ, IsTopGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) P θ) :
    HaveTops Δ m T' T'' := by
  have hdisc : ∀ b ∈ T', ∀ b' ∈ T'', ∀ h : b ≠ b',
      IsDiscSetting (D.pair b b' h) .minus (torsionGenerators D m b b') := fun b hb b' hb' h =>
    isDiscSetting_of_hasDomainGuard h (H.turn.closed b hb b' hb' h) (H.turn.guard b hb b' hb')
      fun hf => H.turn.strong hf b hb b' hb'
  -- the first family changes
  have h₁ : ∀ b ∈ T', ∀ h : b ≠ l, ∃ Q, Δ.IsRegularPath 3 b l h Q ∧
      ∃ θ, IsTopGenerator (range ∘ D.curve b) (range ∘ D.curve l) (D.w m) Q θ := fun b hb h => by
    by_cases hbj : b = j
    · subst hbj
      exact ⟨P, hP, hθ⟩
    · obtain ⟨θ, hθ⟩ := hθ
      obtain ⟨_, _, Q, _, _, _, -, -, hQ, -, -, -, h'⟩ :=
        (H.turn.halfLower hl).hasTopProduct_lower hb hj hbj hjl h (H.hasOneTorsionClass hb hl) hP hθ
      exact ⟨Q, hQ, _, h'⟩
  -- the second family changes
  intro b hb b' hb' h Q hQ
  have hbl := H.turn.ne b hb l hl
  obtain ⟨R, hR, θ, hθ⟩ := h₁ b hb hbl
  by_cases hbl' : b' = l
  · subst hbl'
    exact exists_isTopGenerator_of_isRegularPath H.fst.one (hdisc b hb b' hb' h) hR hQ ⟨θ, hθ⟩
  · obtain ⟨_, _, V, _, _, _, -, -, hV, -, -, -, h'⟩ := (H.turn.halfUpper hb).hasTopProduct_upper hl
      hb' hbl (Ne.symm hbl') h (H.hasOneTorsionClass hb hb') hR hθ
    exact exists_isTopGenerator_of_isRegularPath H.fst.one (hdisc b hb b' hb' h) hV hQ ⟨_, h'⟩

/-- **One top generator over one marked surface** gives those of all pairs of a first and a second
upper family over all marked surfaces. -/
theorem IsExchangeSetting.haveTops_marked (H : IsExchangeSetting D m f T T' T'' S) (hj : j ∈ T')
    (hl : l ∈ T'') {hjl : j ≠ l} {Z : MarkedSurface D.Surface}
    (r : PathDatum (D := D.pair j l hjl) (diagramTorsion (D.pair j l hjl) m) Z)
    (hr : HasTop (markedDiagram (D.pair j l hjl) Z) m r.2.1) (Y : MarkedSurface D.Surface)
    (Δ : MultiAnalyticData D) : HaveTops (markedMultiData Y Δ) m T' T'' := by
  obtain ⟨P, hP⟩ := exists_regularPath (markedMultiData Y Δ) hjl
  exact (H.marked Y).haveTops hj hl hP (HasTop.of_marked (D := D.pair j l hjl) H.fst.one
    (hasDomainOrder_of_hasDomainGuard m hjl (H.turn.strong (mem_Iio.2 neg_one_lt_zero) j hj l hl)) r
    ⟨Δ.pairData j l hjl, lowPathOf _ hP⟩ hr)

/-- **Exchanges have top generators and antichains** on all marked surfaces. -/
theorem IsExchangeSetting.isTopCorner (H : IsExchangeSetting D m f T T' T'' S)
    (htop : ∀ Z (Δ : MultiAnalyticData D), HaveTops (markedMultiData Z Δ) m T' T'') (hi : i ∈ T)
    (hj : j ∈ T') (hl : l ∈ T'') (hjl : j ≠ l) : IsTopCorner D m f S i hjl where
  product Z :=
    have ⟨Δ⟩ := nonempty_multiAnalyticData D
    (H.marked Z).product (markedMultiData Z Δ) hi hj hl
  order := hasDomainOrder_of_hasDomainGuard m hjl
    (H.turn.strong (mem_Iio.2 neg_one_lt_zero) j hj l hl)
  top Z Δ Q hQ := htop Z Δ j hj l hl hjl Q hQ

end Tops

end FurtherProofs.FloerNaturality
