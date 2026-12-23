/-
Surgeries of handlebodies on all marked surfaces.
-/
import Canon.Lemmas.FloerAnalysis.ISO.PairDomains
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.TorsionSurgeries

/-!
# The maps of surgeries on all marked surfaces

Let families of circles of an admissible multi-diagram belong to three handlebodies, of which the
second and the third differ by a surgery.  On all marked surfaces the second and the third families
have top generators, and the triangle maps with them commute with changes of circles.

## Main results

* `FurtherProofs.FloerNaturality.IsExchangeSystem.haveTops`,
  `FurtherProofs.FloerNaturality.IsSurgery.haveTops`: the top generators.
* `FurtherProofs.FloerNaturality.IsSurgery.isExchangeRule`: the maps.
-/

open Set Function Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Bruschlinsky
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

section Marked

variable {N : ℕ} {D : MultiDiagram N}

/-- Admissibility on marked surfaces. -/
theorem isAdmissible_marked (h : D.IsAdmissible) (Z : MarkedSurface D.Surface) :
    (markedMulti D Z).IsAdmissible :=
  isAdmissible_of_marked (M := markedMulti D Z)
    ⟨D.Surface, Z.map.symm, MOV.isOrientationPreservingOn_symm Z.isOrientationPreservingOn⟩
    ((markedMulti_pulledMulti D Z.map.symm
      (MOV.isOrientationPreservingOn_symm Z.isOrientationPreservingOn)).symm ▸ h)

variable {F : BasedSurface} {V : Body F} {d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {a : Fin N}
  (Z : MarkedSurface D.Surface)

/-- Circles of a handlebody on marked surfaces. -/
theorem Body.IsReadBy.marked (h : V.IsReadBy d (D.curve a)) :
    V.IsReadBy (Z.map.symm.trans d) ((markedMulti D Z).curve a) := by
  obtain ⟨x, hx, hr⟩ := h
  refine ⟨x, hx, fun i => (hr i).trans ?_⟩
  rw [← range_comp, ← range_comp]
  exact congrArg range (funext fun t => congrArg d (Z.map.symm_apply_apply _).symm)

/-- Readings of marked surfaces. -/
theorem BasedSurface.IsReadOn.marked {m : Fin D.k} (h : F.IsReadOn (D.w m) d) :
    F.IsReadOn ((markedMulti D Z).w m) (Z.map.symm.trans d) :=
  BasedSurface.IsReadOn.comp ((Z.map.symm_apply_apply (D.w m)).symm ▸ h)
    (MOV.isOrientationPreservingOn_symm Z.isOrientationPreservingOn)

end Marked

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {f : Flavour}

/-- The maps of exchanges depend on the generators of different families only. -/
theorem AreExchangeMaps.congr {Δ : MultiAnalyticData D} {T T' T'' : Set (Fin N)}
    {S S' : ∀ a b : Fin N, Set (D.Generator a b)} (H : AreExchangeMaps Δ m f T T' T'' S)
    (h : ∀ a b, a ≠ b → S a b = S' a b) : AreExchangeMaps Δ m f T T' T'' S' where
  comp_first hi hj hj' hl hij hij' hil _ _ _ := by
    rw [← h _ _ hij, ← h _ _ hij', ← h _ _ hil]
    exact H.comp_first hi hj hj' hl
  comp_second hi hj hl hl' hij hil hil' _ _ _ := by
    rw [← h _ _ hij, ← h _ _ hil, ← h _ _ hil']
    exact H.comp_second hi hj hl hl'
  comp_lower hi hi' hj hl _ hij hil hi'j hi'l _ := by
    rw [← h _ _ hij, ← h _ _ hil, ← h _ _ hi'j, ← h _ _ hi'l]
    exact H.comp_lower hi hi' hj hl

/-- **Top generators over all marked surfaces** from those of each pair. -/
theorem haveTops_of_hasTopClass {T T' : Set (Fin N)} (hk : D.k = 1) (hadm : D.IsAdmissible)
    (ht : ∀ a ∈ T, ∀ b ∈ T', ∀ h : a ≠ b, HasTopClass (D.pair a b h) m)
    (Z : MarkedSurface D.Surface) (Δ : MultiAnalyticData D) :
    HaveTops (markedMultiData Z Δ) m T T' := fun a ha b hb h Q hQ => by
  obtain ⟨Y, r, hr⟩ := ht a ha b hb h
  exact HasTop.of_marked (D := D.pair a b h) hk (hasDomainOrder_of_hasDomainGuard m h
    (hasDomainGuard_of_isAdmissible hk m h hadm bot_le ∅ subset_rfl)) r
    ⟨Δ.pairData a b h, lowPathOf _ hQ⟩ hr

variable {F : BasedSurface} {V X X' : Body F} {d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}

/-- **Exchanged circles have top generators** on all marked surfaces. -/
theorem IsExchangeSystem.haveTops {g : ℕ} {x y : Fin g → SimpleClosedCurve (𝓡 2) F}
    (hxy : IsExchangeSystem V X X' x y) (hk : D.k = 1) (hadm : D.IsAdmissible)
    (hd : F.IsReadOn (D.w m) d) {T T' : Set (Fin N)} (hT : ∀ a ∈ T, X.IsReadBy d (D.curve a))
    (hT' : ∀ a ∈ T', X'.IsReadBy d (D.curve a)) (Z : MarkedSurface D.Surface)
    (Δ : MultiAnalyticData D) : HaveTops (markedMultiData Z Δ) m T T' := by
  refine haveTops_of_hasTopClass hk hadm (fun a ha b hb hab => ?_) Z Δ
  obtain rfl : g = D.d := by
    have := (hxy.left.isOfType.of_homeomorph d.symm.toHomeomorph).genus_unique D.isOfType
    have := D.d_add_one
    omega
  exact hxy.hasTopClass (E := D.pair a b hab) hk hd (hT a ha) (hT' b hb)
    (D.curve_isSmoothEmbedding a) (D.curve_isSmoothEmbedding b) .refl .refl (hadm.pair hab)

variable (h : IsSurgery V X X') {σ : Fin N → Fin 3} (hk : D.k = 1) (hadm : D.IsAdmissible)
  (hd : F.IsReadOn (D.w m) d)
include h hk hadm hd

/-- **Surgeries have top generators** on all marked surfaces. -/
theorem IsSurgery.haveTops {T T' : Set (Fin N)} (hT : ∀ a ∈ T, X.IsReadBy d (D.curve a))
    (hT' : ∀ a ∈ T', X'.IsReadBy d (D.curve a)) (Z : MarkedSurface D.Surface)
    (Δ : MultiAnalyticData D) : HaveTops (markedMultiData Z Δ) m T T' :=
  let ⟨_, _, _, hxy⟩ := h.exists_system
  hxy.haveTops hk hadm hd hT hT' Z Δ

variable (hσ : ∀ a, ((![V, X, X'] : Fin 3 → Body F) (σ a)).IsReadBy d (D.curve a))
include hσ

/-- **The maps of surgeries** on all marked surfaces. -/
theorem IsSurgery.isExchangeRule (f : Flavour) :
    IsExchangeRule D m f (σ ⁻¹' {0}) (σ ⁻¹' {1}) (σ ⁻¹' {2}) (torsionGenerators D m) := by
  have H := h.isTorsionExchange hk hadm hd hσ
  have HZ := fun Z : MarkedSurface D.Surface => h.isTorsionExchange (D := markedMulti D Z) hk
    (isAdmissible_marked hadm Z) (hd.marked Z) fun a => (hσ a).marked Z
  have htop := h.haveTops hk hadm hd (isReadBy_of_mem hσ 1) (isReadBy_of_mem hσ 2)
  refine ⟨H.fst f, H.snd f, fun i hi j hj l hl hjl => ⟨fun Z => ?_, ?_, fun Z Δ Q hQ =>
    htop Z Δ j hj l hl hjl Q hQ⟩, fun Z Δ => ?_⟩
  · rw [image_markedPoint_torsionGenerators m (H.ne_first i hi j hj),
      image_markedPoint_torsionGenerators m (H.ne_second i hi l hl)]
    exact (HZ Z).product f hi hj hl
  · exact hasDomainOrder_of_hasDomainGuard m hjl
      (H.turn.strong (mem_Iio.2 neg_one_lt_zero) j hj l hl)
  · refine AreExchangeMaps.congr ⟨(HZ Z).comp_first (htop Z Δ), (HZ Z).comp_second (htop Z Δ),
      (HZ Z).comp_lower (htop Z Δ)⟩ fun a b hab => ?_
    exact (image_markedPoint_torsionGenerators m hab Z).symm

end FurtherProofs.FloerNaturality
