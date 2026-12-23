/-
Lenses over the two sides of a splitting surface.
-/
import Canon.Lemmas.Manifold.ChartTransport
import Canon.Lemmas.Manifold.ImmersionRetraction
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.Collars
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.Folds
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.LensCores
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.LensFunctions
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.LensHeights

/-!
# Lenses over both sides

A collared function of a side and a height on its boundary give a lens. The same height gives a lens
over the other side, for the negative of the function.

## Main results

* `FurtherProofs.FloerNaturality.SideReading.exists_lens`, `exists_lens_disc`: lenses exist;
* `FurtherProofs.FloerNaturality.SideReading.Lens.exists_isOpposite`: the lens over the other
  side.
-/

noncomputable section

open CategoryTheory Set Filter Function Canon FloerAnalysis FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Heights are pulled back along diffeomorphisms. -/
theorem IsLensHeight.comp {F F' : BasedSurface} {e : F → ℝ} {m : F} (h : IsLensHeight F e m)
    (σ : F' ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) (hσ : σ F'.point = F.point) :
    IsLensHeight F' (e ∘ σ) (σ.symm m) where
  isMorseFunction := ⟨h.isMorseFunction.1.comp σ.contMDiff, fun x hx =>
    (h.isMorseFunction.2 _ ((isCriticalPoint_comp_isLocalDiffeomorphAt_iff (σ.isLocalDiffeomorph x)
      (h.isMorseFunction.1.mdifferentiableAt (by simp))).1 hx)).comp_isLocalDiffeomorphAt
        (σ.isLocalDiffeomorph x)⟩
  mem_Icc x := h.mem_Icc _
  apply_lt := by simpa using h.apply_lt
  apply_point := by simpa [hσ] using h.apply_point
  critical p hp hpm := by
    have hp' := (isCriticalPoint_comp_isLocalDiffeomorphAt_iff (σ.isLocalDiffeomorph p)
      (h.isMorseFunction.1.mdifferentiableAt (by simp))).1 hp
    obtain ⟨h1, h2⟩ := h.critical (σ p) hp' fun e => hpm (by rw [← e, σ.symm_apply_apply])
    refine ⟨h1, fun ⟨hi, φ, hφ, hs, h0, hf⟩ => h2 ⟨hi, Manifold.chartMap σ.toHomeomorph φ,
      Manifold.chartMap_mem_maximalAtlas σ le_rfl hφ,
      (Manifold.chartMap_source _ _).symm.subset ⟨p, hs, rfl⟩, ?_, ?_⟩⟩
    · rw [Manifold.chartMap_apply]
      exact (congrArg φ (σ.symm_apply_apply p)).trans h0
    · rw [Manifold.chartMap_source]
      rintro _ ⟨x, hx, rfl⟩
      have h3 := hf x hx
      rw [Manifold.chartMap_apply, show σ.toHomeomorph.symm (σ.toHomeomorph x) = x from
        σ.symm_apply_apply x]
      exact h3

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] {S : SideFunctor X C}
  {T : BendTheory C} {V : BasedSide X} {R : SideReading S T}

/-- **Lenses exist** for every collared function of the side, every fold and every height. -/
theorem SideReading.exists_lens (R : SideReading S T) {f : X.carrier → ℝ} {Z : X.carrier → E3}
    {Φ : ℝ → X.carrier → X.carrier} (hf : IsCollared f Z Φ) (hV : V.carrier = {x | f x < 0})
    {a : ℝ → ℝ} (ha : IsFold a) {e : R.surface V → ℝ} {m : R.surface V}
    (he : IsLensHeight (R.surface V) e m) :
    ∃ L : R.Lens V, L.time = f ∧ L.field = Z ∧ L.flow = Φ ∧ L.fold = a ∧ L.height = e ∧
      L.centre = m := by
  obtain ⟨g, Z', hg, hlow, hhigh, hmid⟩ := exists_lensFunction (R.isSmoothEmbedding V) hf
    (R.range_incl_eq hf hV) ha he
  refine ⟨⟨f, Z, Φ, hf, hV, a, ha, e, m, he, ⟨{x | g x < 0},
    ⟨g, hg.morse, Z', g, hg.splitting, rfl⟩, ?_⟩, R.compl_setOf_lt hf hV hlow hhigh hmid⟩, rfl,
    rfl, rfl, rfl, rfl, rfl⟩
  have h := hmid (R.surface V).point 0 ⟨by norm_num, by norm_num⟩
  rw [hf.isFlowOf.map_zero, R.incl_point, he.apply_point, ha.apply_of_le _ (by norm_num)] at h
  rw [frontier_setOf_lt hg.splitting]
  simpa using h

/-- **Lenses exist** with the minimum of the height as near to the basepoint as one likes, and such
that the low part of the surface is a round disc. -/
theorem SideReading.exists_lens_disc (R : SideReading S T) (V : BasedSide X)
    {K : Set (R.surface V)} (hK : IsClosed K) (hw : (R.surface V).point ∉ K) :
    ∃ (L : R.Lens V) (d : EuclideanSpace ℝ (Fin 2) → R.surface V) (c : ℝ),
      IsRoundHole L.height d c ∧ ∀ x ∈ K, c < L.height x := by
  obtain ⟨f, Z, Φ, hf, hV⟩ := exists_isCollared V
  obtain ⟨a, ha⟩ := exists_isFold
  obtain ⟨e, m, d, c, he, hc, heK⟩ := exists_isLensHeight_disc (R.surface V) hK hw
  obtain ⟨L, -, -, -, -, rfl, -⟩ := R.exists_lens hf hV ha he
  exact ⟨L, d, c, hc, heK⟩

/-- The negative of a collared function is one for the flow run backwards. -/
theorem IsCollared.neg {f : X.carrier → ℝ} {Z : X.carrier → E3} {Φ : ℝ → X.carrier → X.carrier}
    (h : IsCollared f Z Φ) :
    IsCollared (fun x => -f x) (fun x => -Z x) fun t => Φ (-t) where
  isOrdered := ⟨h.isOrdered.morse.neg, isSplitting_neg h.isOrdered.morse h.isOrdered.splitting⟩
  isFlowOf := h.isFlowOf.reverse
  apply_flow x hx t ht := by
    rw [h.apply_flow x (neg_eq_zero.1 hx) (-t) ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩, neg_neg]
  apply_foot x hx := neg_eq_zero.2 (by
    have h1 := h.apply_foot x ⟨neg_le_neg_iff.1 (by simpa using hx.2), by
      have := hx.1; linarith⟩
    rwa [neg_neg])

/-- The lens `L'` over the other side has the same collar, fold and height as `L`, and `σ` is the
identity of the surface. -/
structure SideReading.Lens.IsOpposite (L : R.Lens V) (L' : R.Lens (otherSide V))
    (σ : R.surface (otherSide V) ≃ₘ⟮𝓡 2, 𝓡 2⟯ R.surface V) : Prop where
  time_eq : ∀ x, L'.time x = -L.time x
  flow_eq : ∀ t x, L'.flow t x = L.flow (-t) x
  fold_eq : L'.fold = L.fold
  incl_eq : ∀ y, R.incl V (σ y) = R.incl (otherSide V) y
  height_eq : ∀ y, L'.height y = L.height (σ y)
  centre_eq : σ L'.centre = L.centre

/-- **The lens over the other side.** -/
theorem SideReading.Lens.exists_isOpposite (L : R.Lens V) :
    ∃ (L' : R.Lens (otherSide V)) (σ : R.surface (otherSide V) ≃ₘ⟮𝓡 2, 𝓡 2⟯ R.surface V),
      L.IsOpposite L' σ := by
  have hV : (otherSide V).carrier = {x | -L.time x < 0} := by
    rw [← compl_closure_of_isSplitting L.isCollared.isOrdered.splitting, ← L.carrier_eq]
    rfl
  have hr : range (R.incl (otherSide V)) = range (R.incl V) := by
    rw [R.range_incl_eq L.isCollared.neg hV, L.range_incl]
    simp
  have hi := R.isSmoothEmbedding V
  have hi' := R.isSmoothEmbedding (otherSide V)
  obtain ⟨σ, hσ⟩ := Manifold.exists_diffeomorph_of_range_eq hi'.contMDiff hi.contMDiff
    hi'.isEmbedding hi.isEmbedding (hi'.isImmersion.injective_mfderiv (by simp))
    (hi.isImmersion.injective_mfderiv (by simp)) hr
  have hσw : σ (R.surface (otherSide V)).point = (R.surface V).point :=
    hi.isEmbedding.injective (by rw [hσ, R.incl_point, R.incl_point])
  obtain ⟨L', h1, -, h2, h3, h4, h5⟩ := R.exists_lens L.isCollared.neg hV L.isFold
    (L.isLensHeight.comp σ hσw)
  exact ⟨L', σ, fun x => by rw [h1], fun t x => by rw [h2], h3, hσ, fun y => by rw [h4]; rfl,
    by rw [h5, σ.apply_symm_apply]⟩

end FurtherProofs.FloerNaturality

end
