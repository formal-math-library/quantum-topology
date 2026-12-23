/-
Star charts with given values on annuli and discs with their bands.
-/
import Canon.Lemmas.FurtherTheory.ClasperFusion.StarAtlas
import Canon.Lemmas.FurtherTheory.ClasperFusion.SurfaceAtlas

/-!
# From charts near a surface to star charts

Maps of annuli and discs with bands that fit together near the bands of the edges extend to star
charts with the same values: beyond the middle of a band the map at one end is replaced by the map
at the other end, so that the two agree on the whole box around the band, and a strong squeeze
carries the chart domains near the surface.

## Main results

* `FurtherTheory.ClasperFusion.IsSurfaceAtlas.exists_isStarAtlas`: the star charts.
-/

open Set Filter Topology Clasper FurtherTheory.HomologyCylinders
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.ClasperFusion

variable {L N F : Type*} {ends : L ⊕ N × Fin 3 ≃ F × Bool}

/-- The place of the other end of the edge with an end at a place. -/
def otherPlace (ends : L ⊕ N × Fin 3 ≃ F × Bool) (x : L ⊕ N × Fin 3) : L ⊕ N × Fin 3 :=
  ends.symm ((ends x).1, !(ends x).2)

theorem ends_otherPlace (x : L ⊕ N × Fin 3) :
    ends (otherPlace ends x) = ((ends x).1, !(ends x).2) :=
  ends.apply_symm_apply _

theorem otherPlace_ne (x : L ⊕ N × Fin 3) : otherPlace ends x ≠ x := fun e => by
  have h := congrArg Prod.snd ((congrArg ends e).symm.trans (ends_otherPlace x))
  simp at h

theorem eq_otherPlace {x y : L ⊕ N × Fin 3} (hxy : x ≠ y) (he : (ends x).1 = (ends y).1) :
    y = otherPlace ends x := by
  refine ends.injective ?_
  rw [ends_otherPlace]
  refine Prod.ext he.symm ?_
  have h2 : (ends x).2 ≠ (ends y).2 := fun h2 => hxy (ends.injective (Prod.ext he h2))
  revert h2
  cases (ends x).2 <;> cases (ends y).2 <;> simp

/-- The far half of the box around the band at a place; the middle belongs to one of the ends. -/
def farHalf (ends : L ⊕ N × Fin 3 ≃ F × Bool) (x : L ⊕ N × Fin 3) : Set (ℝ × ℂ) :=
  {q ∈ stdOverlap | 13 / 5 < q.2.re ∨ q.2.re = 13 / 5 ∧ (ends x).2 = true}

theorem stdFlip_mem_farHalf {x : L ⊕ N × Fin 3} {q : ℝ × ℂ} (hq : q ∈ stdOverlap) :
    stdFlip false q ∈ farHalf ends (otherPlace ends x) ↔ q ∉ farHalf ends x := by
  have hr : (stdFlip false q).2.re = 26 / 5 - q.2.re := by simp [stdFlip]
  have hf := stdOverlap_stdFlip_mem false hq
  simp only [farHalf, mem_ofPred_eq, hq, hf, true_and, hr, ends_otherPlace]
  rcases lt_trichotomy q.2.re (13 / 5) with h | h | h
  · exact iff_of_true (.inl (by linarith)) (by rintro (h' | h') <;> linarith [h'])
  · rw [h]
    norm_num
  · exact iff_of_false (by rintro (h' | h') <;> linarith [h']) fun h' => h' (.inl h)

theorem place_ext {x y : L ⊕ N × Fin 3} (h : placeStar x = placeStar y)
    (h' : placeSlot x = placeSlot y) : x = y := by
  rcases x with l | ⟨v, k⟩ <;> rcases y with l' | ⟨v', k'⟩ <;> simp_all [placeStar, placeSlot]

/-- The boxes around the bands at different slots are disjoint. -/
theorem place_eq_of_mem {x y : L ⊕ N × Fin 3} {q : ℝ × ℂ} (h : placeStar x = placeStar y)
    (hq : q ∈ stdOverlap)
    (hy : 3 / 2 < (slotRotInv (placeSlot y) (slotRot (placeSlot x) q)).2.re) : x = y := by
  refine place_ext h (by_contra fun hne => ?_)
  have h1 := re_slotRotInv_le_of_ne (slotRot_mem_nodeDomain hq (placeSlot x)) (Ne.symm hne) (by
    rw [slotRotInv_slotRot]
    linarith [hq.2.1])
  linarith

variable {M : Type*}

/-- The map `ψ c` with the far halves of the boxes around its bands seen from the other ends. -/
def spread (ends : L ⊕ N × Fin 3 ≃ F × Bool) (ψ : L ⊕ N → ℝ × ℂ → M) (c : L ⊕ N) (p : ℝ × ℂ) : M :=
  open Classical in
  if h : ∃ x, placeStar x = c ∧ slotRotInv (placeSlot x) p ∈ farHalf ends x then
    ψ (placeStar (otherPlace ends h.choose)) (slotRot (placeSlot (otherPlace ends h.choose))
      (stdFlip false (slotRotInv (placeSlot h.choose) p)))
  else ψ c p

variable {ψ : L ⊕ N → ℝ × ℂ → M}

theorem spread_of_mem {x : L ⊕ N × Fin 3} {q : ℝ × ℂ} (hq : q ∈ farHalf ends x) :
    spread ends ψ (placeStar x) (slotRot (placeSlot x) q) =
      ψ (placeStar (otherPlace ends x)) (slotRot (placeSlot (otherPlace ends x))
        (stdFlip false q)) := by
  have h : ∃ y, placeStar y = placeStar x ∧
      slotRotInv (placeSlot y) (slotRot (placeSlot x) q) ∈ farHalf ends y :=
    ⟨x, rfl, by rwa [slotRotInv_slotRot]⟩
  have e : h.choose = x := (place_eq_of_mem h.choose_spec.1.symm hq.1
    (by linarith [h.choose_spec.2.1.2.1])).symm
  rw [spread, dif_pos h, e, slotRotInv_slotRot]

theorem spread_of_notMem {x : L ⊕ N × Fin 3} {q : ℝ × ℂ} (hq : q ∈ stdOverlap)
    (hx : q ∉ farHalf ends x) :
    spread ends ψ (placeStar x) (slotRot (placeSlot x) q) =
      ψ (placeStar x) (slotRot (placeSlot x) q) := by
  refine dif_neg ?_
  rintro ⟨y, hy, h⟩
  obtain rfl := place_eq_of_mem hy.symm hq (by linarith [h.1.2.1])
  rw [slotRotInv_slotRot] at h
  exact hx h

/-- The maps at the two ends of an edge agree on the box around its band. -/
theorem spread_stdFlip {x y : L ⊕ N × Fin 3} (hxy : x ≠ y) (he : (ends x).1 = (ends y).1)
    {q : ℝ × ℂ} (hq : q ∈ stdOverlap) :
    spread ends ψ (placeStar x) (slotRot (placeSlot x) q) =
      spread ends ψ (placeStar y) (slotRot (placeSlot y) (stdFlip false q)) := by
  have hf := stdOverlap_stdFlip_mem false hq
  by_cases h : q ∈ farHalf ends x
  · obtain rfl := eq_otherPlace hxy he
    rw [spread_of_mem h, spread_of_notMem hf fun h' => (stdFlip_mem_farHalf hq).1 h' h]
  · rw [spread_of_notMem hq h]
    have h' := (stdFlip_mem_farHalf hq).2 h
    rw [← eq_otherPlace hxy he] at h'
    rw [spread_of_mem h', ← eq_otherPlace hxy.symm he.symm, stdFlip_stdFlip]

section Manifold

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

theorem re_slotRotInv_le_two {c : L ⊕ N} {p : ℝ × ℂ} (hp : p ∈ starPiece c) (k : Fin 3) :
    (slotRotInv k p).2.re ≤ 2 := by
  rcases c with l | v
  · exact hp.1.2.2 k
  · exact hp.2.2 k

/-- Near an annulus or disc with its bands nothing has changed. -/
theorem IsSurfaceAtlas.spread_eventuallyEq [Finite L] [Finite N] (h : IsSurfaceAtlas o ends ψ)
    {c : L ⊕ N} {p : ℝ × ℂ} (hp : p ∈ closedStar c) : spread ends ψ c =ᶠ[𝓝 p] ψ c := by
  have key : ∀ x : L ⊕ N × Fin 3, ∀ᶠ z in 𝓝 p, placeStar x = c →
      slotRotInv (placeSlot x) z ∈ farHalf ends x → spread ends ψ c z = ψ c z := by
    intro x
    by_cases hx : placeStar x = c
    swap
    · exact Eventually.of_forall fun z hz => absurd hz hx
    subst hx
    have hc := (smoothPosAt_slotRotInv (placeSlot x) p).1.continuousAt
    by_cases hu : slotRotInv (placeSlot x) p ∈ stdBand
    · filter_upwards [hc.eventually (h.band_eq x _ (otherPlace_ne x).symm
        (congrArg Prod.fst (ends_otherPlace x)).symm _ hu)] with z hz _ hf
      have e := spread_of_mem (ψ := ψ) hf
      rwa [← hz, slotRot_slotRotInv] at e
    · have hr : (slotRotInv (placeSlot x) p).2.re < 13 / 5 := by
        rcases hp with hp | hp
        · linarith [re_slotRotInv_le_two hp (placeSlot x)]
        · obtain ⟨y, hy, q, hq, rfl⟩ := mem_iUnion₂.1 hp
          have hq' : q ∈ stdOverlap := ⟨by rw [hq.1]; norm_num, by linarith [hq.2.1],
            by linarith [hq.2.2.1], hq.2.2.2.trans_lt (by norm_num)⟩
          by_contra hlt
          obtain rfl := place_eq_of_mem hy hq' (by linarith)
          rw [slotRotInv_slotRot] at hu
          exact hu hq
      have hcr : ContinuousAt (fun z => (slotRotInv (placeSlot x) z).2.re) p :=
        Complex.continuous_re.continuousAt.comp (continuous_snd.continuousAt.comp hc)
      filter_upwards [hcr.eventually_lt continuousAt_const hr] with z hz _ hf
      rcases hf.2 with h' | h' <;> linarith [h']
  filter_upwards [eventually_all.2 key] with z hz
  by_cases hz' : ∃ x, placeStar x = c ∧ slotRotInv (placeSlot x) z ∈ farHalf ends x
  · obtain ⟨x, hx, hf⟩ := hz'
    exact hz x hx hf
  · exact dif_neg hz'

/-- **Star charts from charts near the surface.** -/
theorem IsSurfaceAtlas.exists_isStarAtlas [T2Space M] [Finite L] [Finite N]
    (h : IsSurfaceAtlas o ends ψ) :
    ∃ χ : L ⊕ N → ℝ × ℂ → M, IsStarAtlas o ends (fun _ => false) χ ∧
      ∀ c, EqOn (χ c) (ψ c) (closedStar c) := by
  have : Finite (F × Bool) := Finite.of_equiv _ ends
  have : Finite F := Finite.of_injective (fun e : F => (e, false)) fun _ _ e => congrArg Prod.fst e
  let eL := Finite.equivFin L
  let eN := Finite.equivFin N
  let eF := Finite.equivFin F
  let s := numberedStar eL eN
  let p := numberedPlace eL eN
  have hs : ∀ x, s (endConstituent x) = placeStar (p x) := numberedStar_endConstituent eL eN
  have hp : ∀ x, endSlot x = placeSlot (p x) := endSlot_eq_placeSlot eL eN
  have hd : ∀ c, chartDomain c = starDomain (s c) := chartDomain_eq_starDomain eL eN
  have hc : ∀ c, stdStar c = closedStar (s c) := by
    intro c
    refine congrArg₂ _ ?_ ?_
    · rcases c with l | d | v <;> [rfl; exact d.elim0; rfl]
    · refine Subset.antisymm (iUnion_subset ?_) (iUnion₂_subset ?_)
      · rintro ⟨x, rfl⟩
        exact subset_iUnion₂_of_subset (p x) (hs x).symm (by rw [hp])
      · intro x hx
        obtain ⟨x, rfl⟩ := p.surjective x
        have hx' : endConstituent x = c := s.injective ((hs x).trans hx)
        exact subset_iUnion_of_subset ⟨x, hx'⟩ (by rw [hp])
  let ends' : Fin (Nat.card L) ⊕ Fin 0 ⊕ Fin (Nat.card N) × Fin 3 ≃ Fin (Nat.card F) × Bool :=
    p.trans (ends.trans (eF.prodCongr (Equiv.refl _)))
  have hends : ∀ x y, (ends' x).1 = (ends' y).1 ↔ (ends (p x)).1 = (ends (p y)).1 := fun x y =>
    eF.injective.eq_iff
  have hlink : ∀ c q c' q', Same ends' c q c' q' ↔ (s c = s c' ∧ q = q') ∨
      ∃ x y, x ≠ y ∧ (ends x).1 = (ends y).1 ∧ placeStar x = s c ∧ placeStar y = s c' ∧
        ∃ r ∈ stdOverlap, q = slotRot (placeSlot x) r ∧
          q' = slotRot (placeSlot y) (stdFlip false r) := by
    intro c q c' q'
    rw [s.injective.eq_iff]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨x, y, hxy, he, rfl, rfl, r, hr, rfl, rfl⟩
      exact ⟨p x, p y, fun e => hxy (p.injective e), (hends x y).1 he, (hs x).symm, (hs y).symm,
        r, hr, by rw [hp], by rw [hp]⟩
    · rintro ⟨x, y, hxy, he, hx, hy, r, hr, rfl, rfl⟩
      obtain ⟨x, rfl⟩ := p.surjective x
      obtain ⟨y, rfl⟩ := p.surjective y
      rw [← hs, s.injective.eq_iff] at hx hy
      exact ⟨x, y, fun e => hxy (congrArg p e), (hends x y).2 he, hx, hy, r, hr, by rw [hp],
        by rw [hp]⟩
  have hloc : ∀ c, ∀ q ∈ stdStar c, spread ends ψ (s c) =ᶠ[𝓝 q] ψ (s c) := fun c q hq =>
    h.spread_eventuallyEq (hc c ▸ hq)
  obtain ⟨χ, hχ, hχΦ⟩ := exists_isAtlas_of_stars (o := o) (ends := ends')
    (Φ := fun c => spread ends ψ (s c)) (fun c q hq => by
      filter_upwards [h.smooth (s c) q (hc c ▸ hq), (hloc c q hq).eventuallyEq_nhds] with z hz hz'
      exact hz.congr hz'.symm) (by
      rintro _ _ _ _ ⟨x, y, hxy, he, rfl, rfl, q, hq, rfl, rfl⟩
      show spread ends ψ (s _) _ = spread ends ψ (s _) _
      rw [hs, hs, hp, hp]
      exact spread_stdFlip (fun e => hxy (p.injective e)) ((hends x y).1 he) hq) (by
      intro c c' q hq q' hq' e
      rw [(hloc c q hq).self_of_nhds, (hloc c' q' hq').self_of_nhds] at e
      rw [hlink]
      refine (h.eq_cases _ _ _ _ (hc c ▸ hq) (hc c' ▸ hq') e).imp id ?_
      rintro ⟨x, y, hxy, he, hx, hy, r, hr, h1, h2⟩
      exact ⟨x, y, hxy, he, hx, hy, r, ⟨by rw [hr.1]; norm_num, by linarith [hr.2.1],
        by linarith [hr.2.2.1], hr.2.2.2.trans_lt (by norm_num)⟩, h1, h2⟩)
  have hsy : ∀ c, starDomain c = chartDomain (s.symm c) := fun c => by
    rw [hd, Equiv.apply_symm_apply]
  refine ⟨fun c => χ (s.symm c), ⟨fun c => hsy c ▸ hχ.1 _, fun c q hq =>
    hχ.2.1 _ q (hsy c ▸ hq), fun c c' q q' hq hq' => ?_⟩, fun c q hq => ?_⟩
  · refine (hχ.2.2.2.2.2.2.1 _ _ _ _ (hsy c ▸ hq) (hsy c' ▸ hq')).trans ((hlink _ _ _ _).trans ?_)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · have hq' : q ∈ stdStar (s.symm c) := by rwa [hc, Equiv.apply_symm_apply]
    refine (hχΦ _ hq').trans ((hloc _ q hq').self_of_nhds.trans ?_)
    rw [Equiv.apply_symm_apply]

end Manifold

end FurtherTheory.ClasperFusion

end
