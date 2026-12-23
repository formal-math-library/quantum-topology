/-
The collar of a lens, and cores of the side off the edge of the lens.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.ThinCores
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.UnitBand
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.LensBoundary
import Canon.Lemmas.FurtherProofs.FloerNaturality.OtherSide.Proofs.Side

/-!
# The collar of a lens

The points at which the time of a lens is at most `16` are those of the orbits through the boundary
of the side at that time. Off the edge of the lens there is a thin core of the side.

## Main results

* `FurtherProofs.FloerNaturality.SideReading.Lens.eq_of_flow_eq`: the orbits of the collar;
* `FurtherProofs.FloerNaturality.SideReading.Lens.exists_isCore_subset`: thin cores.
-/

noncomputable section

open CategoryTheory Set Function Canon FloerAnalysis FurtherTheory.FloerNaturality
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The boundary of the lower side of a cut is its level. -/
theorem frontier_setOf_lt {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
    [T2Space M] [CompactSpace M] {f h : M → ℝ} {Z : M → E3} (hs : IsSplitting f Z h) :
    frontier {x | h x < 0} = {x | h x = 0} := by
  rw [(isOpen_lt hs.cut.contMDiff.continuous continuous_const).frontier_eq,
    ← compl_compl (closure _), compl_closure_of_isSplitting hs]
  ext x
  simp [le_antisymm_iff]

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] {S : SideFunctor X C}
  {T : BendTheory C} {V : BasedSide X}

namespace SideReading

variable {f : X.carrier → ℝ} {Z : X.carrier → E3} {Φ : ℝ → X.carrier → X.carrier}

/-- The boundary of a side is the level zero of its collared functions. -/
theorem range_incl_eq (R : SideReading S T) (hf : IsCollared f Z Φ) (hV : V.carrier = {x | f x < 0}) :
    range (R.incl V) = {x | f x = 0} := by
  rw [R.range_incl, hV, frontier_setOf_lt hf.isOrdered.splitting]

/-- The points of the collar lie on the orbits through the boundary. -/
theorem exists_flow_eq (R : SideReading S T) (hf : IsCollared f Z Φ) (hV : V.carrier = {x | f x < 0})
    {y : X.carrier} (hy : f y ∈ Icc (-16 : ℝ) 16) : ∃ x, Φ (f y) (R.incl V x) = y := by
  obtain ⟨x, hx⟩ := (R.range_incl_eq hf hV).symm.subset (hf.apply_foot y hy)
  refine ⟨x, ?_⟩
  rw [hx, ← hf.isFlowOf.map_add, add_neg_cancel, hf.isFlowOf.map_zero]

/-- The points at which a function that is a fold in the collar is not negative. -/
theorem compl_setOf_lt (R : SideReading S T) (hf : IsCollared f Z Φ) (hV : V.carrier = {x | f x < 0})
    {g : X.carrier → ℝ} (hlow : ∀ x, f x ≤ -4 → g x = f x) (hhigh : ∀ x, 4 ≤ f x → g x < 0)
    {l : R.surface V → ℝ → ℝ}
    (hl : ∀ x, ∀ t ∈ Icc (-4 : ℝ) 4, g (Φ t (R.incl V x)) = l x t) :
    {x | g x < 0}ᶜ = {y | ∃ x, ∃ t ∈ Icc (-4 : ℝ) 4, 0 ≤ l x t ∧ Φ t (R.incl V x) = y} := by
  ext y
  simp only [mem_ofPred_eq, mem_compl_iff, not_lt]
  refine ⟨fun hy => ?_, ?_⟩
  · have h1 : f y ∈ Icc (-4 : ℝ) 4 := by
      refine ⟨not_lt.1 fun h => ?_, not_lt.1 fun h => (hhigh y h.le).not_ge hy⟩
      rw [hlow y h.le] at hy
      linarith
    obtain ⟨x, hx⟩ := R.exists_flow_eq hf hV (Icc_subset_Icc (by norm_num) (by norm_num) h1)
    exact ⟨x, _, h1, by rwa [← hl x _ h1, hx], hx⟩
  · rintro ⟨x, t, ht, h, rfl⟩
    rwa [hl x t ht]

end SideReading

namespace SideReading.Lens

variable {R : SideReading S T} (L : R.Lens V)

/-- The boundary of the side is the level zero. -/
theorem range_incl : range (R.incl V) = {x | L.time x = 0} :=
  R.range_incl_eq L.isCollared L.carrier_eq

/-- The orbits through the boundary are disjoint. -/
theorem eq_of_flow_eq {x x' : R.surface V} {t t' : ℝ}
    (h : L.flow t (R.incl V x) = L.flow t' (R.incl V x')) : t = t' ∧ x = x' := by
  have hs := L.isCollared.isOrdered.splitting
  have hΦ := L.isCollared.isFlowOf
  have h1 : L.flow (t - t') (R.incl V x) = R.incl V x' := by
    rw [show t - t' = -t' + t by ring, hΦ.map_add, h, ← hΦ.map_add, neg_add_cancel, hΦ.map_zero]
  have h2 : t - t' = 0 := hs.cut.eq_of_zero hΦ (x := R.incl V x) (by rw [h1, L.time_incl])
    (by rw [hΦ.map_zero, L.time_incl])
  rw [h2, hΦ.map_zero] at h1
  exact ⟨sub_eq_zero.1 h2, (R.isSmoothEmbedding V).isEmbedding.injective h1⟩

/-- **Thin cores** of the side off the edge of the lens, in every open set that holds the deep part
of the side and the way to it from the basepoint. -/
theorem exists_isCore_subset {O : Set X.carrier} (hO : IsOpen O) (hlow : ∀ x, L.time x ≤ -16 → x ∈ O)
    (hwO : ∀ t ∈ Icc (-16 : ℝ) 0, L.flow t X.basepoint ∈ O) :
    ∃ a, L.IsCore a ∧ ∀ x, a x ≤ 0 → x ∈ O := by
  have hs := L.isCollared.isOrdered.splitting
  have hΦ := L.isCollared.isFlowOf
  have he := L.isLensHeight.isMorseFunction.1.continuous
  have hw : L.time X.basepoint = 0 := by rw [← R.incl_point V, L.time_incl]
  set Q : Set (ℝ × R.surface V) := {z | z.1 ∈ Icc (-4 : ℝ) 4 ∧ L.height z.2 + 1 / 4 ≤ z.1}
  have hQ : IsClosed ((fun z : ℝ × R.surface V => L.flow z.1 (R.incl V z.2)) '' Q) := by
    refine IsCompact.isClosed (IsCompact.image (IsCompact.of_isClosed_subset
      (isCompact_Icc.prod isCompact_univ) ?_ fun z hz => ⟨hz.1, mem_univ _⟩) ?_)
    · exact (isClosed_Icc.preimage continuous_fst).inter
        (isClosed_le ((he.comp continuous_snd).add continuous_const) continuous_fst)
    · exact hΦ.continuous.comp (continuous_fst.prodMk ((R.incl V).continuous.comp continuous_snd))
  obtain ⟨a, ha, haO, haw, hah, hac⟩ := exists_thin_low hs.cut hΦ hw (hO.inter hQ.isOpen_compl)
    (fun x hx => by
      refine ⟨hlow x (not_lt.1 fun h => ?_), ?_⟩
      · have h1 := hx 0
        rw [hΦ.map_zero] at h1
        exact (hx (-L.time x)).ne (L.isCollared.apply_foot x ⟨h.le, h1.le.trans (by norm_num)⟩)
      · rintro ⟨z, -, rfl⟩
        have h := hx (-z.1)
        rw [← hΦ.map_add, neg_add_cancel, hΦ.map_zero, L.time_incl] at h
        exact h.false)
    (fun t ht => by
      refine ⟨?_, ?_⟩
      · rcases le_total (-16) t with h | h
        · exact hwO t ⟨h, ht⟩
        · exact hlow _ ((HandleCalculus.monotone_height hs.pseudoGradient hΦ hs.cut.contMDiff _
            h).trans_eq (L.isCollared.apply_flow _ hw _ ⟨le_rfl, by norm_num⟩))
      · rintro ⟨z, hz, h⟩
        rw [← R.incl_point V] at h
        obtain ⟨h1, h2⟩ := L.eq_of_flow_eq h
        have h3 := hz.2
        rw [h1, h2, L.isLensHeight.apply_point] at h3
        linarith)
  refine ⟨a, ⟨⟨hs.pseudoGradient, ha, fun p hp => ?_⟩, haw, hah, fun x t ht h =>
    not_lt.1 fun hlt => (haO _ h).2 ⟨(t, x), ⟨ht, hlt.le⟩, rfl⟩⟩, fun x hx => (haO x hx).1⟩
  have hp0 := hs.pseudoGradient.eq_zero p hp
  rw [hac p ?_, hs.neg_iff p hp]
  rintro ⟨t, h0⟩
  rw [hΦ.eq_self_of_field_eq_zero hs.pseudoGradient.contMDiff_field hp0] at h0
  exact hs.cut.ne_zero_of_field_eq_zero hp0 h0

/-- There are cores of the side off the edge of the lens. -/
theorem exists_isCore : ∃ a, L.IsCore a :=
  let ⟨a, ha, _⟩ := L.exists_isCore_subset isOpen_univ (fun _ _ => trivial) fun _ _ => trivial
  ⟨a, ha⟩

end SideReading.Lens

end FurtherProofs.FloerNaturality

end
