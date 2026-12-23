import Canon.Lemmas.FurtherNotions.LinkBundle.Proofs.Atlas
import Canon.Lemmas.FurtherNotions.LinkBundle.Proofs.Pick

/-!
# Embeddings put side by side

Locally finitely many embeddings of a bundle, each defined where a function does not vanish, give
one embedding: side by side, multiplied by the functions.

## Main definitions

* `FurtherNotions.LinkBundle.BundleAtlas.glue A π r e`: the placements `e`, multiplied by `r`, side by
  side.

## Main results

* `FurtherNotions.LinkBundle.BundleAtlas.isEmbeddingAt_glue`: they embed the bundle.
-/

open CobordismSingularities CobordismSingularities.StrataSmoothing Filter HigherBord Set

open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.LinkBundle

open FibreFamily

variable {n k : ℕ} {X : StructuredShape n (k + 1)} {E : FibreFamily X} {P : Type}
  [TopologicalSpace P] {π : P → (topBundle X).Base}

/-- Placements that are smooth along each other agree in the radial coordinates. -/
theorem FibreFamily.IsSmoothAlong.keep {e e' : E.Placement P} {p : P}
    (h : IsSmoothAlong π e e' p) {j : Fin (k + 1)} {v : E.Vec j} (hv : v ∈ E.vectors j (π p))
    {c : ℕ} (hc : c < k) : (e' j p v).1 c = (e j p v).1 c ∧ (e' j p v).2 c = (e j p v).2 c := by
  obtain ⟨U, R, ε, ψ, -, hp, hR, -, h⟩ := h
  rw [← h.map j p hp v hv]
  exact (h.collar j p hp).vectorMap_keep (((h.smooth j).1 p hp).differentiable (by simp)) hR _ hc

/-- Finitely many changes of placements near one parameter are moves in the same coordinates over
one open set with one width. -/
theorem FibreFamily.exists_forall_isMove {f f' : ℕ → E.Placement P} {p : P} (s : Finset ℕ)
    (h : ∀ m ∈ s, IsSmoothAlong π (f m) (f' m) p) :
    ∃ (U : Set P) (R : ℕ) (ε : ℝ) (ψ : ℕ → Fin (k + 1) → P → (Fin R → ℝ) → Fin R → ℝ),
      IsOpen U ∧ p ∈ U ∧ k ≤ R ∧ 0 < ε ∧ ∀ m ∈ s, IsMove π (f m) (f' m) U ε (ψ m) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨univ, k, 1, fun _ _ _ => id, isOpen_univ, mem_univ _, le_rfl, one_pos, by simp⟩
  | insert m s hm ih =>
    obtain ⟨U, R, ε, ψ, hU, hp, hR, hε, h1⟩ := ih fun m hm => h m (Finset.mem_insert_of_mem hm)
    obtain ⟨U', R', ε', φ, hU', hp', hR', hε', h2⟩ := h m (Finset.mem_insert_self m s)
    refine ⟨U ∩ U', max R R', min ε ε', fun m' => if m' = m then
      fun j p => padMap (max R R') (max R R') (φ j p) else
      fun j p => padMap (max R R') (max R R') (ψ m' j p), hU.inter hU', ⟨hp, hp'⟩,
      hR.trans (le_max_left _ _), lt_min hε hε', fun m' hm' => ?_⟩
    by_cases hmm : m' = m
    · subst hmm
      simp only [if_true]
      exact (h2.pad hR' (le_max_right _ _)).mono inter_subset_right (min_le_right _ _)
    · simp only [if_neg hmm]
      exact ((h1 m' ((Finset.mem_insert.1 hm').resolve_left hmm)).pad hR (le_max_left _ _)).mono
        inter_subset_left (min_le_left _ _)

namespace BundleAtlas

variable (A : BundleAtlas E)

/-- The placements `e`, multiplied by the functions `r`, side by side. -/
def glue (π : P → (topBundle X).Base) (r : ℕ → P → ℝ) (e : ℕ → E.Placement P) : E.Placement P :=
  fun j p v => (sideBySide k (A.chart (π p) j (π p) v).1 (fun m => r m p) fun m => (e m j p v).1,
    sideBySide k (A.chart (π p) j (π p) v).2 (fun m => r m p) fun m => (e m j p v).2)

variable {A} {r : ℕ → P → ℝ} {e : ℕ → E.Placement P} {p₀ : P}

omit [TopologicalSpace P] in
/-- Placements side by side keep the coordinates of the strata. -/
theorem fitsAt_glue (he : ∀ m, r m p₀ ≠ 0 → FitsAt π (e m) p₀) : FitsAt π (A.glue π r e) p₀ := by
  have hA := fitsAt_of_isBundleAt (A.isBundleAt (π p₀) (π p₀) (A.mem_dom _))
  refine ⟨fun j v hv c hc => ?_, fun i j w hw hx => ⟨?_, ?_⟩⟩
  · rcases eq_or_exists_slot k c with hck | ⟨m, b, rfl⟩
    · simp only [glue, sideBySide_of_lt hck]
      exact hA.coord j v hv c hc
    · simp only [glue, sideBySide_slot]
      by_cases hm : r m p₀ = 0
      · simp [hm]
      · have h := (he m hm).coord j v hv (k + b) (mt add_slot_mem_stratumCoords.2 hc)
        simp [h.1, h.2]
  · simp only [glue]
    refine (indicator_sideBySide _).trans (sideBySide_congr (fun c _ => ?_) fun m hm => ?_)
    · exact congrFun (hA.wall i j w hw hx).1 c
    · exact ((he m hm).wall i j w hw hx).1
  · simp only [glue]
    refine (indicator_sideBySide _).trans (sideBySide_congr (fun c _ => ?_) fun m hm => ?_)
    · exact congrFun (hA.wall i j w hw hx).2 c
    · exact ((he m hm).wall i j w hw hx).2

/-- **Embeddings side by side** embed the bundle, when near the parameter finitely many have a
factor, one of them at the parameter. -/
theorem isEmbeddingAt_glue (hπ : Continuous π) (hr : ∀ m, Continuous (r m)) {N : ℕ}
    (hN : ∀ᶠ p in 𝓝 p₀, ∀ m, N ≤ m → r m p = 0) (hne : ∃ m, r m p₀ ≠ 0)
    (he : ∀ m, p₀ ∈ tsupport (r m) → A.IsEmbeddingAt π (e m) p₀) :
    A.IsEmbeddingAt π (A.glue π r e) p₀ := by
  classical
  let a : E.Placement P := fun j q => A.chart (π p₀) j (π q)
  -- near the parameter the placements of the bundle have the same radial coordinates
  have hrad : ∀ᶠ q in 𝓝 p₀, ∀ j, ∀ v ∈ E.vectors j (π q), ∀ c < k,
      (A.chart (π q) j (π q) v).1 c = (a j q v).1 c ∧
        (A.chart (π q) j (π q) v).2 c = (a j q v).2 c := by
    filter_upwards [hπ.continuousAt.eventually ((A.isOpen_dom _).mem_nhds (A.mem_dom (π p₀)))]
      with q hq j v hv c hc
    exact (A.isSmoothAlong (π p₀) (π q) (π q) ⟨hq, A.mem_dom _⟩).keep hv hc
  -- near the parameter only the factors in `s` count
  let s : Finset ℕ := (Finset.range N).filter fun m => p₀ ∈ tsupport (r m)
  have hs : ∀ᶠ q in 𝓝 p₀, ∀ m ∉ s, r m q = 0 := by
    have h1 : ∀ᶠ q in 𝓝 p₀, ∀ m ∈ Finset.range N, p₀ ∉ tsupport (r m) → r m q = 0 := by
      refine (Filter.eventually_all_finset _).2 fun m _ => ?_
      by_cases hm : p₀ ∈ tsupport (r m)
      · exact Eventually.of_forall fun q h => absurd hm h
      · filter_upwards [(isClosed_tsupport (r m)).isOpen_compl.mem_nhds hm] with q hq _
        exact image_eq_zero_of_notMem_tsupport hq
    filter_upwards [hN, h1] with q hq hq' m hm
    rcases lt_or_ge m N with hmN | hmN
    · exact hq' m (Finset.mem_range.2 hmN) fun h => hm (Finset.mem_filter.2
        ⟨Finset.mem_range.2 hmN, h⟩)
    · exact hq m hmN
  obtain ⟨U, R, ε, ψ, hU, hpU, hR, hε, hψ⟩ := exists_forall_isMove (f := fun _ => a) (f' := e) s
    fun m hm => (he m (Finset.mem_filter.1 hm).2).of_chart
  obtain ⟨W, hW, hWo, hpW⟩ := eventually_nhds_iff.1 (hrad.and hs)
  obtain ⟨R', hRR', hR'⟩ : ∃ R', R ≤ R' ∧ ∀ m ∈ s, ∀ b, k + b < R → k + slot (m, b) < R' := by
    refine ⟨R + k + (s ×ˢ Finset.range R).sup slot + 1, by omega, fun m hm b hb => ?_⟩
    have := Finset.le_sup (f := slot) (Finset.mk_mem_product hm (Finset.mem_range.2
      (show b < R by omega)))
    omega
  refine ⟨fitsAt_glue fun m hm => (he m (subset_tsupport _ hm)).fitsAt, ?_, ?_⟩
  · refine ⟨U ∩ W, R', ε, fun j q => spread k R' s (fun m => r m q) fun m => ψ m j q,
      hU.inter hWo, ⟨hpU, hpW⟩, hR.trans hRR', hε, fun j => ?_, fun j q hq => ?_,
      fun j q hq v hv => ?_⟩
    · exact isSmoothFamily_spread (fun m _ => (hr m).continuousOn)
        fun m hm => ((hψ m hm).smooth j).mono inter_subset_left
    · exact IsCollarMap.spread hRR' fun m hm => (hψ m hm).collar j q hq.1
    · rw [vectorMap_spread (hW q hq.2).2 hR hRR' hR'
        fun m hm => (((hψ m hm).smooth j).1 q hq.1).differentiable (by simp)]
      have hm : ∀ m, r m q ≠ 0 → vectorMap (ψ m j q) (a j q v) = e m j q v := fun m hm =>
        (hψ m (not_not.1 fun h => hm ((hW q hq.2).2 m h))).map j q hq.1 v hv
      exact Prod.ext
        (sideBySide_congr (fun c hc => ((hW q hq.2).1 j v hv c hc).1.symm)
          fun m h => congrArg Prod.fst (hm m h))
        (sideBySide_congr (fun c hc => ((hW q hq.2).1 j v hv c hc).2.symm)
          fun m h => congrArg Prod.snd (hm m h))
  · obtain ⟨m, hm⟩ := hne
    have hms : m ∈ s := not_not.1 fun h => hm (hs.self_of_nhds m h)
    refine IsSmoothAlong.trans ?_ (he m (subset_tsupport _ hm)).to_chart
    refine ⟨U ∩ W ∩ {q | r m q ≠ 0}, R', ε, fun j q => gather k R' m (r m q)⁻¹,
      (hU.inter hWo).inter ((hr m).isOpen_preimage _ isOpen_ne), ⟨⟨hpU, hpW⟩, hm⟩, hR.trans hRR',
      hε, fun j => isSmoothFamily_gather k R' m ((hr m).continuousOn.inv₀ fun q hq => hq.2),
      fun j q _ => isCollarMap_gather k R' m _ ε, fun j q hq v hv => ?_⟩
    have h1 := (hψ m hms).map j q hq.1.1 v hv
    have h2 : ∀ c < k, _ := fun c hc => ((hψ m hms).collar j q hq.1.1).vectorMap_keep
      (((hψ m hms).smooth j).1 q hq.1.1 |>.differentiable (by simp)) hR (a j q v) hc
    rw [h1] at h2
    rw [vectorMap_linear]
    refine Prod.ext
      (extendZero_gather (r := fun m => r m q) (y := fun m => (e m j q v).1) hq.2 hRR' (hR' m hms)
        ?_ fun c hc => ?_)
      (extendZero_gather (r := fun m => r m q) (y := fun m => (e m j q v).2) hq.2 hRR' (hR' m hms)
        ?_ fun c hc => ?_)
    · exact fun c hc => ((hW q hq.1.2).1 j v hv c hc).1.trans (h2 c hc).1.symm
    · show (e m j q v).1 c = 0
      rw [← h1]
      simp [vectorMap, extendZero, hc.not_gt]
    · exact fun c hc => ((hW q hq.1.2).1 j v hv c hc).2.trans (h2 c hc).2.symm
    · show (e m j q v).2 c = 0
      rw [← h1]
      simp [vectorMap, extendZero, hc.not_gt]

end BundleAtlas

end FurtherNotions.LinkBundle
