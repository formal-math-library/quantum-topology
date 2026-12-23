import Canon.Lemmas.Links2.Proofs.Morse.GradientLike
import Canon.Lemmas.Links2.Proofs.Morse.SelfIndexing
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.BranchPush
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.ZeroIndex
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Existence
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.MiddleExistence
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.OfMorse
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SelfIndexing
import Canon.Published2.Morse.HeegaardFlow
import Canon.Published2.Morse.LinearZero

/-!
# Linear zeros and Heegaard flows

The proofs split a closed oriented three-manifold along a flow with linear zeros, one source and one
sink, whose branches run between saddles and extrema.  They use no function.  The official notion is
a self-indexing Morse function, with one minimum and one maximum, and a gradient-like field of it.
The fields are the same: a field of the official notion has such a flow, and every such flow raises
a self-indexing function.

## Main results

* `Published2.Links.Morse.isLinearZero_iff`: linear zeros of vector fields.
* `Published2.Links.Morse.genus_eq_splittingGenus`: the genus.
* `Published2.Links.Morse.existsUnique_heegaardFlow_iff`: Heegaard flows.
-/

open Set Filter
open scoped Manifold ContDiff Topology

namespace Published2.Links.Morse

section LinearZero

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {X : M → EuclideanSpace ℝ (Fin n)} {f : M → ℝ} {p : M} {i : ℕ}

/-- **Linear zeros.**  On a manifold modelled on `ℝⁿ` the linear zeros of index `i` of the proofs
are the official ones, for all vector fields. -/
theorem isLinearZero_iff :
    Canon.IsLinearZero X p i ↔ Published2.Morse.IsLinearZero (𝓡 n) X p i := by
  have key : ∀ v w : EuclideanSpace ℝ (Fin n),
      (∀ l, w l = Canon.morseSign i l * v l) ↔ w = Published2.Morse.standardField i v :=
    fun v w => by
      rw [PiLp.ext_iff]
      refine forall_congr' fun l => ?_
      simp only [Canon.morseSign, Published2.Morse.standardField]
      split_ifs <;> simp
  constructor
  · rintro ⟨hi, φ, hφ, hp, h0, h⟩
    exact ⟨n, φ, isCentredChart_iff.2 ⟨hφ, hp, h0⟩, hi, fun x hx => (key _ _).1 (h x hx)⟩
  · rintro ⟨m, φ, h⟩
    obtain rfl := eq_of_isCentredChart h.toIsCentredChart
    obtain ⟨h1, h2, h3⟩ := isCentredChart_iff.1 h.toIsCentredChart
    exact ⟨h.index_le, φ, h1, h2, h3, fun x hx => (key _ _).2 (h.mfderiv_apply x hx)⟩

/-- The linear zeros of a gradient-like field are the critical points of its function, with the same
index. -/
theorem isLinearZero_iff_isCriticalPoint (h : Published2.Morse.IsGradientLike (𝓡 n) f X) :
    Canon.IsLinearZero X p i ↔
      Manifold.IsCriticalPoint (𝓡 n) f p ∧ Manifold.morseIndexB (𝓡 n) f p = i := by
  have hf := h.contMDiff
  have hX := (isGradientLike_iff.1 h).2
  have key : Manifold.IsCriticalPoint (𝓡 n) f p →
      Canon.IsLinearZero X p (Manifold.morseIndexB (𝓡 n) f p) := fun hp => by
    obtain ⟨m, k, φ, h1, h2⟩ := h.exists_chart p hp
    obtain rfl := eq_of_isCentredChart h1.toIsCentredChart
    have hk : min k m = k := min_eq_left h1.index_le
    rw [← hessianIndex_eq_morseIndexB f BoundarylessManifold.isInteriorPoint,
      (isMorseChart_iff.2 (hk.symm ▸ h1)).hessianIndex_eq h1.index_le
        ((hf p).of_le (by norm_cast))]
    exact isLinearZero_iff.2 ⟨m, φ, h2⟩
  constructor
  · intro hi
    have hp : Manifold.IsCriticalPoint (𝓡 n) f p :=
      hX.isCriticalPoint_of_field_eq_zero hi.field_eq_zero
    exact ⟨hp, (key hp).unique hi⟩
  · rintro ⟨hp, rfl⟩
    exact key hp

end LinearZero

section ThreeManifold

variable {M : Canon.ClosedOrientedManifold 3} {ξ : M.carrier → EuclideanSpace ℝ (Fin 3)}
  {f : M.carrier → ℝ} {i : ℕ} {p : M.carrier}

/-- The points which a flow of the proofs records as its zeros of an index are all the official
linear zeros of its field of that index. -/
theorem mem_zeros_iff (H : Canon.LinearZeroFlow M) :
    p ∈ H.zeros i ↔ Published2.Morse.IsLinearZero (𝓡 3) H.field p i := by
  rw [← isLinearZero_iff]
  refine ⟨H.isLinearZero i p, fun h => ?_⟩
  obtain ⟨j, hj⟩ := H.exists_mem_zeros p h.field_eq_zero
  exact (H.isLinearZero j p hj).unique h ▸ hj

/-- **The genus.**  If the field of a flow with linear zeros is gradient-like for a function, the
genus of the flow is the official genus of the function. -/
theorem genus_eq_splittingGenus (H : Canon.LinearZeroFlow M)
    (h : Published2.Morse.IsGradientLike (𝓡 3) f H.field) :
    H.genus = Published2.Morse.splittingGenus f := by
  have key : ∀ i, {p | Manifold.IsCriticalPoint (𝓡 3) f p ∧
      Manifold.morseIndexB (𝓡 3) f p = i}.ncard = (H.zeros i).card := fun i => by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    exact (isLinearZero_iff_isCriticalPoint h).symm.trans
      (isLinearZero_iff.trans (mem_zeros_iff H).symm)
  rw [Canon.LinearZeroFlow.genus, Published2.Morse.splittingGenus, key, key]

/-- A flow of the proofs is known from its field. -/
theorem linearZeroFlow_ext {H H' : Canon.LinearZeroFlow M} (h : H.field = H'.field) : H = H' := by
  have hflow : H.flow = H'.flow := funext fun t => funext fun x =>
    (H.isFlow.eq_of_forall_eq H'.isFlow H'.contMDiff_field (fun s => by rw [h]) t).symm
  have hzeros : H.zeros = H'.zeros := funext fun i => Finset.ext fun p => by
    rw [mem_zeros_iff, mem_zeros_iff, h]
  cases H
  cases H'
  subst h hflow hzeros
  rfl

/-- A closed three-manifold with a flow of the proofs that has one source and one sink is
connected. -/
theorem connectedSpace_of_heegaardFlow (H : Canon.HeegaardFlow M) : ConnectedSpace M.carrier := by
  obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.1 H.card_zeros_zero
  have hc : ∀ x, Continuous fun t => H.flow t x := fun x =>
    H.isFlow.continuous.comp (continuous_id.prodMk continuous_const)
  have hinv : ∀ {C : Set M.carrier}, IsClopen C → ∀ x ∈ C, ∀ t, H.flow t x ∈ C := fun hC x hx =>
    eq_univ_iff_forall.1 ((isClopen_iff.1 (hC.preimage (hc x))).resolve_left
      (nonempty_iff_ne_empty.1 ⟨0, by simpa [H.isFlow.map_zero] using hx⟩))
  have hlim : ∀ {C : Set M.carrier}, IsClopen C → ∀ x ∈ C, ∀ {l : Filter ℝ} [l.NeBot] {p},
      Tendsto (fun t => H.flow t x) l (𝓝 p) → p ∈ C := fun hC x hx _ _ _ h =>
    hC.1.mem_of_tendsto h (Eventually.of_forall (hinv hC x hx))
  -- the orbits into the sink and out of the saddles of index two fill no open set
  have hint : interior H.highGraph = ∅ := by
    obtain ⟨F, hF, hsub⟩ := Canon.LinearZeroFlow.exists_orbits_lowGraph_union_highGraph
      H.toLinearZeroFlow
    have := hF.countable.to_subtype
    refine Canon.interior_eq_empty_of_subset_curves (I := 𝓡 3) (by simp) (fun y t _ => ?_)
      (subset_union_right.trans hsub)
    exact ((H.isFlow.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).contMDiffAt).of_le
      (by exact_mod_cast le_top)
  have key : ∀ {C : Set M.carrier}, IsClopen C → p₀ ∉ C → C = ∅ := fun {C} hC hp => by
    by_contra hne
    obtain ⟨x, hx, hx'⟩ : ∃ x ∈ C, x ∉ H.highGraph := by
      by_contra! h
      exact hne (subset_eq_empty (interior_maximal h hC.2) hint)
    obtain ⟨p, hp0 | hp1, hxp⟩ :=
      Canon.LinearZeroFlow.exists_tendsto_atBot_of_notMem_highGraph hx'
    · rw [hp₀] at hp0
      exact hp (Finset.mem_singleton.1 hp0 ▸ hlim hC x hx hxp)
    · obtain ⟨y, hyp, hy⟩ := Canon.LinearZeroFlow.exists_branch hp1
      obtain ⟨q, hq, hyq⟩ := H.hasBranchesToExtrema.1 y p hp1 hyp hy
      rw [hp₀, Finset.mem_singleton] at hq
      by_cases hyC : y ∈ C
      · exact hp (hq ▸ hlim hC y hyC hyq)
      · exact hlim hC.compl y hyC hy (hlim hC x hx hxp)
  have : PreconnectedSpace M.carrier := preconnectedSpace_iff_clopen.2 fun s hs => by
    by_cases hp : p₀ ∈ s
    · exact Or.inr (compl_empty_iff.1 (key hs.compl fun h => h hp))
    · exact Or.inl (key hs hp)
  exact ⟨⟨p₀⟩⟩

/-- If the field of a flow of the proofs with one source and one sink is gradient-like for a
self-indexing function, they are an official Heegaard flow. -/
theorem isHeegaardFlow_of_isGradientLike (H : Canon.HeegaardFlow M)
    (hf : Published2.Morse.IsSelfIndexing (𝓡 3) f)
    (hg : Published2.Morse.IsGradientLike (𝓡 3) f H.field) :
    Published2.Morse.IsHeegaardFlow f H.field := by
  have key : ∀ k, (H.zeros k).card = 1 → ∃! p, Manifold.IsCriticalPoint (𝓡 3) f p ∧
      Manifold.morseIndexB (𝓡 3) f p = k := fun k hk => by
    obtain ⟨p, hp⟩ := Finset.card_eq_one.1 hk
    have h : ∀ q, Manifold.IsCriticalPoint (𝓡 3) f q ∧ Manifold.morseIndexB (𝓡 3) f q = k ↔
        q = p := fun q => by
      rw [← isLinearZero_iff_isCriticalPoint hg, isLinearZero_iff, ← mem_zeros_iff, hp,
        Finset.mem_singleton]
    exact ⟨p, (h p).2 rfl, fun q => (h q).1⟩
  refine ⟨hf, hg, ?_⟩
  rintro k (rfl | rfl)
  exacts [key 0 H.card_zeros_zero, key 3 H.card_zeros_three]

/-- **Every flow of the proofs with one source and one sink has an official function**: its field is
gradient-like for a self-indexing Morse function with one minimum and one maximum. -/
theorem exists_isHeegaardFlow (H : Canon.HeegaardFlow M) :
    ∃ f : M.carrier → ℝ, Published2.Morse.IsHeegaardFlow f H.field := by
  have := connectedSpace_of_heegaardFlow H
  obtain ⟨m⟩ := H.nonempty_middleSurface
  obtain ⟨f, hf, hg, -⟩ := m.exists_isSelfIndexing
  exact ⟨f, isHeegaardFlow_of_isGradientLike H (isSelfIndexing_iff.1 hf)
    (isGradientLike_iff.2 ⟨hf.1.1, hg⟩)⟩

/-- **Every official Heegaard flow is one of the proofs**: the field of an official Heegaard flow on
a closed oriented three-manifold is that of a flow of the proofs with one source and one sink. -/
theorem exists_heegaardFlow (h : Published2.Morse.IsHeegaardFlow f ξ) :
    ∃ H : Canon.HeegaardFlow M, H.field = ξ := by
  have hf := isSelfIndexing_iff.2 h.isSelfIndexing
  obtain ⟨hfs, hg⟩ := isGradientLike_iff.1 h.isGradientLike
  obtain ⟨φ, hφ⟩ := Canon.exists_isFlowOf hg.1
  have hz : ∀ {i p}, p ∈ (hg.linearZeroFlow hf.1 hφ).zeros i ↔
      Manifold.IsCriticalPoint (𝓡 3) f p ∧ Manifold.morseIndexB (𝓡 3) f p = i :=
    (hg.mem_linearZeroFlow_zeros hf.1 hφ).trans (isLinearZero_iff_isCriticalPoint h.isGradientLike)
  -- an orbit between two zeros leads to a greater index
  have hlt : ∀ {x p q : M.carrier}, Manifold.IsCriticalPoint (𝓡 3) f p →
      Manifold.IsCriticalPoint (𝓡 3) f q → ¬ Manifold.IsCriticalPoint (𝓡 3) f x →
      Tendsto (fun t => φ t x) atBot (𝓝 p) → Tendsto (fun t => φ t x) atTop (𝓝 q) →
      Manifold.morseIndexB (𝓡 3) f p < Manifold.morseIndexB (𝓡 3) f q :=
    fun {x p q} hp hq hx hxp hxq => by
      have hm := hg.strictMono_height hφ hfs hx
      have h0 := hm.monotone.le_of_tendsto ((hfs.continuous.tendsto p).comp hxp) 0
      have h1 := hm.monotone.ge_of_tendsto ((hfs.continuous.tendsto q).comp hxq) 1
      have := h0.trans_lt ((hm zero_lt_one).trans_le h1)
      rw [h.isSelfIndexing.apply_eq p hp, h.isSelfIndexing.apply_eq q hq] at this
      exact_mod_cast this
  have hcrit : ∀ {x q : M.carrier} {l : Filter ℝ} [l.NeBot], x ≠ q →
      Tendsto (fun t => φ t x) l (𝓝 q) → ¬ Manifold.IsCriticalPoint (𝓡 3) f x :=
    fun hne hq hx => hne (tendsto_nhds_unique (tendsto_const_nhds.congr fun t =>
      (hg.flow_eq_self hφ hx t).symm) hq)
  have hcard : ∀ k ∈ ({0, 3} : Set ℕ), ((hg.linearZeroFlow hf.1 hφ).zeros k).card = 1 :=
    fun k hk => by
      obtain ⟨p, hp, hu⟩ := h.existsUnique k hk
      exact Finset.card_eq_one.2 ⟨p, Finset.eq_singleton_iff_unique_mem.2
        ⟨hz.2 hp, fun q hq => hu q (hz.1 hq)⟩⟩
  refine ⟨⟨hg.linearZeroFlow hf.1 hφ, ⟨fun x q hq hne hlim => ?_, fun x q hq hne hlim => ?_⟩,
    hcard 0 (by simp), hcard 3 (by simp)⟩, rfl⟩
  · obtain ⟨p, hp, hxp⟩ := hg.exists_tendsto_atBot hφ hf.1 x
    have := hlt hp (hz.1 hq).1 (hcrit hne hlim) hxp hlim
    rw [(hz.1 hq).2, Nat.lt_one_iff] at this
    exact ⟨p, hz.2 ⟨hp, this⟩, hxp⟩
  · obtain ⟨p, hp, hxp⟩ := hg.exists_tendsto_atTop hφ hf.1 x
    have := hlt (hz.1 hq).1 hp (hcrit hne hlim) hlim hxp
    rw [(hz.1 hq).2] at this
    exact ⟨p, hz.2 ⟨hp, le_antisymm
      ((isLinearZero_iff_isCriticalPoint h.isGradientLike).2 ⟨hp, rfl⟩).1 this⟩, hxp⟩

/-- **Heegaard flows.**  On a closed oriented three-manifold the fields of the official Heegaard
flows are those of the flows of the proofs with one source and one sink, and such a flow is known
from its field.  The official notion also gives the self-indexing function, the proofs only say that
the field has one. -/
theorem existsUnique_heegaardFlow_iff : (∃! H : Canon.HeegaardFlow M, H.field = ξ) ↔
    ∃ f : M.carrier → ℝ, Published2.Morse.IsHeegaardFlow f ξ := by
  constructor
  · rintro ⟨H, rfl, -⟩
    exact exists_isHeegaardFlow H
  · rintro ⟨f, hf⟩
    obtain ⟨H, rfl⟩ := exists_heegaardFlow hf
    refine ⟨H, rfl, fun H' h => ?_⟩
    have := linearZeroFlow_ext h
    cases H
    cases H'
    subst this
    rfl

end ThreeManifold

end Published2.Links.Morse
