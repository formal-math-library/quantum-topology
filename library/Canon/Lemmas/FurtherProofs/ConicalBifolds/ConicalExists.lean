/-
Bifolds in normal coordinates along the facets and seams of a foam.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FacetChart
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FittingData
import Canon.Lemmas.FurtherProofs.ConicalBifolds.SeamChart
import Canon.Lemmas.FurtherProofs.ConicalBifolds.SeamFrames

/-!
# Existence of bifolds in normal coordinates

Along its facets and seams a foam is the singular set of a bifold in normal coordinates.  The bifold
may be prescribed near closed sets.

## Main result

* `FoamBifolds.exists_bifoldAtlas_isConicalAt`
-/

open scoped ContDiff Topology Manifold
open Set Filter InstantonWeb Manifold FurtherProofs.FoamMaps StatementNotions.ConicalBifold

noncomputable section

namespace FoamBifolds

variable {S Z : Set SpaceTime} {E : SpaceTime → SpaceTime}
  {G : SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ} {ψ : SpaceTime → SpaceTime}
  {m : ℝ → Fin 3 → Space}

/-- The quotient map in coordinates along a seam has at each point of the seam near the origin the
germ of the quotient maps there. -/
theorem IsNormalFrame.eventually_isGermEquiv (h : IsNormalFrame S Z E G ψ m) :
    ∀ᶠ q in 𝓝 0, seamChart ψ m q ∈ Z → ∀ ψ' m', ψ' 0 = seamChart ψ m q →
      IsNormalFrame S Z E G ψ' m' → IsGermEquiv (seamChart ψ' m') 0 (seamChart ψ m) q := by
  have h1 : Tendsto (fun q : SpaceTime => q.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto' _ _ rfl
  filter_upwards [h.eventually_seamChart_mem_iff, h1.eventually h.translate]
    with q h2 h4 hq ψ' m' h0 h'
  obtain ⟨s, v⟩ := q
  obtain rfl : v = 0 := h2.2.1 hq
  have h5 : seamChart ψ m (s, 0) = ψ (s, 0) := by rw [seamChart, fold_zero]
  obtain ⟨g, hg0, hg, hgc⟩ := h'.isFoldMap_id h4 (by rw [h0, h5, zero_add])
  let τ : SpaceTime ≃ₘ^∞⟮𝓘(ℝ, SpaceTime), 𝓘(ℝ, SpaceTime)⟯ SpaceTime :=
    ⟨Equiv.addRight ((s, 0) : SpaceTime), (contDiff_id.add contDiff_const).contMDiff,
      (contDiff_id.add contDiff_const).contMDiff⟩
  refine .trans ⟨g, hg0, hg, hgc⟩ ⟨τ, zero_add _, τ.isLocalDiffeomorph 0, .of_forall fun r => ?_⟩
  change seamChart ψ m (r + (s, 0)) = ψ ((r.1, fold (m (r.1 + s)) r.2) + (s, 0))
  simp [seamChart]

/-- **Bifolds in normal coordinates exist**, and they may be prescribed near closed sets. -/
theorem exists_bifoldAtlas_isConicalAt {J : Type} [Finite J] {S' C : J → Set SpaceTime}
    (B : ∀ j, BifoldAtlas 4 𝓘(ℝ, SpaceTime) SpaceTime (S' j)) (hS : IsClosed S)
    (hC : ∀ j, IsClosed (C j)) (hd : Pairwise fun i j => Disjoint (C i) (C j))
    (hS' : ∀ j, ∀ p ∈ C j, ∀ᶠ q in 𝓝 p, q ∈ S' j ↔ q ∈ S)
    (hK : IsCompact (closure (S \ ⋃ j, C j)))
    (hB : ∀ j, ∀ p ∈ C j ∩ closure (S \ ⋃ j, C j), ∀ᶠ q in 𝓝 p, q ∈ S → (B j).IsConicalAt q)
    (hf : ∀ p ∈ closure (S \ ⋃ j, C j), IsSurfaceAt S p ∨ ∃ d : Fin 3 → Space, (∀ i, d i ≠ 0) ∧
      (∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j)) ∧ HasLocalModel S p (seamModel d)) :
    ∃ A : BifoldAtlas 4 𝓘(ℝ, SpaceTime) SpaceTime S, (∀ j, ∀ p ∈ C j, (B j).IsIsoAt A id p) ∧
      ∀ p ∈ S, (∀ j, p ∉ C j) → A.IsConicalAt p := by
  have hs (p) (hp : p ∈ closure (S \ ⋃ j, C j)) : ∀ᶠ q in 𝓝 p, q ∈ seams S →
      IsSeamAt S (seams S) q := by
    obtain h | ⟨d, hd, hd', h⟩ := hf p hp
    · exact h.eventually.mono fun q h1 h2 => (h2.2 h1).elim
    · exact (isSeamAt_of_seamModel hd hd' h).eventually
  obtain ⟨E, G, ι, U, f, hU, hUZ, hSU, hE, hψ, hBj⟩ := exists_isRadialData_isEquationSystem B hS
    (isClosed_seams hS) (fun p hp h => not_not.1 fun h' => h ⟨hp, h'⟩) hC hd hS' hK subset_closure
    hB hs
  have hR {p} (hp : p ∈ S) (hpC : ∀ j, p ∉ C j) : p ∈ closure (S \ ⋃ j, C j) :=
    subset_closure ⟨hp, fun h => (mem_iUnion.1 h).elim hpC⟩
  let Q (c : Coord 4 → SpaceTime) (x : Coord 4) : Prop :=
    (∀ j, c x ∈ C j → ∃ i, ∃ y ∈ (B j).domain i, IsGermEquiv c x ((B j).chart i) y) ∧
      ((∀ j, c x ∉ C j) → IsCoverAt S U f c x ∧ (c x ∈ seams S → ∀ ψ m, ψ 0 = c x →
        IsNormalFrame S (seams S) E G ψ m → IsGermEquiv (seamChart ψ m) 0 c x))
  let P (p : SpaceTime) (A : BifoldAtlas 4 𝓘(ℝ, SpaceTime) SpaceTime S) : Prop :=
    (∀ j, p ∈ C j → (B j).IsIsoAt A id p) ∧ (p ∈ S → (∀ j, p ∉ C j) → A.IsConicalAt p)
  suffices h : ∃ A, ∀ p, P p A by
    obtain ⟨A, hA⟩ := h
    exact ⟨A, fun j p hp => (hA p).1 j hp, fun p => (hA p).2⟩
  refine exists_bifoldAtlas_of_isGermEquiv hS (Q := Q) (fun {c c' x x'} h h' he hcS => ?_)
    fun p => ?_
  · by_cases hp : ∃ j, c x ∈ C j
    · obtain ⟨j, hj⟩ := hp
      obtain ⟨i, y, hy, e⟩ := h.1 j hj
      obtain ⟨i', y', hy', e'⟩ := h'.1 j (he ▸ hj)
      exact e.trans (.trans (BifoldAtlas.exists_isLocalDiffeomorphAt hy hy'
        (e.apply_eq.symm.trans (he.trans e'.apply_eq))) e'.symm)
    · push Not at hp
      have h1 := hR hcS hp
      obtain ⟨h2, h3⟩ := h.2 hp
      obtain ⟨h2', h3'⟩ := h'.2 (he ▸ hp)
      by_cases hz : c x ∈ seams S
      · obtain ⟨ψ, m, h0, h4⟩ := (hE _ ⟨hz, h1⟩).exists_isNormalFrame ((hs _ h1).self_of_nhds hz)
        exact (h3 hz ψ m h0 h4).symm.trans (h3' (he ▸ hz) ψ m (h0.trans he) h4)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 (hSU ⟨⟨hcS, h1⟩, hz⟩)
        exact h2.isGermEquiv hU h2' he (by simp) (by simp) hcS hi
  by_cases hp : ∃ j, p ∈ C j
  · obtain ⟨j, hj⟩ := hp
    have hj' {j'} (hj' : p ∈ C j') : j' = j := by_contra fun h => disjoint_left.1 (hd h) hj' hj
    obtain ⟨i, x, hx, rfl⟩ := (B j).exists_chart p
    refine ⟨{k ∈ (B j).axes i | x k = 0}, (B j).chart i, x,
      (B j).exists_isBifoldChart hx (hS' j _ hj), fun k hk => (Finset.mem_filter.1 hk).2, rfl, ?_,
      fun A k hk _ hc => ⟨fun j' h' => ?_, fun _ h => (h j hj).elim⟩⟩
    · have hCj : ∀ᶠ q in 𝓝 ((B j).chart i x), ∀ j', q ∈ C j' → j' = j :=
        eventually_all.2 fun j' => by
          by_cases h : (B j).chart i x ∈ C j'
          · exact .of_forall fun _ _ => hj' h
          · filter_upwards [(hC j').isOpen_compl.mem_nhds h] with q hq hq' using (hq hq').elim
      have hc := (B j).continuousAt_chart hx
      filter_upwards [((B j).isOpen_domain i).mem_nhds hx, hc.eventually hCj,
        hc.eventually (hBj j _ hj)] with y hy h1 h2 hyS
      refine ⟨fun j' hj' => ?_, fun hyC => ?_⟩
      · obtain rfl := h1 j' hj'
        exact ⟨i, y, hy, .refl _ _⟩
      · obtain ⟨h3, h4⟩ := h2 (hR hyS hyC)
        refine ⟨h4 i y hy rfl, fun hz ψ m h0 h5 => ?_⟩
        obtain ⟨i', φ, hi', hφ, he⟩ := h3 ψ m h0 hz h5
        have h6 : IsGermEquiv (seamChart ψ m) 0 ((B j).chart i') (φ 0) := ⟨φ, rfl, hφ, he⟩
        exact h6.trans (BifoldAtlas.exists_isLocalDiffeomorphAt hi' hy
          (h6.apply_eq.symm.trans (seamChart_zero.trans h0)))
    · obtain rfl := hj' h'
      exact ⟨i, k, id, x, hx, rfl, hk, (Diffeomorph.refl _ _ _).isLocalDiffeomorph x,
        .of_forall fun y => congrFun hc y⟩
  push Not at hp
  have hCp : ∀ᶠ q in 𝓝 p, ∀ j, q ∉ C j :=
    eventually_all.2 fun j => (hC j).isOpen_compl.mem_nhds (hp j)
  by_cases hpS : p ∈ S
  swap
  · let τ : Coord 4 ≃ₘ^∞⟮𝓘(ℝ, Coord 4), 𝓘(ℝ, SpaceTime)⟯ SpaceTime :=
      timeEquiv.symm.toDiffeomorph.trans ⟨Equiv.addRight p,
        (contDiff_id.add contDiff_const).contMDiff, (contDiff_id.add contDiff_const).contMDiff⟩
    have h0 : τ 0 = p := (congrArg (· + p) (map_zero timeEquiv.symm)).trans (zero_add p)
    have hD : IsOpen (τ ⁻¹' Sᶜ) := hS.isOpen_compl.preimage τ.continuous
    have hD0 : τ 0 ∈ Sᶜ := h0.symm ▸ hpS
    refine ⟨∅, τ, 0, ⟨τ ⁻¹' Sᶜ, hD0, isBifoldChart_of_injOn (FlatModel.smoothAtlas 4) ()
      hD (subset_univ _) (fun s hs x hx => ?_) τ.injective.injOn
      (fun x _ => τ.isLocalDiffeomorph x) fun x hx => iff_of_false hx id⟩, nofun, h0, ?_,
      fun A k _ _ _ => ⟨fun j hj => (hp j hj).elim, fun h => (hpS h).elim⟩⟩
    · rw [FlatModel.mem_signGroup_empty.1 hs, FlatModel.signAct_one]
      exact hx
    · filter_upwards [hD.mem_nhds hD0] with y hy hyS using (hy hyS).elim
  have hpR := hR hpS hp
  by_cases hpZ : p ∈ seams S
  · obtain ⟨ψ, m₀, rfl, hm₀⟩ := (hE p ⟨hpZ, hpR⟩).exists_isNormalFrame
      ((hs p hpR).self_of_nhds hpZ)
    obtain ⟨m, hm, h⟩ := hm₀.exists_isDirections
    have ht : Tendsto timeEquiv.symm (𝓝 (0 : Coord 4)) (𝓝 0) :=
      timeEquiv.symm.continuous.tendsto' _ _ (map_zero _)
    refine ⟨_, _, 0, h.exists_isBifoldChart hm, fun _ _ => rfl, ?_, ?_, fun A k hk ha hc =>
      ⟨fun j hj => (hp j hj).elim, fun _ _ => hm.isConicalAt h.isLocalDiffeomorphAt hk ha hc⟩⟩
    · rw [Function.comp_apply, map_zero, seamChart_zero]
    · filter_upwards [ht.eventually (h.tendsto_seamChart.eventually hCp),
        ht.eventually (hψ ψ m ⟨hpZ, hpR⟩ h), ht.eventually h.eventually_isGermEquiv,
        ht.eventually h.eventually_seamChart_mem_iff] with y h1 h2 h3 h4 hyS
      have h5 : IsGermEquiv (seamChart ψ m ∘ timeEquiv.symm) y (seamChart ψ m) (timeEquiv.symm y) :=
        ⟨timeEquiv.symm, rfl, timeEquiv.symm.toDiffeomorph.isLocalDiffeomorph y,
          .of_forall fun _ => rfl⟩
      refine ⟨fun j hj => (h1 j hj).elim, fun _ => ⟨?_, fun hz ψ' m' h0 h' =>
        (h3 hz ψ' m' h0 h').trans h5.symm⟩⟩
      by_cases hy : (timeEquiv.symm y).2 = 0
      · exact fun _ i hi => (disjoint_left.1 (hUZ i) hi (h4.2.2 hy)).elim
      · exact (h2 hy).of_isGermEquiv h5
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hSU ⟨⟨hpS, hpR⟩, hpZ⟩)
    obtain ⟨c, D, q, ψ, h0, rfl, hD, hcD, hψ, hq, hcq⟩ :=
      exists_isBifoldChart_of_isEquationSystem hU ⟨hpS, hi⟩
    have hD0 := hD.isOpen_domain.mem_nhds h0
    have hc := hD.continuousOn.continuousAt hD0
    refine ⟨_, c, 0, ⟨D, h0, hD⟩, fun _ _ => rfl, rfl, ?_, fun A k hk ha hc =>
      ⟨fun j hj => (hp j hj).elim, fun _ _ => ⟨k, id, ψ, q, hk, congrFun hc 0,
        (Diffeomorph.refl _ _ _).isLocalDiffeomorph 0, hψ, ?_, by rwa [hc]⟩⟩⟩
    · filter_upwards [hD0, hc.eventually hCp,
        hc.eventually ((isClosed_seams hS).isOpen_compl.mem_nhds hpZ)] with y h1 h2 h3 hyS
      exact ⟨fun j hj => (h2 j hj).elim, fun _ => ⟨hcD y h1, fun h => (h3 h).elim⟩⟩
    · rw [ha]
      simpa using hq

end FoamBifolds
