/-
Flat bundles over compact sets to whose neighbourhoods squares can be pushed.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.Cocycle
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Separation.Regular

/-!
# Compact sets to whose neighbourhoods squares can be pushed

Let `R` be a compact set in a simply connected space, and assume that every square in the space can
be pushed into any given neighbourhood of `R` without moving its points that are close to `R`.  Then
`R` is connected and flat bundles over `R` are trivial.

## Main definitions

* `FurtherTheory.Faithful.HasLowering`: squares can be pushed to `R`.

## Main results

* `FurtherTheory.Faithful.HasLowering.isConnected`: `R` is connected.
* `FurtherTheory.Faithful.HasLowering.isFlatAcyclic`: flat bundles over `R` are trivial.
-/

open Set Topology Filter Metric
open scoped unitInterval

noncomputable section

namespace FurtherTheory.Faithful

variable {X A : Type*} [CommGroup A]

/-- Every square can be pushed into any given neighbourhood of `R` without moving its points that
are close to `R`. -/
def HasLowering [TopologicalSpace X] (R : Set X) : Prop :=
  ∀ O, IsOpen O → R ⊆ O → ∃ O', IsOpen O' ∧ R ⊆ O' ∧ O' ⊆ O ∧
    ∀ H : C(I × I, X), ∃ H' : C(I × I, X), (∀ p, H' p ∈ O) ∧ ∀ p, H p ∈ O' → H' p = H p

section Connected

variable [TopologicalSpace X] {R : Set X}

/-- The set is not empty. -/
theorem HasLowering.nonempty [Nonempty X] (h : HasLowering R) : R.Nonempty := by
  by_contra hR
  rw [not_nonempty_iff_eq_empty] at hR
  obtain ⟨_, -, -, -, h⟩ := h ∅ isOpen_empty hR.subset
  obtain ⟨H, hH, -⟩ := h (.const _ (Classical.arbitrary X))
  exact hH (0, 0)

/-- The set has arbitrarily small path connected open neighbourhoods. -/
theorem HasLowering.exists_isPathConnected [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (h : HasLowering R) {O : Set X} (hO : IsOpen O) (hRO : R ⊆ O) :
    ∃ V, IsOpen V ∧ R ⊆ V ∧ V ⊆ O ∧ IsPathConnected V := by
  obtain ⟨x, hx⟩ := h.nonempty
  obtain ⟨O', -, hRO', -, hO'⟩ := h O hO hRO
  refine ⟨pathComponentIn O x, hO.pathComponentIn x, fun y hy => ?_, pathComponentIn_subset,
    isPathConnected_pathComponentIn (hRO hx)⟩
  obtain ⟨γ⟩ := PathConnectedSpace.joined x y
  obtain ⟨H, hH, hH'⟩ := hO' ⟨fun p => γ p.1, by fun_prop⟩
  refine ⟨⟨⟨fun s => H (s, 0), by fun_prop⟩, ?_, ?_⟩, fun s => hH _⟩
  · exact (hH' (0, 0) (by simpa using hRO' hx)).trans γ.source
  · exact (hH' (1, 0) (by simpa using hRO' hy)).trans γ.target

/-- The set is connected. -/
theorem HasLowering.isConnected [NormalSpace X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] (h : HasLowering R) (hR : IsClosed R) : IsConnected R := by
  refine ⟨h.nonempty, (isPreconnected_iff_subset_of_disjoint_closed).2 fun u v hu hv huv hd => ?_⟩
  obtain ⟨U, V, hU, hV, hRU, hRV, hUV⟩ := normal_separation (hR.inter hu) (hR.inter hv)
    (disjoint_iff_inter_eq_empty.2 (by rw [← inter_inter_distrib_left, hd]))
  have hsub : R ⊆ U ∪ V := fun x hx => (huv hx).imp (fun h => hRU ⟨hx, h⟩) fun h => hRV ⟨hx, h⟩
  obtain ⟨W, -, hRW, hW, hWc⟩ := h.exists_isPathConnected (hU.union hV) hsub
  rcases hWc.isConnected.isPreconnected.subset_or_subset hU hV hUV hW with h | h
  · exact Or.inl fun x hx => (huv hx).resolve_right fun hxv =>
      hUV.le_bot ⟨h (hRW hx), hRV ⟨hx, hxv⟩⟩
  · exact Or.inr fun x hx => (huv hx).resolve_left fun hxu =>
      hUV.le_bot ⟨hRU ⟨hx, hxu⟩, h (hRW hx)⟩

end Connected

/-! ### Flat bundles -/

/-- A flat cocycle on an open set is trivial on `R`. -/
theorem HasLowering.exists_isFlatFrame [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] {R O : Set X} (h : HasLowering R) (hO : IsOpen O) (hRO : R ⊆ O)
    {c : X → X → A} (hc : IsFlatCocycle c O) : ∃ b, IsFlatFrame c R b := by
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  obtain ⟨O', hO', hRO', hO'O, hlow⟩ := h O hO hRO
  obtain ⟨V, hV, hRV, hVO', hVc⟩ := h.exists_isPathConnected hO' hRO'
  have hVO := hVO'.trans hO'O
  have := isPathConnected_iff_pathConnectedSpace.1 hVc
  have := hV.locallyPathConnectedSpace
  have hc' : IsFlatCocycle (fun p q : O => c p q) univ :=
    hc.comp continuous_subtype_val.continuousOn fun p _ => p.2
  have cov := isCoveringMap_cocycleCore hc'
  let f : C(V, O) := ⟨inclusion hVO, continuous_inclusion hVO⟩
  obtain ⟨a₀⟩ := (inferInstance : Nonempty V)
  have ex : ∀ γ : C(I, V), γ 0 = a₀ → ∃ Γ : C(I, (cocycleCore _ hc').TotalSpace),
      Γ 0 = ⟨f a₀, (1 : A)⟩ ∧ Bundle.TotalSpace.proj ∘ Γ = f.comp γ := fun γ hγ => by
    obtain ⟨Γ, hΓ, hΓ0⟩ := cov.exists_path_lifts (f.comp γ) ⟨f a₀, (1 : A)⟩
      (by rw [ContinuousMap.comp_apply, hγ])
    exact ⟨Γ, hΓ0, hΓ⟩
  -- two paths in `V` with the same ends are homotopic in `O`
  have hom : ∀ γ γ' : C(I, V), γ 0 = a₀ → γ' 0 = a₀ → γ 1 = γ' 1 →
      (f.comp γ).HomotopicRel (f.comp γ') {0, 1} := fun γ γ' h0 h0' h1 => by
    obtain ⟨G⟩ := SimplyConnectedSpace.paths_homotopic
      (⟨⟨fun t => (γ t : X), by fun_prop⟩, by simp [h0], rfl⟩ : Path (a₀ : X) (γ 1))
      ⟨⟨fun t => (γ' t : X), by fun_prop⟩, by simp [h0'], by simp [h1]⟩
    obtain ⟨H, hH, hHG⟩ := hlow G.toContinuousMap
    have hV : ∀ z (v : V), G z = v → H z = v := fun z v h =>
      (hHG z (by simpa only [ContinuousMap.HomotopyWith.coe_toContinuousMap, h]
        using hVO' v.2)).trans h
    exact ⟨{
      toFun := fun z => ⟨H z, hH z⟩
      map_zero_left := fun s => Subtype.ext (hV _ (γ s) (G.apply_zero s))
      map_one_left := fun s => Subtype.ext (hV _ (γ' s) (G.apply_one s))
      prop' := fun t s hs => Subtype.ext (hV _ (γ s) (G.eq_fst t hs)) }⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := cov.isLocalHomeomorph.existsUnique_continuousMap_lifts f a₀
    ⟨f a₀, (1 : A)⟩ rfl ex fun γ γ' Γ Γ' h0 h0' hΓ hΓ' hp hp' h1 => by
      rw [(cov.eq_liftPath_iff' (by simp [h0])).2 ⟨hp, hΓ⟩,
        (cov.eq_liftPath_iff' (by simp [h0'])).2 ⟨hp', hΓ'⟩]
      exact cov.liftPath_apply_one_eq_of_homotopicRel (hom γ γ' h0 h0' h1) _ _ _
  refine (exists_isFlatFrame_of_subtype (V := V) (b := fun p => (F p).2)
    ((continuous_cocycleCore_iff hc' f.continuous _).1 ?_)).imp fun b hb => hb.mono hRV
  convert F.continuous using 1
  funext x
  have h : (F x).1 = f x := congrFun hF x
  exact Bundle.TotalSpace.ext h.symm HEq.rfl

/-- A flat cocycle on a compact set extends to a neighbourhood. -/
theorem IsFlatCocycle.exists_extension [PseudoMetricSpace X] {K : Set X} (hK : IsCompact K)
    {c : X → X → A} (hc : IsFlatCocycle c K) : ∃ (O : Set X) (c' : X → X → A), IsOpen O ∧ K ⊆ O ∧
      IsFlatCocycle c' O ∧ ∀ p ∈ K, ∀ q ∈ K, c' p q = c p q := by
  classical
  choose! O hO hOc using hc
  choose! r hr hrO using fun x (hx : x ∈ K) => Metric.mem_nhdsWithin_iff.1 (hO x hx)
  obtain ⟨δ, hδ, hδK⟩ := lebesgue_number_lemma_of_metric hK (c := fun x : K => ball (x : X) (r x))
    (fun _ => isOpen_ball) fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hr x hx)⟩
  let ρ : X → X := fun p => if p ∈ K then p else if h : ∃ k ∈ K, dist p k < δ / 3 then h.choose
    else p
  have hρK : ∀ p ∈ K, ρ p = p := fun p hp => if_pos hp
  have hρ : ∀ p ∈ thickening (δ / 3) K, ρ p ∈ K ∧ dist p (ρ p) < δ / 3 := fun p hp => by
    by_cases hpK : p ∈ K
    · rw [hρK p hpK, dist_self]
      exact ⟨hpK, by positivity⟩
    · have h := mem_thickening_iff.1 hp
      simp only [ρ, if_neg hpK, dif_pos h]
      exact h.choose_spec
  refine ⟨thickening (δ / 3) K, fun p q => c (ρ p) (ρ q), isOpen_thickening,
    self_subset_thickening (by positivity) K, fun x hx => ?_,
    fun p hp q hq => by simp only [hρK p hp, hρK q hq]⟩
  obtain ⟨i, hi⟩ := hδK (ρ x) (hρ x hx).1
  have hmem : ∀ p ∈ ball x (δ / 3) ∩ thickening (δ / 3) K, ρ p ∈ O i := fun p hp => by
    refine hrO i i.2 ⟨hi (mem_ball.2 ?_), (hρ p hp.2).1⟩
    have h1 := dist_triangle4 (ρ p) p x (ρ x)
    rw [dist_comm (ρ p) p] at h1
    linarith [(hρ p hp.2).2, (hρ x hx).2, mem_ball.1 hp.1]
  exact ⟨ball x (δ / 3) ∩ thickening (δ / 3) K,
    inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (by positivity))) self_mem_nhdsWithin,
    fun p hp q hq s hs => hOc i i.2 _ (hmem p hp) _ (hmem q hq) _ (hmem s hs)⟩

/-- Flat bundles over `R` are trivial. -/
theorem HasLowering.isFlatAcyclic [PseudoMetricSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] {R : Set X} (h : HasLowering R) (hR : IsCompact R) :
    IsFlatAcyclic A R := fun c hc => by
  obtain ⟨O, c', hO, hRO, hc', hcc'⟩ := hc.exists_extension hR
  obtain ⟨b, hb⟩ := h.exists_isFlatFrame hO hRO hc'
  refine ⟨b, fun x hx => ?_⟩
  obtain ⟨N, hN, hNb⟩ := hb x hx
  refine ⟨N ∩ R, inter_mem hN self_mem_nhdsWithin, fun p hp q hq => ?_⟩
  rw [← hcc' p hp.2 q hq.2, hNb p hp.1 q hq.1]

end FurtherTheory.Faithful
