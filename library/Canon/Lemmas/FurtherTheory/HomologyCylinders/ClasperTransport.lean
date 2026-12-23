/-
Extending a path transport with values in a nilpotent group over surgery along a graph clasper.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.NodeCircle
import Canon.Lemmas.FurtherTheory.HomologyCylinders.NodeZones
import Canon.Lemmas.FurtherTheory.HomologyCylinders.TransportTwist
import Mathlib.Analysis.Convex.Contractible

/-!
# Transports in the complement of a graph clasper

Let a connected graph clasper with two nodes or more and without disk-leaves lie in an open part of
a space `M`, and let `t` be a path transport on `M` with values in a group of nilpotency class two.
This file changes `t` in the complement of the cores of the framed link so that it becomes trivial
on all parallels, and does not change on the paths outside the part.

## Main results

* `Clasper.IsAtlas.exists_transport`.
-/

open Set Metric Topology FundamentalGroup StatementNotions.NullType
open scoped Manifold ContDiff IsMulCommutative

noncomputable section

namespace Clasper

variable {W : Type} [TopologicalSpace W] [T2Space W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] [IsManifold (𝓡 3) ∞ W]
  {o : Manifold.Orientation (𝓡 3) W} {γ : Set W} {nl nd nn ne : ℕ}
  {leaf : Fin nl → Set W} {diskLeaf : Fin nd → Set W} {node : Fin nn → Set W}
  {edge : Fin ne → Set W} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → W}
  {M : Type} [TopologicalSpace M] {j : W → M} {H : Type*} [Group H]

omit [T2Space W] in
/-- The parallel at a place at a node is trivial in the space. -/
theorem IsAtlas.toFun_parallel_node (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (hj : IsOpenEmbedding j) (t : PathTransport M H) (q : Fin nn × Fin 3) {ℓ : C(Circle, M)}
    (hℓ : ∀ z : Circle, ℓ z = j (χ (Sum.inr (Sum.inr q.1))
      (slotRot q.2 (stdTube ((z : ℂ).arg, 1))))) : t.toFun (circleLoop ℓ) = 1 := by
  have hmem : ∀ z : Circle, slotRot q.2 (stdTube ((z : ℂ).arg, 1)) ∈ nodeDomain := fun z =>
    slotRot_stdTube_mem_chartDomain_of_norm_le_two (nl := nl) (nd := nd)
      (Sum.inr (Sum.inr q)) _ (by simp)
  let f : C(nodeDomain, M) := ⟨fun p => j (χ (Sum.inr (Sum.inr q.1)) p),
    hj.continuous.comp ((h.1 (Sum.inr (Sum.inr q.1))).continuousOn.comp_continuous
      continuous_subtype_val fun p => p.2)⟩
  let ℓ' : C(Circle, nodeDomain) := ⟨fun z => ⟨_, hmem z⟩,
    ((contDiff_slotRot _).continuous.comp
      (continuous_stdTube_arg continuous_id continuous_const)).subtype_mk _⟩
  have hz : (0 : ℝ × ℂ) ∈ nodeDomain := Or.inl ⟨by simp, by simp⟩
  have : ContractibleSpace nodeDomain := StarConvex.contractibleSpace (x := (0 : ℝ × ℂ))
    (starConvex_zero_iff.2 fun p hp a h0 h1 => smul_mem_nodeDomain hp h0 h1) ⟨0, hz⟩
  have e : t.toFun (circleLoop ℓ) = (t.comap f).toFun (circleLoop ℓ') :=
    t.toFun_congr _ _ fun s => hℓ _
  rw [e, (t.comap f).map_homotopic (SimplyConnectedSpace.paths_homotopic _ (Path.refl _)),
    PathTransport.map_refl]

omit [T2Space W] in
/-- A path transport has a potential on the box at a place at a node. -/
theorem IsAtlas.exists_isPotentialOn_box (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (hj : IsOpenEmbedding j) (t : PathTransport M H) (v : Fin nn) (k : Fin 3) :
    ∃ u : M → H, t.IsPotentialOn (range (boxChart j χ v k)) u := by
  have h1 : (1 : ℂ) ∈ ball (1 : ℂ) (41 / 20) := mem_ball_self (by norm_num)
  have hconv : windingBox = Ioo (-1 : ℝ) 1 ×ˢ ball (1 : ℂ) (41 / 20) := by
    ext p
    simp [windingBox, abs_lt, dist_eq_norm]
  have : ContractibleSpace windingBox := by
    rw [hconv]
    exact ((convex_Ioo _ _).prod (convex_ball _ _)).contractibleSpace ⟨(0, 1), by simp, h1⟩
  have : ContractibleSpace (range (boxChart j χ v k)) :=
    (h.isOpenEmbedding_boxChart hj v k).isEmbedding.toHomeomorph.symm.contractibleSpace
  exact t.exists_isPotentialOn _

/-- The sign of the winding of the parallel at one end of an edge around the core at the other. -/
def bandSign (b : Bool) : ℤ := if b then 1 else -1

theorem bandSign_mul_self (b : Bool) : bandSign b * bandSign b = 1 := by
  cases b <;> rfl

/-- Each end of an edge has another end. -/
theorem exists_other_end (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) : ∃ y, x ≠ y ∧ (ends x).1 = (ends y).1 :=
  ⟨ends.symm ((ends x).1, !(ends x).2), (ne_and_edge_eq_iff ends _ _).2 (by simp)⟩

variable [T2Space M]

omit [T2Space W] in
/-- **Making the parallels central.**  In the complement of the cores of a connected graph clasper
without disk-leaves, a path transport of the space with values in a group of nilpotency class two
can be changed along the discs at the slots with leaves, except one slot `e v` at each node `v`, so
that its values on the parallels are central. -/
theorem IsAtlas.exists_transport_center
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) (hj : IsOpenEmbedding j)
    (hcon : (incidenceGraph ends).Connected) (hd : nd = 0) (hn : 0 < nn)
    (hH : commutator H ≤ Subgroup.center H) (t : PathTransport M H) {E : Set M}
    (hE : ∀ y ∈ E, ∀ (q : Fin nn × Fin 3) (s : ℝ),
      y ≠ j (χ (Sum.inr (Sum.inr q.1)) (slotRot q.2 (stdTube (s, 0)))))
    (par : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 → C(Circle, E))
    (hpar : ∀ x z, (par x z : M) =
      j (χ (endConstituent x) (slotRot (endSlot x) (stdTube ((z : ℂ).arg, 1)))))
    (e : Fin nn → Fin 3) (he : ∀ v l, (ends (Sum.inl l)).1 = (ends (Sum.inr (Sum.inr (v, e v)))).1 →
      (t.comap ⟨Subtype.val, continuous_subtype_val⟩).toFun (circleLoop (par (Sum.inl l))) = 1)
    {V : Fin nn × Fin 3 → Set M} (hV : ∀ q, IsOpen (V q))
    (hV' : ∀ q, range (boxChart j χ q.1 q.2) ⊆ V q) {u : Fin nn × Fin 3 → M → H}
    (hu : ∀ q, t.IsPotentialOn (V q) (u q)) :
    ∃ ρ : PathTransport E H,
      (∀ {a b : E} (p : Path a b), (∀ s, (p s : M) ∉ range j) →
        ρ.toFun p = (t.comap ⟨Subtype.val, continuous_subtype_val⟩).toFun p) ∧
      (∀ x, ρ.toFun (circleLoop (par x)) ∈ Subgroup.center H) ∧
      (∀ q, IsLeafSlot ends q → q.2 ≠ e q.1 →
        ρ.toFun (circleLoop (par (Sum.inr (Sum.inr q)))) = 1) ∧
      ∀ q l, (ends (Sum.inl l)).1 = (ends (Sum.inr (Sum.inr q))).1 → q.2 ≠ e q.1 →
        ∀ Φ : C(E, Circle), (∀ y, Φ y = shiftedCircle j χ q.1 q.2 (discSign e q) y) →
        ∀ {a b : E} (p : Path a b), (∀ s, (p s : M) ∈ V q) →
        (∀ q', IsLeafSlot ends q' → q'.2 ≠ e q'.1 → q' ≠ q →
          ∀ s, (p s : M) ∉ nodeZone j χ q'.1 q'.2 (discSign e q')) →
        ρ.toFun p = (u q a)⁻¹ * ((t.comap ⟨Subtype.val, continuous_subtype_val⟩).toFun
          (circleLoop (par (Sum.inl l))) ^ (-bandSign (twist (ends (Sum.inl l)).1))) ^
            ((PathTransport.winding Φ).toFun p).toAdd * u q b := by
  classical
  subst hd
  let val : C(E, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let τ : PathTransport E H := t.comap val
  let ι := {q : Fin nn × Fin 3 // IsLeafSlot ends q ∧ q.2 ≠ e q.1}
  choose l hl using fun i : ι => i.2.1
  -- the winding functions for disjoint discs
  let Φ : ι → C(E, Circle) := fun i =>
    ⟨fun y => shiftedCircle j χ i.1.1 i.1.2 (discSign e i.1) y,
      h.continuous_shiftedCircle hj continuous_const (fun _ => abs_discSign_le e i.1)
        continuous_subtype_val fun y s => hE y y.2 i.1 s⟩
  have hΦ : ∀ i x, Circle.degree ((Φ i).comp (par x)) =
      if x ≠ Sum.inr (Sum.inr i.1) ∧ (ends x).1 = (ends (Sum.inr (Sum.inr i.1))).1
      then bandSign (twist (ends x).1) else 0 := fun i x =>
    h.degree_shiftedCircle hj i.1.1 i.1.2 (abs_discSign_le e i.1) x fun z => by
      rw [← hpar]
      rfl
  obtain ⟨ρ, hρ, hρu, hρ'⟩ := PathTransport.exists_twists
    (K := fun i : ι => val ⁻¹' nodeZone j χ i.1.1 i.1.2 (discSign e i.1))
    (W := fun i : ι => val ⁻¹' V i.1)
    (fun i => IsClosed.preimage val.continuous (((isCompact_preimage_windingBox
      (isCompact_discZone (abs_discSign_le e i.1)) ((discZone_subset_discHull
        (abs_discSign_le e i.1)).trans discHull_subset_windingBox)).image
          (h.isOpenEmbedding_boxChart hj _ _).continuous).isClosed))
    (fun i i' hne => (h.disjoint_nodeZone hj i'.2.1 i.2.2 i'.2.2 fun h =>
      hne (Subtype.ext h)).preimage val)
    (fun i => (hV i.1).preimage val.continuous)
    (fun i => preimage_mono ((image_subset_range _ _).trans (hV' i.1))) τ
    (u := fun i => u i.1 ∘ val) (fun i a b p hp => hu i.1 (p.map val.continuous) hp)
    Φ (fun i y hy => h.shiftedCircle_eq_one hj hy)
    fun i => τ.toFun (circleLoop (par (Sum.inl (l i)))) ^
      (-bandSign (twist (ends (Sum.inl (l i))).1))
  have hzero : ∀ q, τ.toFun (circleLoop (par (Sum.inr (Sum.inr q)))) = 1 := fun q =>
    (t.toFun_congr _ (circleLoop (val.comp (par (Sum.inr (Sum.inr q))))) fun _ => rfl).trans
      (h.toFun_parallel_node hj t q fun z => hpar _ z)
  have huniq : ∀ {x y y' : Fin nl ⊕ Fin 0 ⊕ Fin nn × Fin 3}, x ≠ y → (ends x).1 = (ends y).1 →
      x ≠ y' → (ends x).1 = (ends y').1 → y' = y := fun hxy hy hxy' hy' =>
    (eq_or_eq_of_ends_fst_eq hxy hy.symm hy'.symm).resolve_left hxy'.symm
  refine ⟨ρ, fun p hp => hρ p ?_, fun x => hH ((QuotientGroup.eq_one_iff _).1 ?_),
    fun q hq hk => ?_, ?_⟩
  · rintro i s ⟨d, -, hs⟩
    exact hp s ⟨_, hs⟩
  · -- the parallels become trivial in the abelianization
    change Abelianization.of (ρ.toFun (circleLoop (par x))) = 1
    rw [hρ', windingTransport_circleLoop]
    simp only [hΦ]
    rcases x with l' | d | q
    · obtain ⟨y, hne, hy⟩ := exists_other_end ends (Sum.inl l')
      obtain ⟨v, k, rfl⟩ := exists_node_of_connected_incidenceGraph hcon rfl hn l' hy.symm hne.symm
      by_cases hk : k = e v
      · subst hk
        rw [show τ.toFun (circleLoop (par (Sum.inl l'))) = 1 from he v l' hy, map_one, one_mul]
        refine Finset.prod_eq_one fun i _ => ?_
        rw [if_neg, zpow_zero]
        rintro ⟨hne', hy'⟩
        exact i.2.2 (by rw [show i.1 = (v, e v) by simpa using huniq hne hy hne' hy'])
      let i₀ : ι := ⟨(v, k), ⟨l', hy⟩, hk⟩
      have hl₀ : l i₀ = l' := Sum.inl_injective (huniq hne.symm hy.symm (by simp) (hl i₀).symm)
      rw [Finset.prod_eq_single i₀, if_pos ⟨hne, hy⟩, hl₀, map_zpow, ← zpow_mul, neg_mul,
        bandSign_mul_self, zpow_neg_one, mul_inv_cancel]
      · intro i _ hi
        rw [if_neg, zpow_zero]
        rintro ⟨hne', hy'⟩
        exact hi (Subtype.ext (by simpa using huniq hne hy hne' hy'))
      · simp
    · exact d.elim0
    · rw [hzero, map_one, one_mul]
      refine Finset.prod_eq_one fun i _ => ?_
      rw [if_neg, zpow_zero]
      rintro ⟨hne, hx⟩
      exact hne (by rw [i.2.1.eq_of_edge_eq hx.symm])
  · exact (hρ _ fun i s hs => h.parallel_notMem_nodeZone hj (.inr hq) i.2.2 hk
      ((Circle.exp (2 * Real.pi * s) : Circle) : ℂ).arg (by
        have h1 := hpar (Sum.inr (Sum.inr q)) (Circle.exp (2 * Real.pi * s))
        exact h1 ▸ hs)).trans (hzero q)
  · intro q l' hl' hk Φ' hΦ' a b p hp hp'
    let i₀ : ι := ⟨q, ⟨l', hl'⟩, hk⟩
    have hl₀ : l i₀ = l' := Sum.inl_injective
      (huniq (x := Sum.inr (Sum.inr q)) (by simp) hl'.symm (by simp) (hl i₀).symm)
    have h1 := hρu i₀ p hp fun i hi s hs =>
      hp' i.1 i.2.1 i.2.2 (fun e => hi (Subtype.ext e)) s hs
    rw [hl₀, show Φ i₀ = Φ' from ContinuousMap.ext fun y => (hΦ' y).symm] at h1
    exact h1

/-- **Making central parallels trivial.**  If a path transport in the complement of the cores is
central on the parallels and trivial on those at the slots with leaves, then it can be changed
inside the clasper so that it is trivial on all parallels. -/
theorem IsAtlas.exists_transport_of_center
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) (hj : IsOpenEmbedding j)
    (hcon : (incidenceGraph ends).Connected) (hd : nd = 0) (hn : 0 < nn) {E : Set M}
    (hE : ∀ y ∈ E, ∀ (q : Fin nn × Fin 3) (s : ℝ),
      y ≠ j (χ (Sum.inr (Sum.inr q.1)) (slotRot q.2 (stdTube (s, 0)))))
    (par : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 → C(Circle, E))
    (hpar : ∀ x z, (par x z : M) =
      j (χ (endConstituent x) (slotRot (endSlot x) (stdTube ((z : ℂ).arg, 1)))))
    (ρ : PathTransport E H) (hcenter : ∀ x, ρ.toFun (circleLoop (par x)) ∈ Subgroup.center H)
    (hleaf : ∀ q, IsLeafSlot ends q → ρ.toFun (circleLoop (par (Sum.inr (Sum.inr q)))) = 1) :
    ∃ ρ' : PathTransport E H,
      (∀ {a b : E} (p : Path a b), (∀ s, (p s : M) ∉ range j) → ρ'.toFun p = ρ.toFun p) ∧
      ∀ x, ρ'.toFun (circleLoop (par x)) = 1 := by
  classical
  subst hd
  have huniq : ∀ {x y y' : Fin nl ⊕ Fin 0 ⊕ Fin nn × Fin 3}, x ≠ y → (ends x).1 = (ends y).1 →
      x ≠ y' → (ends x).1 = (ends y').1 → y' = y := fun hxy hy hxy' hy' =>
    (eq_or_eq_of_ends_fst_eq hxy hy.symm hy'.symm).resolve_left hxy'.symm
  choose Ψ hΨc hΨ1 hΨ using fun q : Fin nn × Fin 3 =>
    FiniteTypeFoundations.exists_nodeCircle hj h q.1 q.2
  let Ψ' : Fin nn × Fin 3 → C(E, Circle) := fun q =>
    ⟨fun y => Ψ q y, (hΨc q).comp_continuous continuous_subtype_val fun y => by
      rintro ⟨_, ⟨s, rfl⟩, hs⟩
      exact hE y y.2 q s hs.symm⟩
  have hΨ' : ∀ q x, Circle.degree ((Ψ' q).comp (par x)) =
      if x ≠ Sum.inr (Sum.inr q) ∧ (ends x).1 = (ends (Sum.inr (Sum.inr q))).1
      then bandSign (twist (ends x).1) else 0 := fun q x =>
    (hΨ q x _).2 fun z => by
      rw [← hpar]
      rfl
  choose y hy using fun q : Fin nn × Fin 3 => exists_other_end ends (Sum.inr (Sum.inr q))
  obtain ⟨ρ', hρc⟩ := PathTransport.exists_central ρ Ψ' fun q =>
    (⟨ρ.toFun (circleLoop (par (y q))), hcenter _⟩ : Subgroup.center H) ^
      (-bandSign (twist (ends (y q)).1))
  refine ⟨ρ', fun p hp => ?_, fun x => ?_⟩
  · rw [hρc, windingTransport_eq_one _ _ p, Subgroup.coe_one, mul_one]
    rintro q s
    refine hΨ1 q _ ?_
    rintro ⟨d, -, hs⟩
    exact hp s ⟨_, hs⟩
  · rw [hρc, windingTransport_circleLoop]
    simp only [hΨ']
    obtain ⟨x', hne, hx'⟩ := exists_other_end ends x
    rcases x' with l' | d | q₀
    · obtain ⟨v, k, rfl⟩ := exists_node_of_connected_incidenceGraph hcon rfl hn l' hx' hne
      rw [hleaf _ ⟨l', hx'.symm⟩, one_mul, Finset.prod_eq_one, Subgroup.coe_one]
      intro q _
      rw [if_neg, zpow_zero]
      rintro ⟨hne', hq⟩
      exact absurd (huniq hne hx' hne' hq) (by simp)
    · exact d.elim0
    · have hy₀ : y q₀ = x := huniq hne.symm hx'.symm (hy q₀).1 (hy q₀).2
      rw [Finset.prod_eq_single q₀, if_pos ⟨hne, hx'⟩, hy₀, ← zpow_mul, neg_mul, bandSign_mul_self,
        zpow_neg_one, Subgroup.coe_inv, mul_inv_cancel]
      · intro q _ hq
        rw [if_neg, zpow_zero]
        rintro ⟨hne', hq'⟩
        exact hq (by simpa using huniq hne hx' hne' hq')
      · simp

/-- **Making the parallels trivial.**  In the complement of the cores of a connected graph clasper
with two nodes or more and without disk-leaves, a path transport of the space with values in a
group of nilpotency class two can be changed inside the clasper so that it is trivial on the
parallels. -/
theorem IsAtlas.exists_transport (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (hj : IsOpenEmbedding j) (hcon : (incidenceGraph ends).Connected) (hd : nd = 0) (hn : 2 ≤ nn)
    (hH : commutator H ≤ Subgroup.center H) (t : PathTransport M H) {E : Set M}
    (hE : ∀ y ∈ E, ∀ (q : Fin nn × Fin 3) (s : ℝ),
      y ≠ j (χ (Sum.inr (Sum.inr q.1)) (slotRot q.2 (stdTube (s, 0)))))
    (par : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 → C(Circle, E))
    (hpar : ∀ x z, (par x z : M) =
      j (χ (endConstituent x) (slotRot (endSlot x) (stdTube ((z : ℂ).arg, 1))))) :
    ∃ ρ : PathTransport E H,
      (∀ {a b : E} (p : Path a b), (∀ s, (p s : M) ∉ range j) →
        ρ.toFun p = t.toFun (p.map continuous_subtype_val)) ∧
      ∀ x, ρ.toFun (circleLoop (par x)) = 1 := by
  choose e he using exists_not_isLeafSlot hcon hn
  choose u hu using fun q : Fin nn × Fin 3 => h.exists_isPotentialOn_box hj t q.1 q.2
  obtain ⟨ρ, h1, h2, h3, -⟩ := h.exists_transport_center hj hcon hd (by omega) hH t hE par hpar e
    (fun v l hl => absurd ⟨l, hl⟩ (he v))
    (fun q => (h.isOpenEmbedding_boxChart hj _ _).isOpen_range) (fun q => subset_rfl) hu
  obtain ⟨ρ', h4, h5⟩ := h.exists_transport_of_center hj hcon hd (by omega) hE par hpar ρ h2
    fun q hq => h3 q hq fun h0 => he q.1 (h0 ▸ hq)
  exact ⟨ρ', fun p hp => (h4 p hp).trans (h1 p hp), h5⟩

end Clasper

end
