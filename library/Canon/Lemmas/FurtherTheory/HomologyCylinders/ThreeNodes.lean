/-
Extending a path transport with values in a group of class three over surgery along a graph clasper.
-/
import Canon.Lemmas.FurtherTheory.HomologyCylinders.ClasperTransport
import Canon.Lemmas.FurtherTheory.HomologyCylinders.TransportRatio

/-!
# Transports in the complement of a graph clasper with three nodes

Let a connected graph clasper with three nodes or more and without disk-leaves lie in an open part
of a space `M`, and let `t` be a path transport on `M` with values in a group of nilpotency class
three.  This file changes `t` in the complement of the cores of the framed link so that it becomes
trivial on all parallels, and does not change on the paths outside the part.

First `t` is twisted along the discs at the slots with leaves so that the parallels of the leaves
become central.  Then only the parallels at the slots between two leaves may be not trivial.  They
are products of commutators, and a twist along the disc at the other end of the edge removes them.

## Main definitions and results

* `Clasper.IsLeafTwist`, `Clasper.IsAtlas.exists_isLeafTwist_center`: the first twist.
* `Clasper.IsAtlas.exists_gauge_leafTwist`, `Clasper.IsAtlas.leafTwist_parallel`: the discs may be
  moved, so that most parallels do not meet them.
* `Clasper.IsAtlas.exists_twist_leafTwist`: the second twist.
* `Clasper.IsAtlas.exists_transport_three`.
-/

open Set Metric Topology FundamentalGroup StatementNotions.NullType
open scoped Manifold ContDiff IsMulCommutative commutatorElement

noncomputable section

namespace Clasper

variable {W : Type} [TopologicalSpace W] [T2Space W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] [IsManifold (𝓡 3) ∞ W]
  {o : Manifold.Orientation (𝓡 3) W} {γ : Set W} {nl nd nn ne : ℕ}
  {leaf : Fin nl → Set W} {diskLeaf : Fin nd → Set W} {node : Fin nn → Set W}
  {edge : Fin ne → Set W} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → W}
  {M : Type} [TopologicalSpace M] {j : W → M} {H : Type*} [Group H]

/-- In a connected clasper with three nodes or more, a node with two leaves is not joined to a node
with two leaves. -/
theorem exists_not_isLeafSlot_of_edge_eq (hc : (incidenceGraph ends).Connected) (hn : 3 ≤ nn)
    {q q' : Fin nn × Fin 3} (hne : q ≠ q')
    (hedge : (ends (Sum.inr (Sum.inr q))).1 = (ends (Sum.inr (Sum.inr q'))).1)
    (hq' : ∀ k, k ≠ q'.2 → IsLeafSlot ends (q'.1, k)) :
    ∃ k, k ≠ q.2 ∧ ¬ IsLeafSlot ends (q.1, k) := by
  by_contra! hcon
  let S : Set (Fin nl ⊕ Fin nd ⊕ Fin nn) := {c | c = Sum.inr (Sum.inr q.1) ∨
    c = Sum.inr (Sum.inr q'.1) ∨ ∃ l v k, c = Sum.inl l ∧ (v = q.1 ∨ v = q'.1) ∧
      (ends (Sum.inl l)).1 = (ends (Sum.inr (Sum.inr (v, k)))).1}
  have hS : ∀ v, v = q.1 ∨ v = q'.1 → Sum.inr (Sum.inr v) ∈ S := fun v hv =>
    hv.elim (fun h => Or.inl (by rw [h])) fun h => Or.inr (Or.inl (by rw [h]))
  -- the other end of an edge at one of the two nodes
  have hend : ∀ v k, v = q.1 ∨ v = q'.1 → ∀ y : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3,
      (ends y).1 = (ends (Sum.inr (Sum.inr (v, k)))).1 → endConstituent y ∈ S := by
    intro v k hv y hy
    by_cases hl : IsLeafSlot ends (v, k)
    · obtain ⟨l, hl⟩ := hl
      rcases eq_or_eq_of_ends_fst_eq (a := Sum.inr (Sum.inr (v, k))) (b := Sum.inl l) (by simp) hl
        hy with rfl | rfl
      · exact hS v hv
      · exact Or.inr (Or.inr ⟨l, v, k, rfl, hv, hl⟩)
    have hvk : (v, k) = q ∨ (v, k) = q' := by
      rcases hv with rfl | rfl
      · exact Or.inl (Prod.ext rfl (by_contra fun h => hl (hcon k h)))
      · exact Or.inr (Prod.ext rfl (by_contra fun h => hl (hq' k h)))
    have hy' : (ends y).1 = (ends (Sum.inr (Sum.inr q))).1 :=
      hvk.elim (fun h => h ▸ hy) fun h => (h ▸ hy).trans hedge.symm
    rcases eq_or_eq_of_ends_fst_eq (a := Sum.inr (Sum.inr q)) (b := Sum.inr (Sum.inr q'))
      (by simpa using hne) hedge.symm hy' with rfl | rfl
    · exact hS _ (.inl rfl)
    · exact hS _ (.inr rfl)
  have key : ∀ c, (incidenceGraph ends).Reachable (Sum.inr (Sum.inr q.1)) c → c ∈ S := by
    intro c hr
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => exact hS _ (.inl rfl)
    | tail _ hadj ih =>
      obtain ⟨-, x, y, rfl, rfl, hxy⟩ := hadj
      rcases ih with hx | hx | ⟨l, v, k, hx, hv, hl⟩
      · obtain ⟨k, rfl⟩ : ∃ k, x = Sum.inr (Sum.inr (q.1, k)) :=
          ⟨endSlot x, eq_of_endConstituent_eq_of_endSlot_eq hx rfl⟩
        exact hend _ _ (.inl rfl) y hxy.symm
      · obtain ⟨k, rfl⟩ : ∃ k, x = Sum.inr (Sum.inr (q'.1, k)) :=
          ⟨endSlot x, eq_of_endConstituent_eq_of_endSlot_eq hx rfl⟩
        exact hend _ _ (.inr rfl) y hxy.symm
      · rw [endConstituent_eq_inl_iff] at hx
        subst hx
        exact hend v k hv y (hxy.symm.trans hl)
  obtain ⟨v, hv⟩ : ∃ v, v ∉ ({q.1, q'.1} : Finset (Fin nn)) := by
    by_contra! h
    have h1 := Finset.card_le_card (Finset.subset_iff.2 fun v (_ : v ∈ Finset.univ) => h v)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    exact absurd (h1.trans Finset.card_le_two) (by omega)
  rcases key _ (hc.preconnected _ (Sum.inr (Sum.inr v))) with h | h | ⟨l, -, -, h, -⟩
  · exact hv (by simp [show v = q.1 by simpa using h])
  · exact hv (by simp [show v = q'.1 by simpa using h])
  · exact absurd h (by simp)

/-- The path transport `ρ` on a part `E` of the space `M` is the twist of `t` along the discs at the
slots with leaves, moved in the directions that `e` gives, with the elements `a`.  On the boxes at
the slots `t` has the potentials `u`. -/
structure IsLeafTwist (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool) (j : W → M)
    (χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → W) (t : PathTransport M H)
    (u : Fin nn × Fin 3 → M → H) (e : Fin nn → Fin 3) (a : {q // IsLeafSlot ends q} → H) {E : Set M}
    (ρ : PathTransport E H) : Prop where
  /-- Off the discs nothing changes. -/
  off : ∀ {x y : E} (p : Path x y), (∀ q, IsLeafSlot ends q → ∀ s,
    (p s : M) ∉ nodeZone j χ q.1 q.2 (discSign e q)) →
      ρ.toFun p = t.toFun (p.map continuous_subtype_val)
  /-- In the box at a slot the element is taken up at the disc. -/
  box : ∀ (i : {q // IsLeafSlot ends q}) (Φ : C(E, Circle)),
    (∀ y, Φ y = shiftedCircle j χ i.1.1 i.1.2 (discSign e i) y) → ∀ {x y : E} (p : Path x y),
      (∀ s, (p s : M) ∈ range (boxChart j χ i.1.1 i.1.2)) →
      (∀ q, IsLeafSlot ends q → q ≠ i → ∀ s, (p s : M) ∉ nodeZone j χ q.1 q.2 (discSign e q)) →
        ρ.toFun p = (u i x)⁻¹ * a i ^ ((PathTransport.winding Φ).toFun p).toAdd * u i y

variable [T2Space M] {t : PathTransport M H} {u : Fin nn × Fin 3 → M → H} {E : Set M}
  {e : Fin nn → Fin 3}

omit [T2Space W] in
/-- The winding function of a disc at a slot is continuous off the cores. -/
theorem IsAtlas.exists_slotCircle (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (hj : IsOpenEmbedding j)
    (hE : ∀ y ∈ E, ∀ (q : Fin nn × Fin 3) (s : ℝ),
      y ≠ j (χ (Sum.inr (Sum.inr q.1)) (slotRot q.2 (stdTube (s, 0)))))
    (q : Fin nn × Fin 3) {s : ℝ} (hs : |s| ≤ 1) :
    ∃ Φ : C(E, Circle), ∀ y, Φ y = shiftedCircle j χ q.1 q.2 s y :=
  ⟨⟨fun y => shiftedCircle j χ q.1 q.2 s y, h.continuous_shiftedCircle hj continuous_const
    (fun _ => hs) continuous_subtype_val fun y s => hE y y.2 q s⟩, fun _ => rfl⟩

omit [T2Space W] in
/-- The neighbourhood of a disc at a slot is closed. -/
theorem IsAtlas.isClosed_nodeZone (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (hj : IsOpenEmbedding j) (q : Fin nn × Fin 3) :
    IsClosed (nodeZone j χ q.1 q.2 (discSign e q)) :=
  ((isCompact_preimage_windingBox (isCompact_discZone (abs_discSign_le e q))
    ((discZone_subset_discHull (abs_discSign_le e q)).trans discHull_subset_windingBox)).image
      (h.isOpenEmbedding_boxChart hj _ _).continuous).isClosed

omit [T2Space W] in
/-- **The twist along the discs at the slots with leaves exists.** -/
theorem IsAtlas.exists_isLeafTwist (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (hj : IsOpenEmbedding j)
    (hE : ∀ y ∈ E, ∀ (q : Fin nn × Fin 3) (s : ℝ),
      y ≠ j (χ (Sum.inr (Sum.inr q.1)) (slotRot q.2 (stdTube (s, 0)))))
    (hu : ∀ q, t.IsPotentialOn (range (boxChart j χ q.1 q.2)) (u q))
    (he : ∀ q, IsLeafSlot ends q → q.2 ≠ e q.1) (a : {q // IsLeafSlot ends q} → H) :
    ∃ ρ : PathTransport E H, IsLeafTwist ends j χ t u e a ρ := by
  let val : C(E, M) := ⟨Subtype.val, continuous_subtype_val⟩
  choose Φ hΦ using fun i : {q // IsLeafSlot ends q} =>
    h.exists_slotCircle hj hE i.1 (abs_discSign_le e i.1)
  classical
  obtain ⟨ρ, h1, h2, -⟩ := PathTransport.exists_twists
    (K := fun i : {q // IsLeafSlot ends q} => val ⁻¹' nodeZone j χ i.1.1 i.1.2 (discSign e i.1))
    (W := fun i => val ⁻¹' range (boxChart j χ i.1.1 i.1.2))
    (fun i => (h.isClosed_nodeZone hj i.1).preimage val.continuous)
    (fun i i' hne => (h.disjoint_nodeZone hj i'.2 (he _ i.2) (he _ i'.2)
      fun h => hne (Subtype.ext h)).preimage val)
    (fun i => (h.isOpenEmbedding_boxChart hj _ _).isOpen_range.preimage val.continuous)
    (fun i => preimage_mono (image_subset_range _ _)) (t.comap val) (u := fun i => u i.1 ∘ val)
    (fun i x y p hp => hu i.1 (p.map val.continuous) hp) Φ
    (fun i y hy => (hΦ i y).trans (h.shiftedCircle_eq_one hj hy)) a
  refine ⟨ρ, fun p hp => h1 p fun i => hp i.1 i.2, fun i Φ' hΦ' x y p hp hp' => ?_⟩
  rw [show Φ' = Φ i from ContinuousMap.ext fun y => (hΦ' y).trans (hΦ i y).symm]
  exact h2 i p hp fun i' hne => hp' i'.1 i'.2 fun h => hne (Subtype.ext h)

omit [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W]
  [IsManifold (𝓡 3) ∞ W] [T2Space M] in
/-- The path transport of the space is the twist with trivial elements. -/
theorem isLeafTwist_one (hu : ∀ q, t.IsPotentialOn (range (boxChart j χ q.1 q.2)) (u q)) :
    IsLeafTwist ends j χ t u e (fun _ => 1)
      (t.comap (⟨Subtype.val, continuous_subtype_val⟩ : C(E, M))) where
  off _ _ := rfl
  box i _ _ _ _ p hp _ := by
    rw [one_zpow, mul_one]
    exact hu i.1 (p.map continuous_subtype_val) hp

variable {a b : {q // IsLeafSlot ends q} → H} {ρ σ : PathTransport E H}

omit [T2Space W] in
/-- **Two twists on the parallels**, under a homomorphism which makes the ratios of the elements
central: the values on the parallels at the nodes agree, those on the parallel of a leaf differ by
the ratio at its slot. -/
theorem IsAtlas.map_leafTwist (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (hj : IsOpenEmbedding j)
    (hE : ∀ y ∈ E, ∀ (q : Fin nn × Fin 3) (s : ℝ),
      y ≠ j (χ (Sum.inr (Sum.inr q.1)) (slotRot q.2 (stdTube (s, 0)))))
    (par : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 → C(Circle, E))
    (hpar : ∀ x z, (par x z : M) =
      j (χ (endConstituent x) (slotRot (endSlot x) (stdTube ((z : ℂ).arg, 1)))))
    (he : ∀ q, IsLeafSlot ends q → q.2 ≠ e q.1) (hρ : IsLeafTwist ends j χ t u e a ρ)
    (hσ : IsLeafTwist ends j χ t u e b σ) {G' : Type*} [Group G'] (f : H →* G')
    (z : {q // IsLeafSlot ends q} → Subgroup.center G') (hz : ∀ i, f (b i) = f (a i) * z i) :
    (∀ q, f (σ.toFun (circleLoop (par (Sum.inr (Sum.inr q))))) =
      f (ρ.toFun (circleLoop (par (Sum.inr (Sum.inr q)))))) ∧
    ∀ l i, (ends (Sum.inl l)).1 = (ends (Sum.inr (Sum.inr i.1))).1 →
      f (σ.toFun (circleLoop (par (Sum.inl l)))) = f (ρ.toFun (circleLoop (par (Sum.inl l)))) *
        (z i : G') ^ bandSign (twist (ends (Sum.inl l)).1) := by
  classical
  let val : C(E, M) := ⟨Subtype.val, continuous_subtype_val⟩
  choose Φ hΦ using fun i : {q // IsLeafSlot ends q} =>
    h.exists_slotCircle hj hE i.1 (abs_discSign_le e i.1)
  have hdeg : ∀ i x, Circle.degree ((Φ i).comp (par x)) =
      if x ≠ Sum.inr (Sum.inr i.1) ∧ (ends x).1 = (ends (Sum.inr (Sum.inr i.1))).1
      then bandSign (twist (ends x).1) else 0 := fun i x =>
    h.degree_shiftedCircle hj i.1.1 i.1.2 (abs_discSign_le e i.1) x fun z => by
      rw [← hpar]
      exact hΦ i (par x z)
  have key : ∀ x, f (σ.toFun (circleLoop (par x))) = f (ρ.toFun (circleLoop (par x))) *
      (∏ i, z i ^ Circle.degree ((Φ i).comp (par x)) : Subgroup.center G') := fun x => by
    rw [← windingTransport_circleLoop]
    refine PathTransport.map_eq_mul_windingTransport f
      (K := fun i : {q // IsLeafSlot ends q} => val ⁻¹' nodeZone j χ i.1.1 i.1.2 (discSign e i.1))
      (W := fun i => val ⁻¹' range (boxChart j χ i.1.1 i.1.2))
      (fun i => (h.isClosed_nodeZone hj i.1).preimage val.continuous)
      (fun i i' hne => (h.disjoint_nodeZone hj i'.2 (he _ i.2) (he _ i'.2)
        fun h => hne (Subtype.ext h)).preimage val)
      (fun i => (h.isOpenEmbedding_boxChart hj _ _).isOpen_range.preimage val.continuous)
      (fun i => preimage_mono (image_subset_range _ _)) Φ
      (fun i y hy => (hΦ i y).trans (h.shiftedCircle_eq_one hj hy)) z
      (fun p hp => ?_) (fun i x y p hp hp' => ?_) _
    · rw [hσ.off p fun q hq => hp ⟨q, hq⟩, hρ.off p fun q hq => hp ⟨q, hq⟩]
    · have hp'' : ∀ q, IsLeafSlot ends q → q ≠ i → ∀ s,
          (p s : M) ∉ nodeZone j χ q.1 q.2 (discSign e q) := fun q hq hne =>
        hp' ⟨q, hq⟩ fun h => hne (congrArg Subtype.val h)
      rw [hσ.box i (Φ i) (hΦ i) p hp hp'', hρ.box i (Φ i) (hΦ i) p hp hp'']
      have hc : Commute (f (a i)) (z i) := Subgroup.mem_center_iff.1 (z i).2 (f (a i))
      simp only [map_mul, map_inv, map_zpow, hz]
      rw [hc.mul_zpow, mul_assoc, mul_assoc, mul_assoc, mul_assoc,
        ← Subgroup.mem_center_iff.1 (zpow_mem (z i).2 _)]
  refine ⟨fun q => ?_, fun l i hl => ?_⟩
  · rw [key, Finset.prod_eq_one, Subgroup.coe_one, mul_one]
    intro i _
    rw [hdeg, if_neg, zpow_zero]
    rintro ⟨hne, hx⟩
    exact hne (by rw [i.2.eq_of_edge_eq hx.symm])
  · rw [key, Finset.prod_eq_single i, hdeg, if_pos ⟨by simp, hl⟩, Subgroup.coe_zpow]
    · intro i' _ hi'
      rw [hdeg, if_neg, zpow_zero]
      rintro ⟨-, hx⟩
      exact hi' (Subtype.ext (i'.2.eq_of_edge_eq (hx.symm.trans hl)))
    · simp

omit [T2Space W] in
/-- **The twist that makes the parallels of the leaves central**, if the commutators are central
modulo the centre.  Its values on the parallels at the nodes are products of commutators. -/
theorem IsAtlas.exists_isLeafTwist_center (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (hj : IsOpenEmbedding j) (hcon : (incidenceGraph ends).Connected) (hd : nd = 0) (hn : 0 < nn)
    (hH : ∀ c ∈ commutator H,
      QuotientGroup.mk' (Subgroup.center H) c ∈ Subgroup.center (H ⧸ Subgroup.center H))
    (hE : ∀ y ∈ E, ∀ (q : Fin nn × Fin 3) (s : ℝ),
      y ≠ j (χ (Sum.inr (Sum.inr q.1)) (slotRot q.2 (stdTube (s, 0)))))
    (par : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 → C(Circle, E))
    (hpar : ∀ x z, (par x z : M) =
      j (χ (endConstituent x) (slotRot (endSlot x) (stdTube ((z : ℂ).arg, 1)))))
    (hu : ∀ q, t.IsPotentialOn (range (boxChart j χ q.1 q.2)) (u q))
    (he : ∀ q, IsLeafSlot ends q → q.2 ≠ e q.1) :
    ∃ (a : {q // IsLeafSlot ends q} → H) (ρ : PathTransport E H), IsLeafTwist ends j χ t u e a ρ ∧
      (∀ q, ρ.toFun (circleLoop (par (Sum.inr (Sum.inr q)))) ∈ commutator H) ∧
      ∀ l, ρ.toFun (circleLoop (par (Sum.inl l))) ∈ Subgroup.center H := by
  subst hd
  let τ : PathTransport E H := t.comap ⟨Subtype.val, continuous_subtype_val⟩
  choose l hl using fun i : {q // IsLeafSlot ends q} => i.2
  let s : {q // IsLeafSlot ends q} → ℤ := fun i => bandSign (twist (ends (Sum.inl (l i))).1)
  have hleaf : ∀ l', ∃ i, l i = l' := fun l' => by
    obtain ⟨y, hne, hy⟩ := exists_other_end ends (Sum.inl l')
    obtain ⟨v, k, rfl⟩ := exists_node_of_connected_incidenceGraph hcon rfl hn l' hy.symm hne.symm
    refine ⟨⟨(v, k), l', hy⟩, ?_⟩
    rcases eq_or_eq_of_ends_fst_eq (a := Sum.inl l') (b := Sum.inr (Sum.inr (v, k))) hne hy.symm
      ((hl ⟨(v, k), l', hy⟩).trans hy.symm) with e | e
    · exact Sum.inl_injective e
    · exact absurd e (by simp)
  have hcomm : ∀ c : H, Abelianization.of c ∈ Subgroup.center (Abelianization H) := fun c =>
    Subgroup.mem_center_iff.2 fun _ => mul_comm _ _
  have hker : ∀ c : H, Abelianization.of c = 1 → c ∈ commutator H := fun c hc =>
    (QuotientGroup.eq_one_iff c).1 hc
  have hone := isLeafTwist_one (ends := ends) (E := E) (e := e) hu
  -- the values on the parallels at the nodes are products of commutators for every twist
  have hnode : ∀ {a : {q // IsLeafSlot ends q} → H} {ρ : PathTransport E H},
      IsLeafTwist ends j χ t u e a ρ →
        ∀ q, ρ.toFun (circleLoop (par (Sum.inr (Sum.inr q)))) ∈ commutator H := fun {a ρ} hρ q =>
    hker _ (((h.map_leafTwist hj hE par hpar he hone hρ Abelianization.of
      (fun i => ⟨Abelianization.of (a i), hcomm _⟩) fun i => by simp).1 q).trans (by
        rw [show τ.toFun (circleLoop (par (Sum.inr (Sum.inr q)))) = 1 from
          (t.toFun_congr _ (circleLoop ((⟨Subtype.val, continuous_subtype_val⟩ : C(E, M)).comp
            (par (Sum.inr (Sum.inr q))))) fun _ => rfl).trans
              (h.toFun_parallel_node hj t q fun z => hpar _ z), map_one]))
  -- the first choice of the elements
  obtain ⟨ρ₁, hρ₁⟩ := h.exists_isLeafTwist hj hE hu he fun i =>
    τ.toFun (circleLoop (par (Sum.inl (l i)))) ^ (-s i)
  have h1 : ∀ i, ρ₁.toFun (circleLoop (par (Sum.inl (l i)))) ∈ commutator H := fun i =>
    hker _ (((h.map_leafTwist hj hE par hpar he hone hρ₁ Abelianization.of
      (fun i => ⟨Abelianization.of (τ.toFun (circleLoop (par (Sum.inl (l i)))) ^ (-s i)), hcomm _⟩)
      fun i => by simp).2 (l i) i (hl i)).trans (by
        show Abelianization.of (τ.toFun _) * Abelianization.of (τ.toFun _ ^ (-s i)) ^ s i = 1
        rw [map_zpow, ← zpow_mul, neg_mul, bandSign_mul_self, zpow_neg_one, mul_inv_cancel]))
  -- the second choice
  obtain ⟨ρ₂, hρ₂⟩ := h.exists_isLeafTwist hj hE hu he fun i =>
    τ.toFun (circleLoop (par (Sum.inl (l i)))) ^ (-s i) *
      ρ₁.toFun (circleLoop (par (Sum.inl (l i)))) ^ (-s i)
  refine ⟨_, ρ₂, hρ₂, hnode hρ₂, fun l' => ?_⟩
  obtain ⟨i, rfl⟩ := hleaf l'
  refine (QuotientGroup.eq_one_iff _).1 (((h.map_leafTwist hj hE par hpar he hρ₁ hρ₂
    (QuotientGroup.mk' (Subgroup.center H)) (fun i => ⟨QuotientGroup.mk' (Subgroup.center H)
      (ρ₁.toFun (circleLoop (par (Sum.inl (l i)))) ^ (-s i)), hH _ (zpow_mem (h1 i) _)⟩)
    fun i => map_mul _ _ _).2 (l i) i (hl i)).trans ?_)
  show QuotientGroup.mk' _ (ρ₁.toFun _) * QuotientGroup.mk' _ (ρ₁.toFun _ ^ (-s i)) ^ s i = 1
  rw [map_zpow, ← zpow_mul, neg_mul, bandSign_mul_self, zpow_neg_one, mul_inv_cancel]

omit [T2Space W] in
/-- The winding function of a disc at a slot is moved by a homotopy when the disc is moved. -/
theorem IsAtlas.exists_slotHomotopy (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (hj : IsOpenEmbedding j)
    (hE : ∀ y ∈ E, ∀ (q : Fin nn × Fin 3) (s : ℝ),
      y ≠ j (χ (Sum.inr (Sum.inr q.1)) (slotRot q.2 (stdTube (s, 0)))))
    (q : Fin nn × Fin 3) {s s' : ℝ} (hs : |s| ≤ 1) (hs' : |s'| ≤ 1) {Φ Φ' : C(E, Circle)}
    (hΦ : ∀ y, Φ y = shiftedCircle j χ q.1 q.2 s y)
    (hΦ' : ∀ y, Φ' y = shiftedCircle j χ q.1 q.2 s' y) :
    ∃ F : Φ.Homotopy Φ', ∀ r, ∀ y : E,
      (y : M) ∉ boxChart j χ q.1 q.2 '' {p | (p : ℝ × ℂ) ∈ discHull} → F (r, y) = 1 := by
  have h1 : ∀ r : unitInterval, |(1 - (r : ℝ)) * s + r * s'| ≤ 1 := fun r =>
    abs_le.2 ((convex_Icc (-1 : ℝ) 1) (abs_le.1 hs) (abs_le.1 hs') (sub_nonneg.2 r.2.2)
      r.2.1 (sub_add_cancel _ _))
  have hc : Continuous fun y : unitInterval × E =>
      shiftedCircle j χ q.1 q.2 ((1 - (y.1 : ℝ)) * s + y.1 * s') (y.2 : M) :=
    h.continuous_shiftedCircle (α := fun y : unitInterval × E => (1 - (y.1 : ℝ)) * s + y.1 * s')
      (c := fun y : unitInterval × E => (y.2 : M)) hj (by fun_prop) (fun y => h1 y.1)
      (continuous_subtype_val.comp continuous_snd) fun y t => hE (y.2 : M) y.2.2 q t
  refine ⟨⟨⟨_, hc⟩, fun y => by simp [hΦ], fun y => by simp [hΦ']⟩, fun r y hy => ?_⟩
  exact h.shiftedCircle_eq_one hj fun hy' => hy <| image_mono (f := boxChart j χ q.1 q.2)
    (fun p hp => discZone_subset_discHull (h1 r) hp) hy'


omit [T2Space W] in
/-- **Moving the discs at a node.**  The twist along the discs at the slots with leaves is, up to a
gauge transformation, also the twist along discs which are moved in other directions: so it is
the path transport of the space off these. -/
theorem IsAtlas.exists_gauge_leafTwist (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (hj : IsOpenEmbedding j)
    (hE : ∀ y ∈ E, ∀ (q : Fin nn × Fin 3) (s : ℝ),
      y ≠ j (χ (Sum.inr (Sum.inr q.1)) (slotRot q.2 (stdTube (s, 0)))))
    (hu : ∀ q, t.IsPotentialOn (range (boxChart j χ q.1 q.2)) (u q))
    (hρ : IsLeafTwist ends j χ t u e a ρ) (he : ∀ v, ¬ IsLeafSlot ends (v, e v)) {v : Fin nn}
    {k : Fin 3} (hk : ¬ IsLeafSlot ends (v, k)) :
    ∃ g : E → H, ∀ {x y : E} (p : Path x y), (∀ q, IsLeafSlot ends q → ∀ s,
      (p s : M) ∉ nodeZone j χ q.1 q.2 (discSign (Function.update e v k) q)) →
        (ρ.gauge g).toFun p = t.toFun (p.map continuous_subtype_val) := by
  classical
  let val : C(E, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hsign : ∀ q, IsLeafSlot ends q → (q.1 = v → k = e v) →
      discSign (Function.update e v k) q = discSign e q := fun q hq hqv => by
    by_cases h0 : q.1 = v
    · rw [hqv h0, Function.update_eq_self]
    · rw [discSign, discSign, Function.update_of_ne h0]
  by_cases hk₀ : k ≠ e v ∧ ∃ k₀, IsLeafSlot ends (v, k₀)
  swap
  · refine ⟨fun _ => 1, fun p hp => ?_⟩
    have h1 := hρ.off p fun q hq s => by
      rw [← hsign q hq fun h0 => by_contra fun h1 => hk₀ ⟨h1, q.2, h0 ▸ hq⟩]
      exact hp q hq s
    show (1 : H)⁻¹ * ρ.toFun p * 1 = _
    rw [h1, inv_one, one_mul, mul_one]
  obtain ⟨hke, k₀, hl⟩ := hk₀
  have hk₀e : k₀ ≠ e v := fun h0 => he v (h0 ▸ hl)
  have hk₀k : k₀ ≠ k := fun h0 => hk (h0 ▸ hl)
  have honly : ∀ q, IsLeafSlot ends q → q.1 = v → q = (v, k₀) := by
    rintro ⟨w, k'⟩ hq rfl
    have h1 : k' ≠ e w := fun h0 => he w (h0 ▸ hq)
    have h2 : k' ≠ k := fun h0 => hk (h0 ▸ hq)
    have h3 : k₀ ≠ e w := hk₀e
    have h4 : k ≠ e w := hke
    rw [show k' = k₀ by omega]
  have hs := abs_discSign_le e (v, k₀)
  have hs' := abs_discSign_le (Function.update e v k) (v, k₀)
  obtain ⟨Φ, hΦ⟩ := h.exists_slotCircle hj hE (v, k₀) hs
  obtain ⟨Φ', hΦ'⟩ := h.exists_slotCircle hj hE (v, k₀) hs'
  obtain ⟨F, hF⟩ := h.exists_slotHomotopy hj hE (v, k₀) hs' hs hΦ' hΦ
  obtain ⟨g, hg⟩ := PathTransport.exists_gauge_of_homotopy
    (D := val ⁻¹' (boxChart j χ v k₀ '' {p | (p : ℝ × ℂ) ∈ discHull}))
    (B := val ⁻¹' range (boxChart j χ v k₀))
    (K := {y | ∃ q, IsLeafSlot ends q ∧ q ≠ (v, k₀) ∧
      (y : M) ∈ nodeZone j χ q.1 q.2 (discSign e q)})
    (((isCompact_preimage_windingBox isCompact_discHull discHull_subset_windingBox).image
      (h.isOpenEmbedding_boxChart hj v k₀).continuous).isClosed.preimage val.continuous)
    ((h.isOpenEmbedding_boxChart hj v k₀).isOpen_range.preimage val.continuous)
    (preimage_mono (image_subset_range _ _))
    (τ := t.comap val) (ρ := ρ) (u := u (v, k₀) ∘ val)
    (fun {x y} p hp => hu (v, k₀) (p.map val.continuous) hp) F (fun s y hy => hF s y hy)
    (a := a ⟨(v, k₀), hl⟩)
    (fun p hp hp' => hρ.off p fun q hq s hs => by
      by_cases h0 : q = (v, k₀)
      · subst h0
        exact hp s (image_mono (f := boxChart j χ v k₀)
          (fun p hp => discZone_subset_discHull (abs_discSign_le e _) hp) hs)
      · exact hp' s ⟨q, hq, h0, hs⟩)
    fun p hp hp' => hρ.box ⟨(v, k₀), hl⟩ Φ hΦ p hp fun q hq hne s hs => hp' s ⟨q, hq, hne, hs⟩
  refine ⟨g, fun p hp => (hg p ?_ fun s => ?_).trans (t.toFun_congr _ _ fun _ => rfl)⟩
  · rintro s ⟨q, hq, hne, hs⟩
    refine hp q hq s ?_
    rwa [hsign q hq fun h0 => absurd (honly q hq h0) hne]
  · exact (hΦ' _).trans (h.shiftedCircle_eq_one hj (hp _ hl s))

omit [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W]
  [IsManifold (𝓡 3) ∞ W] [TopologicalSpace M] [T2Space M] [Group H] in
/-- A slot without leaf may be changed at one node. -/
theorem IsLeafSlot.ne_update (he : ∀ v, ¬ IsLeafSlot ends (v, e v)) {v : Fin nn} {k : Fin 3}
    (hk : ¬ IsLeafSlot ends (v, k)) {q : Fin nn × Fin 3} (hq : IsLeafSlot ends q) :
    q.2 ≠ Function.update e v k q.1 := fun h0 => by
  by_cases h1 : q.1 = v
  · rw [h1, Function.update_self] at h0
    exact hk (by rwa [← h1, ← h0])
  · rw [Function.update_of_ne h1] at h0
    exact he q.1 (by rwa [← h0])

section

variable (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) (hj : IsOpenEmbedding j)
    (hE : ∀ y ∈ E, ∀ (q : Fin nn × Fin 3) (s : ℝ),
      y ≠ j (χ (Sum.inr (Sum.inr q.1)) (slotRot q.2 (stdTube (s, 0)))))
    (par : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 → C(Circle, E))
    (hpar : ∀ x z, (par x z : M) =
      j (χ (endConstituent x) (slotRot (endSlot x) (stdTube ((z : ℂ).arg, 1)))))
    (hu : ∀ q, t.IsPotentialOn (range (boxChart j χ q.1 q.2)) (u q))
    (hρ : IsLeafTwist ends j χ t u e a ρ) (he : ∀ v, ¬ IsLeafSlot ends (v, e v))

include h hj hE hpar hu hρ he

omit [T2Space W] in
/-- The twist along the discs at the slots with leaves is trivial on the parallel at a slot of a
node, if another slot of the node has no leaf. -/
theorem IsAtlas.leafTwist_parallel {q : Fin nn × Fin 3} {k : Fin 3} (hkq : q.2 ≠ k)
    (hk : ¬ IsLeafSlot ends (q.1, k)) :
    ρ.toFun (circleLoop (par (Sum.inr (Sum.inr q)))) = 1 := by
  obtain ⟨g, hg⟩ := h.exists_gauge_leafTwist hj hE hu hρ he hk
  have h1 := hg (circleLoop (par (Sum.inr (Sum.inr q)))) fun q' hq' s hs =>
    h.parallel_notMem_nodeZone hj (.inl hq') (hq'.ne_update he hk) (by rwa [Function.update_self])
      ((Circle.exp (2 * Real.pi * s) : Circle) : ℂ).arg (by
        have h2 := hpar (Sum.inr (Sum.inr q)) (Circle.exp (2 * Real.pi * s))
        exact h2 ▸ hs)
  exact conj_eq_one_iff.1 ((congrArg (_ * ·) (inv_inv _)).trans (h1.trans ((t.toFun_congr _
    (circleLoop ((⟨Subtype.val, continuous_subtype_val⟩ : C(E, M)).comp
      (par (Sum.inr (Sum.inr q))))) fun _ => rfl).trans
        (h.toFun_parallel_node hj t q fun z => hpar _ z))))

omit [T2Space W] in
/-- **A further twist at a slot without leaf**, if another slot of the node has no leaf either. -/
theorem IsAtlas.exists_twist_leafTwist {q : Fin nn × Fin 3} {k : Fin 3} (hkq : q.2 ≠ k)
    (hk : ¬ IsLeafSlot ends (q.1, k)) (hq : ¬ IsLeafSlot ends q) (c : H) :
    ∃ (σ : PathTransport E H) (Φ : C(E, Circle)),
      (∀ {x y : E} (p : Path x y), (∀ s, (p s : M) ∉
        nodeZone j χ q.1 q.2 (discSign (Function.update e q.1 k) q)) → σ.toFun p = ρ.toFun p) ∧
      (∀ x, Circle.degree (Φ.comp (par x)) =
        if x ≠ Sum.inr (Sum.inr q) ∧ (ends x).1 = (ends (Sum.inr (Sum.inr q))).1
        then bandSign (twist (ends x).1) else 0) ∧
      ∀ {G' : Type*} [Group G'] (f : H →* G'), f c ∈ Subgroup.center G' → ∀ {x y : E}
        (p : Path x y), f (σ.toFun p) =
          f (ρ.toFun p) * f c ^ ((PathTransport.winding Φ).toFun p).toAdd := by
  obtain ⟨g, hg⟩ := h.exists_gauge_leafTwist hj hE hu hρ he hk
  let val : C(E, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hs := abs_discSign_le (Function.update e q.1 k) q
  obtain ⟨Φ, hΦ⟩ := h.exists_slotCircle hj hE q hs
  let C : Set M := ⋃ q' ∈ {q' | IsLeafSlot ends q'},
    nodeZone j χ q'.1 q'.2 (discSign (Function.update e q.1 k) q')
  have hC : IsClosed C := (Set.toFinite _).isClosed_biUnion fun q' _ => h.isClosed_nodeZone hj q'
  have hCq : ∀ y ∈ nodeZone j χ q.1 q.2 (discSign (Function.update e q.1 k) q), y ∉ C := by
    intro y hy hyC
    obtain ⟨q', hq', hyq'⟩ := mem_iUnion₂.1 hyC
    exact disjoint_left.1 (h.disjoint_nodeZone hj hq' (by rwa [Function.update_self])
      (IsLeafSlot.ne_update he hk hq') fun h0 : q = q' => hq (h0 ▸ hq')) hy hyq'
  have hpot : ρ.IsPotentialOn (val ⁻¹' (range (boxChart j χ q.1 q.2) \ C))
      fun y => u q y * (g y)⁻¹ := fun {x y} p hp => by
    have h1 : (g x)⁻¹ * ρ.toFun p * g y = (u q x)⁻¹ * u q y :=
      (hg p fun q' hq' s hs => (hp s).2 (mem_iUnion₂.2 ⟨q', hq', hs⟩)).trans
        (hu q (p.map val.continuous) fun s => (hp s).1)
    rw [mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc (u q x)⁻¹, ← h1]
    group
  obtain ⟨σ, h1, h2⟩ := PathTransport.exists_twist_map
    (K := val ⁻¹' nodeZone j χ q.1 q.2 (discSign (Function.update e q.1 k) q))
    (W := val ⁻¹' (range (boxChart j χ q.1 q.2) \ C))
    ((h.isClosed_nodeZone hj q).preimage val.continuous)
    (((h.isOpenEmbedding_boxChart hj _ _).isOpen_range.sdiff hC).preimage val.continuous)
    (preimage_mono fun y hy => ⟨image_subset_range _ _ hy, hCq y hy⟩) ρ
    hpot Φ (fun y hy => (hΦ y).trans (h.shiftedCircle_eq_one hj hy)) c
  refine ⟨σ, Φ, h1, fun x => h.degree_shiftedCircle hj q.1 q.2 hs x fun z => ?_, h2⟩
  rw [← hpar]
  exact hΦ (par x z)

end

omit [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W]
  [IsManifold (𝓡 3) ∞ W] [TopologicalSpace M] [T2Space M] in
/-- In a group of class three the products of commutators are central modulo the centre. -/
theorem mk_mem_center_of_lowerCentralSeries (hH : (⊤ : Subgroup H).lowerCentralSeries 3 = ⊥) :
    ∀ c ∈ commutator H,
      QuotientGroup.mk' (Subgroup.center H) c ∈ Subgroup.center (H ⧸ Subgroup.center H) := by
  intro c hc
  refine Subgroup.mem_center_iff.2 fun y => ?_
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ y
  rw [← map_mul, ← map_mul]
  refine (QuotientGroup.eq (s := Subgroup.center H)).2 ?_
  have h1 : ⁅commutator H, (⊤ : Subgroup H)⁆ ≤ Subgroup.center H := by
    rw [← Subgroup.centralizer_univ, ← Subgroup.coe_top]
    exact Subgroup.commutator_eq_bot_iff_le_centralizer.1 hH
  have h2 := h1 (Subgroup.commutator_mem_commutator (inv_mem hc) (Subgroup.mem_top y⁻¹))
  rwa [show (y * c)⁻¹ * (c * y) = ⁅c⁻¹, y⁻¹⁆ by simp [commutatorElement_def, mul_assoc]]

omit [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W]
  [IsManifold (𝓡 3) ∞ W] [TopologicalSpace M] [T2Space M] in
/-- In a group of class three the products of commutators commute. -/
theorem mul_comm_of_lowerCentralSeries (hH : (⊤ : Subgroup H).lowerCentralSeries 3 = ⊥) :
    ∀ a ∈ commutator H, ∀ b ∈ commutator H, a * b = b * a := by
  have h1 : ⁅⁅commutator H, (⊤ : Subgroup H)⁆, (⊤ : Subgroup H)⁆ = ⊥ := hH
  have h2 := Subgroup.commutator_commutator_eq_bot_of_rotate (H₁ := (⊤ : Subgroup H)) (H₂ := ⊤)
    (H₃ := commutator H) (by rwa [Subgroup.commutator_comm ⊤ (commutator H)]) h1
  intro a ha b hb
  exact (Subgroup.mem_centralizer_iff.1 (Subgroup.commutator_eq_bot_iff_le_centralizer.1 h2 ha) b
    hb).symm

/-- **Making the parallels trivial, for groups of class three.**  In the complement of the cores of
a connected graph clasper with three nodes or more and without disk-leaves, a path transport of the
space with values in a group of nilpotency class three can be changed inside the clasper so that it
is trivial on the parallels. -/
theorem IsAtlas.exists_transport_three (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (hj : IsOpenEmbedding j) (hcon : (incidenceGraph ends).Connected) (hd : nd = 0) (hn : 3 ≤ nn)
    (hH : (⊤ : Subgroup H).lowerCentralSeries 3 = ⊥) (t : PathTransport M H) {E : Set M}
    (hE : ∀ y ∈ E, ∀ (q : Fin nn × Fin 3) (s : ℝ),
      y ≠ j (χ (Sum.inr (Sum.inr q.1)) (slotRot q.2 (stdTube (s, 0)))))
    (par : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 → C(Circle, E))
    (hpar : ∀ x z, (par x z : M) =
      j (χ (endConstituent x) (slotRot (endSlot x) (stdTube ((z : ℂ).arg, 1))))) :
    ∃ ρ : PathTransport E H,
      (∀ {a b : E} (p : Path a b), (∀ s, (p s : M) ∉ range j) →
        ρ.toFun p = t.toFun (p.map continuous_subtype_val)) ∧
      ∀ x, ρ.toFun (circleLoop (par x)) = 1 := by
  classical
  choose e he using exists_not_isLeafSlot hcon (by omega)
  choose u hu using fun q : Fin nn × Fin 3 => h.exists_isPotentialOn_box hj t q.1 q.2
  have hH' := mk_mem_center_of_lowerCentralSeries hH
  obtain ⟨a, ρ, hρ, hnode, hleaf⟩ := h.exists_isLeafTwist_center hj hcon hd (by omega) hH' hE par
    hpar hu (e := e) fun q hq h0 => he q.1 (h0 ▸ hq)
  subst hd
  -- the slots which are joined to a node with two leaves
  let ι := {q : Fin nn × Fin 3 // ∃ q', q ≠ q' ∧
    (ends (Sum.inr (Sum.inr q))).1 = (ends (Sum.inr (Sum.inr q'))).1 ∧
      ∀ k, k ≠ q'.2 → IsLeafSlot ends (q'.1, k)}
  choose q' hne hedge hq' using fun i : ι => i.2
  choose k hkq hk using fun i : ι =>
    exists_not_isLeafSlot_of_edge_eq hcon hn (hne i) (hedge i) (hq' i)
  have hι : ∀ i : ι, ¬ IsLeafSlot ends i.1 := fun i hi => hne i (hi.eq_of_edge_eq (hedge i))
  let c : ι → H := fun i => ρ.toFun (circleLoop (par (Sum.inr (Sum.inr (q' i))))) ^
    (-bandSign (twist (ends (Sum.inr (Sum.inr (q' i)))).1))
  have hc : ∀ i, c i ∈ commutator H := fun i => zpow_mem (hnode _) _
  choose σ Φ hσ1 hΦ hσ using fun i : ι => h.exists_twist_leafTwist hj hE par hpar hu hρ he
    (hkq i).symm (hk i) (hι i) (c i)
  have hdeg : ∀ i x, Circle.degree ((Φ i).comp (par x)) ≠ 0 → x = Sum.inr (Sum.inr (q' i)) := by
    intro i x hx
    rw [hΦ] at hx
    have h1 := (ite_ne_right_iff.1 hx).1
    rcases eq_or_eq_of_ends_fst_eq (a := Sum.inr (Sum.inr i.1)) (b := Sum.inr (Sum.inr (q' i)))
      (by simpa using hne i) (hedge i).symm h1.2 with h2 | h2
    · exact absurd h2 h1.1
    · exact h2
  have hA : ∀ i {x y : E} (p : Path x y), (ρ.toFun p)⁻¹ * (σ i).toFun p ∈ commutator H := by
    intro i x y p
    have h1 : Abelianization.of (c i) = 1 := (QuotientGroup.eq_one_iff _).2 (hc i)
    have h2 := hσ i Abelianization.of (by rw [h1]; exact one_mem _) p
    rw [h1, one_zpow, mul_one] at h2
    exact QuotientGroup.eq.1 h2.symm
  obtain ⟨ρ', hρ'⟩ := PathTransport.exists_prod_ratio (mul_comm_of_lowerCentralSeries hH) ρ σ hA
  have hoff : ∀ {x y : E} (p : Path x y), (∀ i, (σ i).toFun p = ρ.toFun p) →
      ρ'.toFun p = ρ.toFun p := fun p hp => by
    simpa using hρ' (MonoidHom.id H) (fun _ => 1) p fun i => by simpa using hp i
  let f := QuotientGroup.mk' (Subgroup.center H)
  have key : ∀ x, f (ρ'.toFun (circleLoop (par x))) = f (ρ.toFun (circleLoop (par x))) *
      (∏ i, (⟨f (c i), hH' _ (hc i)⟩ : Subgroup.center (H ⧸ Subgroup.center H)) ^
        Circle.degree ((Φ i).comp (par x)) : Subgroup.center (H ⧸ Subgroup.center H)) := fun x =>
    hρ' f _ _ fun i => by
      rw [hσ i f (hH' _ (hc i)), PathTransport.winding_circleLoop]
      rfl
  have hzero : ∀ q k, q.2 ≠ k → ¬ IsLeafSlot ends (q.1, k) →
      ρ.toFun (circleLoop (par (Sum.inr (Sum.inr q)))) = 1 := fun q k hqk hk =>
    h.leafTwist_parallel hj hE par hpar hu hρ he hqk hk
  have hcenter : ∀ x, ρ'.toFun (circleLoop (par x)) ∈ Subgroup.center H := fun x => by
    refine (QuotientGroup.eq_one_iff _).1 ((key x).trans ?_)
    rcases x with l | d | q
    · rw [show f (ρ.toFun (circleLoop (par (Sum.inl l)))) = 1 from
        (QuotientGroup.eq_one_iff _).2 (hleaf l), one_mul, Finset.prod_eq_one, Subgroup.coe_one]
      intro i _
      rw [by_contra fun h0 => absurd (hdeg i _ h0) (by simp), zpow_zero]
    · exact d.elim0
    by_cases hq : ∃ i, q' i = q
    · obtain ⟨i, rfl⟩ := hq
      rw [Finset.prod_eq_single i, hΦ, if_pos ⟨by simpa using (hne i).symm, (hedge i).symm⟩,
        Subgroup.coe_zpow]
      · show f (ρ.toFun _) * f (ρ.toFun _ ^ (-_)) ^ _ = 1
        rw [map_zpow, ← zpow_mul, neg_mul, bandSign_mul_self, zpow_neg_one, mul_inv_cancel]
      · intro i' _ hi'
        have h0 : Circle.degree ((Φ i').comp (par (Sum.inr (Sum.inr (q' i))))) = 0 := by
          by_contra h0
          have h1 : q' i = q' i' := by simpa using hdeg i' _ h0
          rcases eq_or_eq_of_ends_fst_eq (a := Sum.inr (Sum.inr (q' i)))
            (b := Sum.inr (Sum.inr i.1)) (x := Sum.inr (Sum.inr i'.1))
            (by simpa using (hne i).symm) (hedge i) (by rw [hedge i', h1]) with h2 | h2
          · exact hne i' ((by simpa using h2 : i'.1 = q' i).trans h1)
          · exact hi' (Subtype.ext (by simpa using h2))
        rw [h0, zpow_zero]
      · simp
    obtain ⟨k, hqk, hk⟩ : ∃ k, q.2 ≠ k ∧ ¬ IsLeafSlot ends (q.1, k) := by
      by_contra! hall
      obtain ⟨y, hy, hy'⟩ := exists_other_end ends (Sum.inr (Sum.inr q))
      rcases y with l | d | q₀
      · exact he q.1 (hall _ fun h0 => he q.1 (h0 ▸ ⟨l, hy'.symm⟩))
      · exact d.elim0
      · have hi : ∃ q', q₀ ≠ q' ∧
            (ends (Sum.inr (Sum.inr q₀))).1 = (ends (Sum.inr (Sum.inr q'))).1 ∧
              ∀ k, k ≠ q'.2 → IsLeafSlot ends (q'.1, k) :=
          ⟨q, by simpa using hy.symm, hy'.symm, fun k hk => hall k hk.symm⟩
        refine hq ⟨⟨q₀, hi⟩, ?_⟩
        rcases eq_or_eq_of_ends_fst_eq (a := Sum.inr (Sum.inr q₀)) (b := Sum.inr (Sum.inr q))
          (x := Sum.inr (Sum.inr (q' ⟨q₀, hi⟩))) hy.symm hy' (hedge ⟨q₀, hi⟩).symm with h2 | h2
        · exact absurd (by simpa using h2.symm) (hne ⟨q₀, hi⟩)
        · simpa using h2
    rw [hzero q k hqk hk, map_one, one_mul, Finset.prod_eq_one, Subgroup.coe_one]
    intro i _
    have h0 : Circle.degree ((Φ i).comp (par (Sum.inr (Sum.inr q)))) = 0 := by
      by_contra h0
      exact hq ⟨i, by simpa using (hdeg i _ h0).symm⟩
    rw [h0, zpow_zero]
  have hleaf' : ∀ q, IsLeafSlot ends q → ρ'.toFun (circleLoop (par (Sum.inr (Sum.inr q)))) = 1 :=
    fun q hq => by
      refine (hoff _ fun i => hσ1 i _ fun s hs => ?_).trans
        (hzero q (e q.1) (fun h0 => he q.1 (h0 ▸ hq)) (he q.1))
      exact h.parallel_notMem_nodeZone hj (.inr hq)
        (by rw [Function.update_self]; exact (hkq i).symm) (hq.ne_update he (hk i))
        ((Circle.exp (2 * Real.pi * s) : Circle) : ℂ).arg (by
          have h1 := hpar (Sum.inr (Sum.inr q)) (Circle.exp (2 * Real.pi * s))
          exact h1 ▸ hs)
  obtain ⟨ρ'', h1, h2⟩ := h.exists_transport_of_center hj hcon rfl (by omega) hE par hpar ρ'
    hcenter hleaf'
  refine ⟨ρ'', fun p hp => (h1 p hp).trans ((hoff p fun i => hσ1 i p ?_).trans
    (hρ.off p ?_)), h2⟩
  · rintro s ⟨d, -, hs⟩
    exact hp s ⟨_, hs⟩
  · rintro q - s ⟨d, -, hs⟩
    exact hp s ⟨_, hs⟩

end Clasper

end
