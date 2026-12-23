/-
Discs joined to a closed stable map.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.Discs
import Canon.Lemmas.GromovWitten.FixedMaps.Shape

/-!
# Discs joined to a closed stable map

The first `h` marked points of a closed stable map lie over `0`.  If the discs
`t ↦ (t ^ (Q μ_j), t ^ (P μ_j), 0)` are joined to it there, then a stable map with boundary on the
brane of the torus knot results.

## Main definitions

* `GromovWitten.FixedMaps.joinCurve`: a nodal curve with discs.
* `GromovWitten.FixedMaps.join`: a stable map with discs.
-/

open Canon.Models CayleyDisc FloerTheory.BorderedNice Set SkeinsOnBranes StableMappingClass.Moduli
open scoped Manifold

attribute [local instance] RiemannSphereOnePoint.sphereChartedSpace
  RiemannSphereOnePoint.sphere_isManifold RiemannSphereOnePoint.sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

section

variable {h n : ℕ} (C : NodalCurve (h + n))

/-- The nodes of a closed nodal curve, and one for each of the first `h` marked points. -/
def joinNode : Fin (C.nodes + h) →
    (C.carrier ⊕ DiscFamily (Fin h)) × (C.carrier ⊕ DiscFamily (Fin h)) :=
  Fin.addCases (fun k => (.inl (C.node k).1, .inl (C.node k).2))
    fun j => (.inl (C.mark (j.castAdd n)), .inr (discCentre j))

theorem joinNode_castAdd (k : Fin C.nodes) :
    joinNode C (k.castAdd h) = (.inl (C.node k).1, .inl (C.node k).2) := by
  simp [joinNode]

theorem joinNode_natAdd (j : Fin h) :
    joinNode C (j.natAdd C.nodes) = (.inl (C.mark (j.castAdd n)), .inr (discCentre j)) := by
  simp [joinNode]

/-- The branches and the marked points, in terms of those of the closed curve. -/
theorem joinSpecial_comp : ∃ e : ((Fin C.nodes × Bool) ⊕ Fin (h + n)) ⊕ Fin h →
    (Fin (C.nodes + h) × Bool) ⊕ Fin n, Function.Surjective e ∧
      Sum.elim (fun p : Fin (C.nodes + h) × Bool =>
        if p.2 then (joinNode C p.1).2 else (joinNode C p.1).1)
          (fun i => .inl (C.mark (i.natAdd h))) ∘ e =
        Sum.elim (Sum.inl ∘ Sum.elim C.branch C.mark) (Sum.inr ∘ discCentre) := by
  refine ⟨Sum.elim (Sum.elim (fun p => .inl (p.1.castAdd h, p.2))
    (Fin.addCases (fun j => .inl (j.natAdd C.nodes, false)) Sum.inr))
      fun j => .inl (j.natAdd C.nodes, true), ?_, ?_⟩
  · rintro (⟨k, b⟩ | i)
    · induction k using Fin.addCases with
      | left k => exact ⟨.inl (.inl (k, b)), rfl⟩
      | right j =>
        cases b
        · exact ⟨.inl (.inr (j.castAdd n)), by simp⟩
        · exact ⟨.inr j, rfl⟩
    · exact ⟨.inl (.inr (i.natAdd h)), by simp⟩
  · funext p
    rcases p with (⟨k, b⟩ | i) | j
    · cases b <;> simp [joinNode_castAdd, NodalCurve.branch]
    · induction i using Fin.addCases <;> simp [joinNode_natAdd]
    · simp [joinNode_natAdd]

/-- A closed nodal curve with a disc joined to each of its first `h` marked points. -/
def joinCurve : BorderedCurve h n where
  closed := C.carrier
  bordered := DiscFamily (Fin h)
  loop := discLoop
  isBoundaryLoops := isBoundaryLoops_discLoop h
  exists_loop := exists_discLoop_mem
  nodes := C.nodes + h
  node := joinNode C
  mark i := .inl (C.mark (i.natAdd h))
  injective_special := by
    obtain ⟨e, he, h1⟩ := joinSpecial_comp C
    refine Function.Injective.of_comp_right (g := e) ?_ he
    rw [h1]
    exact (Sum.inl_injective.comp (C.injective_branch.sumElim C.injective_mark fun p i hp =>
      C.mark_ne_branch i p hp.symm)).sumElim (Sum.inr_injective.comp fun i j hij =>
        (DiscFamily.mk_eq_mk.1 hij).1) fun _ _ => Sum.inl_ne_inr
  ne_loop j t := by
    obtain ⟨e, he, h1⟩ := joinSpecial_comp C
    rw [← he.range_comp, h1]
    rintro ⟨p | i, hp⟩
    · exact Sum.inl_ne_inr hp
    · exact discCentre_ne_discLoop i j t (Sum.inr_injective hp)

end

/-- The branches and the marked points. -/
theorem specialSet_joinCurve {h n : ℕ} (C : NodalCurve (h + n)) : (joinCurve C).specialSet =
    Sum.inl '' C.specialSet ∪ range (Sum.inr ∘ discCentre) := by
  obtain ⟨e, he, h1⟩ := joinSpecial_comp C
  refine (he.range_comp _).symm.trans ((congrArg range h1).trans ?_)
  rw [Sum.elim_range, range_comp, Sum.elim_range]
  rfl

variable {P Q : ℕ} {g n d h : ℕ} {μ : Fin h → ℕ}

/-- A closed stable map with discs joined to it at the first `h` marked points, which lie over `0`.
The discs are `t ↦ (t^(Q μ_j), t^(P μ_j), 0)`. -/
def join (ε : ℝ) (hP : 0 < P) (hQ : 0 < Q) (hμ : ∀ j, 0 < μ j) (F : StableMap g (h + n) d)
    (hF : ∀ j : Fin h, F.toFun (F.curve.mark (j.castAdd n)) = (0 : ℂ)) :
    BorderedMap P Q ε g n d μ where
  curve := joinCurve F.curve
  coord := Sum.elim 0 (discCoord P Q μ)
  base := Sum.elim F.toFun fun _ => ((0 : ℂ) : OnePoint ℂ)
  connected := by
    have := F.connected
    obtain ⟨q₀⟩ := F.connected.toNonempty
    let φ : F.curve.Glued → (joinCurve F.curve).Glued := Quot.map Sum.inl (by
      rintro x y ⟨k, hk⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
      exact ⟨k.castAdd h, joinNode_castAdd F.curve k⟩)
    have hφ : Continuous φ :=
      continuous_quot_lift _ (continuous_quot_mk.comp continuous_inl)
    have hφ' (q) : φ q ∈ connectedComponent (φ q₀) :=
      (isPreconnected_range hφ).subset_connectedComponent (mem_range_self q₀) (mem_range_self q)
    refine connectedSpace_iff_connectedComponent.2 ⟨φ q₀, eq_univ_of_forall ?_⟩
    rintro ⟨x | p⟩
    · exact hφ' (Quot.mk _ x)
    · obtain ⟨j, q, rfl⟩ := DiscFamily.exists_mk_eq p
      have hψ : Continuous fun q => (Quot.mk _ (.inr (DiscFamily.mk j q)) :
          (joinCurve F.curve).Glued) :=
        continuous_quot_mk.comp (continuous_inr.comp (DiscFamily.isOpenEmbedding_mk j).continuous)
      have h1 : φ (Quot.mk _ (F.curve.mark (j.castAdd n))) = Quot.mk _ (.inr (discCentre j)) :=
        Quot.sound ⟨j.natAdd F.curve.nodes, joinNode_natAdd F.curve j⟩
      rw [connectedComponent_eq (hφ' (Quot.mk _ (F.curve.mark (j.castAdd n)))), h1]
      exact (isPreconnected_range hψ).subset_connectedComponent (mem_range_self _)
        (mem_range_self q)
  genus_eq := by
    have := F.finite_connectedComponents
    obtain ⟨h1, h2⟩ := finsum_genus_sum_discFamily
      (.refl (F.curve.carrier ⊕ DiscFamily (Fin h)))
    have h3 := F.genus_eq
    have h4 : (∑ᶠ K : ConnectedComponents (F.curve.carrier ⊕ DiscFamily (Fin h)),
        Surface.genus {x // ConnectedComponents.mk x = K}) + (F.curve.nodes + h) + 1 =
          g + Nat.card (ConnectedComponents (F.curve.carrier ⊕ DiscFamily (Fin h))) := by
      rw [h1, h2]
      omega
    exact h4
  coord_closed := mdifferentiable_const
  coord_bordered := isHolomorphicMap_discCoord P Q μ
  base_closed := F.mdifferentiable
  base_bordered := isHolomorphicMap_discFamily (fun _ => mdifferentiable_const) fun _ _ => rfl
  mem_conifold := by
    rintro (x | p)
    · exact ⟨fun _ => ⟨rfl, rfl⟩, fun ζ _ => ⟨(zero_mul ζ).symm, (zero_mul ζ).symm⟩⟩
    · refine ⟨fun h => (OnePoint.coe_ne_infty _ h).elim, fun ζ h => ?_⟩
      obtain rfl := OnePoint.coe_injective (X := ℂ) h
      exact ⟨(mul_zero _).symm, (mul_zero _).symm⟩
  node_eq k := by
    induction k using Fin.addCases with
    | left k =>
      rw [show (joinCurve F.curve).node (k.castAdd h) = _ from joinNode_castAdd F.curve k]
      exact ⟨rfl, F.toFun_node k⟩
    | right j =>
      rw [show (joinCurve F.curve).node (j.natAdd F.curve.nodes) = _ from
        joinNode_natAdd F.curve j]
      exact ⟨(discCoord_discCentre hP hQ hμ j).symm, hF j⟩
  boundary j := by
    obtain ⟨H, h1, h2, h3, h4⟩ := exists_homotopy_discCoord P Q μ ε j
    exact ⟨H, h1, h2, fun t => ⟨0, rfl, h3 t⟩, h4⟩
  degree := by
    have h1 := F.finite_ncard_ne.subset (sdiff_subset (t := {OnePoint.infty}))
    filter_upwards [nhdsWithin_le_nhds (h1.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl),
      nhdsWithin_le_nhds (isOpen_ne.mem_nhds (OnePoint.infty_ne_coe (0 : ℂ))),
      self_mem_nhdsWithin] with q hq hq0 hq1
    have h2 : Sum.elim F.toFun (fun _ : DiscFamily (Fin h) => ((0 : ℂ) : OnePoint ℂ)) ⁻¹' {q} =
        Sum.inl '' (F.toFun ⁻¹' {q}) := by
      ext (x | p)
      · simp
      · simp [hq0.symm]
    exact (congrArg ncard h2).trans ((ncard_image_of_injective _ Sum.inl_injective).trans
      (by_contra fun h => hq ⟨h, hq1⟩))
  stable := by
    rintro (x | p) hp
    · have h1 : Sum.inl '' connectedComponent x =
          connectedComponent (Sum.inl x : F.curve.carrier ⊕ DiscFamily (Fin h)) :=
        image_connectedComponent_eq .inl isClosed_range_inl x
      have h2 := F.stable x fun y hy => (hp (.inl y) (h1.le (mem_image_of_mem _ hy))).2
      refine h2.trans_le (Nat.le_add_right_of_le (Nat.add_le_add (le_of_eq ?_) ?_))
      · exact congrArg (2 * ·) (genus_eq_of_homeomorph
          ((Topology.IsEmbedding.inl.homeomorphImage _).trans (Homeomorph.setCongr h1)))
      · rw [← ncard_image_of_injective _ (Sum.inl_injective (β := DiscFamily (Fin h)))]
        refine ncard_le_ncard (fun p hp => ?_) ((finite_range _).inter_of_left _)
        obtain ⟨y, ⟨hy, hyx⟩, rfl⟩ := hp
        exact ⟨(specialSet_joinCurve F.curve).ge (.inl (mem_image_of_mem _ hy)),
          h1.le (mem_image_of_mem _ hyx)⟩
    · obtain ⟨q, hq, h1⟩ := exists_discCoord_ne (Q := Q) hP hμ p
      exact absurd (hp (.inr q) ((isPreconnected_connectedComponent.image _
        continuous_inr.continuousOn).subset_connectedComponent
          (mem_image_of_mem _ mem_connectedComponent) (mem_image_of_mem _ hq))).1 h1

end GromovWitten.FixedMaps
