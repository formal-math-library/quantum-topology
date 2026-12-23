/-
Making central values of a path transport on the parallels of a graph clasper trivial.
-/
import Canon.Lemmas.FurtherTheory.HomologyCylinders.ClasperTransport

/-!
# Central corrections at the nodes of a clasper

Let a path transport in the complement of the framed link of a graph clasper be central on all
parallels, and trivial on those of the components at the nodes.  Then it can be multiplied by
central elements, with the windings around the components at the nodes as exponents, so that it
becomes trivial on all parallels.  It changes only near the nodes.

## Main results

* `Clasper.nodeSupport`: the compact part of the manifold in which the change takes place.
* `Clasper.IsAtlas.exists_transport_of_central`: the change.
-/

open Set Metric Topology FundamentalGroup StatementNotions.NullType
open scoped Manifold ContDiff IsMulCommutative

noncomputable section

namespace Clasper

/-- The supports of the winding functions around the components at the nodes of a clasper. -/
def nodeSupport {W : Type} {nl nd nn : ℕ} (χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → W) : Set W :=
  ⋃ q : Fin nn × Fin 3, (fun p => χ (Sum.inr (Sum.inr q.1)) (slotRot q.2 p)) '' windingSupport

/-- They lie in the neighbourhood that the charts of the clasper fill. -/
theorem nodeSupport_subset {W : Type} {nl nd nn : ℕ} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → W} :
    nodeSupport χ ⊆ ⋃ c, χ c '' chartDomain c :=
  iUnion_subset fun q => by
    rintro _ ⟨p, hp, rfl⟩
    exact mem_iUnion.2 ⟨_, _, slotRot_mem_nodeDomain_of_mem_windingBox q.2
      (windingSupport_subset_windingBox hp), rfl⟩

variable {W : Type} [TopologicalSpace W] [T2Space W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] [IsManifold (𝓡 3) ∞ W]
  {o : Manifold.Orientation (𝓡 3) W} {γ : Set W} {nl nd nn ne : ℕ}
  {leaf : Fin nl → Set W} {diskLeaf : Fin nd → Set W} {node : Fin nn → Set W}
  {edge : Fin ne → Set W} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → W}

/-- They are compact. -/
theorem IsAtlas.isCompact_nodeSupport (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) :
    IsCompact (nodeSupport χ) :=
  isCompact_iUnion fun q => (FiniteTypeFoundations.exists_nodeWinding_compact h q.1 q.2).1

/-- **Making central parallels trivial.**  In the complement of the components at the nodes of a
connected graph clasper without disk-leaves, a path transport which is central on the parallels, and
trivial on those at the nodes, can be changed near the nodes so that it is trivial on all
parallels. -/
theorem IsAtlas.exists_transport_of_central {M : Type} [TopologicalSpace M] [T2Space M] {j : W → M}
    {H : Type*} [Group H] (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (hj : IsOpenEmbedding j) (hcon : (incidenceGraph ends).Connected) (hd : nd = 0) (hn : 0 < nn)
    {E : Set M} (hE : ∀ y ∈ E, ∀ (q : Fin nn × Fin 3) (s : ℝ),
      y ≠ j (χ (Sum.inr (Sum.inr q.1)) (slotRot q.2 (stdTube (s, 0)))))
    (par : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 → C(Circle, E))
    (hpar : ∀ x z, (par x z : M) =
      j (χ (endConstituent x) (slotRot (endSlot x) (stdTube ((z : ℂ).arg, 1)))))
    (ρ : PathTransport E H) (hcen : ∀ x, ρ.toFun (circleLoop (par x)) ∈ Subgroup.center H)
    (hnode : ∀ q, ρ.toFun (circleLoop (par (Sum.inr (Sum.inr q)))) = 1) :
    ∃ ρ' : PathTransport E H,
      (∀ {a b : E} (p : Path a b), (∀ s, (p s : M) ∉ j '' nodeSupport χ) →
        ρ'.toFun p = ρ.toFun p) ∧
      ∀ x, ρ'.toFun (circleLoop (par x)) = 1 := by
  classical
  subst hd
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
  have huniq : ∀ {x y y' : Fin nl ⊕ Fin 0 ⊕ Fin nn × Fin 3}, x ≠ y → (ends x).1 = (ends y).1 →
      x ≠ y' → (ends x).1 = (ends y').1 → y' = y := fun hxy hy hxy' hy' =>
    (eq_or_eq_of_ends_fst_eq hxy hy.symm hy'.symm).resolve_left hxy'.symm
  choose y hy using fun q : Fin nn × Fin 3 => exists_other_end ends (Sum.inr (Sum.inr q))
  obtain ⟨ρ', hρc⟩ := PathTransport.exists_central ρ Ψ' fun q =>
    (⟨ρ.toFun (circleLoop (par (y q))), hcen _⟩ : Subgroup.center H) ^
      (-bandSign (twist (ends (y q)).1))
  refine ⟨ρ', fun p hp => ?_, fun x => ?_⟩
  · rw [hρc, windingTransport_eq_one _ _ p, Subgroup.coe_one, mul_one]
    rintro q s
    refine hΨ1 q _ fun hs => hp s ?_
    obtain ⟨w, hw, e⟩ := hs
    exact ⟨w, mem_iUnion.2 ⟨q, hw⟩, e⟩
  · rw [hρc, windingTransport_circleLoop]
    simp only [hΨ']
    obtain ⟨x', hne, hx'⟩ := exists_other_end ends x
    rcases x' with l' | d | q₀
    · obtain ⟨v, k, rfl⟩ := exists_node_of_connected_incidenceGraph hcon rfl hn l' hx' hne
      rw [hnode _, one_mul, Finset.prod_eq_one, Subgroup.coe_one]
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

end Clasper

end
