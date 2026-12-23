/-
Simultaneous surgery on disjoint claspers of a cobordism does not depend on the solid tori.
-/
import Canon.FiniteTypeFoundations.FiniteType.YSurgery
import Canon.Lemmas.Clasper.SurgeryFamilyIndependence
import Canon.Lemmas.Covering.EquivariantChart
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.Factor.CubeCut
import Canon.Lemmas.FiniteTypeFoundations.Topology.TubeTurn

/-!
# The solid tori of a family of claspers in a cobordism

Each member of a finite family of disjoint claspers in an interior piece of a cobordism may be
given two systems of solid tori.  The systems are moved to common smaller ones by pushes with
disjoint supports, so the surgeries on all members at once have the same results.

## Main results

* `FurtherTheory.SurgeryBracket.isSurgeryAlong_comp_support`: solid tori moved in the piece.
* `FurtherTheory.SurgeryBracket.isSurgeryAlong_of_isSurgeryTube`: other solid tori.
-/

open Set Metric Clasper FiniteTypeFoundations
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.SurgeryBracket

variable {g f : ℕ} {M N : Cobordism g f} {P : M.InteriorPiece}

/-- Surgery along solid tori moved by a homeomorphism of the piece with compact support. -/
theorem isSurgeryAlong_comp_support {ι : Type} {κ : ι → ℝ × ℂ → P.space.carrier}
    (h : M.IsSurgeryAlong P κ N) (r : P.space.carrier ≃ₜ P.space.carrier)
    {K : Set P.space.carrier} (hK : IsCompact K) (hr : ∀ x ∉ K, r x = x) :
    M.IsSurgeryAlong P (fun i => r ∘ κ i) N := by
  have := M.isTopologicalManifold.t2Space
  have hP := P.isOrientedPiece.1
  let c : range P.map ≃ₜ P.space.carrier := hP.isEmbedding.toHomeomorph.symm
  have hc : ∀ x, c ⟨P.map x, mem_range_self x⟩ = x := hP.isEmbedding.toHomeomorph.symm_apply_apply
  let ψ := Homeomorph.chartExtendHomeomorph hP.isOpen_range c hK r hr
  have h₁ : ∀ x, ψ (P.map x) = P.map (r x) := fun x =>
    (Homeomorph.chartExtend_coe c r ⟨P.map x, mem_range_self x⟩).trans (by rw [hc]; rfl)
  have h₂ : ∀ p, ψ (M.param p) = M.param p := fun p =>
    Homeomorph.chartExtend_of_notMem c r fun ⟨x, e⟩ => P.map_notMem_range x ⟨p, e.symm⟩
  have h' := IsSurgeryRelBoundary.transport h ψ (Homeomorph.refl _)
    (n := M.param) (n' := N.param) fun z => ⟨z, (h₂ z).symm, rfl⟩
  exact h'.congr fun i q _ => (h₁ _).symm

variable {ι : Type} [Finite ι]
  {G : ι → GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
  {U U' : ι → Set P.space.carrier}
  {κ κ' : ∀ i, Fin (G i).numEdges × Bool → ℝ × ℂ → P.space.carrier}

/-- Two families of systems of solid tori whose unions are disjoint have the same surgeries. -/
theorem isSurgeryAlong_of_disjoint_union (hκ : ∀ i, (G i).IsSurgeryTube (U i) (κ i))
    (hκ' : ∀ i, (G i).IsSurgeryTube (U' i) (κ' i))
    (hd : Pairwise fun i j => Disjoint (U i ∪ U' i) (U j ∪ U' j))
    (h : M.IsSurgeryAlong P (fun x : Σ i, Fin (G i).numEdges × Bool => κ x.1 x.2) N) :
    M.IsSurgeryAlong P (fun x : Σ i, Fin (G i).numEdges × Bool => κ' x.1 x.2) N := by
  choose Φ e S hΦ hval using fun i => (hκ i).exists_push (hκ' i)
  obtain ⟨Ψ, ⟨ψ, -, -, -, -, hψ1, C, hC, -, hfix⟩, hΨU, -⟩ := Manifold.exists_isPush_pieces hΦ hd
  have h₁ := isSurgeryAlong_comp_support h Ψ.toHomeomorph hC fun x hx =>
    (hψ1 x).symm.trans (hfix 1 x hx)
  have h₂ : IsSurgeryRelBoundary (fun z : Σ i, Fin (G i).numEdges × Bool =>
      P.map ∘ κ' z.1 (e z.1 z.2)) M.param N.param := by
    refine (IsSurgeryRelBoundary.turn h₁ fun z => S z.1 z.2).congr fun z q hq => ?_
    show P.map (κ' z.1 (e z.1 z.2) q) = P.map (Ψ (κ z.1 z.2 (turn (S z.1 z.2) q)))
    have h1 : ‖(turn (S z.1 z.2) q).2‖ ≤ 1 := (mem_ball_zero_iff.1 (turn_mem_tube hq).2).le
    rw [← Prod.mk.eta (p := turn (S z.1 z.2) q), hΨU z.1 _ (.inl ((hκ z.1).apply_mem z.2 _ h1)),
      hval z.1 z.2 _ _ h1, Prod.mk.eta, turn_turn]
  refine (h₂.reindex (Equiv.sigmaCongrRight fun i => (e i).symm)).congr fun z q _ => ?_
  show _ = P.map (κ' z.1 (e z.1 ((e z.1).symm z.2)) q)
  rw [Equiv.apply_symm_apply]
  rfl

/-- **The result of simultaneous surgery on disjoint claspers does not depend on the solid tori**
around them. -/
theorem isSurgeryAlong_of_isSurgeryTube (hκ : ∀ i, (G i).IsSurgeryTube (U i) (κ i))
    (hκ' : ∀ i, (G i).IsSurgeryTube (U' i) (κ' i))
    (hd : Pairwise fun i j => Disjoint (U i) (U j))
    (hd' : Pairwise fun i j => Disjoint (U' i) (U' j))
    (h : M.IsSurgeryAlong P (fun x : Σ i, Fin (G i).numEdges × Bool => κ x.1 x.2) N) :
    M.IsSurgeryAlong P (fun x : Σ i, Fin (G i).numEdges × Bool => κ' x.1 x.2) N := by
  choose V ν hν hV using fun i => (hκ i).exists_isSurgeryTube_subset (O := U' i) (hκ' i).isOpen
    (hκ' i).carrier_subset_tube
  refine isSurgeryAlong_of_disjoint_union hν hκ' (fun i j hij => ?_)
    (isSurgeryAlong_of_disjoint_union hκ hν (fun i j hij => ?_) h)
  · exact (hd' hij).mono (union_subset ((hV i).trans inter_subset_left) subset_rfl)
      (union_subset ((hV j).trans inter_subset_left) subset_rfl)
  · exact (hd hij).mono (union_subset subset_rfl ((hV i).trans inter_subset_right))
      (union_subset subset_rfl ((hV j).trans inter_subset_right))

end FurtherTheory.SurgeryBracket

end
