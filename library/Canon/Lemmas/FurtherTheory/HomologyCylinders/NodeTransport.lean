/-
Path transports on the result of surgery along a graph clasper with one node.
-/
import Canon.Lemmas.FurtherTheory.HomologyCylinders.NodeCommutator
import Canon.Lemmas.FurtherTheory.HomologyCylinders.SurgeryTransport

/-!
# Surgery along a Y-graph and nilpotent representations

Let `N` be a result of surgery on a cobordism `M` along a graph clasper with one node and three
leaves.  A representation of the fundamental groupoid of `M` in a group of nilpotency class two
which is trivial on the third leaf has a counterpart on `N`.  On the boundary the two differ by the
commutator of the values on the two other leaves, to the winding of a function about the core of
the third leaf.

## Main results

* `FiniteTypeFoundations.Cobordism.IsSurgeryAlong.exists_transport_node`.
-/

open Set Metric FundamentalGroup Clasper
open scoped commutatorElement

noncomputable section

namespace FiniteTypeFoundations

variable {H : Type*} [Group H] {g f : ℕ} {M N : Cobordism g f} {P : M.InteriorPiece}
  {G : GraphClasper P.space.orientation (∅ : Set P.space.carrier)} {U : Set P.space.carrier}
  {κ : Fin G.numEdges × Bool → ℝ × ℂ → P.space.carrier}
  {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃ Fin G.numEdges × Bool}
  {twist : Fin G.numEdges → Bool}
  {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → P.space.carrier}

/-- **Surgery along a Y-graph changes the representations by a commutator.** -/
theorem Cobordism.IsSurgeryAlong.exists_transport_node (hS : M.IsSurgeryAlong P κ N)
    (hκ : G.IsSurgeryTube U κ)
    (hat : IsAtlas P.space.orientation ∅ G.leaf G.diskLeaf G.node G.edge ends twist χ)
    (hκχ : ∀ x t (w : ℂ), ‖w‖ ≤ 1 →
      κ (ends x) (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))))
    (hconn : IsConnected G.carrier) (hA : G.IsAllowable) (hn : G.numNodes = 1)
    (hH : ∀ a b c : H, ⁅⁅a, b⁆, c⁆ = 1) (t : PathTransport M.carrier H) {v : Fin G.numNodes}
    {k : Fin 3} {l : Fin 3 → Fin G.numLeaves}
    (hl : ∀ i, (ends (Sum.inl (l i))).1 = (ends (Sum.inr (Sum.inr (v, i)))).1) {a : Fin 3 → H}
    (ha : ∀ i (ℓ : C(Circle, M.carrier)),
      (∀ z : Circle, ℓ z = P.map (χ (Sum.inl (l i)) (stdTube ((z : ℂ).arg, 1)))) →
        t.toFun (circleLoop ℓ) = a i) (hk : a k = 1)
    {Ψ : M.carrier → Circle} (hΨ : ContinuousOn Ψ (GraphClasper.tubeCores fun i => P.map ∘ κ i)ᶜ)
    (hdeg : ∀ i (f : C(Circle, Circle)), (∀ z : Circle, f z = Ψ (P.map
      (χ (Sum.inr (Sum.inr v)) (slotRot i (stdTube ((z : ℂ).arg, 1)))))) →
        Circle.degree f = if i = k then 1 else 0)
    {Ψ₀ : C(modelSurface g f, Circle)} (hΨ₀ : ∀ p, Ψ₀ p = Ψ (M.param p)) :
    ∃ t' : PathTransport N.carrier H, ∀ {p q : modelSurface g f} (γ : Path p q),
      (t'.comap N.param).toFun γ = (t.comap M.param).toFun γ * ⁅a (k + 1), a (k + 2)⁆ ^
        (bandSign (twist (ends (Sum.inl (l (k + 1)))).1) *
          bandSign (twist (ends (Sum.inl (l (k + 2)))).1) *
            ((PathTransport.winding Ψ₀).toFun γ).toAdd) := by
  obtain ⟨par, hpar, hext⟩ := hS.exists_parallels (H := H) hκ hκχ
  have : T2Space M.carrier := M.isTopologicalManifold.t2Space
  have hP := P.isOrientedPiece.1
  have hH' : commutator H ≤ Subgroup.center H := Subgroup.commutator_le.2 fun x _ y _ =>
    Subgroup.mem_center_iff.2 fun z => (commutatorElement_eq_one_iff_mul_comm.1 (hH x y z)).symm
  let val : C(↥(GraphClasper.tubeCores fun i => P.map ∘ κ i)ᶜ, M.carrier) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  let Ψ' : C(↥(GraphClasper.tubeCores fun i => P.map ∘ κ i)ᶜ, Circle) :=
    ⟨fun y => Ψ y, continuousOn_iff_continuous_domRestrict.1 hΨ⟩
  have hleaf : ∀ i, (t.comap val).toFun (circleLoop (par (Sum.inl (l i)))) = a i := fun i =>
    (t.toFun_congr _ (circleLoop (val.comp (par (Sum.inl (l i))))) fun _ => rfl).trans
      (ha i _ fun z => (hpar _ z).trans
        (congrArg (fun p => P.map (χ (Sum.inl (l i)) p)) (slotRot_zero_apply _)))
  obtain ⟨ρ, hρ1, hρ⟩ := hat.exists_transport_node hP (hat.connected_incidenceGraph hconn) hA.1 hn
    hH' t (E := (GraphClasper.tubeCores fun i => P.map ∘ κ i)ᶜ) (fun y hy q s e => hy (mem_iUnion.2
      ⟨ends (Sum.inr (Sum.inr q)), s, (congrArg P.map (hκχ _ s 0 (by simp))).trans e.symm⟩))
    par hpar hl ((hleaf k).trans hk) Ψ' fun i => hdeg i _ fun z => congrArg Ψ (hpar _ z)
  obtain ⟨t', ht'⟩ := hext ρ hρ1
  refine ⟨t', fun γ => ?_⟩
  let bd : C(modelSurface g f, ↥(GraphClasper.tubeCores fun i => P.map ∘ κ i)ᶜ) :=
    ⟨fun p => ⟨M.param p, hS.2.1 p⟩, M.param.continuous.subtype_mk _⟩
  refine (ht' γ (γ.map bd.continuous) fun s => rfl).trans ((hρ _ fun s hs => ?_).trans ?_)
  · obtain ⟨w, hw⟩ := hs
    obtain ⟨-, hint, -⟩ := P.isOrientedPiece.2 w
    exact hint (hw ▸ M.range_param.le (mem_range_self (γ s)))
  · rw [PathTransport.winding_congr Ψ' Ψ₀ (γ.map bd.continuous) γ fun s => (hΨ₀ (γ s)).symm,
      ← hleaf, ← hleaf]
    exact congrArg (· * _) (t.toFun_congr _ _ fun s => rfl)

end FiniteTypeFoundations

end
