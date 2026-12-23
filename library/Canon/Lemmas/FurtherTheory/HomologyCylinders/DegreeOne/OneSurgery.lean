/-
One surgery along a Y-graph and the representations of a homology cylinder in a nilpotent group.
-/
import Canon.Lemmas.FurtherTheory.HomologyCylinders.BottomExtension
import Canon.Lemmas.FurtherTheory.HomologyCylinders.DegreeOne.CentralCorrection
import Canon.Lemmas.FurtherTheory.HomologyCylinders.DegreeOne.SurgeryParallels

/-!
# One surgery along a Y-graph

A representation of the bottom surface of a homology cylinder in a nilpotent group extends uniquely
to the cylinder.  After surgery along a Y-graph the extension has the same values in the abelianized
group, off a compact part of the neighbourhood of the Y-graph.

## Main results

* `FurtherTheory.HomologyCylinders.toFun_eq_of_bottom`: the extension is unique on loops.
* `FurtherTheory.HomologyCylinders.exists_transport_bottom`: it exists.
* `FurtherTheory.HomologyCylinders.exists_transport_of_isSurgeryAlong`: the effect of one surgery.
-/

open AlgebraicTopology CategoryTheory Set Metric Topology FundamentalGroup Clasper
open FiniteTypeFoundations Cobordism.InteriorPiece
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.HomologyCylinders

variable {g : ℕ} {H : Type} [Group H]

/-- The derived series of a commutative group ends at once. -/
theorem lowerCentralSeries_one_eq_bot (A : Type) [CommGroup A] :
    (⊤ : Subgroup A).lowerCentralSeries 1 = ⊥ := by
  rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero, eq_bot_iff,
    Subgroup.commutator_le]
  exact fun a _ b _ => Subgroup.mem_bot.2 (commutatorElement_eq_one_iff_commute.2 (mul_comm a b))

/-- Two path transports of a homology cylinder with the same values on the loops of the bottom
surface, for values in a nilpotent group, agree on all loops at the base point. -/
theorem toFun_eq_of_bottom {N : Cobordism g g} (hN : N.IsHomologyCylinder) {p : standardSurface g}
    {α : Type} (e : FreeGroup α ≃* FundamentalGroup (standardSurface g) p) {m : ℕ}
    (hH : (⊤ : Subgroup H).lowerCentralSeries m = ⊥) {s t : PathTransport N.carrier H}
    (hst : ∀ w : Path p p, s.toFun (w.map N.bottom.continuous) =
      t.toFun (w.map N.bottom.continuous)) (q : Path (N.bottom p) (N.bottom p)) :
    s.toFun q = t.toFun q := by
  have h := (existsUnique_hom_bottom hN e hH ((t.holonomyHom (N.bottom p)).comp
    (FundamentalGroup.map N.bottom p))).unique (y₁ := s.holonomyHom (N.bottom p))
      (MonoidHom.ext fun c => by
        induction c using Quotient.inductionOn with
        | _ w => exact congrArg Inv.inv (hst w)) rfl
  exact inv_injective (DFunLike.congr_fun h (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk q)))

/-- **The transport from the bottom.**  A path transport of the bottom surface of a homology
cylinder with values in a nilpotent group is on loops the restriction of one of the cylinder. -/
theorem exists_transport_bottom {N : Cobordism g g} (hN : N.IsHomologyCylinder)
    {p : standardSurface g} {α : Type} (e : FreeGroup α ≃* FundamentalGroup (standardSurface g) p)
    {m : ℕ} (hH : (⊤ : Subgroup H).lowerCentralSeries m = ⊥)
    (τ : PathTransport (standardSurface g) H) :
    ∃ s : PathTransport N.carrier H,
      ∀ w : Path p p, s.toFun (w.map N.bottom.continuous) = τ.toFun w := by
  have := N.connectedSpace
  have := N.isTopologicalManifold.locallyPathConnectedSpace
  have := N.isTopologicalManifold.pathConnectedSpace
  obtain ⟨γ, hγ, -⟩ := existsUnique_hom_bottom hN e hH (τ.holonomyHom p)
  obtain ⟨s, rfl⟩ := PathTransport.exists_holonomyHom_eq (N.bottom p) γ
  exact ⟨s, fun w => inv_injective (DFunLike.congr_fun hγ
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk w)))⟩

/-- **The transport from the bottom with a given abelianization**: its values in the abelianized
group can be those of any transport which agrees with the given one on the bottom. -/
theorem exists_transport_bottom_of_abelianization {N : Cobordism g g} (hN : N.IsHomologyCylinder)
    {p : standardSurface g} {α : Type} (e : FreeGroup α ≃* FundamentalGroup (standardSurface g) p)
    {m : ℕ} (hH : (⊤ : Subgroup H).lowerCentralSeries m = ⊥)
    (τ : PathTransport (standardSurface g) H) (a : PathTransport N.carrier (Abelianization H))
    (ha : ∀ w : Path p p, a.toFun (w.map N.bottom.continuous) = Abelianization.of (τ.toFun w)) :
    ∃ s : PathTransport N.carrier H,
      (∀ {x y : N.carrier} (q : Path x y), Abelianization.of (s.toFun q) = a.toFun q) ∧
      ∀ w : Path p p, s.toFun (w.map N.bottom.continuous) = τ.toFun w := by
  classical
  have := N.connectedSpace
  have := N.isTopologicalManifold.locallyPathConnectedSpace
  have := N.isTopologicalManifold.pathConnectedSpace
  obtain ⟨ρ, hb⟩ := exists_transport_bottom hN e hH τ
  obtain ⟨k, hk, rfl⟩ := PathTransport.exists_eq_gauge_of_forall_loop (ρ.map Abelianization.of) a
    (N.bottom p) (toFun_eq_of_bottom hN e (lowerCentralSeries_one_eq_bot _) fun w =>
      (ha w).trans (congrArg _ (hb w).symm))
  choose l hl using fun y => QuotientGroup.mk_surjective (k y)
  let l' : N.carrier → H := fun y => if y = N.bottom p then 1 else l y
  have hl' : ∀ y, Abelianization.of (l' y) = k y := fun y => by
    by_cases hy : y = N.bottom p
    · exact (congrArg _ (if_pos hy)).trans ((map_one _).trans (hy ▸ hk.symm))
    · exact (congrArg _ (if_neg hy)).trans (hl y)
  refine ⟨ρ.gauge l', fun q => ?_, fun w => ?_⟩
  · rw [PathTransport.gauge_toFun, PathTransport.gauge_toFun, map_mul, map_mul, map_inv, hl', hl']
    rfl
  · rw [PathTransport.gauge_toFun]
    simp only [l', if_pos, inv_one, one_mul, mul_one, hb]

/-- **One surgery.**  Let `N` be a homology cylinder that is the result of surgery on `M` along a
Y-graph, and `t` a path transport of `M` with values in a group of class two.  Then some transport
`s` of `N` with the same values on the bottom surface is, in the complement of the framed link, a
transport which differs from `t` by elements of the commutator subgroup off a compact part of the
neighbourhood of the Y-graph. -/
theorem exists_transport_of_isSurgeryAlong {M N : Cobordism g g} {P : M.InteriorPiece}
    {G : GraphClasper P.space.orientation (∅ : Set P.space.carrier)} {U : Set P.space.carrier}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → P.space.carrier} {H : Type} [Group H]
    (hY : G.IsYGraph) (hκ : G.IsSurgeryTube U κ) (h : M.IsSurgeryAlong P κ N)
    (hN : N.IsHomologyCylinder) {m : ℕ} (hH : (⊤ : Subgroup H).lowerCentralSeries m = ⊥)
    {p : standardSurface g} {α : Type} (e : FreeGroup α ≃* FundamentalGroup (standardSurface g) p)
    (t : PathTransport M.carrier H) :
    ∃ (s : PathTransport N.carrier H) (r : PathTransport (P.coreComplement κ) H)
      (K : Set P.space.carrier), IsCompact K ∧ K ⊆ U ∧
      (∀ w : Path p p, s.toFun (w.map N.bottom.continuous) = t.toFun (w.map M.bottom.continuous)) ∧
      (∀ i (l : C(Circle, P.coreComplement κ)),
        (∀ z : Circle, (l z : M.carrier) = P.map (κ i ((z : ℂ).arg, 1))) →
          r.toFun (circleLoop l) = 1) ∧
      (∀ {x y : P.coreComplement κ} (q : Path x y), (∀ i, (q i : M.carrier) ∉ P.map '' K) →
        Abelianization.of (r.toFun q) =
          Abelianization.of (t.toFun (q.map continuous_subtype_val))) ∧
      ∀ {x y : P.coreComplement κ} (q : Path x y) {x' y' : modelSurface g g} (q' : Path x' y'),
        (∀ i, (q i : M.carrier) = M.param (q' i)) →
          r.toFun q = s.toFun (q'.map N.param.continuous) := by
  have hκf := hκ.isFramedTubes
  obtain ⟨ends, twist, χ, hat, rfl, hκχ⟩ := hκ
  obtain ⟨-, hbd, φ, ν, hreg, hmφ⟩ := h
  have : T2Space M.carrier := M.isTopologicalManifold.t2Space
  have hP := P.isOrientedPiece.1
  obtain ⟨par, hpar⟩ := exists_parallels hκf
  have hpar' : ∀ x (z : Circle), (par (ends x) z : M.carrier) = P.map (χ (endConstituent x)
      (slotRot (endSlot x) (stdTube ((z : ℂ).arg, 1)))) := fun x z =>
    (hpar _ z).trans (congrArg P.map (hκχ x _ 1 (by simp)))
  -- the abelianization, corrected at the node
  let val : C(P.coreComplement κ, M.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨a', ha', ha1⟩ := hat.exists_transport_of_central hP
    (hat.connected_incidenceGraph hY.2.2.2) hY.2.2.1 (one_pos.trans_eq hY.1.symm)
    (E := P.coreComplement κ)
    (fun y hy q s e => hy (mem_iUnion.2 ⟨ends (Sum.inr (Sum.inr q)), s,
      (congrArg P.map (hκχ (Sum.inr (Sum.inr q)) s 0 (by simp))).trans e.symm⟩))
    (fun x => par (ends x)) hpar' ((t.map Abelianization.of).comap val)
    (fun x => Subgroup.mem_center_iff.2 fun y => mul_comm _ _)
    fun q => hat.toFun_parallel_node hP (t.map Abelianization.of) q
      (ℓ := val.comp (par (ends (Sum.inr (Sum.inr q))))) fun z => hpar' _ z
  obtain ⟨a, ha⟩ := hreg.exists_transport N.isTopologicalManifold (continuousOn_comp hκf)
    (comp_eq_iff hκf) rfl a' fun i l hl => by
      obtain ⟨x, rfl⟩ := ends.surjective i
      rw [show l = par (ends x) from ContinuousMap.ext fun z =>
        Subtype.ext ((hl z).trans (hpar _ z).symm)]
      exact ha1 x
  let bot : C(standardSurface g, P.coreComplement κ) :=
    ⟨fun y => ⟨M.bottom y, hbd _⟩, M.bottom.continuous.subtype_mk _⟩
  obtain ⟨s, hs, hsb⟩ := exists_transport_bottom_of_abelianization hN e hH (t.comap M.bottom) a
    fun w => (ha (w.map bot.continuous) _ fun i => (hmφ _).symm).trans
      (ha' _ fun i => P.param_notMem_image _ _)
  refine ⟨s, s.comap ⟨fun y => φ y, hreg.1.continuous⟩, nodeSupport χ, hat.isCompact_nodeSupport,
    nodeSupport_subset, hsb, fun i l hl => ?_, fun q hq => ?_, fun q x' y' q' hq => ?_⟩
  · exact hreg.toFun_parallel (continuousOn_comp hκf) (comp_eq_iff hκf) s _ (fun _ => rfl) hl
  · exact (hs _).trans ((ha q _ fun _ => rfl).trans (ha' q hq))
  · exact s.toFun_congr _ _ fun i => (congrArg φ (hq i)).trans (hmφ _)

end FurtherTheory.HomologyCylinders

end
