import Canon.DerivedGeometry.DG.ZeroHomologyMap
import Canon.Lemmas.DerivedGeometry.EtaleLift.ZeroHomologyMap
import Canon.Lemmas.LanglandsTheory.UnitAssociative.HomologyTensorSquares
import Canon.Lemmas.LanglandsTheory.UnitAssociative.LeafTransfer
import Canon.Lemmas.LanglandsTheory.UnitAssociative.SpectatorMoves

/-!
# Moves of the level that are tensor products on homology

Over a constant algebra a move of the level at a point and that at a restriction of it are tensor
products on homology together, at a leaf that restricts to another.  A move only depends on the
edge, so restricted chains have the same ones, and a first operator followed by a move that is
injective on homology is one as soon as a second factorisation of the composite is.

## Main results

* `LanglandsTheory.isHomologyTensor_move`, `LanglandsTheory.forall_isHomologyTensor_move_small`:
  restrictions of points;
* `LanglandsTheory.forall_isHomologyTensor_move_restrict`: restricted chains;
* `LanglandsTheory.IsHomologyTensor.of_composites`: second factorisations.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry DerivedGeometry.Koszul CommDGAlgCat

namespace LanglandsTheory

section Modules

variable {k : Type u} [CommRing k] {a b c a₁ b₁ c₁ : (moduleFamily k) _⦋0⦌}

/-- An edge over a constant algebra is bijective on the scalars. -/
theorem bijective_zeroHomologyMap_of_constant {φ : SSet.Edge a b}
    (hA : (moduleFamilyToAlgebra k).app _ φ.edge =
      (DGAlgebra k).σ 0 ((moduleFamilyToAlgebra k).app _ a)) :
    Function.Bijective (zeroHomologyMap (levelEdgeMap φ).algHom) := by
  have := isIso_algHom_of_constant φ hA
  refine ⟨Function.LeftInverse.injective (g := zeroHomologyMap (inv (levelEdgeMap φ).algHom))
    fun r => ?_, surjective_zeroHomologyMap _⟩
  have h := DFunLike.congr_fun (zeroHomologyMap_comp (levelEdgeMap φ).algHom
    (inv (levelEdgeMap φ).algHom)) r
  rw [IsIso.hom_inv_id, zeroHomologyMap_id] at h
  exact h.symm

/-- Being a tensor product on homology at all positions depends on the edge alone. -/
theorem forall_isHomologyTensor_of_edge_eq (ea : a₁ = a) (eb : b₁ = b) {f : SSet.Edge a b}
    {f₁ : SSet.Edge a₁ b₁} (he : f₁.edge = f.edge)
    (H : ∀ i, IsHomologyTensor (levelEdgeMap f) i) : ∀ i, IsHomologyTensor (levelEdgeMap f₁) i := by
  subst ea eb
  obtain rfl : f₁ = f := SSet.Edge.ext he
  exact H

/-- **A tensor product on homology from a second factorisation with the same long edge.** -/
theorem IsHomologyTensor.of_composites [Algebra ℚ k] {f : SSet.Edge a b} {g : SSet.Edge b c}
    {h : SSet.Edge a c} {f₁ : SSet.Edge a₁ b₁} {g₁ : SSet.Edge b₁ c₁} {h₁ : SSet.Edge a₁ c₁}
    (T : SSet.Edge.CompStruct f g h) (T₁ : SSet.Edge.CompStruct f₁ g₁ h₁) (ea : a₁ = a)
    (ec : c₁ = c) (hh : h₁.edge = h.edge) {i : Fin (vertexTuple b).index.card}
    {j : Fin (vertexTuple c).index.card} {j₁ : Fin (vertexTuple c₁).index.card}
    (hj : (j₁ : ℕ) = j) (hi : fibre (levelEdgeMap g).indexHom j = {i})
    (hg : ∀ n, Function.Injective (unaryClass (levelEdgeMap g) j hi n))
    (hz : Function.Bijective (zeroHomologyMap (levelEdgeMap f₁).algHom))
    (hf₀ : ∀ S v, crossing (levelEdgeMap f).indexHom S v = 0)
    (hf₁ : ∀ S v, crossing (levelEdgeMap f₁).indexHom S v = 0)
    (hq : ∀ d ∈ fibre (levelEdgeMap g₁).indexHom j₁, ∃ p,
      fibre (levelEdgeMap f₁).indexHom d = {p} ∧ ((levelEdgeMap f₁).maps d).IsQuasiIsoAt p)
    (H : IsHomologyTensor (levelEdgeMap g₁) j₁) : IsHomologyTensor (levelEdgeMap f) i := by
  subst ea ec
  obtain rfl : h₁ = h := SSet.Edge.ext hh
  obtain rfl : j₁ = j := Fin.ext hj
  exact H.of_square T T₁ hi hz hf₀ hf₁ (fun d hd => (hq d hd).imp fun p hp =>
    ⟨hp.1, fun hd => bijective_unaryClass_of_isQuasiIsoAt _ hd hp.2⟩) hg

end Modules

section Family

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation π)} {k : Type u} [CommRing k] {β : W ⟶ DGAlgebra k} {n : ℕ}
  {σ : ComposableArrows O n} (F : nerve O ⟶ correspondenceFamily ω β (moduleFamilyProj k))
  (hF : F ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) = 𝟙 _)

/-- A move on a restricted chain is a tensor product on homology everywhere if that on the chain
is, and conversely. -/
theorem forall_isHomologyTensor_move_restrict {τ : ComposableArrows O 1}
    {θ : Fin 2 →o Fin (n + 1)} (h : σ.whiskerLeft θ.monotone.functor = τ)
    {i j : Fin (n + 1)} (hi : θ 0 = i) (hj : θ 1 = j) (hij : i ≤ j)
    {r : Fin (π.obj (σ.obj j)).card} {r₀ : Fin (π.obj (τ.obj 1)).card} (hr : r ≍ r₀) (a : W _⦋0⦌)
    (ha : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj
      (partAtLevel π σ (le_refl i) hij r)))
    (ha₀ : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation τ).obj
      (partAtLevel π τ (le_refl 0) (Fin.zero_le 1) r₀))) :
    (∀ p, IsHomologyTensor (levelEdgeMap ((moveEdge (le_refl i) hij (le_refl j) r a ha).map
      (sectionAt F hF σ))) p) ↔
    ∀ p, IsHomologyTensor (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) r₀ a
      ha₀).map (sectionAt F hF τ))) p := by
  have e₀ := sectionAt_point_eq F hF h hi.symm hi.symm hj.symm hr
    (pointOf (partAtLevel π τ (le_refl 0) (Fin.zero_le 1) r₀) a ha₀)
    (pointOf (partAtLevel π σ (le_refl i) hij r) a ha)
    ((val_pointOf ..).trans (val_pointOf ..).symm)
  have e₁ := sectionAt_point_eq F hF h hi.symm hj.symm hj.symm hr
    (pointOf (partAtLevel π τ (Fin.zero_le 1) le_rfl r₀) a ha₀)
    (pointOf (partAtLevel π σ hij le_rfl r) a ha) ((val_pointOf ..).trans (val_pointOf ..).symm)
  have he := sectionAt_edge_eq F hF h hi.symm hi.symm hj.symm hr hi.symm hj.symm hj.symm hr
    (moveEdge (le_refl (0 : Fin 2)) (Fin.zero_le 1) (le_refl 1) r₀ a ha₀).edge
    (moveEdge (le_refl i) hij (le_refl j) r a ha).edge (fst_moveEdge ..) (fst_moveEdge ..)
    ((snd_moveEdge ..).trans (snd_moveEdge ..).symm)
  constructor <;> intro H
  · refine forall_isHomologyTensor_of_edge_eq e₀.symm e₁.symm ?_ H
    exact he.symm
  · refine forall_isHomologyTensor_of_edge_eq e₀ e₁ ?_ H
    exact he

variable [Algebra ℚ k] {s : partPoints ω σ ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection ω β (moduleFamilyProj k) σ s)
  {i l l' j : Fin (n + 1)} (hil : i ≤ l) (hll : l ≤ l') (hlj : l' ≤ j)
  {r : Fin (π.obj (σ.obj j)).card} {i' j' : Fin (n + 1)} (hil' : i' ≤ l) (hlj' : l' ≤ j')
  {r' : Fin (π.obj (σ.obj j')).card}
  (g : partAtLevel π σ hil (hll.trans hlj) r ⟶ partAtLevel π σ hil' (hll.trans hlj') r')
  (g' : partAtLevel π σ (hil.trans hll) hlj r ⟶ partAtLevel π σ (hil'.trans hll) hlj' r')
  (a b : W _⦋0⦌)
  (ha : ω.app _ a = ComposableArrows.mk₀
    ((SubOperation.toOperation σ).obj (partAtLevel π σ hil (hll.trans hlj) r)))
  (hb : ω.app _ b = ComposableArrows.mk₀
    ((SubOperation.toOperation σ).obj (partAtLevel π σ hil' (hll.trans hlj') r')))
  (ρ : SSet.Edge a b) (hρ : ω.app _ ρ.edge = ComposableArrows.mk₁
    ((SubOperation.toOperation σ).map g))
  (hρβ : β.app _ ρ.edge = (DGAlgebra k).σ 0 (β.app _ a))
  (hf : ∀ c c' d d', c < c' → SubOperation.leavesMap (moveHom σ hil hll hlj r) c = some d →
    SubOperation.leavesMap (moveHom σ hil hll hlj r) c' = some d' → d ≤ d')

include hs hρ hρβ hf in
/-- The moves at a point and at a restriction of it form a square whose restrictions are bijective
on homology at single inputs and do not move the scalars. -/
theorem exists_moveSquare {d : Fin (partAtLevel π σ (hil.trans hll) hlj r).leaves.card}
    {d' : Fin (partAtLevel π σ (hil'.trans hll) hlj' r').leaves.card}
    (hd : SubOperation.leavesMap g' d = some d') :
    ∃ (eg' : SSet.Edge (s.app _ (pointOf (partAtLevel π σ (hil.trans hll) hlj r) a ha).point)
        (s.app _ (pointOf (partAtLevel π σ (hil'.trans hll) hlj' r') b hb).point))
      (eg : SSet.Edge (s.app _ (pointOf (partAtLevel π σ hil (hll.trans hlj) r) a ha).point)
        (s.app _ (pointOf (partAtLevel π σ hil' (hll.trans hlj') r') b hb).point))
      (eh : SSet.Edge (s.app _ (pointOf (partAtLevel π σ hil (hll.trans hlj) r) a ha).point)
        (s.app _ (pointOf (partAtLevel π σ (hil'.trans hll) hlj' r') b hb).point))
      (_ : SSet.Edge.CompStruct ((moveEdge hil hll hlj r a ha).map s) eg' eh)
      (_ : SSet.Edge.CompStruct eg ((moveEdge hil' hll hlj' r' b hb).map s) eh)
      (hi : fibre (levelEdgeMap eg').indexHom
          (leafPosition hs (pointOf (partAtLevel π σ (hil'.trans hll) hlj' r') b hb) d') =
        {leafPosition hs (pointOf (partAtLevel π σ (hil.trans hll) hlj r) a ha) d}),
      (∀ n, Function.Bijective (unaryClass (levelEdgeMap eg') _ hi n)) ∧
      Function.Bijective (zeroHomologyMap (levelEdgeMap eg).algHom) ∧
      (∀ S v, crossing (levelEdgeMap ((moveEdge hil hll hlj r a ha).map s)).indexHom S v = 0) ∧
      (∀ S v, crossing (levelEdgeMap eg).indexHom S v = 0) ∧
      ∀ q, ∃ p, fibre (levelEdgeMap eg).indexHom q = {p} ∧
        ∀ (hq : fibre (levelEdgeMap eg).indexHom q = {p}) (n : ℤ),
          Function.Bijective (unaryClass (levelEdgeMap eg) q hq n) := by
  obtain ⟨ef, eg', eg, ef', eh, hef, hefr, heg, hegr, heg', hegr', hef', hefr', ⟨T⟩, ⟨T'⟩⟩ :=
    exists_levelSquare (moveHom σ hil hll hlj r) g g' (moveHom σ hil' hll hlj' r') ρ.edge
      rfl (toOperation_moveHom σ hil hll hlj r) rfl (toOperation_moveHom σ hil' hll hlj' r') hρ
      (pointOf _ a ha) (pointOf (partAtLevel π σ (hil.trans hll) hlj r) a ha) (pointOf _ b hb)
      (pointOf (partAtLevel π σ (hil'.trans hll) hlj' r') b hb)
      (ρ.src_eq.trans (val_pointOf _ a ha).symm)
      (ρ.src_eq.trans (val_pointOf (partAtLevel π σ (hil.trans hll) hlj r) a ha).symm)
      (ρ.tgt_eq.trans (val_pointOf _ b hb).symm)
      (ρ.tgt_eq.trans (val_pointOf (partAtLevel π σ (hil'.trans hll) hlj' r') b hb).symm)
  obtain rfl : ef = moveEdge hil hll hlj r a ha := edge_eq_of_fst_snd
    (hef.trans (fst_moveEdge ..).symm) ((hefr.trans (congrArg (W.σ 0) (val_pointOf _ a ha))).trans
      (snd_moveEdge ..).symm)
  obtain rfl : ef' = moveEdge hil' hll hlj' r' b hb := edge_eq_of_fst_snd
    (hef'.trans (fst_moveEdge ..).symm) ((hefr'.trans (congrArg (W.σ 0) (val_pointOf _ b hb))).trans
      (snd_moveEdge ..).symm)
  have hi : fibre (levelEdgeMap (eg'.map s)).indexHom
      (leafPosition hs (pointOf (partAtLevel π σ (hil'.trans hll) hlj' r') b hb) d') =
      {leafPosition hs (pointOf (partAtLevel π σ (hil.trans hll) hlj r) a ha) d} := by
    obtain ⟨d₀, hd₀⟩ := exists_leaves_single g' d'
    obtain rfl : d = d₀ :=
      Finset.eq_of_mem_singleton (hd₀.subset (Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩))
    rw [fibre_eq_leaves hs heg', hd₀, Finset.map_singleton]
    rfl
  have hA : ∀ {x y : SubOperation π σ} {P : PartPoint ω σ x} {Q : PartPoint ω σ y}
      (e : SSet.Edge P.point Q.point),
      (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ e.edge = ρ.edge →
      P.val = a → β.app _ ((pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ e.edge) =
        (DGAlgebra k).σ 0 (β.app _ P.val) := fun e he hP => by rw [he, hρβ, hP]
  refine ⟨eg'.map s, eg.map s, eh.map s, T.map s, T'.map s, hi,
    bijective_unaryClass_of_isQuasiIsoAt _ hi
      (isQuasiIsoAt_of_levelEdge hs heg' rfl (hA eg' hegr' (val_pointOf ..)) hi),
    bijective_zeroHomologyMap_of_constant ?_, crossing_eq_zero_of_leaves hs hef hf,
    crossing_eq_zero_of_leaves hs heg (leavesMap_monotone_levelEq g), fun q => ?_⟩
  · exact (moduleFamilyToAlgebra_section hs _).trans ((hA eg hegr (val_pointOf ..)).trans
      (congrArg ((DGAlgebra k).σ 0) (moduleFamilyToAlgebra_section hs _).symm))
  · obtain ⟨c', rfl⟩ := (leafPosition hs _).surjective q
    obtain ⟨c, hc⟩ := exists_leaves_single g c'
    have hfib : fibre (levelEdgeMap (eg.map s)).indexHom (leafPosition hs _ c') =
        {leafPosition hs (pointOf (partAtLevel π σ hil (hll.trans hlj) r) a ha) c} := by
      rw [fibre_eq_leaves hs heg, hc, Finset.map_singleton]
      rfl
    exact ⟨_, hfib, fun hq => bijective_unaryClass_of_isQuasiIsoAt _ hq
      (isQuasiIsoAt_of_levelEdge hs heg rfl (hA eg hegr (val_pointOf ..)) hfib)⟩

include hs g' hρ hρβ hf in
/-- **A move of the level is a tensor product on homology as that at a restriction is**, at a leaf
over which lies a single leaf of the large part. -/
theorem isHomologyTensor_move {d : Fin (partAtLevel π σ (hil.trans hll) hlj r).leaves.card}
    {d' : Fin (partAtLevel π σ (hil'.trans hll) hlj' r').leaves.card}
    (hd : SubOperation.leavesMap g' d = some d')
    (H : IsHomologyTensor (levelEdgeMap ((moveEdge hil' hll hlj' r' b hb).map s))
      (leafPosition hs (pointOf (partAtLevel π σ (hil'.trans hll) hlj' r') b hb) d')) :
    IsHomologyTensor (levelEdgeMap ((moveEdge hil hll hlj r a ha).map s))
      (leafPosition hs (pointOf (partAtLevel π σ (hil.trans hll) hlj r) a ha) d) := by
  obtain ⟨_, _, _, T, T', hi, hb', hz, hf₀, hg₀, hg⟩ :=
    exists_moveSquare hs hil hll hlj hil' hlj' g g' a b ha hb ρ hρ hρβ hf hd
  exact H.of_square T T' hi hz hf₀ hg₀ (fun q _ => hg q) fun n => (hb' n).1

include hs g' hρ hρβ hf in
/-- **Tensor products on homology pass from a point to a restriction of it.** -/
theorem forall_isHomologyTensor_move_small
    (H : ∀ p, IsHomologyTensor (levelEdgeMap ((moveEdge hil hll hlj r a ha).map s)) p)
    (p : Fin (vertexTuple (s.app _ (pointOf (partAtLevel π σ (hil'.trans hll) hlj' r') b
      hb).point)).index.card) :
    IsHomologyTensor (levelEdgeMap ((moveEdge hil' hll hlj' r' b hb).map s)) p := by
  obtain ⟨d', rfl⟩ := (leafPosition hs _).surjective p
  obtain ⟨d, hd⟩ := exists_leaves_single g' d'
  have hd' := (Finset.mem_filter.1 (hd.symm.subset (Finset.mem_singleton_self d))).2
  obtain ⟨_, _, _, T, T', hi, hb', hz, hf₀, hg₀, hg⟩ :=
    exists_moveSquare hs hil hll hlj hil' hlj' g g' a b ha hb ρ hρ hρβ hf hd'
  exact (H _).of_square_large T T' hi hz hf₀ hg₀ (fun q _ => hg q) hb'

end Family

end LanglandsTheory

end
