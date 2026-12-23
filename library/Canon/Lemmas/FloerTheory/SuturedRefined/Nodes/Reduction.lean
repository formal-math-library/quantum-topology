/-
Isotopies off the cap from small translates and fingers.
-/
import Canon.Lemmas.FloerTheory.SuturedRefined.Nodes.Fingers
import Canon.Lemmas.FloerTheory.SuturedRefined.Nodes.SmallMoves

/-!
# Isotopies of inner pairs

Two inner pairs whose families are isotopic off the cap `X` are joined by four inner moves of one
family each: fingers of the lower family toward the cap, a move of the upper one, a move of the
lower one, and the fingers of the upper family undone.  No circle on the way enters the cap.  So a
relation that holds for small translates and fingers of either family holds between the two pairs.

## Main results

* `FarFloer.Sutured.Nodes.exists_fingers_transverse_off`: fingers and general position.
* `FarFloer.Sutured.Nodes.exists_inner_segments`: the four moves.
* `FarFloer.Sutured.Nodes.IsInnerMoveRelation.of_isotopic`: isotopic inner pairs are related.
-/

noncomputable section

open Set Function HeegaardFloer Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (IsCircleWitness disjoint_of_isotopy exists_isOpen_isotopy
  isSmoothCircleIsotopy_mono)
open FarFloer.Based (BasedDiagram)
open FarFloer.Based.Isotopy (IsDiagramFamily)
open scoped Manifold ContDiff

namespace FarFloer.Sutured.Nodes

variable {D : BasedDiagram} {X : Set D.Surface} {a c : Fin D.d → Circle → D.Surface}

/-- **Fingers toward the cap and general position** against two families: circles off `X` move
off `X` and a finite set to circles that cross both and have a common finite witness with each in
a given neighbourhood of `X`. -/
theorem exists_fingers_transverse_off (hX : IsClosed X) (hXp : IsPreconnected X)
    (hwX : range D.w ⊆ X) (hw : (range D.w).Nonempty) (hc : IsDiagramFamily D c)
    {P U : Set D.Surface} (hP : P.Finite) (hcP : Disjoint (X ∪ P) (circleSet c)) (hU : IsOpen U)
    (hXU : X ⊆ U) {x y : Fin D.d → Circle → D.Surface} (hx : IsDiagramFamily D x)
    (hy : IsDiagramFamily D y) (hxU : Disjoint U (circleSet x)) (hyU : Disjoint U (circleSet y)) :
    ∃ (c' : Fin D.d → Circle → D.Surface) (T : Set D.Surface), T.Finite ∧ T ⊆ U ∧
      IsDiagramFamily D c' ∧ IsSmoothCircleIsotopy (X ∪ P) c c' ∧ CurveFamily.Crosses c' x ∧
      CurveFamily.Crosses c' y ∧ IsCircleWitness (range D.w) T c' x ∧
      IsCircleWitness (range D.w) T c' y := by
  have hXP : X ∪ P \ X = X ∪ P := union_sdiff_self
  obtain ⟨c₁, T, hT, hTU, -, hTc, hiso₁, hemb₁, hdis₁, hwit⟩ :=
    exists_fingers_isCircleWitness_off_connected hX hXp hwX hw hP.sdiff
      disjoint_sdiff_left hc.isSmoothEmbedding hc.disjoint (hXP ▸ hcP) hc.exists_mem hU hXU
  rw [hXP] at hiso₁
  have hK : IsClosed (X ∪ P ∪ T) := (hX.union hP.isClosed).union hT.isClosed
  have hc₁K : ∀ i, Disjoint (range (c₁ i)) (X ∪ P ∪ T) := fun i => by
    refine Disjoint.mono_left (subset_iUnion (fun i => range (c₁ i)) i) (Disjoint.symm ?_)
    exact disjoint_union_left.2 ⟨disjoint_of_isotopy hiso₁, hTc⟩
  obtain ⟨c', -, hemb, hdis, -, hiso₂, hcr, -, -, -, -⟩ := MOV.exists_transverse_translate
    hemb₁ hdis₁ hK hc₁K (b := Sum.elim x y) fun j => by
      rcases j with j | j
      · exact (hx.isSmoothEmbedding j).contMDiff
      · exact (hy.isSmoothEmbedding j).contMDiff
  have hiso : IsSmoothCircleIsotopy (X ∪ P) c c' :=
    MOV.isSmoothCircleIsotopy_trans hiso₁ (isSmoothCircleIsotopy_mono hiso₂ subset_union_left)
  have hmove : ∀ {v : Fin D.d → Circle → D.Surface}, IsCircleWitness (range D.w) T c₁ v →
      IsCircleWitness (range D.w) T c' v := fun {v} h =>
    (h.symm.move hK (union_subset_union_left T (hwX.trans subset_union_left)) hiso₂).symm
  exact ⟨c', T, hT, hTU,
    hc.move (hX.union hP.isClosed) (hwX.trans subset_union_left) hiso hemb hdis, hiso,
    fun i j => hcr i (.inl j), fun i j => hcr i (.inr j),
    hmove (hwit x hx.isSmoothEmbedding hx.disjoint hxU hx.exists_mem),
    hmove (hwit y hy.isSmoothEmbedding hy.disjoint hyU hy.exists_mem)⟩

/-- **Inner segments.**  Inner pairs with families isotopic off `X` are joined by four inner
moves, each of one family, through inner pairs. -/
theorem exists_inner_segments (hX : IsClosed X) (hXp : IsPreconnected X) (hwX : range D.w ⊆ X)
    (hw : (range D.w).Nonempty) {p q : CirclePair D} (hp : IsInnerPair D X p)
    (hq : IsInnerPair D X q) (Ha : IsSmoothCircleIsotopy X p.1 q.1)
    (Hc : IsSmoothCircleIsotopy X p.2 q.2) :
    ∃ a' c' : Fin D.d → Circle → D.Surface, IsInnerPair D X (a', p.2) ∧
      IsInnerPair D X (a', c') ∧ IsInnerPair D X (q.1, c') ∧
      IsInnerMove X p.2 p.1 a' ∧ IsInnerMove X a' p.2 c' ∧
      IsInnerMove X c' a' q.1 ∧ IsInnerMove X q.1 c' q.2 := by
  obtain ⟨Q₀, hQ₀, hw₀⟩ := hp.exists_witness
  obtain ⟨Q₁, hQ₁, hw₁⟩ := hq.exists_witness
  obtain ⟨Uc, hUc, hXUc, Hc'⟩ := exists_isOpen_isotopy Hc
  obtain ⟨Ua, hUa, hXUa, Ha'⟩ := exists_isOpen_isotopy Ha
  -- fingers of the lower family
  have hU₀ : Disjoint Uc (circleSet p.2) :=
    disjoint_of_isotopy (MOV.isSmoothCircleIsotopy_symm Hc')
  obtain ⟨a', Ta, hTa, hTaU, ha', hisoA, hxA, -, hwA, -⟩ :=
    exists_fingers_transverse_off hX hXp hwX hw hp.lower hQ₀
      (disjoint_union_left.2 ⟨(disjoint_union_right.1 hp.disjoint).1,
        (disjoint_union_left.1 hw₀.1).2.mono_right subset_union_left⟩)
      hUc hXUc hp.upper hp.upper hU₀ hU₀
  -- fingers of the upper family
  obtain ⟨UA, hUA, hPUA, hisoA'⟩ := exists_isOpen_isotopy hisoA
  have hPc₁ : Disjoint (X ∪ (Ta ∪ Q₁)) (circleSet q.2) := by
    refine disjoint_union_left.2 ⟨disjoint_of_isotopy Hc, disjoint_union_left.2
      ⟨(disjoint_of_isotopy Hc').mono_left hTaU, ?_⟩⟩
    exact (disjoint_union_left.1 hw₁.1).2.mono_right subset_union_right
  obtain ⟨c', Tc, hTc, hTcU, hc', hisoC, hxC, hxC', hwC, hwC'⟩ :=
    exists_fingers_transverse_off hX hXp hwX hw hq.upper (hTa.union hQ₁) hPc₁ (hUA.inter hUa)
      (subset_inter (subset_union_left.trans hPUA) hXUa) ha' hq.lower
      ((disjoint_of_isotopy hisoA').mono_left inter_subset_left)
      ((disjoint_of_isotopy Ha').mono_left inter_subset_right)
  have hXa : Disjoint X (circleSet a') :=
    (disjoint_of_isotopy hisoA).mono_left subset_union_left
  have hXc : Disjoint X (circleSet c') :=
    (disjoint_of_isotopy hisoC).mono_left subset_union_left
  refine ⟨a', c', .of_witness ha' hp.upper hxA hXa (disjoint_union_right.1 hp.disjoint).2 hwA,
    .of_witness ha' hc' (MOV.crosses_symm hxC) hXa hXc hwC.symm,
    .of_witness hq.lower hc' (MOV.crosses_symm hxC') (disjoint_union_right.1 hq.disjoint).1 hXc
      hwC'.symm,
    ⟨Q₀, hQ₀, hw₀.symm, hisoA⟩, ⟨Ta, hTa, hwA, ?_⟩, ⟨Tc, hTc, hwC, ?_⟩, ⟨Q₁, hQ₁, ?_, ?_⟩⟩
  · exact MOV.isSmoothCircleIsotopy_trans
      (isSmoothCircleIsotopy_mono Hc' (union_subset hXUc hTaU))
      (isSmoothCircleIsotopy_mono hisoC (union_subset_union_right X subset_union_left))
  · exact MOV.isSmoothCircleIsotopy_trans
      (MOV.isSmoothCircleIsotopy_symm (isSmoothCircleIsotopy_mono hisoA'
        (union_subset (subset_union_left.trans hPUA) (hTcU.trans inter_subset_left))))
      (isSmoothCircleIsotopy_mono Ha' (union_subset hXUa (hTcU.trans inter_subset_right)))
  · exact hw₁.move (hX.union (hTa.union hQ₁).isClosed)
      (union_subset_union hwX subset_union_right) hisoC
  · exact MOV.isSmoothCircleIsotopy_symm
      (isSmoothCircleIsotopy_mono hisoC (union_subset_union_right X subset_union_right))

/-- **Isotopic inner pairs are related** by a relation that holds for small translates and small
fingers of either family. -/
theorem IsInnerMoveRelation.of_isotopic {R : CirclePair D → CirclePair D → Prop}
    (hR : IsInnerMoveRelation X R) (htr : IsInnerTranslateInvariant X R)
    (hfi : IsInnerFingerInvariant X R) (htr' : IsInnerTranslateInvariant X (swapRel R))
    (hfi' : IsInnerFingerInvariant X (swapRel R)) (hX : IsClosed X) (hXp : IsPreconnected X)
    (hwX : range D.w ⊆ X) (hw : (range D.w).Nonempty) {p q : CirclePair D}
    (hp : IsInnerPair D X p) (hq : IsInnerPair D X q) (Ha : IsSmoothCircleIsotopy X p.1 q.1)
    (Hc : IsSmoothCircleIsotopy X p.2 q.2) : R p q := by
  obtain ⟨a', c', hp₁, hp₂, hp₃, M₁, M₂, M₃, M₄⟩ :=
    exists_inner_segments hX hXp hwX hw hp hq Ha Hc
  have h₁ : R p (a', p.2) := hR.swap.of_innerMove htr' hfi' hX hwX hp.swap hp₁.swap M₁
  have h₂ : R (a', p.2) (a', c') := hR.of_innerMove htr hfi hX hwX hp₁ hp₂ M₂
  have h₃ : R (a', c') (q.1, c') := hR.swap.of_innerMove htr' hfi' hX hwX hp₂.swap hp₃.swap M₃
  have h₄ : R (q.1, c') q := hR.of_innerMove htr hfi hX hwX hp₃ hq M₄
  exact hR.trans (hR.trans (hR.trans h₁ h₂) h₃) h₄

end FarFloer.Sutured.Nodes
