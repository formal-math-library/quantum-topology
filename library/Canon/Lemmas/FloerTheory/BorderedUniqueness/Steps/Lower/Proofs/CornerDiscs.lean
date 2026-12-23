/-
The discs of the two families of a half slide at the complex structure.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.BlockPathData
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Exclusion.AppendWinding
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.PairIndex
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.PairSplit
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.BlockParts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.Swap
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Map

/-!
# Discs at the first vertex of a half slide

Let the two families of a half meet only in two disjoint open places, a left and a right one, and
let marks that a disc avoids see every point outside them.  At the complex structure a disc of the
families that starts at a pair in the two places stays there, so it is a pair of holomorphic
discs of the two pieces.  If right discs have index at least zero, the index of the disc is at
least that of its left part, whose multiplicities it has outside the right place.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.exists_split_cornerDisc`: the splitting.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open BorderedFloer BorderedFloer.Gluing
open Manifold3 (circleSet)
open FarFloer.Based hiding MultiDiagram
open FarFloer.Based.Isotopy (IsDiagramFamily)
open FloerTheory.BorderedUniqueness.Cap
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- A family numbered as the glued lower circles, read by the two pieces of an arc. -/
private theorem append_select {c : Fin (L.genus + H.genus) → Circle → GluedSurface L H}
    (hc : IsDiagramFamily (gluedBased L H) c) (i : Fin 2) :
    IsCurveFamily (Fin.append (leftSelect c i) (cappedSelect c i)) ∧
      (∀ k, range (c (((finSumFinEquiv (m := L.genus) (n := H.genus)).symm.trans
        (pieceLower L H i)) k)) =
          range (Fin.append (leftSelect c i) (cappedSelect c i) k)) ∧
      torus (range ∘ c) =
        torus (range ∘ Fin.append (leftSelect c i) (cappedSelect c i)) := by
  set π := (finSumFinEquiv (m := L.genus) (n := H.genus)).symm.trans (pieceLower L H i)
  have he : c ∘ π = Fin.append (leftSelect c i) (cappedSelect c i) := by
    funext k
    refine Fin.addCases (fun a => ?_) (fun a => ?_) k <;>
      simp only [π, comp_apply, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd, Fin.append_left, Fin.append_right]
  refine ⟨he ▸ Diag.isCurveFamily_of_isSmoothEmbedding (fun k => hc.isSmoothEmbedding _)
    (fun k l hkl => hc.disjoint (π.injective.ne hkl)),
    fun k => congrArg range (congrFun he k), ?_⟩
  rw [← he]
  exact (torus_comp_perm (range ∘ c) π).symm

/-- Windings do not depend on how the places are numbered. -/
private theorem hasWindingAt_of_points_eq {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {n n' : ℕ} (hn : n = n')
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S n)}
    {u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S n')}
    (h : ∀ z, points (u' z) = points (u z)) {p : S} {k : ℤ} (hk : HasWindingAt p u k) :
    HasWindingAt p u' k := by
  subst hn
  rwa [show u' = u from ContinuousMap.ext fun z => SymmetricProductSpace.ext (h z)]

/-- The two parts of a disc of the complex structure are holomorphic. -/
private theorem isHolomorphicDisk_parts {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {dL dR : ℕ} (hdR : 0 < dR) {U V : Set S}
    (hU : IsOpen U) (hV : IsOpen V) (hd : Disjoint U V)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S (dL + dR))}
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S dL)}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S dR)}
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin (dL + dR) → ℂ)
      (complexStructurePath (SymmetricProductSpace S (dL + dR))) u)
    (huvw : ∀ z, u z = Stab.appendTuple (v z, w z)) (hv : ∀ z, ∀ r ∈ points (v z), r ∈ U)
    (hw : ∀ z, ∀ r ∈ points (w z), r ∈ V) :
    IsHolomorphicDisk 𝓘(ℝ, Fin dL → ℂ) (complexStructurePath (SymmetricProductSpace S dL)) v ∧
      IsHolomorphicDisk 𝓘(ℝ, Fin dR → ℂ) (complexStructurePath (SymmetricProductSpace S dR)) w := by
  -- on the block the complex structure is the product of those of the parts
  have hne : ∀ z : SymmetricProductSpace S (dL + dR),
      z ∉ Stab.appendTuple '' coreBox (dL := dL) (dR := dR) univ ∅ := by
    rintro z ⟨⟨q, p⟩, hqp, -⟩
    obtain ⟨f, rfl⟩ := SymmetricProductSpace.mk_surjective p
    exact hqp.2 _ (SymmetricProductSpace.mem_points_mk.2 ⟨⟨0, hdR⟩, rfl⟩)
  have hu' : IsHolomorphicDisk 𝓘(ℝ, Fin (dL + dR) → ℂ) (blockPath hU hV hd (fun _ => 0)
      (complexStructurePath (SymmetricProductSpace S dR))) u :=
    ⟨hu.1, fun z hz => (hu.2 z hz).trans (blockPath_apply_of_notMem (C := univ) (K := ∅) hU hV hd
      (fun _ _ _ _ _ => rfl) (fun x ⟨p, _, hp⟩ => absurd (mem_univ p) hp)
      (MultiplicityPositive.stripCoordinate_mem_Icc hz) (hne _) _).symm⟩
  obtain ⟨hL, hsm, heq⟩ := isHolomorphicDisk_parts_of_blockPath hU hV hd hu' huvw hv hw
  exact ⟨hL, hsm, fun z hz => (heq z hz).trans (Scaling.scaledPath_apply_of_eq (fun _ => rfl) _)⟩

/-- **A disc of the complex structure that vanishes at marks stays in the places** outside which
the marks see every point. -/
private theorem points_subset_of_isWFree {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {n m : ℕ} {A B C : Fin n → Circle → S}
    (hA : IsCurveFamily A) (hB : IsCurveFamily B) (hC : IsCurveFamily C) {O : Set S}
    {w : Fin m → S} (hw : ∀ o, w o ∉ circleSet A ∪ circleSet B ∪ circleSet C)
    (hmeet : ∀ p ∉ O, ∀ᶠ q in 𝓝 p, q ∉ circleSet A ∪ circleSet B ∪ circleSet C →
      ∃ o, q ∈ connectedComponentIn (circleSet A ∪ circleSet B ∪ circleSet C)ᶜ (w o))
    (hmisses : circleSet A ∩ circleSet B ⊆ O) {x y : SymmetricProductSpace S n}
    (hy : y ∈ torus (range ∘ A) ∩ torus (range ∘ B))
    {φ : WhitneyClass (torus (range ∘ A)) (torus (range ∘ B)) x y}
    (hfree : IsWFree (range ∘ A) (range ∘ B) w φ)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S n)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin n → ℂ) (complexStructurePath (SymmetricProductSpace S n))
      (torus (range ∘ A)) (torus (range ∘ B)) x y φ)
    (z : closedBall (0 : ℂ) 1) : ∀ r ∈ points (u z), r ∈ O := by
  intro r hr
  by_contra hrO
  obtain ⟨O', hO', hO'o, hrO'⟩ := eventually_nhds_iff.1 (hmeet r hrO)
  have hAc : ∀ k, IsClosed (range (A k)) := fun k => (isCompact_range (hA.continuous k)).isClosed
  have hBc : ∀ k, IsClosed (range (B k)) := fun k => (isCompact_range (hB.continuous k)).isClosed
  refine notMem_points_of_standard (a := range ∘ A) (b := range ∘ B) ?_ hu hO'o
    (fun _ _ _ _ _ => rfl) ?_ hrO' ?_ z hr
  · simp only [comp_apply, iUnion_union_distrib, compl_union]
    exact (dense_compl_iUnion_range hA).inter_of_isOpen_right (dense_compl_iUnion_range hB)
      (isClosed_iUnion_of_finite hBc).isOpen_compl
  · intro q hq hqa hqb
    have hqX : q ∈ (⋃ k, range (A k) ∪ range (B k))ᶜ := fun hm => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hm
      exact hk.elim (hqa k) (hqb k)
    have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
    have hXo : IsOpen (⋃ k, range (A k) ∪ range (B k))ᶜ :=
      (isClosed_iUnion_of_finite fun k => (hAc k).union (hBc k)).isOpen_compl
    -- a nearby point off all three families is in the region of a mark
    obtain ⟨q', ⟨hq'C, hq'O⟩, hq'u⟩ := (dense_compl_iUnion_range hC).inter_open_nonempty _
      (hXo.connectedComponentIn.inter hO'o) ⟨q, mem_connectedComponentIn hqX, hq⟩
    obtain ⟨o, ho⟩ := hO' q' hq'O fun hm => hm.elim (fun hm => connectedComponentIn_subset _ _ hq'C
      (by simpa only [circleSet, iUnion_union_distrib] using hm)) hq'u
    have hoC : q' ∈ connectedComponentIn (⋃ k, range (A k) ∪ range (B k))ᶜ (w o) := by
      refine connectedComponentIn_mono _ (compl_subset_compl.2 ?_) ho
      rw [iUnion_union_distrib]
      exact subset_union_left
    refine CLS.hasClassMultiplicity_of_mem_connectedComponentIn (a := range ∘ A) (b := range ∘ B)
      hAc hBc ?_ ?_ ((hfree o 0).2 rfl)
    · simpa only [circleSet, iUnion_union_distrib, comp_apply, mem_union] using
        fun hm => hw o (Or.inl hm)
    · show q ∈ connectedComponentIn (⋃ k, range (A k) ∪ range (B k))ᶜ (w o)
      rw [connectedComponentIn_eq hoC, ← connectedComponentIn_eq hq'C]
      exact mem_connectedComponentIn hqX
  · intro hry
    obtain ⟨⟨p, hp, hpe⟩, p', hp', hpe'⟩ := hy
    obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 (hpe.symm ▸ hry)
    obtain ⟨l, hl⟩ := SymmetricProductSpace.mem_points_mk.1 (hpe'.symm ▸ hry)
    exact hrO (hmisses ⟨mem_iUnion.2 ⟨k, hp k⟩, mem_iUnion.2 ⟨l, hl ▸ hp' l⟩⟩)

/-- **The parts of a disc in two places** that starts at a pair of them. -/
private theorem exists_parts {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {dL dR : ℕ} (hdR : 0 < dR) {U V : Set S} (hU : IsOpen U)
    (hV : IsOpen V) (hd : Disjoint U V) {A B : Fin (dL + dR) → Circle → S}
    {a b : Fin dL → Circle → S} {α β : Fin dR → Circle → S}
    (hA : IsCurveFamily (Fin.append a α)) (hB : IsCurveFamily (Fin.append b β))
    (hα : IsCurveFamily α) (hβ : IsCurveFamily β)
    (hTA : torus (range ∘ A) = torus (range ∘ Fin.append a α))
    (hTB : torus (range ∘ B) = torus (range ∘ Fin.append b β))
    {p : SymmetricProductSpace S dL} {q : SymmetricProductSpace S dR}
    (hp : ∀ r ∈ points p, r ∈ U) (hq : ∀ r ∈ points q, r ∈ V)
    (hqT : q ∈ torus (range ∘ α) ∩ torus (range ∘ β)) {x y : SymmetricProductSpace S (dL + dR)}
    (hx : x = Stab.appendTuple (p, q))
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S (dL + dR))}
    (hW : IsWhitneyDisk (torus (range ∘ A)) (torus (range ∘ B)) x y u)
    (hol : IsHolomorphicDisk 𝓘(ℝ, Fin (dL + dR) → ℂ)
      (complexStructurePath (SymmetricProductSpace S (dL + dR))) u)
    (hin : ∀ z, ∀ r ∈ points (u z), r ∈ U ∪ V) :
    ∃ (p' : SymmetricProductSpace S dL) (q' : SymmetricProductSpace S dR)
      (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S dL))
      (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S dR)),
      (y = Stab.appendTuple (p', q') ∧ (∀ r ∈ points p', r ∈ U) ∧ ∀ r ∈ points q', r ∈ V) ∧
      (p' ∈ torus (range ∘ a) ∩ torus (range ∘ b) ∧ q' ∈ torus (range ∘ α) ∩ torus (range ∘ β)) ∧
      ((∀ z, u z = Stab.appendTuple (v z, w z)) ∧ (∀ z, ∀ r ∈ points (v z), r ∈ U) ∧
        ∀ z, ∀ r ∈ points (w z), r ∈ V) ∧
      IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) p p' v ∧
      IsWhitneyDisk (torus (range ∘ α)) (torus (range ∘ β)) q q' w ∧
      IsHolomorphicDisk 𝓘(ℝ, Fin dL → ℂ) (complexStructurePath (SymmetricProductSpace S dL)) v ∧
      IsHolomorphicDisk 𝓘(ℝ, Fin dR → ℂ) (complexStructurePath (SymmetricProductSpace S dR)) w := by
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
  set zb : closedBall (0 : ℂ) 1 := ⟨-Complex.I, by simp⟩
  set zt : closedBall (0 : ℂ) 1 := ⟨Complex.I, by simp⟩
  have hglue : ∀ r : SymmetricProductSpace S dL × SymmetricProductSpace S dR,
      gluePair (OpenPartialHomeomorph.ofSet U hU) r = Stab.appendTuple r := fun r => by
    refine SymmetricProductSpace.ext ?_
    rw [points_gluePair, Stab.points_appendTuple, OpenPartialHomeomorph.ofSet_apply,
      Multiset.map_id]
  obtain ⟨v, w, hvw⟩ := exists_pairSplit (e := OpenPartialHomeomorph.ofSet U hU) (q := (p, q))
    hV hd u hin (z₀ := zb) ⟨hp, hq⟩ ((hW.1 zb rfl).trans (hx.trans (hglue _).symm))
  have heq : ∀ z, u z = Stab.appendTuple (v z, w z) := fun z => (hvw z).2.symm.trans (hglue _)
  obtain ⟨hvb, hwb⟩ : v zb = p ∧ w zb = q :=
    Prod.ext_iff.1 (Stab.injOn_appendTuple hd (x₁ := (v zb, w zb)) ⟨(hvw zb).1.1, (hvw zb).1.2⟩
      (x₂ := (p, q)) ⟨hp, hq⟩ ((heq zb).symm.trans ((hW.1 zb rfl).trans hx)))
  -- the boundary
  have hside : ∀ {D : Fin (dL + dR) → Circle → S} {c : Fin dL → Circle → S}
      {γ : Fin dR → Circle → S}, IsCurveFamily (Fin.append c γ) → IsCurveFamily γ →
      torus (range ∘ D) = torus (range ∘ Fin.append c γ) → ∀ {σ : ℂ}, (σ = 1 ∨ σ = -1) →
      (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → 0 ≤ (σ * z).re → u z ∈ torus (range ∘ D)) →
      q ∈ torus (range ∘ γ) → ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → 0 ≤ (σ * z).re →
        v z ∈ torus (range ∘ c) ∧ w z ∈ torus (range ∘ γ) := by
    intro D c γ hc hγ hT σ hσ huT hqγ z h₁ h₂
    obtain ⟨Z, hZ⟩ := exists_isTorusBlock_append hc hU V
    exact hZ.mem_of_isPreconnected
      (isClosed_torus_of_isCompact fun k => isCompact_range (hγ.continuous k))
      (L := {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (σ * z).re})
      (isPreconnected_halfCircle hσ) (f := v) (g := w) w.continuous (fun z => (hvw z).1)
      (fun z hz => (hvw z).2.symm ▸ hT ▸ huT z hz.1 hz.2)
      (z₀ := zb) (by rcases hσ with rfl | rfl <;> simp [zb]) (hwb.symm ▸ hqγ) ⟨h₁, h₂⟩
  have hlo := hside hA hα hTA (.inl rfl) (fun z h₁ h₂ => hW.2.2.1 z h₁ (by simpa using h₂)) hqT.1
  have hup := hside hB hβ hTB (.inr rfl) (fun z h₁ h₂ => hW.2.2.2 z h₁ (by simpa using h₂)) hqT.2
  have hzt : ‖((zt : closedBall (0 : ℂ) 1) : ℂ)‖ = 1 := by simp [zt]
  obtain ⟨hta, htα⟩ := hlo zt hzt (by simp [zt])
  obtain ⟨htb, htβ⟩ := hup zt hzt (by simp [zt])
  have hbot : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = -Complex.I → z = zb := fun z hz =>
    Subtype.ext hz
  have htop : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = Complex.I → z = zt := fun z hz =>
    Subtype.ext hz
  obtain ⟨hholv, hholw⟩ := isHolomorphicDisk_parts hdR hU hV hd hol heq (fun z => (hvw z).1.1)
    fun z => (hvw z).1.2
  exact ⟨v zt, w zt, v, w, ⟨(hW.2.1 zt rfl).symm.trans (heq zt), (hvw zt).1.1, (hvw zt).1.2⟩,
    ⟨⟨hta, htb⟩, htα, htβ⟩, ⟨heq, fun z => (hvw z).1.1, fun z => (hvw z).1.2⟩,
    ⟨fun z hz => by rw [hbot z hz, hvb], fun z hz => by rw [htop z hz],
      fun z h₁ h₂ => (hlo z h₁ (by simpa using h₂)).1,
      fun z h₁ h₂ => (hup z h₁ (by simpa using h₂)).1⟩,
    ⟨fun z hz => by rw [hbot z hz, hwb], fun z hz => by rw [htop z hz],
      fun z h₁ h₂ => (hlo z h₁ (by simpa using h₂)).2,
      fun z h₁ h₂ => (hup z h₁ (by simpa using h₂)).2⟩,
    hholv, hholw⟩

/-- [CORNER-DISCS] **Discs at the first vertex.**  At the complex structure the discs of the two
families of a half that vanish outside the places split, the right factor of index at least zero
by hypothesis. -/
theorem exists_split_cornerDisc (i : Fin 2) {U V : Set (GluedSurface L H)} (hU : IsOpen U)
    (hV : IsOpen V) (hUV : Disjoint U V)
    {b b' : Fin (L.genus + H.genus) → Circle → GluedSurface L H} (h : IsLowerTriple b b')
    {m : ℕ} {w : Fin m → GluedSurface L H} (hbase : gluedBasepoint L H ∈ range w)
    (hwout : ∀ o, w o ∉ U ∪ V ∧
      w o ∉ circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper)
    (hmeet : ∀ p ∉ V ∪ U, ∀ᶠ q in 𝓝 p,
      q ∉ circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper →
      ∃ o, q ∈ connectedComponentIn
        (circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper)ᶜ (w o))
    (hn : H.genus + L.genus = (gluedBased L H).d)
    (hmisses : circleSet b ∩ circleSet b' ⊆ U ∪ V)
    (hright : ∀ (g g' : (h.piece i).Generator 0 1) (φ : (h.piece i).DiscClass g g'),
      IsWFree (range ∘ cappedSelect b i) (range ∘ cappedSelect b' i) (h.piece i).w φ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin H.genus → ℂ)
        (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface H.genus))
        (torus (range ∘ cappedSelect b i)) (torus (range ∘ cappedSelect b' i)) g.1 g'.1 φ,
      ∃ ν, 0 ≤ ν ∧ IsMaslovIndex (range ∘ cappedSelect b i) (range ∘ cappedSelect b' i) φ ν) :
    let e : OpenPartialHomeomorph (GluedSurface L H) (GluedSurface L H) :=
      OpenPartialHomeomorph.ofSet V hV
    ∀ (gR : (h.piece i).Generator 0 1) (gL : (h.left i).Generator 0 1)
      (g g' : h.glued.Generator 0 1) (φ : h.glued.DiscClass g g'),
      (∀ r ∈ points gR.1, r ∈ V) → (∀ r ∈ points gL.1, r ∈ U) →
      g.1 = castTuple hn (gluePair e (gR.1, gL.1)) →
      IsWFree (S := (gluedBased L H).Surface) (range ∘ b) (range ∘ b') w φ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
        (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d))
        (torus (range ∘ b)) (torus (range ∘ b')) g.1 g'.1 φ, (∃ z z', u z ≠ u z') →
      ∃ (g'R : (h.piece i).Generator 0 1) (g'L : (h.left i).Generator 0 1)
        (φL : (h.left i).DiscClass gL g'L),
        (∀ r ∈ points g'R.1, r ∈ V) ∧ (∀ r ∈ points g'L.1, r ∈ U) ∧
        g'.1 = castTuple hn (gluePair e (g'R.1, g'L.1)) ∧
        (∃ uL, uL ∈ moduliSpace 𝓘(ℝ, Fin L.genus → ℂ)
          (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface L.genus))
          (torus (range ∘ leftSelect b i)) (torus (range ∘ leftSelect b' i)) gL.1 g'L.1 φL) ∧
        (∀ μ ν, IsMaslovIndex (range ∘ h.glued.curve 0) (range ∘ h.glued.curve 1) φ μ →
          IsMaslovIndex (range ∘ (h.left i).curve 0) (range ∘ (h.left i).curve 1) φL ν → ν ≤ μ) ∧
        ∀ q : GluedSurface L H, q ∉ V ∨ q ∈ range w →
          q ∉ circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper → ∀ k,
          HasClassMultiplicity SymmetricProductSpace.mk (range ∘ b) (range ∘ b')
            (id q : (gluedBased L H).Surface) φ k →
          HasClassMultiplicity SymmetricProductSpace.mk (range ∘ leftSelect b i)
            (range ∘ leftSelect b' i) (id q : (gluedBased L H).Surface) φL k := by
  intro e gR gL g g' φ hgR hgL hg hfree u hu _
  obtain ⟨hA, hπA, hTA⟩ := append_select h.fst i
  obtain ⟨hB, hπB, hTB⟩ := append_select h.snd i
  have hcast : ∀ (p : SymmetricProductSpace (GluedSurface L H) H.genus)
      (q : SymmetricProductSpace (GluedSurface L H) L.genus),
      castTuple hn (gluePair e (p, q)) = Stab.appendTuple (q, p) := fun p q => by
    refine SymmetricProductSpace.ext ?_
    rw [points_castTuple, points_gluePair, OpenPartialHomeomorph.ofSet_apply, Multiset.map_id,
      add_comm]
    exact (Stab.points_appendTuple (q, p)).symm
  have hfA : IsCurveFamily (S := (gluedBased L H).Surface) b :=
    Diag.isCurveFamily_of_isSmoothEmbedding h.fst.isSmoothEmbedding h.fst.disjoint
  have hfB : IsCurveFamily (S := (gluedBased L H).Surface) b' :=
    Diag.isCurveFamily_of_isSmoothEmbedding h.snd.isSmoothEmbedding h.snd.disjoint
  have hcfR : IsCurveFamily (S := GluedSurface L H) (cappedSelect b i) :=
    Diag.isCurveFamily_of_isSmoothEmbedding (h.capped_fst i).isSmoothEmbedding
      (h.capped_fst i).disjoint
  have hcfR' : IsCurveFamily (S := GluedSurface L H) (cappedSelect b' i) :=
    Diag.isCurveFamily_of_isSmoothEmbedding (h.capped_snd i).isSmoothEmbedding
      (h.capped_snd i).disjoint
  have hcfL : IsCurveFamily (S := GluedSurface L H) (leftSelect b i) :=
    Diag.isCurveFamily_of_isSmoothEmbedding (h.left_fst i).isSmoothEmbedding
      (h.left_fst i).disjoint
  have hcfL' : IsCurveFamily (S := GluedSurface L H) (leftSelect b' i) :=
    Diag.isCurveFamily_of_isSmoothEmbedding (h.left_snd i).isSmoothEmbedding
      (h.left_snd i).disjoint
  obtain ⟨gT, hgT⟩ := g
  obtain ⟨gT', hgT'⟩ := g'
  subst hg
  -- the disc stays in the two places and splits
  have hin := points_subset_of_isWFree (n := L.genus + H.genus) hfA hfB
    (gluedBased L H).isCurveFamily_upper (fun o => (hwout o).2)
    (fun p hp => hmeet p fun hm => hp hm.symm) hmisses hgT' hfree hu
  obtain ⟨-, hW, rfl, hhol⟩ := hu
  obtain ⟨g'L, g'R, uL, uR, ⟨hye, hg'LU, hg'RV⟩, ⟨hg'L, hg'R⟩, ⟨heq, huU, huV⟩, hWL, hWR,
    hholL, hholR⟩ := exists_parts (cappedBased L H i).d_pos hU hV hUV hA hB hcfR hcfR' hTA hTB
      hgL hgR gR.2 (hcast gR.1 gL.1) hW hhol hin
  -- the right part
  have hbaseR : ∀ z, gluedBasepoint L H ∉ points (uR z) := fun z hm => by
    obtain ⟨o, ho⟩ := hbase
    exact (hwout o).1 (Or.inr (ho ▸ huV z _ hm))
  have hfreeR : IsWFree (range ∘ cappedSelect b i) (range ∘ cappedSelect b' i) (h.piece i).w
      (Quot.mk _ ⟨uR, hWR⟩ : WhitneyClass (torus (range ∘ cappedSelect b i))
        (torus (range ∘ cappedSelect b' i)) gR.1 g'R) := fun o n => by
    have h0 := FloerAnalysis.Stab.hasClassMultiplicity_zero_of_notMem_points hWR
      (p := (h.piece i).w o) hbaseR
    exact ⟨fun hk => DiagramClasses.hasClassMultiplicity_unique
      (fun k hk' => (h.capped_fst i).w_notMem o (mem_iUnion.2 ⟨k, hk'⟩))
      (fun k hk' => (h.capped_snd i).w_notMem o (mem_iUnion.2 ⟨k, hk'⟩)) hk h0, fun e => e ▸ h0⟩
  obtain ⟨νR, hνR0, hνR⟩ := hright gR ⟨g'R, hg'R⟩ _ hfreeR uR
    ⟨ComplexStructurePath.isAlmostComplexPath_smul_I, hWR, rfl, hholR⟩
  refine ⟨⟨g'R, hg'R⟩, ⟨g'L, hg'L⟩, Quot.mk _ ⟨uL, hWL⟩, hg'RV, hg'LU,
    hye.trans (hcast _ _).symm,
    ⟨uL, ComplexStructurePath.isAlmostComplexPath_smul_I, hWL, rfl, hholL⟩, fun μ ν hμ hν => ?_,
    fun q hq hqc k hk => ?_⟩
  · -- the index
    have key : ∀ {x y : SymmetricProductSpace (GluedSurface L H) (L.genus + H.genus)}
        (_ : x = Stab.appendTuple (gL.1, gR.1)) (_ : y = Stab.appendTuple (g'L, g'R))
        (hW' : IsWhitneyDisk (torus (range ∘ b)) (torus (range ∘ b')) x y u),
        IsMaslovIndex (range ∘ b) (range ∘ b')
          (Quot.mk _ ⟨u, hW'⟩ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ b')) x y)
          (ν + νR) := by
      rintro x y rfl rfl hW'
      exact isMaslovIndex_appendTuple hU hV hUV hcfL hcfL' (h.left_crosses i).1 hcfR hcfR'
        (h.capped_crosses i).1 _ _ hπA hπB heq huU huV hWL hWR hW' hν hνR
    have := (DiagramClasses.existsUnique_hasClassMaslovIndex hfA hfB h.crosses _).unique hμ
      (key (hcast _ _) hye hW)
    omega
  · -- the multiplicities
    have hqV : q ∉ V := hq.elim id fun ⟨o, ho⟩ hqV => (hwout o).1 (Or.inr (ho ▸ hqV))
    have hqb : ∀ j, q ∉ range (b j) := fun j hj => hqc (Or.inl (Or.inl (mem_iUnion.2 ⟨j, hj⟩)))
    have hqb' : ∀ j, q ∉ range (b' j) := fun j hj => hqc (Or.inl (Or.inr (mem_iUnion.2 ⟨j, hj⟩)))
    obtain ⟨k', hk'⟩ := CLS.exists_hasClassMultiplicity (fun j => hqb (pieceLower L H i (.inl j)))
      (fun j => hqb' (pieceLower L H i (.inl j))) (Quot.mk _ ⟨uL, hWL⟩ :
        WhitneyClass (torus (range ∘ leftSelect b i)) (torus (range ∘ leftSelect b' i))
          gL.1 g'L)
    have hwind := (CLS.hasClassMultiplicity_iff_hasWindingAt
      (fun j => hqb (pieceLower L H i (.inl j))) (fun j => hqb' (pieceLower L H i (.inl j)))
      hWL).1 hk'
    set u' : C(closedBall (0 : ℂ) 1,
        SymmetricProductSpace (GluedSurface L H) (H.genus + L.genus)) :=
      ⟨fun z => Stab.appendTuple (uR z, uL z),
        Stab.continuous_appendTuple.comp (uR.continuous.prodMk uL.continuous)⟩
    have hu' : HasWindingAt (S := GluedSurface L H) q u' k' :=
      hasWindingAt_appendTuple (fun z => rfl) (fun z hm => hqV (huV z q hm)) (fun z hz hm => by
        rcases le_total 0 (z : ℂ).re with hre | hre
        · obtain ⟨r, hr, he⟩ := hWL.2.2.1 z hz hre
          obtain ⟨j, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 (he.symm ▸ hm)
          exact hqb _ (hr j)
        · obtain ⟨r, hr, he⟩ := hWL.2.2.2 z hz hre
          obtain ⟨j, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 (he.symm ▸ hm)
          exact hqb' _ (hr j)) hwind
    let u₀ : C(closedBall (0 : ℂ) 1,
        SymmetricProductSpace (GluedSurface L H) (L.genus + H.genus)) := u
    have hku : HasWindingAt (S := GluedSurface L H) q u₀ k' :=
      hasWindingAt_of_points_eq (u := u') (Nat.add_comm H.genus L.genus) (fun z =>
        (congrArg points (heq z)).trans <| (Stab.points_appendTuple _).trans
          ((add_comm _ _).trans (Stab.points_appendTuple (uR z, uL z)).symm)) hu'
    obtain rfl : k = k' := ((CLS.hasClassMultiplicity_iff_hasWindingAt
      (S := (gluedBased L H).Surface) hqb hqb' hW).1 hk).unique hku
    exact hk'

end FloerTheory.BorderedUniqueness.Lower

end
