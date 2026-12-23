/-
The discs of index at most one of a long neck.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.DiscSums
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.NeckTriangle

/-!
# The discs of a long neck

A low disc of a long neck is one of index at most one and at most one more than the index of the
torus at its corners.  When its multiplicities are bounded, off boundedly many small squares it is
split, with sum near the cross and no point near a marked one of the torus.

## Main definitions

* `FurtherProofs.NeckTriangles.NeckBigon`: a low disc of a long neck.
* `FurtherProofs.NeckTriangles.NeckBigon.IsSplitAt`: the times at which it is split.

## Main results

* `FurtherProofs.NeckTriangles.NeckBigon.exists_squares`: the squares.
-/

open MeasureTheory Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}

/-- A low disc of a long neck over the generators `x` and `y`: one of index at most one and at most
one more than the index of the torus at its corners. -/
structure NeckBigon (S : TripleSetup Δ J K V T) (B : ℝ) (C : ℝ≥0)
    (O : Set (SymmetricProductSpace D.Surface D.d)) (ρ t : ℝ) {i j : Fin 3}
    (x y : D.Generator i j) where
  /-- The families are in order. -/
  lt : i < j
  /-- The cut-off of the torus. -/
  χ : AngleTorus → ℝ
  /-- The coordinate. -/
  c : BoundaryCoordinates D.Surface 1
  /-- Its image is the disc of radius four. -/
  target : (c.coord 0).target = ball 0 4
  /-- It avoids the circles and the basepoints. -/
  disjoint : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)
  /-- The cut-off of the neck. -/
  β : ℂ → ℝ
  /-- The data of the model. -/
  data : MultiAnalyticData (modelMultiDiagram D c target disjoint T.isTorusSystem)
  /-- The paths. -/
  path : Fin 3 → Fin 3 → (modelMultiDiagram D c target disjoint T.isTorusSystem).PathOn
  /-- The family. -/
  family : (modelMultiDiagram D c target disjoint T.isTorusSystem).FamilyOn
  /-- The map from the product with the torus. -/
  Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))
  /-- They form a long neck. -/
  isNeckTriple : IsNeckTriple S B C O ρ t χ c target disjoint β data path family Θ
  /-- The points of the torus at the corners. -/
  corner : Fin 2 → AngleTorus
  /-- The first corner. -/
  x' : (modelMultiDiagram D c target disjoint T.isTorusSystem).Generator i j
  /-- The second corner. -/
  y' : (modelMultiDiagram D c target disjoint T.isTorusSystem).Generator i j
  /-- The first corner is over `x`. -/
  x'_eq : x'.1 = gluePoint (oldMap c) (x.1, newMap c (corner 0))
  /-- The second corner is over `y`. -/
  y'_eq : y'.1 = gluePoint (oldMap c) (y.1, newMap c (corner 1))
  /-- The class. -/
  φ' : (modelMultiDiagram D c target disjoint T.isTorusSystem).DiscClass x' y'
  /-- The index. -/
  index : ℤ
  /-- It is the index of the class. -/
  isMaslovIndex : IsMaslovIndex
    (range ∘ (modelMultiDiagram D c target disjoint T.isTorusSystem).curve i)
    (range ∘ (modelMultiDiagram D c target disjoint T.isTorusSystem).curve j) φ' index
  /-- It is at most one. -/
  index_le_one : index ≤ 1
  /-- It is at most one more than that of the torus. -/
  index_le : index ≤ 1 + T.discIndex i j (corner 0) (corner 1)
  /-- The disc. -/
  u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))
  /-- It is holomorphic. -/
  mem : u ∈ moduliSpace
    𝓘(ℝ, Fin (modelMultiDiagram D c target disjoint T.isTorusSystem).d → ℂ) (path i j)
    (torus (range ∘ (modelMultiDiagram D c target disjoint T.isTorusSystem).curve i))
    (torus (range ∘ (modelMultiDiagram D c target disjoint T.isTorusSystem).curve j)) x'.1 y'.1 φ'

namespace NeckBigon

variable {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0}
  {O : Set (SymmetricProductSpace D.Surface D.d)} {ρ t : ℝ} {i j : Fin 3} {x y : D.Generator i j}
  (X : NeckBigon S B C O ρ t x y)

/-- The multi-diagram of the model. -/
abbrev model : MultiDiagram 3 := modelMultiDiagram D X.c X.target X.disjoint T.isTorusSystem

/-- The sum in the torus along the disc. -/
def sum (z : ℝ × ℝ) : AngleTorus :=
  torusSum (pinchMap X.c (neckFunction S.coord X.β (t ^ 20))) (stripForm X.u z)

/-- At the time `z` the disc is split, with sum near the cross and no point near a marked one of the
torus. -/
structure IsSplitAt (z : ℝ × ℝ) : Prop where
  /-- It is split. -/
  split : stripForm X.u z ∈ splitTuples X.c S.coord t D.d
  /-- The sum is near the cross. -/
  near : X.sum z ∈ crossNbhd (1 / 2)
  /-- No point is near a marked one. -/
  notMem : ∀ e ∈ markDiscs T.mark ρ, newMap X.c e ∉ points (stripForm X.u z)

/-- The disc solves the equation of its path on the strip. -/
theorem isStripSolution :
    IsStripSolution (torus (range ∘ X.model.curve j)) (torus (range ∘ X.model.curve i))
      (fun z => X.path i j z.1) univ (stripForm X.u) :=
  X.isNeckTriple.isStripSolution_stripForm X.lt X.mem

/-- The tuples on the edges have a point on the circles of the torus. -/
theorem isEdgeTuple {r : ℝ} (hr : r = 0 ∨ r = 1) (s : ℝ) :
    IsEdgeTuple X.c S.coord (⋃ i, range (T.circle i)) (stripForm X.u (r, s)) := by
  rcases hr with rfl | rfl
  exacts [(S.isEdgeTuple (X.isStripSolution.edge_zero s (mem_univ _))).imp fun e he =>
    ⟨mem_iUnion.2 ⟨j, he.1⟩, he.2⟩, (S.isEdgeTuple (X.isStripSolution.edge_one s (mem_univ _))).imp
    fun e he => ⟨mem_iUnion.2 ⟨i, he.1⟩, he.2⟩]

variable {g : ModelSurface X.c → ℤ}
  (hg : IsDomain (range ∘ X.model.curve i) (range ∘ X.model.curve j) X.φ' g) {M : ℕ}
  (hM : ∀ p ∈ offCurves (range ∘ X.model.curve i) (range ∘ X.model.curve j), g p ≤ M)

include hg hM

/-- **The squares.**  If the logarithms of the parameters are large, off boundedly many small
squares the disc is split, with sum near the cross and no point near a marked one of the torus. -/
theorem exists_squares (hT : T.IsThin) {b : ℝ} (hb : 0 < b) (hTb : T.HasSmallBigons b)
    (hb4 : 2 * b ≤ (1 - Real.cos (1 / 4)) / 2) {δ δ' r I : ℝ} (hI0 : 0 ≤ I)
    (hbump : ∀ n : ℕ, n = 12 ∨ n = 3 → ∃ ψ : ModelSurface X.c → ℝ,
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ψ ∧ (∀ p, 0 ≤ ψ p) ∧
      tsupport ψ ⊆ neckBand X.c S.coord (t ^ (n + 1)) (t ^ (n - 1)) ∧
      (∀ p ∈ neckCircle X.c S.coord (t ^ n), 1 ≤ ψ p) ∧
      ∫⁻ z in ((oldMap X.c).symm ≫ₕ S.coord.coord 0) ''
          neckBand X.c S.coord (t ^ (n + 1)) (t ^ (n - 1)),
        ENNReal.ofReal (sqGrad (ψ ∘ ((oldMap X.c).symm ≫ₕ S.coord.coord 0).symm) z) ≤
          ENNReal.ofReal I)
    {R : ℝ} (hR : R ≤ T.radius) (hRπ : R ≤ Real.pi) (hρ : 0 < ρ) (hρR : ρ < R)
    (hmark : ∀ i, ∃ ψ : ModelSurface X.c → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ψ ∧ (∀ p, 0 ≤ ψ p) ∧
      tsupport ψ ⊆ torusDisc X.c (T.mark i) R ∧
      (∀ w ∈ closedBall (T.mark i) ρ, 1 ≤ ψ (newMap X.c (AngleTorus.proj w))) ∧
      ∫⁻ y in chartAt ℂ (newMap X.c (AngleTorus.proj (T.mark i))) '' torusDisc X.c (T.mark i) R,
        ENNReal.ofReal
          (sqGrad (ψ ∘ (chartAt ℂ (newMap X.c (AngleTorus.proj (T.mark i)))).symm) y) ≤
          ENNReal.ofReal I)
    (hr : 0 < r) (hr1 : r ≤ 1) (hδ' : 0 < δ') (hδ'r : (4 * (2 * M : ℕ) + 5) * δ' ≤ r)
    (hrδ : 2 * r ≤ δ) (hIδ : 16 * ((D.d + 1 : ℕ) * M * I) < δ')
    (hA : (C : ℝ) * t * (C * M) < 1 / 2)
    (hA' : 2 ^ 18 * ((C : ℝ) * t * (C * M)) < r * (1 - Real.cos (1 / 4)) ^ 8) :
    ∃ Z : Fin ((2 + T.size) * M) → ℝ × ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z ∈ farFrom Z δ →
      X.IsSplitAt z := by
  have hN := X.isNeckTriple
  have hC := hN.toIsNeckCoordinate
  have ht := hC.pos
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have := compactSpace_modelSurface X.c hC.shrunk.target
  obtain ⟨-, ⟨E, hE, -, hnd⟩, -⟩ := exists_strip_facts (D := X.model.pair i j X.lt.ne)
    (X.data.pairData i j X.lt.ne) (hN.path i j X.lt) X.mem
  have hopen : Pinch.openStrip ⊆ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
    prod_mono Ioo_subset_Icc_self subset_rfl
  have hdiag : {z ∈ Pinch.openStrip | ¬ (points (stripForm X.u z)).Nodup}.Countable :=
    (hE.subset fun z hz => by_contra fun h => hz.2 (hnd z (hopen hz.1) h)).countable
  have hvc := StripDisc.continuousOn_stripForm X.u
  have hv : IsStripSolution univ univ (fun z => X.path i j z.1) Pinch.openStrip (stripForm X.u) :=
    have h := X.isStripSolution.mono (isOpen_Ioo.prod isOpen_univ) (subset_univ Pinch.openStrip)
    ⟨h.isOpen, h.contMDiffOn, h.equation, fun _ _ => mem_univ _, fun _ _ => mem_univ _⟩
  have hsq : ∀ z ∈ Pinch.openStrip, ∀ (y) (ξ : Fin (D.d + 1) → ℂ),
      X.path i j z.1 y (X.path i j z.1 y ξ) = -ξ := fun z hz =>
    (X.data.pairData i j X.lt.ne).sq_apply_of_isPath (hN.path i j X.lt) _ (hopen hz).1
  have hJ : ∀ z ∈ Pinch.openStrip, IsMarkedStructure S.coord C X.χ O T.mark T.radius t X.c X.β
      X.data.metric X.Θ (J i j z.1) (X.path i j z.1) := fun z hz =>
    hN.structure_path i j X.lt z.1 (hopen hz).1
  -- the counts
  obtain ⟨q₁, hq₁⟩ := hC.nonempty_neckCircle (m := 12) (by norm_num)
  obtain ⟨q₂, hq₂⟩ := hC.nonempty_neckCircle (m := 3) (by norm_num)
  have hle : ∀ {p : ModelSurface X.c} {s : Set (ℝ × ℝ)}, p ∉ circleUnion X.model →
      s.Finite ∧ (s.ncard : ℤ) ≤ g p → s.Finite ∧ s.ncard ≤ M := fun hp h =>
    ⟨h.1, by exact_mod_cast h.2.trans (hM _ (mem_offCurves_of_notMem_circleUnion hp))⟩
  have hcount : ∀ p ∈ neckBand X.c S.coord (t ^ 15) (t ^ 10) ∪ neckBand X.c S.coord (t ^ 4) 2,
      {z ∈ Pinch.openStrip | p ∈ points (stripForm X.u z)}.Finite ∧
      {z ∈ Pinch.openStrip | p ∈ points (stripForm X.u z)}.ncard ≤ M := fun p hp => by
    refine hle ?_ (hN.ncard_disc_band_le X.lt X.mem hg hp)
    obtain ⟨q, ⟨hq, hqs, -⟩, rfl⟩ | ⟨q, ⟨hq, hqs, -⟩, rfl⟩ := hp <;>
    exact oldMap_notMem_circleUnion T.isTorusSystem hq
      (disjoint_left.1 (S.disjoint.mono_right subset_union_left) hqs)
  have hdiscm : ∀ i, ∀ w ∈ ball (T.mark i) R, AngleTorus.proj w ∈ markDiscs T.mark (2 * T.radius) :=
    fun i w hw => ⟨w, mem_iUnion.2 ⟨i, ball_subset_closedBall
      (ball_subset_ball (by linarith [T.radius_pos]) hw)⟩, rfl⟩
  have hcountm : ∀ i, ∀ p ∈ torusDisc X.c (T.mark i) R,
      {z ∈ Pinch.openStrip | p ∈ points (stripForm X.u z)}.Finite ∧
      {z ∈ Pinch.openStrip | p ∈ points (stripForm X.u z)}.ncard ≤ M := fun a p hp => by
    refine hle ?_ (hN.ncard_disc_mark_le X.lt X.mem hg (hρ.trans hρR) hR hRπ hp)
    obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hp
    exact newMap_notMem_circleUnion T (hdiscm a w hw)
  set Y : Set (ℝ × ℝ) := {z ∈ Pinch.openStrip | q₁ ∈ points (stripForm X.u z)} ∪
      {z ∈ Pinch.openStrip | q₂ ∈ points (stripForm X.u z)} ∪
      ⋃ i, {z ∈ Pinch.openStrip | newMap X.c (AngleTorus.proj (T.mark i)) ∈
        points (stripForm X.u z)} with hY
  obtain ⟨hf₁, hc₁⟩ := hcount q₁ (hC.neckCircle_subset_neckBand (Or.inl rfl) hq₁)
  obtain ⟨hf₂, hc₂⟩ := hcount q₂ (hC.neckCircle_subset_neckBand (Or.inr rfl) hq₂)
  have hm := fun i => hcountm i _ ⟨_, ⟨T.mark i, mem_ball_self (hρ.trans hρR), rfl⟩, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : Fin ((2 + T.size) * M) → ℝ × ℝ, Y ⊆ range Z := by
    refine exists_subset_range_of_ncard_le
      ((hf₁.union hf₂).union (finite_iUnion fun i => (hm i).1)) ?_
    refine (ncard_union_le _ _).trans ((add_le_add (ncard_union_le _ _)
      (ncard_iUnion_le_of_fintype _)).trans ?_)
    have h := Finset.sum_le_card_nsmul Finset.univ _ M fun i _ => (hm i).2
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
    rw [add_mul, two_mul]
    exact add_le_add (add_le_add hc₁ hc₂) h
  refine ⟨Z, fun z hz hfar => ?_⟩
  have hfarY : ∀ w ∈ Y, δ < dist z w := fun w hw => by
    obtain ⟨i, rfl⟩ := hZ hw
    exact hfar i
  obtain ⟨L, hL, ⟨P, hP, hLd⟩, hdir, hoff⟩ :=
    hN.exists_disc_lift X.lt X.mem hg hM hb hTb X.x'_eq X.y'_eq
  have hA0 : 0 ≤ (C : ℝ) * t * (C * M) := by positivity
  have hcos : 1 - Real.cos (1 / 4) ≤ 1 := by
    linarith [Real.cos_nonneg_of_mem_Icc (x := 1 / 4) ⟨by linarith [Real.pi_gt_three],
      by linarith [Real.pi_gt_three]⟩]
  have hif : (if T.discIndex i j (X.corner 0) (X.corner 1) ≤ 0 then 0 else 2 * b) ≤ 2 * b := by
    split_ifs <;> linarith
  have hLz : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), AngleTorus.proj (stripForm L z) = X.sum z :=
    fun z hz => by
      rw [stripForm_eq_apply L hz, hL, sum, stripForm_eq_apply X.u hz]
  obtain ⟨h1, h2⟩ := hC.split_and_near_of_far (J := fun z => J i j z.1)
    (J' := fun z => X.path i j z.1) (fun z hz => (hJ z hz).toIsNeckStructure) hvc hv
    (fun z hz ξ => hsq z hz _ ξ) hdiag
    (fun s => ⟨X.isEdgeTuple (Or.inl rfl) s, X.isEdgeTuple (Or.inr rfl) s⟩)
    hcount hI0 hbump hq₁ hq₂ hr hr1 hδ' hδ'r hrδ hIδ (F := stripForm L) (P := P)
    (StripDisc.continuousOn_stripForm L) hP hLd hLz
    (fun w hw => (mem_iUnion.1 hw).elim fun i hi => hT.crossFunction_le i w hi)
    (by split_ifs <;> positivity) hdir (by linarith) hA0
    ((lintegral_mono_set (inter_subset_inter_right _ fun z hz => hb4.trans hz)).trans hoff) hA' hz
    fun w hw h => hfarY w (Or.inl (h.imp (fun h => ⟨hw, h⟩) fun h => ⟨hw, h⟩))
  refine ⟨h1, h2, ?_⟩
  rintro _ ⟨w, hw, rfl⟩ hwz
  obtain ⟨a, ha⟩ := mem_iUnion.1 hw
  obtain ⟨ψ, a1, a2, a3, a4, a5⟩ := hmark a
  have hpt : ∀ {l : Fin 3} {y : SymmetricProductSpace (ModelSurface X.c) (D.d + 1)},
      y ∈ torus (S := ModelSurface X.c) (range ∘ X.model.curve l) → ∀ p ∈ points y,
      p ∉ torusDisc X.c (T.mark a) R := by
    rintro l _ ⟨q, hq, rfl⟩ p hp ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨k, hk⟩ := mem_points_mk.1 hp
    exact newMap_notMem_circleUnion (hc := X.target) (hdis := X.disjoint) T (hdiscm a w hw)
      (mem_iUnion.2 ⟨l, mem_iUnion.2 ⟨k, hk ▸ hq k⟩⟩)
  obtain ⟨w', hw', hmw, hd⟩ := hC.exists_near_disc_time (J := fun z => J i j z.1)
    (J' := fun z => X.path i j z.1) (fun z hz => (hJ z hz).toIsNeckStructure) hvc hv
    (fun z hz ξ => hsq z hz _ ξ) hdiag (hρ.trans hρR) hRπ hρ hρR
    (fun w hw => crossNbhd_mono (by norm_num) (T.markDiscs_subset (hdiscm a w hw)))
    (fun z hz y hy hyU => hN.path_eq_I_of_mem_torusDisc X.lt hR (hopen hz).1 hy hyU)
    (fun s => ⟨hpt (X.isStripSolution.edge_zero s (mem_univ _)),
      hpt (X.isStripSolution.edge_one s (mem_univ _))⟩) (hcountm a) a1 a2 a3 a4 hI0 a5 hδ'
    (by nlinarith) hIδ hz ha hwz
  have h3 := hfarY w' (Or.inr (mem_iUnion.2 ⟨a, hw', hmw⟩))
  nlinarith

end NeckBigon

end FurtherProofs.NeckTriangles

end
