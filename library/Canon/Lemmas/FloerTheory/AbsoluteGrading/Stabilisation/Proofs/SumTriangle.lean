/-
A class of triangles of the sum with a handle over a class of the old triple.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.TriangleTranslate
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.Jumps
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.Triple
import Canon.Lemmas.FloerTheory.GradingAgreement.DualTriangle
import Canon.Lemmas.FloerAnalysis.CLS.TriangleFromArcs

/-!
# Triangles of the sum with a handle

The circles of a handle have a class of triangles on the torus; its domain, less the value at the
puncture, vanishes next to the puncture.  Glued to the domain of a class of the old triple, it
is up to a constant the domain of a class of the sum whose angles are the old ones with those of
the handle appended.

## Main results

* `FloerTheory.AbsoluteGrading.exists_isTriangleDomain_of_isDualPair`: classes of a dual triple.
* `FloerTheory.AbsoluteGrading.IsHandleTriple.exists_torusDomain`: the class on the torus.
* `FloerTheory.AbsoluteGrading.IsHandleSetting.exists_sumTriangle`: the class on the sum.
-/

open Set Function Filter Metric Topology Manifold3 FloerAnalysis FloerAnalysis.Surgery
  FloerAnalysis.Stab HeegaardFloer HeegaardFloer.CurveFamily SymmetricProductSpace
open FloerTheory.GradingAgreement (IsDualPair exists_angles_triple)

noncomputable section

namespace FloerTheory.AbsoluteGrading

/-- **A class with any three corners** of a triple whose last two systems are dual, with its
domain and angles. -/
theorem exists_isTriangleDomain_of_isDualPair {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b c : Fin d → Circle → S} {z : S} (hd : 0 < d)
    (hT : IsPointedTriple a b c z) (h : IsDualPair b c) {x y v : SymmetricProductSpace S d}
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hy : y ∈ torus (range ∘ b) ∩ torus (range ∘ c))
    (hv : v ∈ torus (range ∘ a) ∩ torus (range ∘ c)) :
    ∃ (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
      (f : S → ℤ) (O : TriangleAngles d), IsTriangleDomain ψ f O ∧
      ∀ w ∈ offTriple a b c, ∀ w' ∈ connectedComponentIn (offTriple a b c) w, f w' = f w := by
  have := hT.1.compactSpace
  have := hT.1.pathConnectedSpace
  obtain ⟨hS, ha, hb, hc, -⟩ := id hT
  obtain ⟨sa, ea, sb, eb, sc, ec, e₁, e₂, e₃, e₄, e₅, e₆, hsum⟩ := exists_angles_triple
    ha.isCurveFamily.continuous hb.isCurveFamily.continuous hc.isCurveFamily.continuous
    (h.exists_degree_eq_sum hS hb hc) hx hy hv
  obtain ⟨ψ, f, hf, hm, hA, hC, hB⟩ := exists_triangleClass_of_arcs hS
    (show 2 ≤ d ∨ (d = 1 ∧ d ≤ 1) by omega) ha.isCurveFamily hb.isCurveFamily hc.isCurveFamily
    e₁ e₂ e₃ e₄ e₅ e₆ hsum
  exact ⟨ψ, f, ⟨sa, ea, sc, ec, sb, eb⟩, ⟨hm, hA, hC, hB⟩, hf⟩

/-- A jump is not changed by a constant. -/
theorem hasJump_sub_const {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {f : S → ℤ}
    {γ : Circle → S} {θ : ℝ} {n : ℤ} (k : ℤ) (h : HasJump (fun q => f q + k) γ θ n) :
    HasJump f γ θ n := by
  filter_upwards [h] with ε hε
  simpa [add_sub_add_right_eq_sub] using hε

variable {δ : Fin 3 → Circle → AngleTorus}

/-- **The class on the torus**: the circles of a handle have a class of triangles whose domain is,
up to a constant, a function that vanishes next to the puncture. -/
theorem IsHandleTriple.exists_torusDomain (hδ : IsHandleTriple δ) :
    ∃ (x y v : SymmetricProductSpace AngleTorus 1)
      (ψ : TriangleClass (torus (range ∘ fun _ : Fin 1 => δ 0))
        (torus (range ∘ fun _ : Fin 1 => δ 1)) (torus (range ∘ fun _ : Fin 1 => δ 2)) x y v)
      (η : AngleTorus → ℤ) (H : TriangleAngles 1) (κ : ℤ),
      IsTriangleDomain ψ (fun q => η q + κ) H ∧
      (∀ p ∉ range (δ 0) ∪ range (δ 1) ∪ range (δ 2), ∀ᶠ q in 𝓝 p, η q = η p) ∧
      ∀ p ∈ (torusCoordinates.coord 0).source, η p = 0 := by
  have hT := hδ.isPointedTriple
  obtain ⟨-, ha, hb, hc, -, -, hbc, -⟩ := id hT
  have hdual : IsDualPair (fun _ : Fin 1 => δ 1) (fun _ => δ 2) :=
    ⟨fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ => hδ.meet_once 1 2 (by decide),
      hbc⟩
  have hpt : ∀ i j : Fin 3, i ≠ j → ∃ w : SymmetricProductSpace AngleTorus 1,
      w ∈ torus (range ∘ fun _ : Fin 1 => δ i) ∩ torus (range ∘ fun _ : Fin 1 => δ j) := by
    intro i j hij
    obtain ⟨p, hp⟩ := hδ.meet_once i j hij
    have hp' : p ∈ range (δ i) ∩ range (δ j) := hp.symm ▸ rfl
    exact ⟨SymmetricProductSpace.mk fun _ => p, ⟨_, fun _ => hp'.1, rfl⟩, ⟨_, fun _ => hp'.2, rfl⟩⟩
  obtain ⟨x, hx⟩ := hpt 0 1 (by decide)
  obtain ⟨y, hy⟩ := hpt 1 2 (by decide)
  obtain ⟨v, hv⟩ := hpt 0 2 (by decide)
  obtain ⟨ψ, f, H, hH, hf⟩ := exists_isTriangleDomain_of_isDualPair Nat.one_pos hT hdual hx hy hv
  have hset : offTriple (fun _ : Fin 1 => δ 0) (fun _ => δ 1) (fun _ => δ 2) =
      (range (δ 0) ∪ range (δ 1) ∪ range (δ 2))ᶜ := by
    simp only [offTriple, circleSet, iUnion_const]
  refine ⟨x, y, v, ψ, fun q => f q - f torusCenter, H, f torusCenter, by simpa using hH,
    fun p hp => ?_, fun p hp => sub_eq_zero.2 ?_⟩
  · have hcl : ∀ i, IsClosed (range (δ i)) := fun i =>
      (isCompact_range ((Circle.isCoveringMap_exp.isQuotientMap
        Circle.exp_surjective).continuous_iff.2 (hδ.contMDiff i).continuous)).isClosed
    rw [hset] at hf
    filter_upwards [HS.eventually_eq_of_components (((hcl 0).union (hcl 1)).union (hcl 2)) hf hp]
      with q hq
    rw [hq]
  · have hsub : (torusCoordinates.coord 0).source ⊆
        offTriple (fun _ : Fin 1 => δ 0) (fun _ => δ 1) (fun _ => δ 2) := by
      rw [hset]
      rintro q hq ((⟨t, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩) <;> exact hδ.notMem _ t hq
    have hz := torusCoordinates.point_mem 0
    exact hf _ (hsub hz) p
      ((isPreconnected_coord_source torusCoordinates_target).subset_connectedComponentIn hz hsub
        hp)

variable {D : PointedDiagram} {C : BoundaryCoordinates D.Surface 1} {z : D.Surface}
  {a b c : Fin D.d → Circle → D.Surface}

/-- The tuples of two sum families at angles with one point each on the old and on the new part
agree. -/
theorem mk_modelCircles_congr {g g' : Fin D.d → Circle → D.Surface} {s s' : Fin D.d → ℝ}
    {e e' : Circle → AngleTorus} {s₀ s₀' : ℝ}
    (h : (SymmetricProductSpace.mk fun k => g k (Circle.exp (s k))) =
      SymmetricProductSpace.mk fun k => g' k (Circle.exp (s' k)))
    (h₀ : e (Circle.exp s₀) = e' (Circle.exp s₀')) :
    (SymmetricProductSpace.mk fun k =>
      modelCircles D C g e k (Circle.exp ((Fin.snoc s s₀ : Fin (D.d + 1) → ℝ) k))) =
      SymmetricProductSpace.mk fun k =>
        modelCircles D C g' e' k (Circle.exp ((Fin.snoc s' s₀' : Fin (D.d + 1) → ℝ) k)) := by
  have h' := congrArg (fun w => (points w).map (oldMap C)) h
  simp only [points_mk, Multiset.map_coe, List.map_ofFn] at h'
  refine SymmetricProductSpace.ext ?_
  simp only [points_mk, List.ofFn_succ', List.concat_eq_append, ← Multiset.coe_add, modelCircles,
    Fin.snoc_castSucc, Fin.snoc_last, Function.comp_apply, h₀]
  exact congrArg (· + _) h'

/-- **The class on the sum**: the domain of a class of the old triple glued to that of the handle
is, up to a constant, the domain of a class of the sum at the appended angles. -/
theorem IsHandleSetting.exists_sumTriangle (hs : IsHandleSetting C z a b c δ)
    {x y v : SymmetricProductSpace D.Surface D.d}
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}
    {f : D.Surface → ℤ} {O : TriangleAngles D.d} (h : IsTriangleDomain ψ f O)
    (hf : ∀ w ∈ offTriple a b c, ∀ w' ∈ connectedComponentIn (offTriple a b c) w, f w' = f w)
    {x₁ y₁ v₁ : SymmetricProductSpace AngleTorus 1}
    {ψ₁ : TriangleClass (torus (range ∘ fun _ : Fin 1 => δ 0))
      (torus (range ∘ fun _ : Fin 1 => δ 1)) (torus (range ∘ fun _ : Fin 1 => δ 2)) x₁ y₁ v₁}
    {η : AngleTorus → ℤ} {H : TriangleAngles 1} {κ₁ : ℤ}
    (hH : IsTriangleDomain ψ₁ (fun q => η q + κ₁) H)
    (hη : ∀ p ∉ range (δ 0) ∪ range (δ 1) ∪ range (δ 2), ∀ᶠ q in 𝓝 p, η q = η p)
    (hη₀ : ∀ p ∈ (torusCoordinates.coord 0).source, η p = 0) :
    ∃ (x' y' v' : SymmetricProductSpace (ModelSurface C) (D.d + 1))
      (ψ' : TriangleClass (torus (range ∘ modelCircles D C a (δ 0)))
        (torus (range ∘ modelCircles D C b (δ 1))) (torus (range ∘ modelCircles D C c (δ 2)))
        x' y' v') (κ : ℤ),
      IsTriangleDomain ψ' (fun q => handleDomain C f η q + κ) (O.snoc H) := by
  obtain ⟨hS, ha, hb, hc, -⟩ := id hs.triple
  have := hS.compactSpace
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ _
  have hfC : ∀ p ∈ (C.coord 0).source, f p = f (C.point 0) := by
    have hz : z ∈ offTriple a b c :=
      connectedComponentIn_nonempty_iff.1 ⟨_, hs.subset (C.point_mem 0)⟩
    exact fun p hp =>
      (hf z hz p (hs.subset hp)).trans (hf z hz _ (hs.subset (C.point_mem 0))).symm
  have hna := fun i t => (hs.notMem_source i t).1
  have hnb := fun i t => (hs.notMem_source i t).2.1
  have hnc := fun i t => (hs.notMem_source i t).2.2
  -- the glued function is constant on the regions of the sum
  have hconst : ∀ w ∈ offTriple (modelCircles D C a (δ 0)) (modelCircles D C b (δ 1))
      (modelCircles D C c (δ 2)), ∀ w' ∈ connectedComponentIn (offTriple (modelCircles D C a (δ 0))
        (modelCircles D C b (δ 1)) (modelCircles D C c (δ 2))) w,
        handleDomain C f η w' = handleDomain C f η w := by
    refine fun w _ w' hw => eq_of_forall_eventually_eq (fun p hp => ?_) hw
    have hcl : ∀ {g : Fin D.d → Circle → D.Surface}, IsAttachingFamily g z →
        IsClosed (circleSet g) := fun hg =>
      isClosed_iUnion_of_finite fun i => (isCompact_range (hg.1 i).isEmbedding.continuous).isClosed
    refine eventually_handleDomain_eq hfC hη₀ (A := circleSet a ∪ circleSet b ∪ circleSet c)
      (B := range (δ 0) ∪ range (δ 1) ∪ range (δ 2))
      (fun r hr => HS.eventually_eq_of_components (((hcl ha).union (hcl hb)).union (hcl hc)) hf hr)
      hη ?_
    simp only [offTriple, circleSet_modelCircles, mem_compl_iff, image_union, mem_union] at hp ⊢
    tauto
  -- the corners
  have hnew : ∀ {i j : Fin 3} {s t : Fin 1 → ℝ} {w : SymmetricProductSpace AngleTorus 1},
      SymmetricProductSpace.mk (fun k => (fun _ : Fin 1 => δ i) k (Circle.exp (s k))) = w →
      SymmetricProductSpace.mk (fun k => (fun _ : Fin 1 => δ j) k (Circle.exp (t k))) = w →
      δ i (Circle.exp (s 0)) = δ j (Circle.exp (t 0)) := by
    intro i j s t w e₁ e₂
    obtain ⟨σ, hσ⟩ := (mk_eq_mk_iff _ _).1 (e₂.trans e₁.symm)
    simpa [Subsingleton.elim (σ 0) 0] using congrFun hσ 0
  have hx := mk_modelCircles_congr (C := C) (h.edgeA.start.trans h.edgeB.finish.symm)
    (hnew hH.edgeA.start hH.edgeB.finish)
  have hv := mk_modelCircles_congr (C := C) (h.edgeC.start.trans h.edgeA.finish.symm)
    (hnew hH.edgeC.start hH.edgeA.finish)
  have hy := mk_modelCircles_congr (C := C) (h.edgeB.start.trans h.edgeC.finish.symm)
    (hnew hH.edgeB.start hH.edgeC.finish)
  -- the edges
  have hset : ∀ i, circleSet (fun _ : Fin 1 => δ i) = range (δ i) := fun i => iUnion_const _
  have hA : HasEdgeEnds (handleDomain C f η) (modelCircles D C a (δ 0))
      (circleSet (modelCircles D C b (δ 1)) ∪ circleSet (modelCircles D C c (δ 2)))
      _ _ (O.snoc H).startA (O.snoc H).endA :=
    ⟨rfl, rfl, fun k θ hk => hasEdgeEnds_handleDomain hs.target hfC hη₀ hna (hs.handle.notMem 0)
      h.edgeA.jump (fun θ hθ => hasJump_sub_const κ₁
        (hH.edgeA.jump 0 θ (by rwa [hset, hset]))) k θ hk⟩
  have hC : HasEdgeEnds (handleDomain C f η) (modelCircles D C c (δ 2))
      (circleSet (modelCircles D C a (δ 0)) ∪ circleSet (modelCircles D C b (δ 1)))
      _ _ (O.snoc H).startC (O.snoc H).endC :=
    ⟨hv, rfl, fun k θ hk => hasEdgeEnds_handleDomain hs.target hfC hη₀ hnc (hs.handle.notMem 2)
      h.edgeC.jump (fun θ hθ => hasJump_sub_const κ₁
        (hH.edgeC.jump 0 θ (by rwa [hset, hset]))) k θ hk⟩
  have hB : HasEdgeEnds (handleDomain C f η) (modelCircles D C b (δ 1))
      (circleSet (modelCircles D C a (δ 0)) ∪ circleSet (modelCircles D C c (δ 2)))
      _ _ (O.snoc H).startB (O.snoc H).endB :=
    ⟨hy, hx.symm, fun k θ hk => hasEdgeEnds_handleDomain hs.target hfC hη₀ hnb (hs.handle.notMem 1)
      h.edgeB.jump (fun θ hθ => hasJump_sub_const κ₁
        (hH.edgeB.jump 0 θ (by rwa [hset, hset]))) k θ hk⟩
  obtain ⟨ψ', κ, hψ'⟩ := IsTriangleDomain.exists_of_edges hs.isPointedTriple (Nat.succ_pos D.d)
    hconst hA hC hB
  exact ⟨_, _, _, ψ', κ, hψ'⟩

end FloerTheory.AbsoluteGrading

end
