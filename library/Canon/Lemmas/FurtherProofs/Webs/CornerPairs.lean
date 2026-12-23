/-
Partners of marked connections over cobordisms with other charts at finitely many cones.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.CornerMarked
import Canon.Lemmas.FurtherProofs.Webs.CornerParts

/-!
# Partners of marked connections

Two cobordisms with the same ends have the same bifold off finitely many points, at which both are
cones over the group of all even sign changes.  Then each marked connection over the first one has a
partner over the second one: it has the same limits, and off these points the bundles over the
orbifolds are isomorphic.

## Main results

* `InstantonWeb.CylinderCobordism.exists_arePartners`: **partners of marked connections**.
* `InstantonWeb.CylinderCobordism.ArePartners.symm`: the cobordisms may be exchanged.
-/

open scoped Manifold ContDiff Quaternion
open Set TopologicalSpace FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace InstantonWeb.CylinderCobordism

attribute [local instance] borel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
  {S U w S' U' w' : Set M} {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'}
  {S₄ U₄ w₄ : Set (ℝ × M)}
  {X Y : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄}

local instance : BorelSpace M := ⟨rfl⟩

variable (ha : ∀ i, Convex ℝ (a.atlas.domain i)) (hb : ∀ i, Convex ℝ (b.atlas.domain i))
  (hX : ∀ i, Convex ℝ (X.atlas.domain i)) (hY : ∀ i, Convex ℝ (Y.atlas.domain i))
  {O : Opens (Bifold Y.atlas)} {α : MarkedConnection a.atlas U w}
  {β : MarkedConnection b.atlas U' w'} {c : MarkedConnection X.atlas U₄ w₄}

/-- **Partners of marked connections.**  Let the atlases of two cobordisms with the same ends be the
same on the open set `O`, and let both cobordisms be cones at the points which are not in `O`. -/
theorem exists_arePartners (hO : (O : Set (Bifold Y.atlas))ᶜ.Finite)
    (hOt : ∀ p ∉ O, 0 ≤ Prod.fst p ∧ Prod.fst p ≤ 1)
    (hXY : ∀ p ∈ O, X.atlas.IsIsoAt Y.atlas id p)
    (hXO : ∀ p ∉ O, ∃ i, X.atlas.axes i = Finset.univ ∧ 0 ∈ X.atlas.domain i ∧
      X.atlas.chart i 0 = p)
    (hYO : ∀ p ∉ O, ∃ i, Y.atlas.axes i = Finset.univ ∧ 0 ∈ Y.atlas.domain i ∧
      Y.atlas.chart i 0 = p) (hα : α.IsReduced) (hβ : β.IsReduced)
    (hcα : X.left.IsAsymptotic c α (Iic (-1))) (hcβ : X.right.IsAsymptotic c β (Ici 2)) :
    ∃ d, ArePartners ha hb hX hY O α β c d := by
  obtain ⟨B, f, c', hf, hfO, h1, h2, hcb, hcs, hcf⟩ := c.exists_isPart_corners (A' := Y.atlas)
    O.isOpen hO hXY (fun p hp => (hXO p hp).imp fun _ => And.right)
    (fun p hp => (hYO p hp).imp fun i hi => ⟨by simp [hi.1], hi.2⟩)
    (W := Prod.fst ⁻¹' Ioo (-1 / 2) (3 / 2)) (isOpen_Ioo.preimage continuous_fst)
    fun p hp => ⟨by linarith [(hOt p hp).1], by linarith [(hOt p hp).2]⟩
  refine exists_arePartners_of_isPart ha hb hX hY hO hOt hf hfO h1 h2 hα hβ hcα hcβ hcb hcs
    fun i x hx ht => hcf i x ((hf.domain_inter_eq i).ge ⟨hx, ?_⟩).1
      fun h => ht (Ioo_subset_Icc_self h)
  exact by_contra fun h => ht ⟨by linarith [(hOt _ h).1], by linarith [(hOt _ h).2]⟩

variable {ha hb hX hY} {d : MarkedConnection Y.atlas U₄ w₄}

/-- The two cobordisms may be exchanged. -/
theorem ArePartners.symm (h : ArePartners ha hb hX hY O α β c d) {O' : Opens (Bifold X.atlas)}
    (hO : (O' : Set (Bifold X.atlas)) = (O : Set (Bifold Y.atlas))) :
    ArePartners ha hb hY hX O' α β d c := by
  refine ⟨h.left', h.right', h.left, h.right, fun hδ m m' => ?_⟩
  obtain ⟨h1, V, h2, h3, h4⟩ := h.exists_isCovered hδ m' m
  have h5 : ((identity Y.atlas X.atlas).restrOpen O O.isOpen).symm =
      (identity X.atlas Y.atlas).restrOpen O' O'.isOpen :=
    OpenPartialHomeomorph.ext _ _ (fun _ => rfl) (fun _ => rfl) (by
      show univ ∩ _ = univ ∩ (O' : Set (Bifold X.atlas))
      rw [hO]
      rfl)
  refine ⟨h5 ▸ h1.symm, fun x => (V x).symm, ?_, fun x p q => (V x).injective ?_,
    fun e t y ht => ?_⟩
  · have h6 := h2.symm
    rw [h5] at h6
    exact h6
  · refine ((V x).apply_symm_apply _).trans (((h3 x _ _).trans ?_).symm)
    exact congrArg₂ (· * ·) ((V x).apply_symm_apply p) ((V x).apply_symm_apply q)
  · obtain ⟨h6, h7⟩ := h4 e t y ht
    exact ⟨h6.symm, by rw [← h6]; exact congrArg LinearIsometryEquiv.symm h7⟩

end InstantonWeb.CylinderCobordism
