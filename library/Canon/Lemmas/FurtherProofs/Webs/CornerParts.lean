/-
Partners of marked connections over cobordisms which are the same off finitely many points.
-/
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.FurtherProofs.FoamMaps.UnionEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TwoAtlases
import Canon.Lemmas.FurtherProofs.Webs.CobordismEnds

/-!
# Partners of marked connections

Two cobordisms with the same ends may be the same bifold off finitely many points.  Marked
connections over them are partners if they have the same limits and if the bundles over the
orbifolds are isomorphic off these points.  A marked connection has a partner if it is the same, off
these points, as one in the charts of an atlas with smooth changes of charts to the other cobordism.

## Main definition

* `InstantonWeb.CylinderCobordism.ArePartners`: marked connections over two cobordisms which are the
  same over an open set.

## Main result

* `InstantonWeb.CylinderCobordism.exists_arePartners_of_isPart`: a partner.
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

/-- The marked connections `c` and `d` over two cobordisms have the limits `α` and `β`.  Over the
open set `O` the bundles over the orbifolds are isomorphic, and on the ends they are the same. -/
structure ArePartners (O : Opens (Bifold Y.atlas)) (α : MarkedConnection a.atlas U w)
    (β : MarkedConnection b.atlas U' w') (c : MarkedConnection X.atlas U₄ w₄)
    (d : MarkedConnection Y.atlas U₄ w₄) : Prop where
  left : X.left.IsAsymptotic c α (Iic (-1))
  right : X.right.IsAsymptotic c β (Ici 2)
  left' : Y.left.IsAsymptotic d α (Iic (-1))
  right' : Y.right.IsAsymptotic d β (Ici 2)
  exists_isCovered {T : SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions}
    {T' : SliceTerm (markedSlice b.metric b.isOriented hb β).quaternions} {δ : ℝ} (hδ : 0 ≤ δ)
    (m : (X.bifoldEnds ha hb left right).Model X.isOriented hX (X.sliceTerm ha hb T T') δ)
    (m' : (Y.bifoldEnds ha hb left' right').Model Y.isOriented hY (Y.sliceTerm ha hb T T') δ) :
    m'.frame.IsPositive m.frame ((identity Y.atlas X.atlas).restrOpen O O.isOpen) ∧
      ∃ V, m'.bundle.toMetricBundle.IsCovered m.bundle.toMetricBundle
          ((identity Y.atlas X.atlas).restrOpen O O.isOpen) V ∧
        (∀ x p q, V x (p * q) = V x p * V x q) ∧
        ∀ e t y, 0 < (Sum.elim (fun _ => -1) fun _ => 1 : Fin 1 ⊕ Fin 1 → ℝ) e * t →
          identity Y.atlas X.atlas ((m'.ends.endAt e).map (t, y)) = (m.ends.endAt e).map (t, y) ∧
            V ((m'.ends.endAt e).map (t, y)) = .refl ℝ ℍ[ℝ]

variable {O : Opens (Bifold Y.atlas)} {α : MarkedConnection a.atlas U w}
  {β : MarkedConnection b.atlas U' w'} {c : MarkedConnection X.atlas U₄ w₄}

/-- **A marked connection in the charts of a third atlas** `B`, which is the same as the first one
over `O` and has smooth changes of charts to the second one, gives a partner. -/
theorem exists_arePartners_of_isPart (hO : (O : Set (Bifold Y.atlas))ᶜ.Finite)
    (hOt : ∀ p ∉ O, 0 ≤ Prod.fst p ∧ Prod.fst p ≤ 1)
    {B : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × M) S₄} {f : X.atlas.Index → B.Index}
    (hB : X.atlas.IsPart B f (O : Set (Bifold Y.atlas)))
    (hBO : ∀ i, B.domain (f i) ⊆ X.atlas.chart i ⁻¹' (O : Set (Bifold Y.atlas)))
    (h : B.HasLifts Y.atlas) (h' : Y.atlas.HasLifts B) (hα : α.IsReduced) (hβ : β.IsReduced)
    (hcα : X.left.IsAsymptotic c α (Iic (-1))) (hcβ : X.right.IsAsymptotic c β (Ici 2))
    {c' : MarkedConnection B U₄ w₄} (hcb : c.bundle.IsPart c'.bundle f)
    (hcs : c.spin.IsPart c'.spin f) (hcf : ∀ i, ∀ x ∈ X.atlas.domain i,
      (X.atlas.chart i x).1 ∉ Icc (-1 / 2 : ℝ) (3 / 2) → c'.form (f i) x = c.form i x) :
    ∃ d, ArePartners ha hb hX hY O α β c d := by
  have hOt' {p : ℝ × M} (hp : p.1 ∉ Icc (0 : ℝ) 1) : p ∈ (O : Set (Bifold Y.atlas)) :=
    by_contra fun h => hp (hOt p h)
  have h1 {i : X.atlas.Index} (hi : ∀ z ∈ X.atlas.domain i, (X.atlas.chart i z).1 ∉ Icc (0 : ℝ) 1) :
      X.atlas.IsCopy B i (f i) := by
    have hi' : X.atlas.domain i ⊆ X.atlas.chart i ⁻¹' (O : Set (Bifold Y.atlas)) :=
      fun z hz => hOt' (hi z hz)
    exact ⟨(hB.axes_eq i).symm, (inter_eq_left.2 hi').symm.trans ((hB.domain_inter_eq i).symm.trans
      (inter_eq_left.2 (hBO i))), fun z _ => (congrFun (hB.chart_eq i) z).symm⟩
  have h2 i : X.atlas.IsCopy B (X.left.index i) (f (X.left.index i)) := h1 fun z hz h => by
    have h3 := X.left.fst_chart_index hz
    exact (h.1.trans_eq h3.1).not_gt h3.2
  have h3 i : X.atlas.IsCopy B (X.right.index i) (f (X.right.index i)) := h1 fun z hz h => by
    have h3 := X.right.fst_chart_index hz
    exact (h3.1.symm.trans_le h.2).not_gt h3.2
  obtain ⟨d, R, hR, hd, h4, h5, h6, h7⟩ := exists_isAsymptotic_of_isPart (X := X) (Y := Y) (f := f)
    h2 h3 h h' hY hcb hcs hcf hcα hcβ hα hβ
  refine ⟨d, hcα, hcβ, h4, h5, fun {T T' δ} hδ m m' => ?_⟩
  have h8 := m.exists_isCovered_restrOpen m' hδ (B := B.union Y.atlas h h') (f := Sum.inl ∘ f)
    (f' := Sum.inr) (R := R.bundle) (O := (O : Set (Bifold Y.atlas)))
    ⟨hB.axes_eq, hB.domain_inter_eq, hB.chart_eq⟩ ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    O.isOpen ?_ ?_ ?_ (fun i j => (hR.bundle _ _).trans (hcb _ _)) hd.bundle
      (fun e => by rcases e with e | e <;> exact fun _ _ => rfl) (fun e i x t hx ht => by
        rcases e with e | e
        · exact h6 i x t hx (by linarith [show 0 < -1 * t from ht])
        · exact h7 i x t hx (by linarith [show 1 < 1 * t from ht]))
  · exact ⟨h8.2.1, h8.2.2.imp fun V hV => ⟨hV.1, hV.2.1, fun e t y ht => ⟨h8.1 e t y ht, hV.2.2 _
      (ht.trans_eq (m'.ends.isEndSystem.apply_map e (t, y)
        (((m'.ends.endAt _).mem_source_map _).2 ht)).symm)⟩⟩⟩
  · rw [← compl_compl (O : Set (Bifold Y.atlas)), compl_eq_univ_sdiff]
    refine Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (M := ℝ × M) ?_ isOpen_univ
      isPreconnected_univ (fun x _ => BoundarylessManifold.isInteriorPoint) hO
    rw [← Module.finrank_eq_rank]
    norm_num
  · intro x hx
    obtain ⟨e, p, hp, rfl⟩ := m'.ends.isEndSystem.exists_map_eq hx
    have h9 := ((m'.ends.endAt e).mem_source_map p).1 hp
    refine hOt' (p := (m'.ends.endAt e).map p) fun h10 => ?_
    have h11 := congrArg (Prod.fst : ℝ × M → ℝ) (m'.map_eq e p h9)
    rcases e with e | e
    · have h12 := h10.1.trans_eq (h11.trans (show _ = p.1 + -1 * (0 + δ) from rfl))
      linarith [show 0 < -1 * p.1 from h9]
    · have h12 := (h11.trans (show _ = p.1 + 1 * (1 + δ) from rfl)).symm.trans_le h10.2
      linarith [show 0 < 1 * p.1 from h9]
  · obtain ⟨y₀⟩ : Nonempty (Y.slices ha hb α β (.inr 0)).Slice := inferInstanceAs (Nonempty M)
    have h0 : (0 : ℝ) < 1 * 1 := by norm_num
    exact ⟨_, h0.trans_eq (m'.ends.isEndSystem.apply_map (.inr 0) (1, y₀)
      (((m'.ends.endAt _).mem_source_map _).2 h0)).symm⟩

end InstantonWeb.CylinderCobordism
