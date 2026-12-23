/-
Gluing along stable graphs with one edge.
-/
import Canon.Lemmas.StableMappingClass.Recon.GraphGlue.Map

/-!
# Gluing along graphs with one edge

On Deligne–Mumford data the gluing map of a stable graph with one edge is the elementary gluing
map: separating if the edge joins two vertices, non-separating if it is a loop.

## Main results

* `FurtherTheory.Moduli.glueGraph_eq_glueSep`: one edge between two vertices.
* `FurtherTheory.Moduli.glueGraph_eq_glueNonsep`: one vertex with one loop.
-/

open Function Set Topology StableMappingClass.Moduli StableMappingClass.Recon
  StableMappingClass.Recon.Cut
open scoped Manifold

noncomputable section

namespace FurtherTheory.Moduli

attribute [local instance] sigmaChartedSpace riemannSurface_sigma

/-- The numbers below a sum are those below the first term and the shifted others. -/
theorem finRange_add (m n : ℕ) : List.finRange (m + n) =
    (List.finRange m).map (Fin.castAdd n) ++ (List.finRange n).map (Fin.natAdd m) := by
  rw [← List.ofFn_id, ← List.ofFn_eq_map, ← List.ofFn_eq_map, ← List.ofFn_fin_append]
  exact congrArg List.ofFn (Fin.append_castAdd_natAdd (f := id)).symm

/-- The point of a slot is its place in the list of its vertex. -/
theorem slotPoint_eq_of_getElem? {g n : ℕ} {Γ : StableGraph g n} {v : Fin Γ.numVertices} {k : ℕ}
    {s : Γ.Slot} (h : (Γ.slots v)[k]? = some s) :
    ∃ hk : k < Γ.valence v, slotPoint Γ s = ⟨v, ⟨k, hk⟩⟩ := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact ⟨hk, slotPoint_slot Γ ⟨v, ⟨k, hk⟩⟩⟩

/-- The only pair joined along a graph with one edge. -/
theorem graphJoins_eq_singleton {g n : ℕ} {Γ : StableGraph g n} {e : Fin Γ.numEdges}
    (hE : ∀ k, k = e) : graphJoins Γ =
      {s(slotPoint Γ (.inr (e, false)), slotPoint Γ (.inr (e, true)))} := by
  rw [graphJoins_eq_range]
  exact eq_singleton_iff_unique_mem.2 ⟨⟨e, rfl⟩, by rintro _ ⟨k, rfl⟩; rw [hE k]⟩

variable {M : ModuliIntersectionData.{1}}

/-- **Gluing along a graph with one edge between two vertices**, with the legs in their order, is
separating gluing. -/
theorem glueGraph_eq_glueSep (hM : M.IsDeligneMumford) {g₁ n₁ g₂ n₂ : ℕ}
    {Γ : StableGraph (g₁ + g₂) (n₁ + n₂)} {v w : Fin Γ.numVertices} {e : Fin Γ.numEdges}
    (hvw : v ≠ w) (hV : ∀ u, u = v ∨ u = w) (hE : ∀ k, k = e) (hgv : Γ.genus v = g₁)
    (hgw : Γ.genus w = g₂)
    (hv : Γ.slots v =
      (List.finRange n₁).map (fun i => .inl (Fin.castAdd n₂ i)) ++ [.inr (e, false)])
    (hw : Γ.slots w =
      (List.finRange n₂).map (fun i => .inl (Fin.natAdd n₁ i)) ++ [.inr (e, true)])
    (x : ∀ u, M.space (Γ.genus u) (Γ.valence u)) {y : M.space g₁ (n₁ + 1)}
    {z : M.space g₂ (n₂ + 1)} (hy : HEq (x v) y) (hz : HEq (x w) z) :
    M.glueGraph Γ x = M.glueSep rfl rfl (y, z) := by
  obtain ⟨φ, hφ⟩ := exists_isGluingHomeomorph M hM
  choose Cs hCs using fun w => exists_isPresentedAt (M := M) (e := φ) (x w)
  have hnv : Γ.valence v = n₁ + 1 := (congrArg List.length hv).trans (by simp)
  have hnw : Γ.valence w = n₂ + 1 := (congrArg List.length hw).trans (by simp)
  obtain rfl : y = Part.castMap M hgv hnv (x v) := eq_of_heq (hy.symm.trans (cast_heq _ _).symm)
  obtain rfl : z = Part.castMap M hgw hnw (x w) := eq_of_heq (hz.symm.trans (cast_heq _ _).symm)
  have hΓ := hφ.presentedAt_glueGraph Γ hCs
  have hLR := hφ.presentedAt_glueSep ((hCs v).castMap hgv hnv) ((hCs w).castMap hgw hnw) rfl rfl
  let X : Fin Γ.numVertices → Type := fun u => (Cs u).carrier
  let f : X v ⊕ X w → Σ u, X u := Sum.elim (Sigma.mk v) (Sigma.mk w)
  have hb : Bijective f := by
    refine ⟨?_, fun ⟨u, a⟩ => ?_⟩
    · rintro (a | a) (b | b) h
      · exact congrArg _ (sigma_mk_injective h)
      · exact (hvw (congrArg Sigma.fst h)).elim
      · exact (hvw.symm (congrArg Sigma.fst h)).elim
      · exact congrArg _ (sigma_mk_injective h)
    · obtain rfl | rfl := hV u
      exacts [⟨.inl a, rfl⟩, ⟨.inr a, rfl⟩]
  obtain ⟨F, hF⟩ := exists_biholomorph_of_bijective
    (mdifferentiable_sumElim (mdifferentiable_sigmaMk (X := X) v)
      (mdifferentiable_sigmaMk (X := X) w))
    (.of_continuous_injective_isOpenMap
      (Continuous.sumElim continuous_sigmaMk continuous_sigmaMk) hb.1
      (isOpenMap_sigmaMk.sumElim isOpenMap_sigmaMk)) hb
  let pt : (Σ u, Fin (Γ.valence u)) → Σ u, X u := fun p => ⟨p.1, (Cs p.1).mark p.2⟩
  have hp : pt (slotPoint Γ (.inr (e, false))) =
      ⟨v, (Cs v).mark (Fin.cast hnv.symm (Fin.last n₁))⟩ :=
    congrArg pt (slotPoint_eq_of_getElem? (v := v) (k := n₁) (by rw [hv]; simp)).choose_spec
  have hq : pt (slotPoint Γ (.inr (e, true))) =
      ⟨w, (Cs w).mark (Fin.cast hnw.symm (Fin.last n₂))⟩ :=
    congrArg pt (slotPoint_eq_of_getElem? (v := w) (k := n₂) (by rw [hw]; simp)).choose_spec
  have hl (i : Fin n₁) : pt (graphLeg Γ (Fin.castAdd n₂ i)) =
      ⟨v, (Cs v).mark (Fin.cast hnv.symm i.castSucc)⟩ := by
    rw [graphLeg_eq]
    exact congrArg pt (slotPoint_eq_of_getElem? (v := v) (k := i) (by rw [hv]; simp)).choose_spec
  have hr (i : Fin n₂) : pt (graphLeg Γ (Fin.natAdd n₁ i)) =
      ⟨w, (Cs w).mark (Fin.cast hnw.symm i.castSucc)⟩ := by
    rw [graphLeg_eq]
    exact congrArg pt (slotPoint_eq_of_getElem? (v := w) (k := i) (by rw [hw]; simp)).choose_spec
  refine hΓ.eq (hLR.map F) ?_ fun j => ?_
  · have hU : (⋃ u, Sym2.map (Sigma.mk u) '' (Cs u).nodePairs) =
        Sym2.map (Sigma.mk (β := X) v) '' (Cs v).nodePairs ∪
          Sym2.map (Sigma.mk (β := X) w) '' (Cs w).nodePairs := by
      ext s
      simp only [mem_iUnion, mem_union]
      refine ⟨fun ⟨u, hu⟩ => ?_, fun h => h.elim (fun h => ⟨v, h⟩) fun h => ⟨w, h⟩⟩
      obtain rfl | rfl := hV u
      exacts [.inl hu, .inr hu]
    rw [graphJoins_eq_singleton hE, hU, image_singleton, Sym2.map_mk, image_union, image_union,
      image_singleton, Sym2.map_mk, ← image_comp, ← image_comp, hF, ← Sym2.map_comp,
      ← Sym2.map_comp]
    exact congrArg (_ ∪ {·}) (Sym2.eq_iff.2 (Or.inl ⟨hp, hq⟩))
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · exact (hl i).trans (by simp [hF])
    · exact (hr i).trans (by simp [hF])

/-- **Gluing along a graph with one vertex and one loop** is non-separating gluing. -/
theorem glueGraph_eq_glueNonsep (hM : M.IsDeligneMumford) {g n : ℕ} {Γ : StableGraph (g + 1) n}
    {v : Fin Γ.numVertices} {e : Fin Γ.numEdges} (hV : ∀ u, u = v) (hE : ∀ k, k = e)
    (hgv : Γ.genus v = g)
    (hv : Γ.slots v = (List.finRange n).map .inl ++ [.inr (e, false), .inr (e, true)])
    (x : ∀ u, M.space (Γ.genus u) (Γ.valence u)) {y : M.space g (n + 2)} (hy : HEq (x v) y) :
    M.glueGraph Γ x = M.glueNonsep rfl y := by
  obtain ⟨φ, hφ⟩ := exists_isGluingHomeomorph M hM
  choose Cs hCs using fun w => exists_isPresentedAt (M := M) (e := φ) (x w)
  have hnv : Γ.valence v = n + 2 := (congrArg List.length hv).trans (by simp)
  obtain rfl : y = Part.castMap M hgv hnv (x v) := eq_of_heq (hy.symm.trans (cast_heq _ _).symm)
  have hΓ := hφ.presentedAt_glueGraph Γ hCs
  have hL := hφ.presentedAt_glueNonsep ((hCs v).castMap hgv hnv) rfl
  let X : Fin Γ.numVertices → Type := fun u => (Cs u).carrier
  have hb : Bijective (Sigma.mk (β := X) v) := by
    refine ⟨sigma_mk_injective, fun ⟨u, a⟩ => ?_⟩
    obtain rfl := hV u
    exact ⟨a, rfl⟩
  obtain ⟨F, hF⟩ := exists_biholomorph_of_bijective (mdifferentiable_sigmaMk (X := X) v)
    (.of_continuous_injective_isOpenMap continuous_sigmaMk hb.1 isOpenMap_sigmaMk) hb
  let pt : (Σ u, Fin (Γ.valence u)) → Σ u, X u := fun p => ⟨p.1, (Cs p.1).mark p.2⟩
  have hp : pt (slotPoint Γ (.inr (e, false))) =
      ⟨v, (Cs v).mark (Fin.cast hnv.symm (Fin.last n).castSucc)⟩ :=
    congrArg pt (slotPoint_eq_of_getElem? (v := v) (k := n) (by rw [hv]; simp)).choose_spec
  have hq : pt (slotPoint Γ (.inr (e, true))) =
      ⟨v, (Cs v).mark (Fin.cast hnv.symm (Fin.last (n + 1)))⟩ :=
    congrArg pt (slotPoint_eq_of_getElem? (v := v) (k := n + 1) (by rw [hv]; simp)).choose_spec
  have hl (i : Fin n) : pt (graphLeg Γ i) =
      ⟨v, (Cs v).mark (Fin.cast hnv.symm i.castSucc.castSucc)⟩ := by
    have h : (Γ.slots v)[(i : ℕ)]? = some (.inl i) := by
      rw [hv, List.getElem?_append_left (by simp)]
      simp
    rw [graphLeg_eq]
    exact congrArg pt (slotPoint_eq_of_getElem? h).choose_spec
  refine hΓ.eq (hL.map F) ?_ fun j => (hl j).trans (congrFun hF _).symm
  have hU : (⋃ u, Sym2.map (Sigma.mk u) '' (Cs u).nodePairs) =
      Sym2.map (Sigma.mk (β := X) v) '' (Cs v).nodePairs := by
    ext s
    simp only [mem_iUnion]
    refine ⟨fun ⟨u, hu⟩ => ?_, fun h => ⟨v, h⟩⟩
    obtain rfl := hV u
    exact hu
  rw [graphJoins_eq_singleton hE, hU, image_singleton, Sym2.map_mk, image_union, image_singleton,
    Sym2.map_mk, hF]
  exact congrArg (_ ∪ {·}) (Sym2.eq_iff.2 (Or.inl ⟨hp, hq⟩))

end FurtherTheory.Moduli
