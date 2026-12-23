/-
A curve that is put together along a graph is determined by its parts.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.Assembly
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Gluing
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Presentation

/-!
# A curve is determined by its parts

Two curves are put together along the same graph, and the curves of their vertices are isomorphic.
Then they are isomorphic, by an isomorphism that is the given one on the curves of the vertices, and
any biholomorphic map on the spheres that fixes their ends.

## Main results

* `GromovWitten.CurveGraph.IsJoined.exists_biholomorph`: the normalisation is the disjoint union of
  the parts.
* `GromovWitten.CurveGraph.IsJoined.comp`: isomorphic parts.
* `GromovWitten.CurveGraph.IsJoined.exists_isIso`: the isomorphism.
-/

open Function Set Topology Canon.Models.RiemannSphereOnePoint StableMappingClass.Moduli
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface
  sigmaChartedSpace riemannSurface_sigma

noncomputable section

namespace GromovWitten.CurveGraph

open FixedMaps (endPoint)

variable {V E : Type} [DecidableEq V] {n : ℕ} {Γ : CurveGraph V E n}
  {C C' : ∀ v, StableNodalCurve (Γ.genus v) (Γ.numPoints v)} {D D' : NodalCurve n}
  {i : ∀ v, (C v).carrier → D.carrier} {j : E → OnePoint ℂ → D.carrier}
  {i' : ∀ v, (C' v).carrier → D'.carrier} {j' : E → OnePoint ℂ → D'.carrier}

variable (Γ C) in
/-- The disjoint union of the parts of a curve. -/
abbrev Parts : Type :=
  (Σ v : {v // ¬ Γ.IsPoint v}, (C v).carrier) ⊕ Σ _ : E, OnePoint ℂ

namespace IsJoined

/-- **The normalisation is the disjoint union of the parts.** -/
theorem exists_biholomorph (hJ : Γ.IsJoined C D i j) :
    ∃ F : RiemannSurface.Biholomorph (Γ.Parts C) D.carrier,
      (∀ v x, F.toEquiv (.inl ⟨v, x⟩) = i v x) ∧ ∀ k z, F.toEquiv (.inr ⟨k, z⟩) = j k z := by
  have hb : Bijective (Sum.elim (fun p : Σ v : {v // ¬ Γ.IsPoint v}, (C v).carrier => i p.1 p.2)
      fun p : Σ _ : E, OnePoint ℂ => j p.1 p.2) := by
    convert hJ.bijective.comp (Equiv.sumCongr (Equiv.refl _)
      (Equiv.sigmaEquivProd E (OnePoint ℂ))).bijective using 1
    ext (p | p) <;> rfl
  obtain ⟨F, hF⟩ := exists_biholomorph_of_bijective (mdifferentiable_sumElim
    (mdifferentiable_of_comp_sigmaMk fun v : {v // ¬ Γ.IsPoint v} => (hJ.curve v v.2).1)
    (mdifferentiable_of_comp_sigmaMk fun k => (hJ.cover k).1)) (.of_continuous_injective_isOpenMap
      (continuous_sumElim.2 ⟨continuous_sigma fun v => (hJ.curve v v.2).2.continuous,
        continuous_sigma fun k => (hJ.cover k).2.continuous⟩) hb.1
      (isOpenMap_sumElim.2 ⟨isOpenMap_sigma.2 fun v => (hJ.curve v v.2).2.isOpenMap,
        isOpenMap_sigma.2 fun k => (hJ.cover k).2.isOpenMap⟩)) hb
  exact ⟨F, fun v x => congrFun hF _, fun k z => congrFun hF _⟩

/-- The curves at the vertices can be replaced by isomorphic ones, and the spheres can be moved by
biholomorphic maps that fix their ends. -/
theorem comp (hJ : Γ.IsJoined C' D' i' j') {φ : ∀ v, (C v).carrier → (C' v).carrier}
    (hφ : ∀ v, ¬ Γ.IsPoint v → ∃ e, IsNodalIso (C v) (C' v) e ∧ ⇑e.toEquiv = φ v)
    (r : E → RiemannSurface.Biholomorph (OnePoint ℂ) (OnePoint ℂ))
    (hr : ∀ k s, (r k).toEquiv (endPoint s) = endPoint s) :
    Γ.IsJoined C D' (fun v => i' v ∘ φ v) fun k => j' k ∘ (r k).toEquiv := by
  have hmark (v) (hv : ¬ Γ.IsPoint v) (x) : φ v ((C v).mark x) = (C' v).mark x := by
    obtain ⟨e, he, h⟩ := hφ v hv
    rw [he.2, h]
  have hnode (v) (hv : ¬ Γ.IsPoint v) :
      Sym2.map (i' v ∘ φ v) '' (C v).nodePairs = Sym2.map (i' v) '' (C' v).nodePairs := by
    obtain ⟨e, he, h⟩ := hφ v hv
    rw [← he.1, ← h, Sym2.map_comp, image_comp]
  refine ⟨fun v hv => ?_, fun k => ?_, ?_, fun z => ?_, fun v x y hv hx => ?_,
    fun y s hy hs => ?_⟩
  · obtain ⟨e, he, h⟩ := hφ v hv
    obtain ⟨h₁, h₂⟩ := hJ.curve v hv
    rw [← h]
    exact ⟨h₁.comp e.mdifferentiable_toFun, h₂.comp (biholHomeomorph e).isOpenEmbedding⟩
  · exact ⟨(hJ.cover k).1.comp (r k).mdifferentiable_toFun,
      (hJ.cover k).2.comp (biholHomeomorph (r k)).isOpenEmbedding⟩
  · choose e he h using fun v : {v // ¬ Γ.IsPoint v} => hφ v v.2
    convert hJ.bijective.comp (Equiv.sumCongr (Equiv.sigmaCongrRight fun v => (e v).toEquiv)
      ((Equiv.refl E).prodShear fun k => (r k).toEquiv)).bijective using 1
    ext (⟨v, x⟩ | p)
    · exact congrArg (i' v) (congrFun (h v) x).symm
    · rfl
  · rw [hJ.mem_nodePairs]
    refine or_congr (exists_congr fun v => and_congr_right fun hv => by rw [hnode v hv]) (or_congr
      (exists_congr fun v => exists_congr fun x => exists_congr fun s => and_congr_right fun hv =>
        by simp only [comp_apply, hr, hmark v hv]) (by simp only [comp_apply, hr]))
  · rw [hJ.mark_curve v x y hv hx, comp_apply, hmark v hv]
  · rw [hJ.mark_cover y s hy hs, comp_apply, hr]

/-- **Curves with isomorphic parts are isomorphic**, by an isomorphism that is the given one on the
curves of the vertices and on the spheres. -/
theorem exists_isIso (hJ : Γ.IsJoined C D i j) (hJ' : Γ.IsJoined C' D' i' j')
    (hp : ∀ v, Γ.IsPoint v → ∃ s, Γ.slotVertex (.inl s) = v)
    {φ : ∀ v, (C v).carrier → (C' v).carrier}
    (hφ : ∀ v, ¬ Γ.IsPoint v → ∃ e, IsNodalIso (C v) (C' v) e ∧ ⇑e.toEquiv = φ v)
    (r : E → RiemannSurface.Biholomorph (OnePoint ℂ) (OnePoint ℂ))
    (hr : ∀ k s, (r k).toEquiv (endPoint s) = endPoint s) :
    ∃ H : RiemannSurface.Biholomorph D.carrier D'.carrier,
      Sym2.map H.toEquiv '' D.nodePairs = D'.nodePairs ∧
      (∀ y, H.toEquiv (D.mark y) = D'.mark y) ∧
      (∀ v, ¬ Γ.IsPoint v → ∀ x, H.toEquiv (i v x) = i' v (φ v x)) ∧
      ∀ k z, H.toEquiv (j k z) = j' k ((r k).toEquiv z) := by
  replace hJ' := hJ'.comp hφ r hr
  obtain ⟨F, hF, hF'⟩ := hJ.exists_biholomorph
  obtain ⟨G, hG, hG'⟩ := hJ'.exists_biholomorph
  set H := biholTrans (biholSymm F) G with hH
  have h₁ (v) (hv : ¬ Γ.IsPoint v) (x) : H.toEquiv (i v x) = (i' v ∘ φ v) x := by
    rw [← hF ⟨v, hv⟩ x]
    exact (congrArg G.toEquiv (F.toEquiv.symm_apply_apply _)).trans (hG ⟨v, hv⟩ x)
  have h₂ (k z) : H.toEquiv (j k z) = (j' k ∘ (r k).toEquiv) z := by
    rw [← hF' k z]
    exact (congrArg G.toEquiv (F.toEquiv.symm_apply_apply _)).trans (hG' k z)
  have hinj : Injective (Sym2.map H.toEquiv) := Sym2.map.injective H.toEquiv.injective
  have key (w) : Sym2.map H.toEquiv w ∈ D'.nodePairs ↔ w ∈ D.nodePairs := by
    rw [hJ.mem_nodePairs, hJ'.mem_nodePairs]
    refine or_congr (exists_congr fun v => and_congr_right fun hv => ?_) (or_congr
      (exists_congr fun v => exists_congr fun x => exists_congr fun s => and_congr_right fun hv =>
        and_congr_right fun _ => ?_) (exists_congr fun s => exists_congr fun t =>
          and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_))
    · rw [show i' v ∘ φ v = H.toEquiv ∘ i v from funext fun x => (h₁ v hv x).symm, Sym2.map_comp,
        image_comp, hinj.mem_set_image]
    · rw [← h₁ v hv, ← h₂, ← Sym2.map_mk, hinj.eq_iff]
    · rw [← h₂, ← h₂, ← Sym2.map_mk, hinj.eq_iff]
  refine ⟨H, ?_, fun y => ?_, h₁, h₂⟩
  · refine Subset.antisymm (image_subset_iff.2 fun w hw => (key w).2 hw) fun z hz => ?_
    obtain ⟨w, rfl⟩ : ∃ w, Sym2.map H.toEquiv w = z := ⟨Sym2.map H.toEquiv.symm z, by
      rw [Sym2.map_map, Equiv.self_comp_symm, Sym2.map_id, id]⟩
    exact ⟨w, (key w).1 hz, rfl⟩
  · by_cases hv : Γ.IsPoint (Γ.slotVertex (.inr y))
    · obtain ⟨s, hs⟩ := hp _ hv
      rw [hJ.mark_cover y s hs.symm (hs ▸ hv), hJ'.mark_cover y s hs.symm (hs ▸ hv), h₂]
    · obtain ⟨x, hx, hy⟩ := exists_getElem?_slots (Γ := Γ) (.inr y)
      rw [← numPoints_of_not_isPoint hv] at hx
      rw [hJ.mark_curve _ ⟨x, hx⟩ y hv hy, hJ'.mark_curve _ ⟨x, hx⟩ y hv hy, h₁ _ hv]

end IsJoined

end GromovWitten.CurveGraph
