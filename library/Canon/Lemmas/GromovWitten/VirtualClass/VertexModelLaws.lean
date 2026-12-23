/-
The charts at the vertices of a fixed map describe all polar maps.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.ChartMap
import Canon.Lemmas.GromovWitten.VirtualClass.GraphCut
import Canon.Lemmas.GromovWitten.VirtualClass.ModelBranch
import Canon.Lemmas.GromovWitten.VirtualClass.ResidueVector
import Canon.Lemmas.GromovWitten.VirtualClass.SphereModelLaws
import Canon.Lemmas.GromovWitten.VirtualClass.VertexModelReindex

/-!
# The polar maps of the charts at the vertices

The vectors of the chart at a vertex of a fixed map for which the residues vanish correspond to the
stable polar maps with root vectors, up to isomorphism.

## Main results

* `GromovWitten.PolarMap.IsStable.map`: isomorphic polar maps are stable of the same genus.
* `GromovWitten.VertexModel.isComplete_stable`: a vertex with a stable curve.
* `GromovWitten.FixedMaps.isComplete_vertexModel`, `GromovWitten.FixedMaps.isComplete_graphModel`:
  all vertices.
-/

open Function Set Filter Topology StableMappingClass.Moduli StableMappingClass.Recon
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

variable {g n : ℕ}

/-- Isomorphic polar maps are stable of the same genus. -/
theorem PolarMap.IsStable.map {μ : Fin n → ℕ} {P P' : PolarMap μ} (hP : P.IsStable g)
    {e : RiemannSurface.Biholomorph P.curve.carrier P'.curve.carrier} (he : P.IsIso P' e) :
    P'.IsStable g := by
  let E := biholHomeomorph e
  have hc : ∀ x, E '' connectedComponent x = connectedComponent (E x) := fun x => by
    have h := E.image_connectedComponentIn (mem_univ x)
    rwa [image_univ, E.surjective.range_eq, connectedComponentIn_univ, connectedComponentIn_univ]
      at h
  refine ⟨?_, ?_, fun x' hx' => ?_⟩
  · obtain ⟨⟨x⟩, h⟩ := (connectedSpace_glued_iff _).1 hP.connected
    refine (connectedSpace_glued_iff _).2 ⟨⟨E x⟩, fun F hF hFn x y => ?_⟩
    obtain ⟨x, rfl⟩ := E.surjective x
    obtain ⟨y, rfl⟩ := E.surjective y
    refine h (F ∘ E) (hF.comp E.continuous) (fun z hz x hx y hy => ?_) x y
    exact hFn _ (he.1.subset (mem_image_of_mem _ hz)) _ (Sym2.mem_map.2 ⟨x, hx, rfl⟩) _
      (Sym2.mem_map.2 ⟨y, hy, rfl⟩)
  · have hn : P'.curve.nodes = P.curve.nodes := by
      rw [← P'.curve.ncard_nodePairs_eq, ← he.1,
        ncard_image_of_injective _ (Sym2.map.injective e.toEquiv.injective),
        P.curve.ncard_nodePairs_eq]
    let K : ConnectedComponents P.curve.carrier → ConnectedComponents P'.curve.carrier :=
      E.continuous.connectedComponentsMap
    have hKE (x) : K (.mk x) = .mk (E x) := rfl
    have hK : Bijective K := by
      refine ⟨fun k l h => ?_, fun k => ?_⟩
      · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe k
        obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe l
        rw [hKE, hKE, ConnectedComponents.coe_eq_coe', ← hc, E.injective.mem_set_image] at h
        exact ConnectedComponents.coe_eq_coe'.2 h
      · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe k
        exact ⟨.mk (E.symm x), by rw [hKE, E.apply_symm_apply]⟩
    rw [hn, ← Nat.card_eq_of_bijective K hK, ← hP.genus_eq]
    congr 2
    refine (finsum_eq_of_bijective K hK fun k => genus_eq_of_homeomorph
      (E.subtype fun x => ?_)).symm
    exact hK.1.eq_iff.symm
  · obtain ⟨x, rfl⟩ := E.surjective x'
    have hs : P'.curve.specialSet = E '' P.curve.specialSet := by
      ext y
      obtain ⟨y, rfl⟩ := E.surjective y
      rw [E.injective.mem_set_image]
      refine or_congr (FixedMaps.apply_mem_branchSet_iff he.1) ?_
      exact exists_congr fun i => by rw [← he.2.1]; exact E.injective.eq_iff
    have h := hP.stable x fun y hy => by
      rw [← he.2.2, ← he.2.2]
      exact hx' _ (hc x ▸ mem_image_of_mem E hy)
    rwa [hs, ← hc, ← image_inter E.injective, ncard_image_of_injective _ E.injective,
      ← genus_eq_of_homeomorph (E.image (connectedComponent x))]

/-- **The functions on stable curves, joined with spheres, are all stable polar maps.** -/
theorem VertexModel.isComplete_stable {m r N : ℕ} {μ k : Fin n → ℕ}
    {z : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ} (hg : 2 < 2 * g + n)
    (hz : IsMarkCoordinates (N + 1) z) (hN : ∀ i, μ i ≤ N) (hμ : ∀ i, 0 < μ i) (hm : 0 < m)
    (hk : ∀ i, k i * μ i = m) (hr : r + 2 = 2 * g + n + ∑ i, μ i) :
    (stable hg hz hN hμ hm hk hr).IsComplete := by
  have hcard {C : StableNodalCurve g n} {x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)} {f : C.carrier → ℂ}
      (hf : IsPolarFunction C (polarParts x (z C)) f) : ((polarBranch C x f).card : ℂ) ≠ 0 := by
    have h0 := hf.card_polarBranch hμ (hz.order_mark C)
    exact Nat.cast_ne_zero.2 (by omega)
  refine ⟨fun X hX => ?_, fun {X P t} ⟨C, x, f, i, j, hX, hf, h⟩ => ?_,
    fun ⟨C, x, f, i, j, hX, hf, h⟩ => ?_, fun ⟨C, x, f, i, j, hX, hf, h⟩ =>
      h.isRootVector hz hμ hf.isPolarFunction, fun {P t} hP ht => ?_,
    fun ⟨C, x, f, i, j, hX, hf, h⟩ ⟨C', x', f', i', j', hX', hf', h'⟩ => ?_,
    fun h => branchPoints_eq_of_stable hg hz hN hμ hm hk hr h⟩
  · obtain ⟨C, x, rfl⟩ := X.exists_mk
    obtain ⟨f, hf, -⟩ := (mem_zeros_stableVertex hg hz hN hμ hm hk hr x).1 hX
    obtain ⟨P, t, i, j, -, -, h⟩ := exists_isPolarJoin hz hμ hf.isPolarFunction
    exact ⟨P, t, C, x, f, i, j, rfl, hf, h⟩
  · subst hX
    exact (mem_zeros_stableVertex hg hz hN hμ hm hk hr x).2
      (existsUnique_isVertexFunction hg hμ (hz.order_mark C) ⟨f, hf.isPolarFunction⟩ _)
  · obtain ⟨P', t', i', j', hP, -, h'⟩ := exists_isPolarJoin hz hμ hf.isPolarFunction
    obtain ⟨e, he, -, -⟩ := h'.exists_isIso h
    exact hP.map he
  · obtain ⟨C, x, f, i, j, hf, h⟩ := exists_isPolarJoin_of_isStable hg hz hP ht
    exact ⟨.mk (C := C) (x, fun _ => (polarBranch C x f).sum / (polarBranch C x f).card), C, _, f,
      i, j, rfl, ⟨hf, (mul_div_cancel₀ _ (hcard hf)).symm⟩, h⟩
  · subst hX hX'
    refine CurveBundle.Total.mk_eq_mk_iff.trans (Iff.trans (exists_congr fun φ => exists_congr
      fun hφ => ⟨?_, fun ⟨hx, hff⟩ => ?_⟩) (h.exists_iso_iff hz hN hμ hf.isPolarFunction
        hf'.isPolarFunction h').symm)
    · rintro rfl
      have h1 := (existsUnique_isVertexFunction hg hμ (hz.order_mark C) ⟨f, hf.isPolarFunction⟩
        _).unique hf (IsVertexFunction.comp hz hN hμ hφ hf').1
      exact ⟨rfl, fun y _ => (congrFun h1 y).symm⟩
    · obtain ⟨x', c'⟩ := x'
      obtain rfl : (polarBundle g μ k).map φ hφ x.1 = x' := hx
      have h1 := (IsVertexFunction.comp hz hN hμ hφ hf').1
      obtain ⟨a, ha⟩ := h1.isPolarFunction.exists_eq_add hf.isPolarFunction
      have ha0 : a = 0 := by
        obtain ⟨p⟩ : Nonempty C.carrier := C.connected.toNonempty.elim fun q => ⟨q.out⟩
        have : (𝓝[≠] p).NeBot := (tendsto_chartAt_symm_punctured p).neBot
        obtain ⟨y, hy, hyp⟩ := Filter.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds
          (((finite_range C.mark).sdiff (t := {p})).isClosed.isOpen_compl.mem_nhds fun h =>
            h.2 rfl)) (self_mem_nhdsWithin (s := {p}ᶜ)))
        have h2 := ha y
        rw [hff y fun l _ hl => hy ⟨⟨l, hl⟩, hyp⟩] at h2
        exact left_eq_add.1 h2
      have h2 : (fun y => f' (φ.toEquiv y)) = f := funext fun y => by rw [ha y, ha0, add_zero]
      have h3 := h1.sum_polarBranch
      rw [h2] at h3
      exact Prod.ext rfl (funext fun _ => mul_left_cancel₀ (hcard hf.isPolarFunction)
        (hf.sum_polarBranch.symm.trans h3))

namespace FixedMaps

open TorusKnotBrane

variable {d a b e : ℕ} {Γ : FixedGraph g d 0 a b e} {v : Fin a ⊕ Fin b}

/-- **The polar maps of the chart at a vertex are all stable polar maps** with root vectors. -/
theorem isComplete_vertexModel {m : ℕ} (hd : 0 < d) (hm : 0 < m) (hΓ : ∀ k, (Γ.degree k : ℕ) ∣ m)
    {z : ∀ C : StableNodalCurve (Γ.genus v) (numPoints Γ ![] v), Fin _ → C.carrier → ℂ}
    (hz : IsMarkCoordinates (m + 1) z) : (vertexModel hd hm hΓ hz).IsComplete := by
  by_cases h : IsPoint Γ ![] v
  · by_cases h1 : (slots Γ ![] v).length = 1
    · obtain ⟨hg, hn, hr, h2⟩ := vertexModel_of_length_eq_one hd hm hΓ hz h h1
      rw [h2]
      exact (VertexModel.isComplete_cover ..).reindex _
    · have h2 : (slots Γ ![] v).length = 2 := by
        have := length_slots_pos (Γ := Γ) (v := v) hd
        rw [IsPoint] at h
        omega
      obtain ⟨hg, hn, hr, h3⟩ := vertexModel_of_length_eq_two hd hm hΓ hz h h2
      rw [h3]
      exact (VertexModel.isComplete_node ..).reindex _
  · obtain ⟨hg, hN, hr, hn, h1⟩ := vertexModel_of_not_isPoint hd hm hΓ hz h
    rw [h1]
    exact (VertexModel.isComplete_stable ..).reindex _

/-- The polar maps of the chart of a graph at a vertex are all stable polar maps. -/
theorem isComplete_graphModel (hd : 0 < d) : (graphModel Γ hd v).IsComplete :=
  isComplete_vertexModel ..

end FixedMaps

end GromovWitten
