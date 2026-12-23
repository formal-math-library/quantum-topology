import Canon.Lemmas.CassonGordon.Twisted.Complex
import Canon.Lemmas.CassonGordon.Twisted.Cover
import Canon.Lemmas.Links3.Covering.EdgeCocycle
import Canon.Published3.Covering.CocycleCover
import Mathlib.Topology.Instances.RatLemmas

/-!
# The covering space of a singular cocycle of degree one

In the proofs a map with labels on its total space is a cover of a cocycle of degree one when the
labels grow along paths by the values of the cocycle and every singular simplex has exactly one lift
for each label of its first vertex. Over a locally path-connected space the official coverings of
the cocycle are the local homeomorphisms among these maps. Other maps of this kind exist: the space
of rational numbers over a point.

## Main results

* `Published3.Links.CocycleCover.isCocycleCover_iff`
* `Published3.Links.CocycleCover.isCocycleCover_rat`
-/

open AlgebraicTopology SingularSimplex Topology
open scoped Simplicial

namespace Published3.Links.CocycleCover

variable {X E E' : Type} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace E']
  {G : Type} [AddCommGroup G] {a : singularCochain X G 1} {p : C(E, X)} {b : E → G}
  {p' : C(E', X)} {b' : E' → G}

/-- Along a path the labels of a cover grow by the value of the cocycle. -/
theorem apply_ofPath (h : Knot.CassonGordon.IsCocycleCover a p b) {y z : E} (γ : Path y z) :
    b y + a (singularSimplexMap 1 p (ofPath γ)) = b z := by
  simpa [toMap_ofPath] using h.edge (ofPath γ)

/-- The official coverings of a cocycle have unique lifts of simplices. -/
theorem isCocycleCover_of_official (h : IsCocycleCover p a b) :
    Knot.CassonGordon.IsCocycleCover a p b where
  edge e := by
    have he : a (singularSimplexMap 1 p e) = _ :=
      (congrFun h.coboundary e).trans (EdgeCocycle.singularCoboundary_apply b e)
    rw [he, add_sub_cancel]
  lift n σ g := by
    have : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
      (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
    have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
      (convex_stdSimplex ℝ (Fin (n + 1))).locallyPathConnectedSpace
    obtain ⟨e, he, rfl⟩ := (h.bijOn (toMap σ (stdSimplex.vertex 0))).surjOn (Set.mem_univ g)
    obtain ⟨F, ⟨hF, hpF⟩, hu⟩ := h.isCoveringMap.existsUnique_continuousMap_lifts (toMap σ)
      (stdSimplex.vertex 0) e he
    refine ⟨ofMap F, ⟨ext_toMap fun z => ?_, by rw [toMap_ofMap, hF]⟩, ?_⟩
    · rw [toMap_singularSimplexMap, toMap_ofMap]
      exact congrFun hpF z
    · rintro τ ⟨rfl, hτ⟩
      rw [← ofMap_toMap τ]
      exact congrArg ofMap (hu (toMap τ) ⟨(h.bijOn _).injOn rfl he hτ, rfl⟩)

/-- Every fibre of a cover has a point with a given label. -/
theorem exists_apply_eq (h : Knot.CassonGordon.IsCocycleCover a p b) (x : X) (g : G) :
    ∃ e, p e = x ∧ b e = g := by
  obtain ⟨τ, ⟨hτ, hb⟩, -⟩ := h.lift 0 (ofMap (.const _ x)) g
  exact ⟨_, (congrArg (fun σ => toMap σ (stdSimplex.vertex 0)) hτ).trans (by simp), hb⟩

/-- The points of a fibre of a cover have different labels. -/
theorem eq_of_apply_eq (h : Knot.CassonGordon.IsCocycleCover a p b) {y z : E} (hp : p y = p z)
    (hb : b y = b z) : y = z := by
  have H := (h.lift 0 (ofMap (.const _ (p z))) (b z)).unique (y₁ := ofMap (.const _ y))
    (y₂ := ofMap (.const _ z)) ⟨ext_toMap fun _ => hp, by simp [hb]⟩
    ⟨rfl, by simp⟩
  simpa using congrArg (fun σ => toMap σ (stdSimplex.vertex 0)) H

/-- A map over the base between two covers that are local homeomorphisms is continuous if it keeps
the labels. -/
theorem continuous_of_comp [LocallyPathConnectedSpace X]
    (h : Knot.CassonGordon.IsCocycleCover a p b) (h' : Knot.CassonGordon.IsCocycleCover a p' b')
    (hp : IsLocalHomeomorph p) (hp' : IsLocalHomeomorph p') {t : E → E'}
    (ht : ∀ e, p' (t e) = p e ∧ b' (t e) = b e) : Continuous t := by
  refine continuous_iff_continuousAt.mpr fun e => ?_
  obtain ⟨f, hf, hpf⟩ := hp e
  obtain ⟨f', hf', hpf'⟩ := hp' (t e)
  have he : p e ∈ f.target ∩ f'.target :=
    ⟨hpf ▸ f.map_source hf, (ht e).1.symm.trans (congrFun hpf' _) ▸ f'.map_source hf'⟩
  obtain ⟨U, ⟨hU, hUc⟩, hUs⟩ := (path_connected_basis (p e)).mem_iff.mp
    ((f.open_target.inter f'.open_target).mem_nhds he)
  refine ContinuousAt.congr (f := f'.symm ∘ p)
    ((f'.continuousAt_symm he.2).comp p.continuous.continuousAt) ?_
  filter_upwards [f.open_source.mem_nhds hf, p.continuous.continuousAt.preimage_mem_nhds hU]
    with y hy hyU
  let γ := (hUc.joinedIn (p e) (mem_of_mem_nhds hU) (p y) hyU).somePath
  have hγ (s) : γ s ∈ f.target ∩ f'.target := hUs (JoinedIn.somePath_mem _ s)
  let γ₁ : Path e y :=
    { toFun s := f.symm (γ s)
      continuous_toFun := f.continuousOn_symm.comp_continuous γ.continuous fun s => (hγ s).1
      source' := by rw [γ.source, hpf, f.left_inv hf]
      target' := by rw [γ.target, hpf, f.left_inv hy] }
  let γ₂ : Path (t e) (f'.symm (p y)) :=
    { toFun s := f'.symm (γ s)
      continuous_toFun := f'.continuousOn_symm.comp_continuous γ.continuous fun s => (hγ s).2
      source' := by rw [γ.source, ← (ht e).1, hpf', f'.left_inv hf']
      target' := by rw [γ.target] }
  have hσ : singularSimplexMap 1 p (ofPath γ₁) = singularSimplexMap 1 p' (ofPath γ₂) :=
    ext_toMap fun s => by
      rw [toMap_singularSimplexMap, toMap_singularSimplexMap, ContinuousMap.comp_apply,
        ContinuousMap.comp_apply, toMap_ofPath, toMap_ofPath]
      exact ((congrFun hpf _).trans (f.right_inv (hγ _).1)).trans
        ((congrFun hpf' _).trans (f'.right_inv (hγ _).2)).symm
  refine eq_of_apply_eq h' ?_ ?_
  · rw [(ht y).1, Function.comp_apply, hpf']
    exact f'.right_inv (hUs hyU).2
  · rw [(ht y).2, ← apply_ofPath h γ₁, hσ, ← (ht e).2]
    exact (apply_ofPath h' γ₂).symm

/-- The cochain of a cover is a cocycle. -/
theorem mem_singularCocycles (h : Knot.CassonGordon.IsCocycleCover a p b) :
    a ∈ singularCocyclesB ℤ X G 1 := by
  refine LinearMap.mem_ker.mpr (funext fun σ => ?_)
  obtain ⟨τ, ⟨rfl, -⟩, -⟩ := h.lift 2 σ 0
  have hp : singularCochainMap ℤ G 1 p a =
      singularCoboundary ℤ E G 0 (b ∘ TopCat.toSSetObj₀Equiv) := funext fun e => by
    rw [EdgeCocycle.singularCoboundary_apply, ← h.edge e, add_sub_cancel_left]
    rfl
  have := congrFun (singularCochainMap_singularCoboundary ℤ G 1 p a) τ
  rwa [hp, singularCoboundary_sq_apply] at this

/-- The cocycle of a cover that is a local homeomorphism is exact near every point. -/
theorem exists_primitive (h : Knot.CassonGordon.IsCocycleCover a p b) (hp : IsLocalHomeomorph p)
    (x : X) : ∃ U ∈ 𝓝 x, ∃ f : X → G, ∀ e : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌,
      (∀ s, toMap e s ∈ U) →
        a e = f (toMap e (stdSimplex.vertex 1)) - f (toMap e (stdSimplex.vertex 0)) := by
  obtain ⟨y, rfl, -⟩ := exists_apply_eq h x 0
  obtain ⟨f, hf, hpf⟩ := hp y
  refine ⟨f.target, f.open_target.mem_nhds (hpf ▸ f.map_source hf), b ∘ f.symm, fun e he => ?_⟩
  let τ : (TopCat.toSSet.obj (TopCat.of E)) _⦋1⦌ := ofMap ⟨fun s => f.symm (toMap e s),
    f.continuousOn_symm.comp_continuous (toMap e).continuous he⟩
  have hτ : singularSimplexMap 1 p τ = e := ext_toMap fun s => by
    rw [toMap_singularSimplexMap, toMap_ofMap]
    exact (congrFun hpf _).trans (f.right_inv (he s))
  have H := h.edge τ
  rw [hτ, toMap_ofMap] at H
  exact eq_sub_of_add_eq' H

/-- **The official coverings of a cocycle** over a locally path-connected space are the covers of
the proofs that are local homeomorphisms. -/
theorem isCocycleCover_iff [LocallyPathConnectedSpace X] :
    IsCocycleCover p a b ↔ Knot.CassonGordon.IsCocycleCover a p b ∧ IsLocalHomeomorph p := by
  refine ⟨fun h => ⟨isCocycleCover_of_official h, h.isCoveringMap.isLocalHomeomorph⟩,
    fun ⟨h, hp⟩ => ⟨?_, fun x => ⟨fun _ _ => trivial, fun y hy z hz => ?_, fun g _ => ?_⟩, ?_⟩⟩
  · obtain ⟨E', _, _, p', b', hp', h', -⟩ := Knot.CassonGordon.exists_isCocycleCover
      (mem_singularCocycles h) (exists_primitive h hp)
    choose t ht using fun e => exists_apply_eq h' (p e) (b e)
    have hc := hp'.isCoveringMap
    have hpt : p' ∘ t = p := funext fun e => (ht e).1
    have hloc : IsLocalHomeomorph t := IsLocalHomeomorph.of_comp (hpt ▸ hp) hc.isLocalHomeomorph
      (continuous_of_comp h h' hp hc.isLocalHomeomorph ht)
    have hbij : t.Bijective := by
      refine ⟨fun y z hyz => ?_, fun e' => ?_⟩
      · exact eq_of_apply_eq h ((ht y).1.symm.trans (hyz ▸ (ht z).1))
          ((ht y).2.symm.trans (hyz ▸ (ht z).2))
      · obtain ⟨e, he, hb⟩ := exists_apply_eq h (p' e') (b' e')
        exact ⟨e, eq_of_apply_eq h' ((ht e).1.trans he) ((ht e).2.trans hb)⟩
    rw [← hpt]
    exact hc.comp_homeomorph (hloc.toHomeomorphOfBijective hbij)
  · exact eq_of_apply_eq h (hy.trans hz.symm)
  · exact exists_apply_eq h x g
  · exact funext fun e => by
      rw [EdgeCocycle.singularCoboundary_apply, ← h.edge e, add_sub_cancel_left]
      rfl

/-- **The space of rational numbers over a point**, labelled by itself, is a cover of the cocycle
zero in the proofs, but not an official covering. -/
theorem isCocycleCover_rat :
    Knot.CassonGordon.IsCocycleCover (0 : singularCochain Unit ℚ 1) (.const ℚ ()) id ∧
      ¬ IsCocycleCover (.const ℚ ()) (0 : singularCochain Unit ℚ 1) id := by
  have hc {n : ℕ} (τ : (TopCat.toSSet.obj (TopCat.of ℚ)) _⦋n⦌) (s) :
      toMap τ s = toMap τ (stdSimplex.vertex 0) := by
    have : PreconnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin (n + 1))).isPreconnected
    exact (isPreconnected_range (toMap τ).continuous).subsingleton ⟨_, rfl⟩ ⟨_, rfl⟩
  refine ⟨⟨fun e => (add_zero _).trans (hc e _).symm, fun n σ g => ?_⟩, fun h => ?_⟩
  · refine ⟨ofMap (.const _ g), ⟨ext_toMap fun _ => rfl, by simp⟩, ?_⟩
    rintro τ ⟨-, rfl⟩
    exact ext_toMap fun s => by rw [hc, toMap_ofMap]; rfl
  · obtain ⟨f, hf, -⟩ := h.isCoveringMap.isLocalHomeomorph 0
    refine not_isOpen_singleton (0 : ℚ) ?_
    convert f.open_source
    exact Set.eq_of_subset_of_subset (Set.singleton_subset_iff.2 hf) fun x hx => f.injOn hx hf rfl

end Published3.Links.CocycleCover
