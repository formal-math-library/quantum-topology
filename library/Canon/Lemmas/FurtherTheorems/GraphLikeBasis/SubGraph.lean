/-
Parts of banded graphs.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Collapse
import Canon.Skein.StripGraph

/-!
# Parts of banded graphs

* `FurtherTheorems.GraphLikeBasis.partSupport`: the union of some discs and strips of a banded graph.
* `FurtherTheorems.GraphLikeBasis.isDeformationRetract_partSupport`: a surface that retracts by
  deformation onto a part of a banded graph retracts onto it without a vertex that is univalent in
  the part and its edge.
* `FurtherTheorems.GraphLikeBasis.isDeformationRetract_pointSurface`: it retracts onto the graph cut
  off at its univalent vertices.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE : ℕ} (G : Skein.StripGraph F nV nE)

/-- The union of some discs and strips of a banded graph. -/
def partSupport (V : Set (Fin nV)) (E : Set (Fin nE)) : Set F :=
  (⋃ v ∈ V, G.disc v) ∪ ⋃ e ∈ E, G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)

theorem partSupport_univ : partSupport G univ univ = G.support := by
  simp [partSupport, Skein.StripGraph.support]

theorem partSupport_insert_left (v : Fin nV) (V : Set (Fin nV)) (E : Set (Fin nE)) :
    partSupport G (insert v V) E = G.disc v ∪ partSupport G V E := by
  rw [partSupport, biUnion_insert, union_assoc, partSupport]

theorem partSupport_insert_right (e : Fin nE) (V : Set (Fin nV)) (E : Set (Fin nE)) :
    partSupport G V (insert e E) = G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) ∪ partSupport G V E := by
  rw [partSupport, biUnion_insert, union_left_comm, partSupport]

theorem isCompact_disc (v : Fin nV) : IsCompact (G.disc v) := by
  obtain ⟨φ⟩ := G.disc_homeomorph v
  have := φ.symm.compactSpace
  exact isCompact_iff_compactSpace.2 this

theorem isCompact_strip (e : Fin nE) : IsCompact (G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) :=
  (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (G.contMDiffOn_strip e).continuousOn

/-- The end of a strip lies on the strip. -/
theorem mk_end_mem (b : Bool) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    ((if b then 1 else 0, s) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
  ⟨by cases b <;> simp, hs⟩

/-- The end of a strip is an arc. -/
theorem continuousOn_end_and_injOn (e : Fin nE) (b : Bool) :
    ContinuousOn (fun s : ℝ => G.strip e (if b then 1 else 0, s)) (Icc (-1) 1) ∧
      InjOn (fun s : ℝ => G.strip e (if b then 1 else 0, s)) (Icc (-1) 1) :=
  ⟨(G.contMDiffOn_strip e).continuousOn.comp (by fun_prop) fun _ hs => mk_end_mem b hs,
    fun _ hs _ hs' h => congrArg Prod.snd
      (G.strip_injective e e _ (mk_end_mem b hs) _ (mk_end_mem b hs') h).2⟩

variable [T2Space F]

theorem isClosed_partSupport (V : Set (Fin nV)) (E : Set (Fin nE)) :
    IsClosed (partSupport G V E) :=
  (V.toFinite.isClosed_biUnion fun v _ => (isCompact_disc G v).isClosed).union
    (E.toFinite.isClosed_biUnion fun e _ => (isCompact_strip G e).isClosed)

variable {G} in
/-- A vertex with only one half-edge in the part may be collapsed onto the end of its edge. -/
theorem isDeformationRetract_partSupport_sdiff {V : Set (Fin nV)} {E : Set (Fin nE)} {e : Fin nE}
    {b : Bool} (hend : ∀ e' ∈ E, ∀ b', G.ends e' b' = G.ends e b → e' = e ∧ b' = b)
    (hV : G.ends e b ∈ V) (hE : e ∈ E) (hr : Topology.IsDeformationRetract (partSupport G V E)) :
    Topology.IsDeformationRetract (partSupport G (V \ {G.ends e b}) E) := by
  obtain ⟨φ⟩ := G.disc_homeomorph (G.ends e b)
  obtain ⟨harc, hinj⟩ := continuousOn_end_and_injOn G e b
  refine isDeformationRetract_of_union_arc (isClosed_partSupport G _ _)
    (isCompact_disc G (G.ends e b)).isClosed ?_ (convex_closedBall _ _) φ harc hinj ?_
  · rwa [union_comm, ← partSupport_insert_left, insert_sdiff_singleton, insert_eq_of_mem hV]
  · refine Subset.antisymm ?_ ?_
    · rintro x ⟨hx | hx, hx'⟩
      · obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.1 hx
        exact (disjoint_left.1 (G.disjoint_disc v _ hv.2) hxv hx').elim
      · obtain ⟨e', he', hxe⟩ := mem_iUnion₂.1 hx
        obtain ⟨b', hb', s, hs, rfl⟩ := (G.strip_inter_disc e' (G.ends e b)).subset ⟨hxe, hx'⟩
        obtain ⟨rfl, rfl⟩ := hend e' he' b' hb'
        exact ⟨s, hs, rfl⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨Or.inr (mem_iUnion₂.2 ⟨e, hE, _, mk_end_mem b hs, rfl⟩),
        ((G.strip_inter_disc e (G.ends e b)).superset ⟨b, rfl, s, hs, rfl⟩).2⟩

variable {G} in
/-- A vertex with only one half-edge in the part and its edge may be collapsed. -/
theorem isDeformationRetract_partSupport {V : Set (Fin nV)} {E : Set (Fin nE)} {e : Fin nE}
    {b : Bool} (hend : ∀ e' ∈ E, ∀ b', G.ends e' b' = G.ends e b → e' = e ∧ b' = b)
    (hV : G.ends e b ∈ V) (hw : G.ends e (!b) ∈ V) (hE : e ∈ E)
    (hr : Topology.IsDeformationRetract (partSupport G V E)) :
    Topology.IsDeformationRetract (partSupport G (V \ {G.ends e b}) (E \ {e})) := by
  have hne : G.ends e (!b) ≠ G.ends e b := fun h' => by simpa using (hend e hE _ h').2
  have : CompactSpace (Icc 0 1 ×ˢ Icc (-1) 1 : Set (ℝ × ℝ)) :=
    isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  let φ : G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) ≃ₜ (Icc 0 1 ×ˢ Icc (-1) 1 : Set (ℝ × ℝ)) :=
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn (G.strip e) _
      fun q hq q' hq' h => (G.strip_injective e e q hq q' hq' h).2)
      ((continuousOn_iff_continuous_domRestrict.1
        (G.contMDiffOn_strip e).continuousOn).subtype_mk _)).symm
  obtain ⟨harc, hinj⟩ := continuousOn_end_and_injOn G e !b
  refine isDeformationRetract_of_union_arc (isClosed_partSupport G _ _)
    (isCompact_strip G e).isClosed ?_ ((convex_Icc _ _).prod (convex_Icc _ _)) φ harc hinj ?_
  · have h1 := isDeformationRetract_partSupport_sdiff hend hV hE hr
    rwa [union_comm, ← partSupport_insert_right, insert_sdiff_singleton, insert_eq_of_mem hE]
  · refine Subset.antisymm ?_ ?_
    · rintro x ⟨hx | hx, hx'⟩
      · obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.1 hx
        obtain ⟨b', rfl, s, hs, rfl⟩ := (G.strip_inter_disc e v).subset ⟨hx', hxv⟩
        obtain rfl : b' = !b := by
          cases b <;> cases b' <;> simp_all
        exact ⟨s, hs, rfl⟩
      · obtain ⟨e', he', q, hq, rfl⟩ := mem_iUnion₂.1 hx
        obtain ⟨q', hq', hqq⟩ := hx'
        exact (he'.2 (G.strip_injective e' e q hq q' hq' hqq.symm).1).elim
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨Or.inl (mem_iUnion₂.2 ⟨_, ⟨hw, hne⟩,
        ((G.strip_inter_disc e _).superset ⟨!b, rfl, s, hs, rfl⟩).2⟩), _, mk_end_mem _ hs, rfl⟩

variable {G} in
/-- A surface that retracts by deformation onto a banded graph retracts onto it without the discs of
its univalent vertices. -/
theorem isDeformationRetract_pointSurface (h : Topology.IsDeformationRetract G.support) :
    Topology.IsDeformationRetract G.pointSurface := by
  classical
  have key : ∀ s : Finset (Fin nV), (∀ v ∈ s, (G.halfEdges v).card = 1) →
      Topology.IsDeformationRetract (partSupport G (↑s)ᶜ univ) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa [partSupport_univ] using h
    | insert v s hv ih =>
      intro hs
      obtain ⟨⟨e, b⟩, hv'⟩ := Finset.card_eq_one.1 (hs v (Finset.mem_insert_self v s))
      have hmem : ∀ h : Fin nE × Bool, G.ends h.1 h.2 = v ↔ h = (e, b) := fun h => by
        have h1 : h ∈ G.halfEdges v ↔ h ∈ ({(e, b)} : Finset _) := by rw [hv']
        simpa [Skein.StripGraph.halfEdges] using h1
      have he : G.ends e b = v := (hmem (e, b)).2 rfl
      have hV : G.ends e b ∈ (s : Set (Fin nV))ᶜ := fun h' => hv (he ▸ h')
      have h1 := isDeformationRetract_partSupport_sdiff
        (fun e' _ b' h' => Prod.ext_iff.1 ((hmem (e', b')).1 (h'.trans he))) hV (mem_univ e)
        (ih fun w hw => hs w (Finset.mem_insert_of_mem hw))
      rw [he] at h1
      convert h1 using 2
      ext w
      simp [and_comm]
  convert key {v | (G.halfEdges v).card = 1} (by simp) using 1
  simp [partSupport, Skein.StripGraph.pointSurface]

end FurtherTheorems.GraphLikeBasis
