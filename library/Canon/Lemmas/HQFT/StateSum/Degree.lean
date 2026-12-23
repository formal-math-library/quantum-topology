/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.MarkIso
import Canon.Lemmas.Triangulation.RealizationSupport

/-!
# Degrees of the edges of marked surfaces and fillings

The holonomy of a concatenation is the product of the holonomies, so the degrees are flat on
every face: the degree of the pair `(a, c)` is that of `(b, c)` times that of `(a, b)`.  A
simplicial map over a map of spaces that carries the paths of the source to those of the target
keeps the degrees; so the degrees of a filling are those of its marks on the bases, and isomorphic
marks have the same degrees.
-/

universe u w' v'

noncomputable section

namespace HQFT.StateSum

open FundamentalGroup

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G) {M : Type*} [TopologicalSpace M]

section Holonomy

variable (g : C(M, X)) {a b c : M}

/-- Homotopic loops have the same class. -/
theorem concatMk_congr {p q : Path x x} (h : p.Homotopic q) : Concat.mk p = Concat.mk q :=
  congrArg (fun r => MulOpposite.op (FundamentalGroup.fromPath r)) (Path.Homotopic.Quotient.eq.2 h)

/-- The holonomy depends only on the homotopy classes of the three paths. -/
theorem holonomy_congr {γa γa' : Path (g a) x} {γb γb' : Path (g b) x} {p p' : Path a b}
    (ha : γa.Homotopic γa') (hb : γb.Homotopic γb') (hp : p.Homotopic p') :
    holonomy φ g γa γb p = holonomy φ g γa' γb' p' :=
  congrArg φ (concatMk_congr ((ha.symm₂.hcomp (hp.map g)).hcomp hb))

/-- The holonomy of a concatenation is the product of the holonomies. -/
theorem holonomy_trans (γa : Path (g a) x) (γb : Path (g b) x) (γc : Path (g c) x)
    (p : Path a b) (q : Path b c) :
    holonomy φ g γa γc (p.trans q) = holonomy φ g γa γb p * holonomy φ g γb γc q := by
  rw [holonomy, holonomy, holonomy, ← map_mul, Concat.mk_mul_mk]
  refine congrArg φ (concatMk_congr (Path.Homotopic.Quotient.eq.1 ?_))
  simp only [Path.map_trans, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk γb),
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

/-- The holonomy of a constant path closed up by one path is trivial. -/
theorem holonomy_refl (γa : Path (g a) x) : holonomy φ g γa γa (Path.refl a) = 1 := by
  have h := holonomy_trans φ g γa γa γa (Path.refl a) (Path.refl a)
  rw [holonomy_congr φ g (.refl γa) (.refl γa)
    (Path.Homotopic.trans_refl (Path.refl a))] at h
  exact left_eq_mul.1 h

/-- The holonomy along a path under a composite is that along its image. -/
theorem holonomy_comp {N : Type*} [TopologicalSpace N] (f : C(M, N)) (g : C(N, X))
    {a' b' : N} (ha : a' = f a) (hb : b' = f b) (γa : Path (g (f a)) x) (γb : Path (g (f b)) x)
    (γa' : Path (g a') x) (γb' : Path (g b') x)
    (hγa : ∃ h : g (f a) = g a', (γa'.cast h rfl).Homotopic γa)
    (hγb : ∃ h : g (f b) = g b', (γb'.cast h rfl).Homotopic γb)
    (p : Path a b) (q : Path a' b') (hq : ∀ t, q t = f (p t)) :
    holonomy φ g γa' γb' q = holonomy φ (g.comp f) γa γb p := by
  subst ha hb
  obtain rfl : q = p.map f.continuous := Path.ext (funext hq)
  obtain ⟨_, hγa⟩ := hγa
  obtain ⟨_, hγb⟩ := hγb
  exact congrArg φ (concatMk_congr
    (((Path.Homotopic.symm₂ hγa).hcomp
      (Path.Homotopic.refl ((p.map f.continuous).map g.continuous))).hcomp hγb))

end Holonomy

section EdgeDegree

variable (T : TriangulationB M) (g : C(M, X)) (γ : ∀ v, Path (g (T.vertex v)) x)

/-- The constant path is the edge from a vertex to itself. -/
theorem edgePath_self {v : Fin T.numVertices} (h : {v, v} ∈ T.complex.faces) :
    T.edgePath h = Path.refl (T.vertex v) := by
  refine Path.ext (funext fun t => congrArg T.toHomeomorph (Subtype.ext ?_))
  show (T.complex.linePath _ _ _ t : Fin T.numVertices → ℝ) = _
  rw [AbstractSimplicialComplex.linePath_apply, ← add_smul, sub_add_cancel, one_smul]

/-- Along a face two edges run homotopic to the third. -/
theorem edgePath_trans_homotopic {a b c : Fin T.numVertices}
    (hf : {a, b, c} ∈ T.complex.faces) (hab : {a, b} ∈ T.complex.faces)
    (hbc : {b, c} ∈ T.complex.faces) (hac : {a, c} ∈ T.complex.faces) :
    ((T.edgePath hab).trans (T.edgePath hbc)).Homotopic (T.edgePath hac) := by
  classical
  have hmem : ∀ v ∈ ({a, b, c} : Finset (Fin T.numVertices)),
      (T.complex.vertex v : Fin T.numVertices → ℝ) ∈
        AbstractSimplicialComplex.closedFace {a, b, c} := fun v hv => by
    rw [AbstractSimplicialComplex.coe_vertex]
    exact AbstractSimplicialComplex.single_mem_closedFace hv
  have hline : ∀ (u v : Fin T.numVertices) (h : {u, v} ∈ T.complex.faces),
      u ∈ ({a, b, c} : Finset _) → v ∈ ({a, b, c} : Finset _) → ∀ t,
      (T.complex.linePath (T.complex.vertex u) (T.complex.vertex v)
        (T.segment_vertex_mem_realization h) t : Fin T.numVertices → ℝ) ∈
          AbstractSimplicialComplex.closedFace {a, b, c} := fun u v h hu hv t => by
    rw [AbstractSimplicialComplex.linePath_apply]
    exact AbstractSimplicialComplex.convex_closedFace _ (hmem u hu) (hmem v hv)
      (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _)
  have h := T.complex.homotopic_of_mem_closedFace hf
    ((T.complex.linePath (T.complex.vertex a) (T.complex.vertex b)
      (T.segment_vertex_mem_realization hab)).trans
      (T.complex.linePath (T.complex.vertex b) (T.complex.vertex c)
        (T.segment_vertex_mem_realization hbc)))
    (T.complex.linePath (T.complex.vertex a) (T.complex.vertex c)
      (T.segment_vertex_mem_realization hac))
    (fun t => by
      rw [Path.trans_apply]
      split_ifs
      · exact hline a b hab (by simp) (by simp) _
      · exact hline b c hbc (by simp) (by simp) _)
    (fun t => hline a c hac (by simp) (by simp) t)
  have h' := h.map ⟨T.toHomeomorph, T.toHomeomorph.continuous⟩
  rw [Path.map_trans] at h'
  exact h'

/-- Outside the edges of the complex the degree is one. -/
theorem edgeDegree_of_notMem {u v : Fin T.numVertices} (h : {u, v} ∉ T.complex.faces) :
    edgeDegree φ T g γ u v = 1 :=
  dif_neg h

/-- On an edge of the complex the degree is the inverse of the holonomy. -/
theorem edgeDegree_of_mem {u v : Fin T.numVertices} (h : {u, v} ∈ T.complex.faces) :
    edgeDegree φ T g γ u v = (holonomy φ g (γ u) (γ v) (T.edgePath h))⁻¹ :=
  dif_pos h

/-- The degree of a vertex with itself is one. -/
theorem edgeDegree_self (v : Fin T.numVertices) : edgeDegree φ T g γ v v = 1 := by
  have h : {v, v} ∈ T.complex.faces := by simpa using T.singleton_mem v
  rw [edgeDegree_of_mem φ T g γ h, edgePath_self, holonomy_refl, inv_one]

/-- Degrees are flat on faces. -/
theorem edgeDegree_trans {a b c : Fin T.numVertices} (hf : {a, b, c} ∈ T.complex.faces) :
    edgeDegree φ T g γ a c = edgeDegree φ T g γ b c * edgeDegree φ T g γ a b := by
  have hsub : ∀ u v, u ∈ ({a, b, c} : Finset (Fin T.numVertices)) →
      v ∈ ({a, b, c} : Finset (Fin T.numVertices)) → {u, v} ∈ T.complex.faces := fun u v hu hv =>
    T.down_closed _ hf _ (Finset.insert_subset hu (Finset.singleton_subset_iff.2 hv))
      (Finset.insert_nonempty _ _)
  have hab := hsub a b (by simp) (by simp)
  have hbc := hsub b c (by simp) (by simp)
  have hac := hsub a c (by simp) (by simp)
  rw [edgeDegree_of_mem φ T g γ hab, edgeDegree_of_mem φ T g γ hbc,
    edgeDegree_of_mem φ T g γ hac, ← mul_inv_rev, ← holonomy_trans,
    holonomy_congr φ g (.refl _) (.refl _) (edgePath_trans_homotopic T hf hab hbc hac)]

/-- The reversed pair has the inverse degree. -/
theorem edgeDegree_swap (u v : Fin T.numVertices) :
    edgeDegree φ T g γ v u = (edgeDegree φ T g γ u v)⁻¹ := by
  by_cases h : {u, v} ∈ T.complex.faces
  · have h' : ({u, v, u} : Finset _) ∈ T.complex.faces := by
      rwa [Finset.pair_comm v u, Finset.insert_idem]
    have := edgeDegree_trans φ T g γ h'
    rw [edgeDegree_self] at this
    exact eq_inv_of_mul_eq_one_left this.symm
  · rw [edgeDegree_of_notMem φ T g γ h,
      edgeDegree_of_notMem φ T g γ (by rwa [Finset.pair_comm]), inv_one]

end EdgeDegree

section Map

variable {N : Type*} [TopologicalSpace N] {T : TriangulationB M} {T' : TriangulationB N}
  {ι : Fin T.numVertices → Fin T'.numVertices}

variable {f : C(M, N)} (hι : Function.Injective ι)
  (hmem : ∀ s ∈ T.complex.faces, s.image ι ∈ T'.complex.faces)
  (happly : ∀ (y : T.complex.stdRealization) (y' : T'.complex.stdRealization),
    (∀ v, (y' : Fin T'.numVertices → ℝ) (ι v) = (y : Fin T.numVertices → ℝ) v) →
      T'.toHomeomorph y' = f (T.toHomeomorph y))
include happly

/-- A simplicial map over a map of spaces carries vertices to vertices. -/
theorem vertex_eq_apply (hι : Function.Injective ι) (v : Fin T.numVertices) :
    T'.vertex (ι v) = f (T.vertex v) :=
  happly _ _ fun w => by
    rw [AbstractSimplicialComplex.vertex_apply, AbstractSimplicialComplex.vertex_apply]
    simp [hι.eq_iff]

include hι hmem in
/-- A simplicial map over a map of spaces that carries the paths keeps the degrees. -/
theorem edgeDegree_map (g : C(N, X)) (g' : C(M, X)) (hg : ∀ m, g' m = g (f m))
    (γ : ∀ v, Path (g' (T.vertex v)) x) (γ' : ∀ v, Path (g (T'.vertex v)) x)
    (hγ : ∀ v, ∃ h : g' (T.vertex v) = g (T'.vertex (ι v)),
      ((γ' (ι v)).cast h rfl).Homotopic (γ v))
    {u v : Fin T.numVertices} (h : {u, v} ∈ T.complex.faces) :
    edgeDegree φ T' g γ' (ι u) (ι v) = edgeDegree φ T g' γ u v := by
  obtain rfl : g' = g.comp f := ContinuousMap.ext hg
  have h' : {ι u, ι v} ∈ T'.complex.faces := by simpa using hmem _ h
  rw [edgeDegree_of_mem φ T' g γ' h', edgeDegree_of_mem φ T _ γ h]
  refine congrArg _ (holonomy_comp φ f g (vertex_eq_apply happly hι u)
    (vertex_eq_apply happly hι v) (γ u) (γ v) _ _ (hγ u) (hγ v) _ _ fun t => happly _ _ fun w => ?_)
  show (T'.complex.linePath _ _ _ t : Fin T'.numVertices → ℝ) (ι w) =
    (T.complex.linePath _ _ _ t : Fin T.numVertices → ℝ) w
  rw [AbstractSimplicialComplex.linePath_apply, AbstractSimplicialComplex.linePath_apply]
  simp [AbstractSimplicialComplex.vertex_apply, hι.eq_iff]

end Map

section Marks

variable {M N : XManifold.{u} X x 2} {W : XCobordism.{u} X x 2} {m₀ : Mark x W.xBase₀}
  {m₁ : Mark x W.xBase₁} (F : Filling W m₀ m₁)

namespace Filling

/-- On the incoming base the degrees of a filling are those of its mark. -/
theorem deg_ι₀ {u v : Fin m₀.T.numVertices} (h : {u, v} ∈ m₀.T.faces) :
    F.deg φ (F.ι₀ u) (F.ι₀ v) = m₀.deg φ u v :=
  edgeDegree_map φ (f := ⟨W.incl₀, W.isClosedEmbedding₀.continuous⟩) F.injective₀ F.mem₀ F.apply₀
    W.charMap W.xBase₀.charMap (fun _ => rfl) m₀.path F.path F.path₀ h

/-- On the outgoing base the degrees of a filling are those of its mark. -/
theorem deg_ι₁ {u v : Fin m₁.T.numVertices} (h : {u, v} ∈ m₁.T.faces) :
    F.deg φ (F.ι₁ u) (F.ι₁ v) = m₁.deg φ u v :=
  edgeDegree_map φ (f := ⟨W.incl₁, W.isClosedEmbedding₁.continuous⟩) F.injective₁ F.mem₁ F.apply₁
    W.charMap W.xBase₁.charMap (fun _ => rfl) m₁.path F.path F.path₁ h

/-- The bases have no common vertex. -/
theorem ι₀_ne_ι₁ (a : Fin m₀.T.numVertices) (b : Fin m₁.T.numVertices) : F.ι₀ a ≠ F.ι₁ b := by
  intro h
  have ha := vertex_eq_apply (f := ⟨W.incl₀, W.isClosedEmbedding₀.continuous⟩) F.apply₀
    F.injective₀ a
  have hb := vertex_eq_apply (f := ⟨W.incl₁, W.isClosedEmbedding₁.continuous⟩) F.apply₁
    F.injective₁ b
  refine Set.disjoint_left.1 W.disjoint_range ⟨m₀.T.vertex a, rfl⟩ ⟨m₁.T.vertex b, ?_⟩
  exact hb.symm.trans ((congrArg _ h).symm.trans ha)

end Filling

/-- Isomorphic marks have the same degrees. -/
theorem Mark.Iso.deg_eq {f : M.XHomeomorph N} {m : Mark x M} {m' : Mark x N} (i : Mark.Iso f m m')
    {u v : Fin m.T.numVertices} (h : {u, v} ∈ m.T.faces) :
    m'.deg φ (i.e u) (i.e v) = m.deg φ u v :=
  edgeDegree_map φ (f := ⟨f.toDiffeomorph, f.toDiffeomorph.continuous⟩) i.e.injective
    (fun s hs => (i.mem_iff s).2 hs) i.apply N.charMap M.charMap
    (fun m => (f.charMap_comp m).symm) m.path m'.path i.path h

end Marks

end HQFT.StateSum

end
