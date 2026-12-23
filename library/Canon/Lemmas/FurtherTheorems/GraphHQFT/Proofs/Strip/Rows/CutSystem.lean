/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Signs
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.ClosingDegree
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.Isotopy
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.Opened
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.SheetMap
import Canon.Lemmas.Triangulation.TwistedBoundary

/-!
# The triangulation of a plexus as a system in the exterior of its graph

The tetrahedra of a plexus, cut open along the strips, are a system in the exterior of the thickened
graph.  Its free faces are the triangles of the rows on the sheets.

## Main definitions

* `FurtherTheory.GraphHQFT.PlexusPresentation.CutSystem`: such systems.

## Main results

* `FurtherTheory.GraphHQFT.PlexusPresentation.IsStripMap.exists_cutSystem`
-/

open Set Function RibbonGraphB AlgebraicTopology DefectTQFT DefectTQFT.SurgeryHQFT
open FieldTheoryResults.CutOpen FieldTheoryResults.RimSystem HQFT.StateSum
open FieldTheoryResults.Orbifold (faceMapping freeFaces)
open scoped Manifold unitInterval

universe w' v'

noncomputable section

namespace FurtherTheory.GraphHQFT

namespace RibbonGraph

/-- **Neighbouring triangles of a row** have a common side. -/
theorem Row.sum_side_eq {n : ℕ} {t : Fin n → Bool} (x : Row t) {i i' : Fin n}
    (h : i.succ = i'.castSucc) (q : stdSimplex ℝ (Fin 2)) :
    ∑ j, stdSimplex.map (bif t i then 2 else 0 : Fin 3).succAbove q j • x.corner i j =
      ∑ j, stdSimplex.map (1 : Fin 3).succAbove q j • x.corner i' j := by
  have key : ∀ (f : Fin 2 → Fin 3) (c : Fin 3 → ℝ × ℝ),
      ∑ i, stdSimplex.map f q i • c i = q 0 • c (f 0) + q 1 • c (f 1) := by
    intro f c
    simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_smul]
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun j => {f j}) (by simp [eq_comm])]
    simp
  have h₁ := x.line_succ i
  rw [key, key]
  cases ht : t i <;> rw [ht] at h₁ <;> simp only [Bool.not_true, Bool.not_false] at h₁ <;>
    simp [Row.corner, ht, ← h, h₁, Fin.succAbove]

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} {n : Γ.Leg → ℕ}
  {t : ∀ l, Fin (n l) → Bool} (x : ∀ l, Row (t l))

/-- The corners of the triangles of the rows are on the strips. -/
theorem StripMap.rowTri_vertex_mem (A : Γ.StripMap) (a : (Σ l, Fin (n l)) × Bool) (j : Fin 3) :
    A.rowTri x a (stdSimplex.vertex j) ∈ Γ.core := by
  obtain ⟨s, hs, z, h⟩ := (x a.1.1).exists_sum_vertex a.1.2 j
  have hp : ((s, outward z) : ℝ × ℝ) ∈ stripBox := ⟨hs, outward_mem z⟩
  have h₁ := (sides_of_corners (A.continuousOn a.1.1.tip) (A.bijOn _) (A.map_corner _)).1 z s hs
  change sheet _ (A.map _ (∑ j', stdSimplex.vertex (S := ℝ) j j' • (x a.1.1).corner a.1.2 j')) ∈ _
  rw [h, show A.map a.1.1.tip (s, outward z) = ((A.map a.1.1.tip (s, outward z)).1, outward z) from
    Prod.ext rfl h₁, sheet_outward]
  exact mem_iUnion.2 ⟨_, _, ⟨((A.bijOn _).mapsTo hp).1, mem_singleton _, outward_mem _⟩, rfl⟩

/-- **The triangles of the rows cover the rim** of the exterior. -/
theorem rim_region_rowTri (hΓ : ∀ c, ∃ top, Γ.legs c top ≠ [])
    (hE : ∀ h : Fin Γ.arcs × Bool, ∃ l : Γ.Leg, l.tip = h) (A : Γ.StripMap) {X : Type v'}
    [TopologicalSpace X] {y : X} {g : C(↥Γ.supportᶜ, X)} (η : ∀ q, Path (g q) y) :
    (Γ.region g η (A.rowTri x)).rim = Γ.exterior ∩ Γ.body := by
  obtain ⟨K⟩ := nonempty_closing hΓ
  refine subset_antisymm (iUnion_subset fun a => ?_) fun w hw => ?_
  · rintro _ ⟨q, rfl⟩
    have hp := (A.bijOn a.1.1.tip).mapsTo ((x a.1.1).sum_corner_mem a.1.2 q)
    refine ⟨(K.press_sheet _ _ hp).1, ?_⟩
    rw [← iUnion_block hΓ]
    exact mem_iUnion.2 ⟨_, mem_image_of_mem _ (sheet_mem_box hp)⟩
  · obtain ⟨⟨h, o⟩, p, hp, rfl⟩ := exists_sheet_eq hΓ hw.1 hw.2
    obtain ⟨l, rfl⟩ := hE h
    obtain ⟨p', hp', rfl⟩ := (A.bijOn l.tip).surjOn hp
    obtain ⟨i, q, rfl⟩ := (x l).exists_corner_sum hp'
    refine mem_iUnion.2 ⟨(⟨l, i⟩, !o), q, ?_⟩
    change sheet (l.tip, !!o) _ = _
    rw [Bool.not_not]

end RibbonGraph

namespace PlexusPresentation

open RibbonGraph

variable {X : Type v'} [TopologicalSpace X] {x₀ : X} {P : GGraph X x₀} (Q : PlexusPresentation P)

/-- **Systems in the exterior that are the triangulation cut open** along the strips.  The side of
the last triangle of a strip is known. -/
structure CutSystem {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x₀ ≃* G}
    {x : ∀ l, Row (Q.mark l)} {A : P.graph.StripMap} {η : ∀ q, Path (Q.map.1.1 q) x₀}
    (S : (P.graph.region Q.map.1.1 η (A.rowTri x)).System φ) where
  /-- The tetrahedra of the system in the triangulation. -/
  tet : Fin S.system.card ≃ Q.T.Simplex 3
  positive_iff : ∀ t, S.system.positive t ↔ Q.sign (tet t) = -1
  mate_eq_some_iff : ∀ a b, S.system.mate a = some b ↔ (tet a.1).face a.2 ∉ Q.switches ∧
    tet b.1 ≠ tet a.1 ∧ (tet b.1).face b.2 = (tet a.1).face a.2
  exists_place_face : ∀ a l j, (tet a.1).face a.2 = (Q.strip l j).1 →
    ∃ o, (j.succ = Fin.last _ → o = (Q.side (tet a.1) a.2).2) ∧
      ∀ q, S.place (faceMapping S.system a q) = A.rowTri x (⟨l, j⟩, o) q
  cell_vertex_eq_iff : ∀ t i t' i', S.system.cell t (stdSimplex.vertex i) =
    S.system.cell t' (stdSimplex.vertex i') ↔ (tet t).vertex i = (tet t').vertex i'
  deg_edge : ∀ t (a b : Fin 4) {w w' : ↥P.graph.supportᶜ} (δ : Path w w'),
    w = Q.T.vertex ((tet t).vertex a) → w' = Q.T.vertex ((tet t).vertex b) →
      (∀ s ∈ Ioo (0 : I) 1, ∀ v ∈ (tet t).1, 0 < (Q.T.toHomeomorph.symm (δ s)).1 v) →
        S.degree.deg (S.system.edge t a b) = (pathsDegree φ Q.map.1.1 η).deg δ

variable {Q}

/-- A vertex on a strip is behind or in front of it. -/
theorem exists_vertex_eq_block {v : Fin Q.T.numVertices} {x : ∀ l, Row (Q.mark l)}
    {A : P.graph.StripMap} (hA : Q.IsStripMap x A) (hv : Q.T.vertex v ∈ P.graph.core) :
    ∃ (l : P.graph.Leg) (s : ℝ) (z : Bool), s ∈ Icc (0 : ℝ) 1 ∧
      ∀ o, Q.T.vertex v = block (l.tip, o) (s, 0, outward z) := by
  rw [Q.core_eq] at hv
  obtain ⟨l, hl⟩ := mem_iUnion.1 hv
  rw [Q.strip_eq_union] at hl
  obtain ⟨i, q, hq⟩ := mem_iUnion.1 hl
  have h := (Q.strip l i).1.symm_toSingular_apply q v
  rw [hq, TriangulationB.vertex, Homeomorph.symm_apply_apply,
    AbstractSimplicialComplex.coe_vertex, Pi.single_eq_same] at h
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h ▸ one_ne_zero)
  have hj : (Q.strip l i).1.vertex j = v := by simpa using fun h' => hj (if_neg h')
  obtain ⟨s, hs, z, h⟩ := (x l).exists_sum_vertex i j
  have hp : ((s, outward z) : ℝ × ℝ) ∈ stripBox := ⟨hs, outward_mem z⟩
  have h₁ := (sides_of_corners (A.continuousOn l.tip) (A.bijOn _) (A.map_corner _)).1 z s hs
  refine ⟨l, (A.map l.tip (s, outward z)).1, z, ((A.bijOn _).mapsTo hp).1, fun o => ?_⟩
  rw [← hj, ← (Q.strip l i).1.toSingular_vertex, hA l i _ o, h, h₁]

/-- A vertex of the triangulation is one point of the exterior. -/
theorem IsStripMap.eq_of_press_eq_vertex {x : ∀ l, Row (Q.mark l)} {A : P.graph.StripMap}
    (hA : Q.IsStripMap x A) (hΓ : ∀ c, ∃ top, P.graph.legs c top ≠ []) (K : P.graph.Closing)
    {v : Fin Q.T.numVertices} {e e' : P.graph.exterior} (h : K.press (1, e) = Q.T.vertex v)
    (h' : K.press (1, e') = Q.T.vertex v) : e = e' := by
  by_cases hv : Q.T.vertex v ∈ P.graph.core
  · obtain ⟨l, s, z, hs, hb⟩ := exists_vertex_eq_block hA hv
    have key : ∀ e : P.graph.exterior, K.press (1, e) = Q.T.vertex v →
        (e : P.space.W) = Q.T.vertex v := fun e h => by
      obtain ⟨⟨h', o⟩, p, hp, he⟩ := exists_sheet_eq hΓ e.2
        ((K.press_mem_core_iff e).1 (h ▸ hv))
      obtain ⟨l', rfl⟩ := Q.exists_tip h'
      obtain ⟨hm, hK⟩ := K.press_sheet (l'.tip, o) p hp
      rw [show (⟨sheet (l'.tip, o) p, hm⟩ : P.graph.exterior) = e from Subtype.ext he, h] at hK
      have h₂ : outward z = p.2 :=
        (strip_cases l l' o o (p := (s, outward z)) ⟨hs, outward_mem z⟩ hp (hb o ▸ hK)).1
      rw [← he, hK, ← h₂, ← sheet_outward, h₂]
    exact Subtype.ext ((key e h).trans (key e' h').symm)
  · exact K.isClosing.eq_of_notMem (show K.press (1, e) ∉ _ from h ▸ hv) (h.trans h'.symm)

/-- Two free faces over two sheets are one over each of them. -/
theorem exists_face_over {E W : Type} [TopologicalSpace E] {B : Set E} {T : TetraSystem E B}
    {p : E → W} (hp : Injective p) {a : Bool → Fin T.card × Fin 4} (ha : ∀ b, T.mate (a b) = none)
    (hne : a true ≠ a false) {tri : Bool → stdSimplex ℝ (Fin 3) → W}
    (h : ∀ b, ∃ o, ∀ q, p (faceMapping T (a b) q) = tri o q) (o : Bool) :
    ∃ b, ∀ q, p (faceMapping T (a b) q) = tri o q := by
  choose o' ho' using h
  have h' : o' true ≠ o' false := fun h =>
    hne (eq_of_faceMapping_eq (ha true) (hp (by rw [ho', ho', h])))
  obtain ⟨b, rfl⟩ : ∃ b, o' b = o := by
    by_contra! h
    have h₁ := h true
    have h₂ := h false
    revert h' h₁ h₂
    cases o' true <;> cases o' false <;> cases o <;> simp
  exact ⟨b, ho' b⟩

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x₀ ≃* G)

theorem IsStripMap.exists_cutSystem {x : ∀ l, Row (Q.mark l)} {A : P.graph.StripMap}
    (hA : Q.IsStripMap x A) (hΓ : ∀ c, ∃ top, P.graph.legs c top ≠ [])
    {η : ∀ q, Path (Q.map.1.1 q) x₀}
    (hreg : (P.graph.region Q.map.1.1 η (A.rowTri x)).IsRegular) :
    ∃ S : (P.graph.region Q.map.1.1 η (A.rowTri x)).System φ, Nonempty (Q.CutSystem S) := by
  obtain ⟨K⟩ := nonempty_closing hΓ
  obtain ⟨S₀, hS₀⟩ := hreg.exists_system φ
  have hrim := rim_region_rowTri x hΓ Q.exists_tip A η
  let u : S₀.Space ≃ₜ P.graph.exterior :=
    S₀.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr S₀.range_place)
  have : T2Space P.space.W := Q.T.toHomeomorph.t2Space
  have : T2Space S₀.Space := S₀.isEmbedding.t2Space
  let c : C(S₀.Space, P.space.W) :=
    (homotopySlice K.press 1).comp (u : C(S₀.Space, P.graph.exterior))
  have hc : IsClosing c (slits Q.tetrahedra Q.cut) := by
    rw [slits_cut]
    exact K.isClosing.comp_homeomorph u
  choose f hf using Q.exists_press K
  let f' : Fin Q.tetrahedra.card → C(stdSimplex ℝ (Fin 4), S₀.Space) := fun t =>
    (u.symm : C(P.graph.exterior, S₀.Space)).comp (f (Q.tet t))
  have hplace : ∀ t y, u (f' t y) = f (Q.tet t) y := fun t y => u.apply_symm_apply _
  have hf' : ∀ t y, c (f' t y) = Q.tetrahedra.cell t y := fun t y =>
    (congrArg (fun e => K.press (1, e)) (hplace t y)).trans (hf _ _)
  have hT : Q.tetrahedra.IsGlued :=
    FieldTheoryResults.RimSystem.isGlued_ofTriangulation Q.sign Q.isFundamentalCycle.2.1
  have hinj : ∀ t, Injective (Q.tetrahedra.cell t) := fun t =>
    (Q.tet t).isEmbedding_toSingular.injective
  have hB : ∀ e, e ∈ S₀.place ⁻¹' (P.graph.region Q.map.1.1 η (A.rowTri x)).rim ↔
      c e ∈ slits Q.tetrahedra Q.cut ∪ (𝓡∂ 3).boundary P.space.W := fun e => by
    have h : S₀.place e ∈ P.graph.exterior := (u e).2
    rw [slits_cut, Q.boundary_eq, union_empty, mem_preimage, hrim]
    exact (and_iff_right h).trans (K.press_mem_core_iff (u e)).symm
  set D := pathsDegree φ Q.map.1.1 η
  set T := opened Q.exists_mate_mem hc hf' hT hinj hB
  have hsome : ∀ a b, T.mate a = some b ↔ a ∉ Q.cut ∧ Q.tetrahedra.mate a = some b :=
    mate_opened Q.exists_mate_mem hc hf' hT hinj hB
  have hmate : ∀ a b, T.mate a = some b ↔ (Q.tet a.1).face a.2 ∉ Q.switches ∧
      Q.tet b.1 ≠ Q.tet a.1 ∧ (Q.tet b.1).face b.2 = (Q.tet a.1).face a.2 := fun a b =>
    (hsome a b).trans (and_congr_right' Q.mate_eq_some_iff)
  have hpos : ∀ t, T.positive t ↔ Q.sign (Q.tet t) = -1 := fun t =>
    (iff_of_eq (congrArg (· = true) (positive_opened Q.exists_mate_mem hc hf' hT hinj hB t))).trans
      (Q.positive_tetrahedra t)
  have hnone : ∀ a, T.mate a = none ↔ a ∈ Q.cut := fun a => by
    rw [Option.eq_none_iff_forall_ne_some]
    refine ⟨fun h => by_contra fun ha => ?_, fun ha b h => ((hsome a b).1 h).1 ha⟩
    obtain ⟨b, hb⟩ := Q.exists_mate a
    exact h b ((hsome a b).2 ⟨ha, hb⟩)
  have hface : ∀ a l j, (Q.tet a.1).face a.2 = (Q.strip l j).1 →
      ∃ o, (j.succ = Fin.last _ → o = (Q.side (Q.tet a.1) a.2).2) ∧
        ∀ q, S₀.place (faceMapping T a q) = A.rowTri x (⟨l, j⟩, o) q := by
    intro a l j h
    obtain ⟨o, ho⟩ := hA.exists_lift hΓ K (hf _) h
    refine ⟨!o, fun hj => ?_, fun q =>
      (congrArg Subtype.val (hplace a.1 _)).trans ((ho q).trans ?_)⟩
    · rw [hA.lift_eq hΓ K (hf _) hj h ho, Bool.not_not]
    · change _ = sheet (l.tip, !!o) _
      rw [Bool.not_not]
  have hvert : ∀ t i,
      K.press (1, u (f' t (stdSimplex.vertex i))) = Q.T.vertex ((Q.tet t).vertex i) :=
    fun t i => (hf' t _).trans ((Q.tet t).toSingular_vertex i)
  have hvertex : ∀ t i t' i', f' t (stdSimplex.vertex i) = f' t' (stdSimplex.vertex i') ↔
      (Q.tet t).vertex i = (Q.tet t').vertex i' := fun t i t' i' => by
    refine ⟨fun h => Q.T.vertex_injective ?_, fun h => u.injective
      (hA.eq_of_press_eq_vertex hΓ K (hvert t i) (h ▸ hvert t' i'))⟩
    rw [← hvert, h, hvert]
  have hedge : ∀ t (a b : Fin 4) {w w' : ↥P.graph.supportᶜ} (δ : Path w w'),
      w = Q.T.vertex ((Q.tet t).vertex a) → w' = Q.T.vertex ((Q.tet t).vertex b) →
        (∀ s ∈ Ioo (0 : I) 1, ∀ v ∈ (Q.tet t).1, 0 < (Q.T.toHomeomorph.symm (δ s)).1 v) →
          (S₀.degree.gauge fun z => K.shift D (u z)).deg (T.edge t a b) = D.deg δ := by
    intro t a b w w' δ hw hw' hδ
    obtain ⟨p, hp, -⟩ := (Q.tet t).exists_path_toSingular (a := stdSimplex.vertex a)
      (b := stdSimplex.vertex b) (fun _ => Q.card_le) ((δ.map continuous_subtype_val).cast
        (((Q.tet t).toSingular_vertex a).trans hw.symm)
          (((Q.tet t).toSingular_vertex b).trans hw'.symm))
          hδ
    have hp' : ∀ s, K.press (1, u (f' t (p s))) = δ s := fun s => (hf' t _).trans (hp s)
    have hfree : ∀ s, f' t (p s) ∈ (P.graph.region Q.map.1.1 η (A.rowTri x)).free S₀.place :=
      fun s h => K.press_notMem_support 0 (u (f' t (p s))) (hp' s ▸ (δ s).2) (by
        rw [K.press_zero]
        exact h)
    let q : Path (⟨_, hfree 0⟩ : (P.graph.region Q.map.1.1 η (A.rowTri x)).free S₀.place)
        ⟨_, hfree 1⟩ :=
      { toFun := fun s => ⟨f' t (p s), hfree s⟩
        continuous_toFun := ((f' t).continuous.comp p.continuous).subtype_mk _
        source' := rfl
        target' := rfl }
    have h₁ := S₀.degree_free q
    rw [hS₀, hS₀, inv_one, one_mul, mul_one] at h₁
    have h₂ := K.deg_eq D (p.map (u.continuous.comp (f' t).continuous))
      (fun s h => (δ s).2 (hp' s ▸ h))
        (q.map (FurtherTheorems.GraphHQFT.Region.freeMap _ S₀.place).continuous)
        (fun s => rfl) δ fun s => (hp' s).symm
    have : ContractibleSpace (stdSimplex ℝ (Fin 4)) :=
      (convex_stdSimplex ℝ (Fin 4)).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
    have h₃ : S₀.degree.deg (T.edge t a b) = S₀.degree.deg (q.map continuous_subtype_val) :=
      (S₀.degree.deg_congr ((SimplyConnectedSpace.paths_homotopic _ p).map (f' t))).trans
        (S₀.degree.deg_eq_of_apply_eq _ _ fun s => rfl)
    rw [h₂, PathDegree.gauge_deg, h₃, h₁]
    rfl
  refine ⟨{
    Space := S₀.Space
    place := S₀.place
    isEmbedding := S₀.isEmbedding
    range_place := S₀.range_place
    system := T
    isGlued := isGlued_opened Q.exists_mate_mem hc hf' hT hinj hB
    isLocalCycleAt := fun z hz => ?_
    mem_freeFaces := fun g => ⟨?_, ?_⟩
    degree := S₀.degree.gauge fun z => K.shift D (u z)
    gauge := fun z => K.shift D (u z)
    gauge_vertex := fun z a i h => ?_
    degree_free := fun {a b} p => ?_ }, ⟨{
    tet := Q.tet
    positive_iff := fun t => ?_
    mate_eq_some_iff := fun a b => ?_
    exists_place_face := hface
    cell_vertex_eq_iff := hvertex
    deg_edge := hedge }⟩⟩
  · have hz' : S₀.place z ∉ P.graph.body := fun h => hz (hrim ▸ ⟨(u z).2, h⟩)
    have h₀ : singularChainPush 3 S₀.place T.chain =
        singularChainPush 3 ⟨Subtype.val, continuous_subtype_val⟩
          (singularChainPush 3 (u : C(S₀.Space, P.graph.exterior)) T.chain) := by
      rw [← singularChainPush_comp]
      rfl
    have h₁ : singularChainPush 3 (homotopySlice K.press 1)
        (singularChainPush 3 (u : C(S₀.Space, P.graph.exterior)) T.chain) =
          Q.T.signedChain Q.sign := by
      rw [← singularChainPush_comp, ← chain_ofTriangulation Q.isFundamentalCycle.2.1]
      change singularChainPush 3 c (∑ t, Finsupp.single (SingularSimplex.ofMap (f' t)) _) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [singularChainPush_single_ofMap, show c.comp (f' t) = Q.tetrahedra.cell t from
        ContinuousMap.ext (hf' t)]
      rfl
    have hcl : IsClosed (S₀.place ⁻¹' (P.graph.region Q.map.1.1 η (A.rowTri x)).rim) := by
      rw [hrim]
      exact (P.graph.isClosed_exterior.inter P.graph.isCompact_body.isClosed).preimage
        S₀.place.continuous
    refine h₀ ▸ K.isLocalCycleAt ?_ hz' (h₁ ▸ Q.isFundamentalCycle.2.2 (S₀.place z) ?_)
    · rw [singularChainBoundary_singularChainPush]
      exact singularChainPush_mem_singularChainsIn 2 _ (fun z hz => (hrim ▸ hz).2)
        (T.boundary_chain_mem hcl)
    · change S₀.place z ∈ (𝓡∂ (2 + 1)).interior P.space.W
      rw [← ModelWithCorners.compl_boundary, Q.boundary_eq]
      exact notMem_empty _
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨l, j, h⟩ := (hnone a).1 ha
    obtain ⟨o, -, ho⟩ := hface a l j h.symm
    exact ⟨_, ho⟩
  · rintro ⟨⟨⟨l, j⟩, o⟩, hg⟩
    -- the two sides of the triangle are on different sheets
    have hside : ∀ b, ∃ a : Fin T.card × Fin 4,
        Q.side (Q.tet a.1) a.2 = ((Q.strip l j).1, b) := fun b => by
      obtain ⟨c, hc, -⟩ := existsUnique_side_eq (Q := Q) ((Q.strip l j).1, b)
      exact ⟨(Q.tet.symm c.1, c.2), by rwa [Q.tet.apply_symm_apply]⟩
    choose a ha using hside
    have hfst : ∀ b, (Q.tet (a b).1).face (a b).2 = (Q.strip l j).1 := fun b =>
      congrArg Prod.fst (ha b)
    have ha' : ∀ b, T.mate (a b) = none := fun b => (hnone (a b)).2 ⟨l, j, (hfst b).symm⟩
    have hne : a true ≠ a false := fun h => by
      have h₂ := ha true
      rw [h, ha false] at h₂
      exact Bool.false_ne_true (congrArg Prod.snd h₂)
    obtain ⟨b, hb⟩ := exists_face_over S₀.isEmbedding.injective ha' hne
      (tri := fun o q => A.rowTri x (⟨l, j⟩, o) q)
      (fun b => (hface (a b) l j (hfst b)).imp fun _ h => h.2) o
    exact ⟨a b, ha' b, funext fun q => S₀.isEmbedding.injective ((hb q).trans (hg q).symm)⟩
  · exact K.shift_eq_one D (mem_of_eq_of_mem h (A.rowTri_vertex_mem x a i))
  · rw [PathDegree.gauge_deg, S₀.degree_free p, hS₀, hS₀, inv_one, one_mul, mul_one]
  · exact hpos t
  · exact hmate a b

variable {φ} {x : ∀ l, Row (Q.mark l)} {A : P.graph.StripMap} {η : ∀ q, Path (Q.map.1.1 q) x₀}
  {S : (P.graph.region Q.map.1.1 η (A.rowTri x)).System φ} (h : Q.CutSystem S)

include h

/-- The free faces are those in the strips. -/
theorem CutSystem.mate_eq_none_iff (a : Fin S.system.card × Fin 4) :
    S.system.mate a = none ↔ (h.tet a.1).face a.2 ∈ Q.switches := by
  rw [Option.eq_none_iff_forall_ne_some]
  refine ⟨fun ha => by_contra fun h' => ?_, fun ha b hb => ((h.mate_eq_some_iff a b).1 hb).1 ha⟩
  obtain ⟨c, hc, -⟩ := existsUnique_side_eq (Q := Q)
    ((h.tet a.1).face a.2, !(Q.side (h.tet a.1) a.2).2)
  have hc₁ : c.1.face c.2 = (h.tet a.1).face a.2 := congrArg Prod.fst hc
  refine ha (h.tet.symm c.1, c.2) ((h.mate_eq_some_iff _ _).2 ⟨h', fun h₁ => ?_, ?_⟩)
  · rw [h.tet.apply_symm_apply] at h₁
    rw [h₁] at hc hc₁
    rw [(h.tet a.1).face_injective hc₁] at hc
    simpa using congrArg Prod.snd hc
  · rwa [h.tet.apply_symm_apply]

/-- **The faces in the strips** are on the sheets that the signs of their tetrahedra give. -/
theorem CutSystem.place_face (hreg : (P.graph.region Q.map.1.1 η (A.rowTri x)).IsRegular)
    {a : Fin S.system.card × Fin 4} {l : P.graph.Leg} {j : Fin (Q.number l)}
    (ha : (h.tet a.1).face a.2 = (Q.strip l j).1) (q : stdSimplex ℝ (Fin 3)) :
    S.place (faceMapping S.system a q) = A.rowTri x (⟨l, j⟩, (Q.side (h.tet a.1) a.2).2) q := by
  have hout : ∀ a, S.system.outgoing a = !(Q.side (h.tet a.1) a.2).2 := fun ⟨t, i⟩ => by
    have h₁ := h.positive_iff t
    unfold TetraSystem.outgoing side
    rcases Int.units_eq_one_or (Q.sign (h.tet t)) with h₂ | h₂ <;> rw [h₂] at h₁ ⊢ <;>
      cases h₃ : S.system.positive t <;> simp [h₃] at h₁ <;> fin_cases i <;>
        simp [DualModel.isUpper] <;> decide
  have key : ∀ m (j : Fin (Q.number l)), (j : ℕ) + m + 1 = Q.number l →
      ∀ a, (h.tet a.1).face a.2 = (Q.strip l j).1 → ∀ o,
        (∀ q, S.place (faceMapping S.system a q) = A.rowTri x (⟨l, j⟩, o) q) →
          o = (Q.side (h.tet a.1) a.2).2 := by
    intro m
    induction m with
    | zero =>
      intro j hj a ha o ho
      obtain ⟨o', h₁, h₂⟩ := h.exists_place_face a l j ha
      have h₃ := hreg.isProper.injective_face (ContinuousMap.ext fun q => (ho q).symm.trans (h₂ q) :
        A.rowTri x (⟨l, j⟩, o) = A.rowTri x (⟨l, j⟩, o'))
      obtain rfl : o = o' := congrArg Prod.snd h₃
      exact h₁ (Fin.ext hj)
    | succ m ih =>
      intro j hj a ha o ho
      let j' : Fin (Q.number l) := ⟨j + 1, by omega⟩
      obtain ⟨a', ha', ho'⟩ := S.exists_faceMapping_eq hreg.isProper (⟨l, j'⟩, o)
      have hs : (h.tet a'.1).face a'.2 = (Q.strip l j').1 := by
        obtain ⟨l₁, j₁, h₁⟩ := (h.mate_eq_none_iff a').1 ha'
        obtain ⟨o₁, -, h₂⟩ := h.exists_place_face a' l₁ j₁ h₁.symm
        have h₃ := hreg.isProper.injective_face (ContinuousMap.ext fun q =>
          (ho' q).symm.trans (h₂ q) : A.rowTri x (⟨l, j'⟩, o) = A.rowTri x (⟨l₁, j₁⟩, o₁))
        obtain ⟨rfl, h₄⟩ := Sigma.mk.inj_iff.1 (congrArg Prod.fst h₃)
        obtain rfl : j' = j₁ := eq_of_heq h₄
        exact h₁.symm
      have h₁ := ih j' (by simp only [j']; omega) a' hs o ho'
      have h₂ := S.outgoing_of_side_eq hreg (i := (⟨l, j⟩, o)) (i' := (⟨l, j'⟩, o))
        (m := bif Q.mark l j then 2 else 0) (m' := 1) (fun h => by
          have := congrArg (fun a => (a.1.2 : ℕ)) h
          simp [j'] at this)
        (fun q => congrArg (fun p => sheet _ (A.map _ p)) ((x l).sum_side_eq (Fin.ext rfl) q))
        ((h.mate_eq_none_iff a).2 ⟨l, j, ha.symm⟩) ha' ho ho'
      rw [hout, hout, ← h₁] at h₂
      revert h₂
      cases Q.mark l j <;> cases o <;> cases (Q.side (h.tet a.1) a.2).2 <;> decide
  obtain ⟨o, -, ho⟩ := h.exists_place_face a l j ha
  rw [ho, key (Q.number l - j - 1) j (by omega) a ha o ho]

end PlexusPresentation

end FurtherTheory.GraphHQFT

end
