/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.MarkedSurface.ArcPath
import Canon.Lemmas.FurtherTheory.MarkedSurface.EdgePath
import Canon.MarkedSurface.BandGraph.Collection

/-!
# The elements of generalized arcs

On a surface without punctures every path between marked points, which may cross itself, has
exactly one element in the field of a seed. It is the value of the two cusps between which a lift
of a homotopic path runs, so it depends on the homotopy class alone. An arc has the element of the
paths that trace it.

## Main results

* `FurtherTheory.exists_forall_isCurveElement_path_iff`: the elements as values of pairs of cusps.
* `FurtherTheory.existsUnique_isCurveElement_path`: existence and uniqueness.
-/

open Set Filter Topology Surface FareySet FareySet.IdealTriangulation MarkedSurface
open scoped Manifold unitInterval

noncomputable section

namespace FurtherTheory

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {M : Finset S} {G C E : Type*} [Group G] [CircularOrder C] [MulAction G C] [TopologicalSpace E]
  [MulAction G E] [SimplyConnectedSpace E] {p : E → {x : S // x ∉ (↑M : Set S)}}
  {cusp : C → Filter E} {a b : S} {γ : Path a b} {v w : C}

variable (p cusp) in
/-- The path `γ` is homotopic to one with a lift from the cusp `v` to the cusp `w`. -/
def RunsBetween (γ : Path a b) (v w : C) : Prop :=
  ∃ η u, γ.Homotopic η ∧ IsLiftedArc p cusp η u v w

section Boundary

variable (hbd : ∀ q ∈ M, q ∈ (𝓡∂ 2).boundary S) (ha : a ∈ M) (hb : b ∈ M)

include hbd ha hb in
/-- The cusps of a path are unique up to a deck transformation. -/
theorem RunsBetween.exists_smul_eq {ι : Type*} (L : FareySet.IdealTriangulation G p cusp ι)
    (h : RunsBetween p cusp γ v w) {v' w' : C} (h' : RunsBetween p cusp γ v' w') :
    ∃ g : G, g • v = v' ∧ g • w = w' := by
  obtain ⟨η, u, hη, hu⟩ := h
  obtain ⟨η', u', hη', hu'⟩ := h'
  exact exists_smul_eq_of_homotopic hbd L ha hb (hη.symm.trans hη') hu hu'

end Boundary

section Ends

variable [CompactSpace S] {ι : Type*} (L : FareySet.IdealTriangulation G p cusp ι)

omit [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- The cusps of a path lie over its ends. -/
theorem RunsBetween.cuspPoint_eq (h : RunsBetween p cusp γ v w) :
    L.cuspPoint M.finite_toSet v = a ∧ L.cuspPoint M.finite_toSet w = b := by
  obtain ⟨η, u, -, hu⟩ := h
  simpa using L.cuspPoint_eq_of_isLiftedArc M.finite_toSet η.continuous hu

omit [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- A curve with a lift between two cusps is a path between the points under them. -/
theorem exists_path_of_isLiftedArc (hv : L.cuspPoint M.finite_toSet v = a)
    (hw : L.cuspPoint M.finite_toSet w = b) {g : ℝ → S} (hg : ContinuousOn g (Icc 0 1))
    {u : Ioo (0 : ℝ) 1 → E} (hu : IsLiftedArc p cusp (fun s : I => g s) u v w) :
    ∃ δ : Path a b, (∀ s, δ s = g s) ∧ IsLiftedArc p cusp δ u v w := by
  have hgc : Continuous fun s : I => g s := hg.domRestrict
  obtain ⟨h0, h1⟩ := L.cuspPoint_eq_of_isLiftedArc M.finite_toSet hgc hu
  exact ⟨⟨⟨_, hgc⟩, h0.symm.trans hv, h1.symm.trans hw⟩, fun s => rfl, hu⟩

end Ends

section Triangles

variable [IsManifold (𝓡∂ 2) 1 S] [CompactSpace S] {o : Manifold.Orientation (𝓡∂ 2) S} {ι : Type*}
  {T : ι → Arc (𝓡∂ 2) M} {R : Realisation o T}
  {L : FareySet.IdealTriangulation G p cusp (ι ⊕ Fin R.segmentCount)}
  {π : C × C × C → Fin R.faceCount × Fin 3}
  (hbd : ∀ q ∈ M, q ∈ (𝓡∂ 2).boundary S) (ha : a ∈ M) (hb : b ∈ M)
  (hπ : IsCornerMap G L.label
    (R.triangulation : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _).side π)
  (hL : HasFaceLifts p cusp L.label
    (R.triangulation : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _) π)

include hbd ha hb hπ hL

/-- **The paths of triangles along a path** are those with a lift between its cusps. -/
theorem RunsBetween.followsPath_iff (h : RunsBetween p cusp γ v w) {d : ℕ}
    {q : CrossingPath R.triangulation.side d} :
    q.FollowsPath γ ↔ ∃ cl i j, IsLiftedPath L π q cl ∧ cl 0 i = v ∧ cl d j = w := by
  constructor
  · rintro ⟨η, t, f, hη, hf⟩
    obtain ⟨cl, hcl, hlink⟩ := q.exists_liftedChain hπ
    have hq : IsLiftedPath L π q cl :=
      ⟨hcl, fun i hi => (hlink i hi).1, fun i hi => (hlink i hi).2⟩
    obtain ⟨-, ht, ht0, htl, -⟩ := id hf
    obtain ⟨i, hi⟩ := exists_eq_one_of_mem hf (j := 0) (s := 0)
      ⟨by rw [Fin.castSucc_zero, ht0], ht0 ▸ (ht.monotone (Fin.zero_le _))⟩ (by simpa using ha)
    obtain ⟨j, hj⟩ := exists_eq_one_of_mem hf (j := Fin.last d) (s := 1)
      ⟨htl ▸ (ht.monotone (Fin.le_last _)), by rw [Fin.succ_last, htl]⟩ (by simpa using hb)
    obtain ⟨u, hu⟩ := hq.exists_isLiftedArc hL hf hi hj
    obtain ⟨g, hv, hw⟩ := RunsBetween.exists_smul_eq hbd ha hb L
      ⟨η, u, hη, by simpa using hu⟩ h
    exact ⟨fun k x => g • cl k x, i, j, ⟨fun k hk => (hq.isLiftedFace k hk).smul hπ g,
      fun k hk => congrArg (g • ·) (hq.entry_eq k hk),
      fun k hk => congrArg (g • ·) (hq.entry_succ_eq k hk)⟩, hv, hw⟩
  · rintro ⟨cl, i, j, hcl, rfl, rfl⟩
    obtain ⟨g, t, f, hp, -, -, u, hu⟩ := hcl.exists_passesThrough hL i j
    obtain ⟨hv, hw⟩ := h.cuspPoint_eq L
    obtain ⟨δ, hδ, hδu⟩ := exists_path_of_isLiftedArc L hv hw hp.1 hu
    obtain ⟨η, u', hη, hu'⟩ := h
    obtain ⟨hg, ht, ht0, htl, hf, hin, hside⟩ := hp
    have hδg : EqOn δ.extend g (Icc 0 1) := fun s hs => (δ.extend_apply hs).trans (hδ ⟨s, hs⟩)
    refine ⟨δ, t, f, hη.trans (homotopic_of_isLiftedArc L hu' hδu), hg.congr hδg, ht, ht0, htl, hf,
      fun k s hs => ?_, hside⟩
    rw [hδg ⟨ht0.ge.trans ((ht.monotone (Fin.zero_le _)).trans hs.1.le),
      hs.2.le.trans ((ht.monotone (Fin.le_last _)).trans htl.le)⟩]
    exact hin k s hs

/-- **A path contracts exactly when its cusps are equal.** -/
theorem RunsBetween.exists_const_iff (h : RunsBetween p cusp γ v w) :
    (∃ η, γ.Homotopic η ∧ ∀ t, η t = a) ↔ v = w := by
  constructor
  · rintro ⟨η, hη, hc⟩
    obtain rfl : a = b := (hc 1).symm.trans η.target
    obtain ⟨f, X, i, hX, hi⟩ := exists_isLiftedFace_corner hπ v
    obtain ⟨c, hcl⟩ := IsLiftedChain.exists_isLiftedPath (R := R) (L := L) (π := π) (n := 0)
      (fc := fun _ => f) (cl := fun _ => X) (ex := 0) (en := 0)
      ⟨fun _ _ => hX, by simp, by simp, by simp, by simp, by simp⟩
    obtain ⟨g, t, f', hp, -, -, u, hu⟩ := hcl.exists_passesThrough hL i i
    rw [hi] at hu
    obtain ⟨δ, -, hδ⟩ := exists_path_of_isLiftedArc L (h.cuspPoint_eq L).1 (h.cuspPoint_eq L).1
      hp.1 hu
    obtain ⟨δ', hδ', hc'⟩ := exists_homotopic_const_of_isLiftedArc L hδ
    obtain rfl : η = δ' := Path.ext (funext fun s => (hc s).trans (hc' s).symm)
    obtain ⟨k, hk, hk'⟩ := RunsBetween.exists_smul_eq hbd ha hb L
      ⟨δ, u, hη.trans hδ'.symm, hδ⟩ h
    exact hk.symm.trans hk'
  · rintro rfl
    obtain ⟨η, u, hη, hu⟩ := h
    obtain ⟨η', h', hc⟩ := exists_homotopic_const_of_isLiftedArc L hu
    exact ⟨η', hη.trans h', hc⟩

/-- **A path runs along an edge exactly when its cusps are joined by a lift of that edge.** -/
theorem RunsBetween.exists_bijOn_iff (h : RunsBetween p cusp γ v w) {e : ι ⊕ Fin R.segmentCount} :
    (∃ η, γ.Homotopic η ∧ BijOn η (Ioo 0 1) (Subtype.val '' R.triangulation.edgeSet e)) ↔
      L.label s(v, w) = some e := by
  constructor
  · rintro ⟨η, hη, he⟩
    obtain ⟨v', w', hvw⟩ := exists_forall_isLiftedArc L ha hb ⟨fun q => η q.2, by fun_prop⟩
      (fun s => η.source) (fun s => η.target) fun s t ht => by
        obtain ⟨x, -, hx⟩ := he.mapsTo ht
        exact hx ▸ x.2
    obtain ⟨u, hu⟩ := hvw 0
    obtain ⟨g, rfl, rfl⟩ := RunsBetween.exists_smul_eq hbd ha hb L h ⟨η, u, hη, hu⟩
    have := label_eq_of_bijOn hπ hL ha hb he hu
    rwa [← Sym2.map_mk, L.label_smul] at this
  · obtain ⟨η, u, hη, hu⟩ := h
    intro he
    obtain ⟨η', h', hc⟩ := exists_homotopic_bijOn hπ hL hu he
    exact ⟨η', hη.trans h', hc⟩

end Triangles

section Element

open ClusterAlgebra Cluster
open scoped ContDiff Classical

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {n : ℕ} {T : Fin n → Arc (𝓡∂ 2) M}
  {P F : Type*} [CoefficientSemifield P] [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  {S₀ : SemifieldSeed P F (Fin n)}

/-- **The elements of the paths between marked points** are, with a sign for each kink, the values
of the pairs of cusps at the ends of their lifts, and those of the arcs the values of their pairs of
cusps. -/
theorem exists_forall_isCurveElement_path_iff (hS : IsBordered o M)
    (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hT : Function.Injective T)
    (hTri : IsIdealTriangulation (range T)) (R : Realisation o T) (hB₀ : S₀.B = R.matrix) :
    ∃ (G C : Type) (_ : Group G) (_ : CircularOrder C) (_ : MulAction G C) (E : Type)
      (_ : TopologicalSpace E) (_ : MulAction G E) (_ : SimplyConnectedSpace E)
      (p : E → {x : S // x ∉ (↑M : Set S)}) (cusp : C → Filter E)
      (L : FareySet.IdealTriangulation G p cusp (Fin n ⊕ Fin R.segmentCount)) (V : C → C → F),
      (∀ a, V a a = 0) ∧ (∀ a b, V b a = V a b) ∧ (∀ (g : G) (a b), V (g • a) (g • b) = V a b) ∧
      (∀ a b e, L.label s(a, b) = some e → V a b = Sum.elim S₀.x (fun _ => 1) e) ∧
      (∀ (γ : Arc (𝓡∂ 2) M) v w, (arcOrbit L γ).1 = Quotient.mk _ s(v, w) →
        ∀ z, IsCurveElement R S₀ (.inl (.inl γ)) z ↔ z = V v w) ∧
      ∀ (a b : M) (γ : Path (a : S) b) (v w : C), RunsBetween p cusp γ v w →
        ∀ k z, IsCurveElement R S₀ (.inl (.inr (.inl ⟨a, b, γ⟩, k))) z ↔
          z = (-1) ^ k * V v w := by
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, L, π, V, hπ, hL, h0, hsymm, hsmul, hlabel, hV⟩ :=
    exists_cuspValue hS hbd hT hTri R hB₀
  -- the value of an orbit
  have horb : ∀ {v w v' w' : C}, Quotient.mk (FareySet.pairSetoid C G) s(v, w) =
      Quotient.mk (FareySet.pairSetoid C G) s(v', w') → V v w = V v' w' := fun {v w v' w'} e => by
    obtain ⟨g, hg⟩ := Quotient.exact e
    rw [Sym2.map_mk, Sym2.eq_iff] at hg
    rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [(hsmul g v w).symm, (hsmul g v w).symm.trans (hsymm _ _)]
  refine ⟨G, C, inferInstance, inferInstance, inferInstance, E, inferInstance, inferInstance,
    inferInstance, p, cusp, L, V, h0, hsymm, hsmul, hlabel, fun γ v w h z => ?_,
    fun a b γ v w h k z => ?_⟩
  · -- an arc
    have hz : ∀ {z}, IsCurveElement R S₀ (.inl (.inl γ)) z → z = V v w := by
      rintro z ⟨-, ⟨i, rfl, rfl⟩ | ⟨hγ, d, q, Pmin, J, s, hq, hz⟩⟩
      · have hi : L.IsInnerEdge (Sum.inl i) := by
          by_contra hn
          have := (R.isBoundaryEdge_iff _).1 ((isBoundaryEdge_iff_not_isInnerEdge L hπ _).2 hn)
          simp at this
        obtain ⟨⟨v', w'⟩, hs⟩ := L.exists_label_eq (Sum.inl i)
        obtain ⟨_, _, he⟩ := arcOrbit_eq_mk L (R.isRepresentative i)
          (hasCuspPair_closure_edgeSet L hπ hL hi hs)
        exact (hlabel _ _ _ hs).symm.trans (horb ((congrArg Subtype.val he).symm.trans h))
      · obtain ⟨cl, hcl, he⟩ :=
          exists_isLiftedPath_of_isCrossingSequence hq hγ (hq.one_le hγ) hπ hL
        exact (hV d q (hq.one_le hγ) cl hcl Pmin J s z hz).trans (horb (he.symm.trans h))
    refine ⟨hz, ?_⟩
    rintro rfl
    obtain ⟨z, hz'⟩ : ∃ z, IsCurveElement R S₀ (.inl (.inl γ)) z := by
      by_cases hγ : γ ∈ range T
      · obtain ⟨i, rfl⟩ := hγ
        exact ⟨_, hbd, Or.inl ⟨i, rfl, rfl⟩⟩
      · obtain ⟨d, q, hq⟩ := exists_isCrossingSequence (R := R) hγ
        obtain ⟨z, ⟨Pmin, J, s, hz⟩, -⟩ := existsUnique_isMatchingQuotient S₀ (hq.one_le hγ) q
        exact ⟨z, hbd, Or.inr ⟨hγ, d, q, Pmin, J, s, hq, hz⟩⟩
    exact hz hz' ▸ hz'
  have hpass := fun {d : ℕ} {q : CrossingPath R.triangulation.side d} =>
    h.followsPath_iff hbd a.2 b.2 hπ hL (q := q)
  have hconst := h.exists_const_iff hbd a.2 b.2 hπ hL
  have hedge := fun {e} => h.exists_bijOn_iff hbd a.2 b.2 hπ hL (e := e)
  constructor
  · rintro ⟨-, z, rfl, hz⟩
    refine congrArg _ ?_
    rcases hz with ⟨η, hη, hc, rfl⟩ | ⟨η, e, hη, he, rfl⟩ | ⟨d, q, Pmin, J, s, hd, hq, hmin, hz⟩
    · rw [hconst.1 ⟨η, hη, hc⟩, h0]
    · exact (hlabel _ _ _ (hedge.1 ⟨η, hη, he⟩)).symm
    · obtain ⟨cl, i, j, hcl, hi, hj⟩ := hpass.1 hq
      obtain ⟨rfl, rfl⟩ := hcl.opposite_of_minimal hd fun d' c' cl' i' j' hc' hi' hj' =>
        hmin d' c' (hpass.2 ⟨cl', i', j', hc', hi'.trans hi, hj'.trans hj⟩)
      rw [hV d q hd cl hcl Pmin J s z hz, hi, hj]
  · rintro rfl
    refine ⟨hbd, V v w, rfl, ?_⟩
    by_cases hvw : v = w
    · obtain ⟨η, hη, hc⟩ := hconst.2 hvw
      exact Or.inl ⟨η, hη, hc, by rw [hvw, h0]⟩
    rcases hlab : L.label s(v, w) with _ | e
    swap
    · obtain ⟨η, hη, he⟩ := hedge.2 hlab
      exact Or.inr (Or.inl ⟨η, e, hη, he, hlabel _ _ _ hlab⟩)
    -- the shortest path of triangles
    obtain ⟨m, fc, cl, ex, en, i, j, hch, hi, hj⟩ := exists_isLiftedChain hπ v w
    obtain ⟨q₀, hq₀⟩ := hch.exists_isLiftedPath
    have hex : ∃ d, ∃ q : CrossingPath R.triangulation.side d, q.FollowsPath γ :=
      ⟨m, q₀, hpass.2 ⟨cl, i, j, hq₀, hi, hj⟩⟩
    obtain ⟨d, ⟨q, hq⟩, hmin⟩ : ∃ d, (∃ q : CrossingPath R.triangulation.side d,
        q.FollowsPath γ) ∧ ∀ d' (q' : CrossingPath R.triangulation.side d'),
          q'.FollowsPath γ → d ≤ d' :=
      ⟨Nat.find hex, Nat.find_spec hex, fun _ q' h => Nat.find_min' hex ⟨q', h⟩⟩
    obtain ⟨cl, i, j, hcl, hi, hj⟩ := hpass.1 hq
    have hd : 0 < d := by
      rw [Nat.pos_iff_ne_zero]
      rintro rfl
      have hcor := fun k => (hcl.isLiftedFace 0 Nat.one_pos k).1.2
      rw [← hi, ← hj] at hlab hvw
      rcases (by decide : ∀ i j : Fin 3, i = j ∨ j = i + 1 ∨ i = j + 1) i j with rfl | rfl | rfl
      · exact hvw rfl
      · simpa [hlab] using (hcor i).1
      · rw [Sym2.eq_swap] at hlab
        simpa [hlab] using (hcor j).1
    obtain ⟨z, ⟨Pmin, J, s, hz⟩, -⟩ := existsUnique_isMatchingQuotient S₀ hd q
    obtain ⟨rfl, rfl⟩ := hcl.opposite_of_minimal hd fun d' c' cl' i' j' hc' hi' hj' =>
      hmin d' c' (hpass.2 ⟨cl', i', j', hc', hi'.trans hi, hj'.trans hj⟩)
    refine Or.inr (Or.inr ⟨d, q, Pmin, J, s, hd, hq, hmin, ?_⟩)
    rwa [← hi, ← hj, ← hV d q hd cl hcl Pmin J s z hz]

/-- **Every path between marked points has exactly one element.** -/
theorem existsUnique_isCurveElement_path (hS : IsBordered o M)
    (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hT : Function.Injective T)
    (hTri : IsIdealTriangulation (range T)) (R : Realisation o T) (hB₀ : S₀.B = R.matrix)
    (a b : M) (γ : Path (a : S) b) (k : ℕ) :
    ∃! z, IsCurveElement R S₀ (.inl (.inr (.inl ⟨a, b, γ⟩, k))) z := by
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, L, V, -, -, -, -, -, h⟩ :=
    exists_forall_isCurveElement_path_iff hS hbd hT hTri R hB₀
  obtain ⟨η, u, v, w, hη, hu⟩ := exists_homotopic_isLiftedArc hbd L a.2 b.2 γ
  have h := h a b γ v w ⟨η, u, hη, hu⟩ k
  exact ⟨_, (h _).2 rfl, fun z => (h z).1⟩

end Element

end FurtherTheory

end
