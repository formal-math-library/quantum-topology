/-
The quantum trace of an arc which crosses a diagonal at most once.
-/
import Canon.Lemmas.FurtherTheorems.QuantumTraceNaturality.ArcLifts
import Canon.Lemmas.FurtherTheorems.QuantumTraceNaturality.StateSum
import Canon.Lemmas.FurtherTheorems.SLnNaturality.FlipPairs
import Canon.Lemmas.FurtherNotions.SLnTriangleMap
import Canon.Lemmas.QuantumTrace.Components.Restrict
import Canon.Lemmas.QuantumTrace.CrossTransverse
import Canon.Lemmas.QuantumTrace.SLn.Classical.CornerArcValue
import Canon.Lemmas.QuantumTrace.SLn.DisjointFaces
import Canon.Lemmas.QuantumTrace.SLn.TraceArcValues
import Canon.Lemmas.Skein.StripGluing

/-!
# The quantum trace of an arc of a square

In the torus of the faces the quantum trace of an arc of a triangle is an entry of its arc matrix.
When only the two sides of a diagonal are glued, an arc which crosses the diagonal once has two
pieces in the disjoint triangles, and its lifts are the webs of these pieces with one state at the
crossing.  So its quantum trace is an entry of the product of the arc matrices of the two pieces.

## Main results

* `FurtherTheorems.QuantumTraceNaturality.toFaceTorus_mk_of_isSimpleArc`: disjoint triangles.
* `FurtherTheorems.QuantumTraceNaturality.exists_isSimpleArc_cross`: an arc across the diagonal.
-/

open scoped Manifold ContDiff
open Set Function Surface Surface.IdealTriangulation

universe u v t

noncomputable section

namespace FurtherTheorems.QuantumTraceNaturality

open Skein SLnTriangle SLnNaturality

/-- A homomorphism carries arc matrices to arc matrices. -/
theorem map_arcMatrix {R B B' : Type*} [CommRing R] [Ring B] [Algebra R B] [Ring B'] [Algebra R B']
    {n : ℕ} (φ : B →ₐ[R] B') (z : (SmallVertex n → ℤ) → B) (x y : Fin 3) (s t : Fin n) :
    φ (arcMatrix z x y s t) = arcMatrix (fun k => φ (z k)) x y s t := by
  unfold arcMatrix
  split_ifs <;> exact (map_list_sum φ _).trans (congrArg List.sum (List.map_map ..))

variable {n : ℕ} {R : Type*} [CommRing R] {w : Rˣ} {F : Type v} [Fintype F]

section Triangles

variable {D : Type u} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {oD : Manifold.Orientation (𝓡∂ 2) D} {E : Type t}
  {τ : IdealTriangulation D F E}

/-- **The value of an arc of a triangle.** -/
theorem toFaceTorus_mk_of_isSimpleArc {f : F}
    {φ : StatedSLnSkein n oD R (w ^ n) →ₐ[R] FockGoncharovTorus R w τ n}
    (hφ : IsSLnTriangleMap w τ f φ) {x y : Fin 3} (hxy : x ≠ y) {W : FramedWeb (𝓡∂ 2) D n}
    {s t : Fin n} (hW : W.IsSimpleArc (τ.edgeSet (τ.side f x)) (τ.edgeSet (τ.side f y)) s t) :
    toFaceTorus n τ w (φ (StatedSLnSkein.mk oD R (w ^ n) W)) =
      arcMatrix (faceFamily n w f) x y s t := by
  obtain ⟨-, hinj, hval⟩ := FurtherNotions.SLnTriangleMap.iff_hasArcValues.1 hφ
  have hfam : (fun k => toFaceTorus (R := R) n τ w
      (QuantumTorus.e w (τ.nForm n) (triangleExponent τ f k))) = faceFamily n w f := by
    funext k
    rw [toFaceTorus_e, faceExponent_triangleExponent hinj]
    rfl
  have key : φ (StatedSLnSkein.mk oD R (w ^ n) W) =
      arcMatrix (fun k => QuantumTorus.e w (τ.nForm n) (triangleExponent τ f k)) x y s t := by
    obtain rfl | rfl :=
      (by decide : ∀ x y : Fin 3, x ≠ y → y = x + 1 ∨ y = x + 2) x y hxy
    · have e : x + 1 + 2 = x := (by decide : ∀ x : Fin 3, x + 1 + 2 = x) x
      rw [(hval (x + 1) t s W).2 (by rwa [e]), SLnTriangle.slnReverseCornerValue_eq_bottomMatrix,
        add_assoc, arcMatrix, if_pos rfl]
      rfl
    · rw [(hval x s t W).1 hW, SLnTriangle.slnCornerValue_eq_topMatrix, arcMatrix,
        if_neg ((by decide : ∀ x : Fin 3, x + 2 ≠ x + 1) x)]
  rw [key, map_arcMatrix, hfam]

omit [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D] [Fintype F] in
/-- A curve in disjoint triangles stays in one of them. -/
theorem mem_faceSet_of_continuousOn (hinj : Injective fun p : F × Fin 3 => τ.side p.1 p.2)
    {g : ℝ → D} (hg : ContinuousOn g (Icc 0 1)) {f : F} {r₀ r : ℝ} (h₀ : r₀ ∈ Icc (0 : ℝ) 1)
    (hr₀ : g r₀ ∈ τ.faceSet f) (hr : r ∈ Icc (0 : ℝ) 1) : g r ∈ τ.faceSet f :=
  (isPreconnected_Icc.image g hg).subset_isClopen
    ⟨isClosed_faceSet_of_injective hinj f, isOpen_faceSet_of_injective hinj f⟩
    ⟨g r₀, mem_image_of_mem g h₀, hr₀⟩ (mem_image_of_mem g hr)

omit [IsManifold (𝓡∂ 2) ∞ D] [Fintype F] in
/-- Points of two different boundary edges lie on different components of the boundary. -/
theorem connectedComponentIn_ne {e e' : E} (he : τ.IsBoundaryEdge e) (he' : τ.IsBoundaryEdge e')
    (hne : e ≠ e') {z z' : D} (hz : z ∈ τ.edgeSet e) (hz' : z' ∈ τ.edgeSet e') :
    connectedComponentIn ((𝓡∂ 2).boundary D) z ≠ connectedComponentIn ((𝓡∂ 2).boundary D) z' := by
  rw [connectedComponentIn_boundary_eq he hz, connectedComponentIn_boundary_eq he' hz']
  exact fun h => disjoint_left.1 (τ.edgeSet_disjoint hne) hz (h ▸ hz)

omit [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D] [Fintype F] in
/-- Disjoint triangles are disjoint. -/
theorem eq_of_mem_faceSet (hinj : Injective fun p : F × Fin 3 => τ.side p.1 p.2) {f g : F} {z : D}
    (hf : z ∈ τ.faceSet f) (hg : z ∈ τ.faceSet g) : f = g := by
  obtain ⟨x, rfl⟩ := hf
  obtain ⟨y, hy⟩ := hg
  exact ((faceMap_eq_faceMap_iff_of_injective hinj).1 hy).1.symm

end Triangles

section Cut

variable {S D : Type u} [TopologicalSpace S] [TopologicalSpace D] {E E₀ : Type t}
  {lam : IdealTriangulation S F E} {τ : IdealTriangulation D F E₀} {pr : D → S} {f₁ f₂ : F}
  {k₁ k₂ : Fin 3}

omit [Fintype F] in
/-- A point over an edge lies on a side on this edge. -/
theorem exists_side_of_apply_mem (hpr : ∀ f x, pr (τ.faceMap f x) = lam.faceMap f x) {z : D} {e : E}
    (hz : pr z ∈ lam.edgeSet e) : ∃ f k, lam.side f k = e ∧ z ∈ τ.edgeSet (τ.side f k) := by
  obtain ⟨f, x, rfl⟩ := τ.exists_faceMap_eq z
  rw [hpr, lam.faceMap_mem_edgeSet_iff] at hz
  obtain ⟨k, hk, hx⟩ := hz
  exact ⟨f, k, hk, τ.faceMap_mem_edgeSet hx⟩

omit [TopologicalSpace D] [Fintype F] in
/-- The other sides than those of the diagonal are boundary edges. -/
theorem isBoundaryEdge_side
    (hbase : ∀ p q : F × Fin 3, lam.side p.1 p.2 = lam.side q.1 q.2 → p = q ∨
      (p = (f₁, k₁) ∧ q = (f₂, k₂)) ∨ (p = (f₂, k₂) ∧ q = (f₁, k₁))) {f : F} {k : Fin 3}
    (h₁ : (f, k) ≠ (f₁, k₁)) (h₂ : (f, k) ≠ (f₂, k₂)) : lam.IsBoundaryEdge (lam.side f k) :=
  ⟨(f, k), rfl, fun q hq => (hbase q (f, k) hq).resolve_right fun h =>
    h.elim (fun e => h₂ e.2) fun e => h₁ e.2⟩

omit [Fintype F] in
/-- **The pieces of an arc which crosses the diagonal once.**  They run in the two triangles. -/
theorem exists_isPieces_cross [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
    (hpr : ∀ f x, pr (τ.faceMap f x) = lam.faceMap f x)
    (hinj : Injective fun p : F × Fin 3 => τ.side p.1 p.2)
    (hj : IsCutMap pr (lam.edgeSet (lam.side f₁ k₁))) (hf : f₁ ≠ f₂)
    (hbase : ∀ p q : F × Fin 3, lam.side p.1 p.2 = lam.side q.1 q.2 → p = q ∨
      (p = (f₁, k₁) ∧ q = (f₂, k₂)) ∨ (p = (f₂, k₂) ∧ q = (f₁, k₁)))
    {c : ℝ → S} (hc : RiseArcs.IsArcs (𝓡∂ 2) fun _ : Fin 1 => c)
    (hA : ∀ r ∈ Icc (0 : ℝ) 1, c r ∈ lam.edgeSet (lam.side f₁ k₁) ↔ r = 1 / 2) {x y : Fin 3}
    (hx : x ≠ k₁) (hy : y ≠ k₂) (h0 : c 0 ∈ lam.edgeSet (lam.side f₁ x))
    (h1 : c 1 ∈ lam.edgeSet (lam.side f₂ y)) :
    ∃ g₀ g₁ : ℝ → D, IsPieces pr c ![0, 1 / 2] ![1 / 2, 1] ![g₀, g₁] ∧
      (∀ r ∈ Icc (0 : ℝ) 1, g₀ r ∈ τ.faceSet f₁) ∧ (∀ r ∈ Icc (0 : ℝ) 1, g₁ r ∈ τ.faceSet f₂) ∧
      g₀ 0 ∈ τ.edgeSet (τ.side f₁ x) ∧ g₀ 1 ∈ τ.edgeSet (τ.side f₁ k₁) ∧
      g₁ 0 ∈ τ.edgeSet (τ.side f₂ k₂) ∧ g₁ 1 ∈ τ.edgeSet (τ.side f₂ y) := by
  have := τ.t2Space
  obtain ⟨g₀, hg₀, hgc₀⟩ := exists_piece hj (lo := 0) (hi := 1 / 2) (by norm_num)
    ((hc.contMDiffOn 0).mono (Icc_subset_Icc le_rfl (by norm_num)))
    fun r hr => by
      rw [hA r ⟨hr.1.le, by linarith [hr.2]⟩]
      exact hr.2.ne
  obtain ⟨g₁, hg₁, hgc₁⟩ := exists_piece hj (lo := 1 / 2) (hi := 1) (by norm_num)
    ((hc.contMDiffOn 0).mono (Icc_subset_Icc (by norm_num) le_rfl))
    fun r hr => by
      rw [hA r ⟨by linarith [hr.1], hr.2.le⟩]
      exact hr.1.ne'
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have e₀ : pr (g₀ 0) = c 0 := by simpa [affineTime] using hgc₀ 0 h01.1
  have e₀' : pr (g₀ 1) = c (1 / 2) := by simpa [affineTime] using hgc₀ 1 h01.2
  have e₁ : pr (g₁ 0) = c (1 / 2) := by simpa [affineTime] using hgc₁ 0 h01.1
  have e₁' : pr (g₁ 1) = c 1 := by
    have := hgc₁ 1 h01.2
    rwa [affineTime, one_mul, add_sub_cancel] at this
  have hhalf : c (1 / 2) ∈ lam.edgeSet (lam.side f₁ k₁) := (hA _ ⟨by norm_num, by norm_num⟩).2 rfl
  -- the sides of the ends
  have hm₀ : g₀ 0 ∈ τ.edgeSet (τ.side f₁ x) := by
    obtain ⟨f, k, hk, hz⟩ := exists_side_of_apply_mem hpr (e₀ ▸ h0)
    rcases hbase (f, k) (f₁, x) hk with e | ⟨-, e⟩ | ⟨-, e⟩
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
      exact hz
    · exact absurd (congrArg Prod.fst e) hf
    · exact absurd (congrArg Prod.snd e) hx
  have hm₁' : g₁ 1 ∈ τ.edgeSet (τ.side f₂ y) := by
    obtain ⟨f, k, hk, hz⟩ := exists_side_of_apply_mem hpr (e₁' ▸ h1)
    rcases hbase (f, k) (f₂, y) hk with e | ⟨-, e⟩ | ⟨-, e⟩
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
      exact hz
    · exact absurd (congrArg Prod.snd e) hy
    · exact absurd (congrArg Prod.fst e).symm hf
  have hface₀ : ∀ r ∈ Icc (0 : ℝ) 1, g₀ r ∈ τ.faceSet f₁ := fun r hr =>
    mem_faceSet_of_continuousOn hinj hg₀.continuousOn h01.1
      (τ.edgeSet_side_subset_faceSet _ _ hm₀) hr
  have hface₁ : ∀ r ∈ Icc (0 : ℝ) 1, g₁ r ∈ τ.faceSet f₂ := fun r hr =>
    mem_faceSet_of_continuousOn hinj hg₁.continuousOn h01.2
      (τ.edgeSet_side_subset_faceSet _ _ hm₁') hr
  refine ⟨g₀, g₁, ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, ?_⟩, hface₀, hface₁, hm₀,
    ?_, ?_, hm₁'⟩
  · fin_cases j <;> norm_num
  · fin_cases j
    · exact Icc_subset_Icc le_rfl (by norm_num)
    · exact Icc_subset_Icc (by norm_num) le_rfl
  · fin_cases j
    · exact hg₀
    · exact hg₁
  · fin_cases j
    · exact hgc₀
    · exact hgc₁
  · rintro z ⟨r, hr, hz⟩
    have key : r ≠ 1 / 2 → ∀ z', pr z' = c r → z' = z := fun hne z' h3 =>
      hj.eq_of_notMem_wall (h3.trans hz) (by rw [h3, hA r hr]; exact hne)
    rcases lt_trichotomy r (1 / 2) with hlt | rfl | hlt
    · have h2 : 2 * r ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr.1], by linarith⟩
      exact ⟨0, 2 * r, h2, key hlt.ne _ ((hgc₀ _ h2).trans (congrArg c (by
        simp only [affineTime]
        ring)))⟩
    · rcases hj.fibre_le_two z (g₀ 1) (g₁ 0) (hz.symm.trans e₀'.symm) (e₀'.trans e₁.symm) with
        e | e | e
      · exact ⟨0, 1, h01.2, e.symm⟩
      · exact absurd (eq_of_mem_faceSet hinj (hface₀ 1 h01.2) (e ▸ hface₁ 0 h01.1)) hf
      · exact ⟨1, 0, h01.1, e.symm⟩
    · have h2 : 2 * r - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hr.2]⟩
      exact ⟨1, 2 * r - 1, h2, key hlt.ne' _ ((hgc₁ _ h2).trans (congrArg c (by
        simp only [affineTime]
        ring)))⟩
  · obtain ⟨f, k, hk, hz⟩ := exists_side_of_apply_mem hpr (e₀' ▸ hhalf)
    obtain rfl := eq_of_mem_faceSet hinj (τ.edgeSet_side_subset_faceSet _ _ hz) (hface₀ 1 h01.2)
    rcases hbase (f, k) (f, k₁) hk with e | ⟨-, e⟩ | ⟨e, -⟩
    · obtain rfl : k = k₁ := congrArg Prod.snd e
      exact hz
    · exact absurd (congrArg Prod.fst e) hf
    · exact absurd (congrArg Prod.fst e) hf
  · obtain ⟨f, k, hk, hz⟩ := exists_side_of_apply_mem hpr (e₁ ▸ hhalf)
    obtain rfl := eq_of_mem_faceSet hinj (τ.edgeSet_side_subset_faceSet _ _ hz) (hface₁ 0 h01.1)
    rcases hbase (f, k) (f₁, k₁) hk with e | ⟨e, -⟩ | ⟨e, -⟩
    · exact absurd (congrArg Prod.fst e).symm hf
    · exact absurd (congrArg Prod.fst e).symm hf
    · obtain rfl : k = k₂ := congrArg Prod.snd e
      exact hz

end Cut

/-- The heights of one arc whose ends lie on different components of the boundary are separated. -/
theorem isSeparated_of_ne {D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
    {c : ℝ → D} {η : ℝ → ℝ} (hη : ContDiffOn ℝ ∞ η (Icc 0 1))
    (hne : connectedComponentIn ((𝓡∂ 2).boundary D) (c 0) ≠
      connectedComponentIn ((𝓡∂ 2).boundary D) (c 1)) :
    RiseArcs.IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => c) (fun _ => η) fun _ _ => False := by
  refine ⟨fun _ => hη, fun j j' h => absurd (Subsingleton.elim j j') h, fun _ _ => False.elim,
    fun p q hpq e => ?_⟩
  obtain ⟨j, b⟩ := p
  obtain ⟨j', b'⟩ := q
  obtain rfl := Subsingleton.elim j j'
  cases b <;> cases b'
  exacts [absurd rfl hpq, absurd e hne, absurd e.symm hne, absurd rfl hpq]

section Trace

variable {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o → (StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w lam n)}
  {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {E : Type t}
  {lam : IdealTriangulation S F E} {f₁ f₂ : F} {k₁ k₂ : Fin 3}

/-- **The quantum trace of an arc which crosses the diagonal once.**  It is an entry of the product
of the arc matrices of its two pieces. -/
theorem exists_isSimpleArc_cross (hn : 2 ≤ n) (hTr : IsSLnQuantumTrace n w Tr)
    (h : lam.IsSmooth (𝓡∂ 2) o) (hf : f₁ ≠ f₂) (hd : lam.side f₁ k₁ = lam.side f₂ k₂)
    (hbase : ∀ p q : F × Fin 3, lam.side p.1 p.2 = lam.side q.1 q.2 → p = q ∨
      (p = (f₁, k₁) ∧ q = (f₂, k₂)) ∨ (p = (f₂, k₂) ∧ q = (f₁, k₁)))
    {c : ℝ → S} (hc : RiseArcs.IsArcs (𝓡∂ 2) fun _ : Fin 1 => c)
    (hA : ∀ r ∈ Icc (0 : ℝ) 1, c r ∈ lam.edgeSet (lam.side f₁ k₁) ↔ r = 1 / 2) {x y : Fin 3}
    (hx : x ≠ k₁) (hy : y ≠ k₂) (h0 : c 0 ∈ lam.edgeSet (lam.side f₁ x))
    (h1 : c 1 ∈ lam.edgeSet (lam.side f₂ y)) (s t : Fin n) :
    ∃ V : FramedWeb (𝓡∂ 2) S n,
      V.IsSimpleArc (lam.edgeSet (lam.side f₁ x)) (lam.edgeSet (lam.side f₂ y)) s t ∧
      toFaceTorus n lam w (Tr S o F E lam h (StatedSLnSkein.mk o R (w ^ n) V)) =
        (arcMatrix (faceFamily n w f₁) x k₁ * arcMatrix (faceFamily n w f₂) k₂ y) s t := by
  obtain ⟨D, _, _, _, oD, E₀, τ, hτ, pr, hpr, hinj, hj, hsum⟩ :=
    exists_triangles_sum_lifts hn hTr h hf hd hbase
  obtain ⟨g₀, g₁, hP, hface₀, hface₁, hm₀, hm₀', hm₁, hm₁'⟩ :=
    exists_isPieces_cross hpr hinj hj hf hbase hc hA hx hy h0 h1
  set g : Fin 2 → ℝ → D := ![g₀, g₁] with hg
  -- the ends lie on different sides
  let side : Fin 2 × Bool → F × Fin 3 := fun p =>
    ![bif p.2 then (f₁, k₁) else (f₁, x), bif p.2 then (f₂, y) else (f₂, k₂)] p.1
  have hside : Injective side := by
    rintro ⟨j, b⟩ ⟨j', b'⟩ e
    fin_cases j <;> fin_cases j' <;> cases b <;> cases b' <;>
      simp_all [side, Prod.ext_iff, Ne.symm hf, Ne.symm hx, Ne.symm hy]
  have hmem : ∀ p : Fin 2 × Bool,
      g p.1 (endTime p.2) ∈ τ.edgeSet (τ.side (side p).1 (side p).2) := by
    rintro ⟨j, b⟩
    fin_cases j <;> cases b
    exacts [hm₀, hm₀', hm₁, hm₁']
  have hcomp : ∀ p q : Fin 2 × Bool, connectedComponentIn ((𝓡∂ 2).boundary D)
      (g p.1 (endTime p.2)) = connectedComponentIn ((𝓡∂ 2).boundary D) (g q.1 (endTime q.2)) →
      p = q := fun p q e => by_contra fun hne =>
    connectedComponentIn_ne (isBoundaryEdge_of_injective hinj _)
      (isBoundaryEdge_of_injective hinj _) (fun e' => hne (hside (hinj e'))) (hmem p) (hmem q) e
  have hsep : ∀ η : Fin 2 → ℝ → ℝ, (∀ j, ContDiffOn ℝ ∞ (η j) (Icc 0 1)) →
      RiseArcs.IsSeparated (𝓡∂ 2) g η fun _ _ => False := fun η hη =>
    ⟨hη, fun j j' hne r hr r' hr' e => by
      fin_cases j <;> fin_cases j'
      · exact absurd rfl hne
      · exact absurd (eq_of_mem_faceSet hinj (hface₀ r hr) (by
          have : g₀ r = g₁ r' := e
          exact this ▸ hface₁ r' hr')) hf
      · exact absurd (eq_of_mem_faceSet hinj (hface₀ r' hr') (by
          have : g₁ r = g₀ r' := e
          exact this ▸ hface₁ r hr)) hf
      · exact absurd rfl hne, fun _ _ => False.elim, fun p q hpq e => absurd (hcomp p q e) hpq⟩
  have hgA : RiseArcs.IsArcs (𝓡∂ 2) g := hP.isArcs hj hc fun j r hr => by
    have hm := hP.subset j (image_affineTime (hP.lt j) ▸ mem_image_of_mem _ hr)
    rw [hc.mem_boundary_iff 0 _ hm, hA _ hm]
    fin_cases j
    · have e : affineTime (0 : ℝ) (1 / 2) r = r / 2 := by simp only [affineTime]; ring
      show (affineTime (0 : ℝ) (1 / 2) r = 0 ∨ affineTime (0 : ℝ) (1 / 2) r = 1) ∨
        affineTime (0 : ℝ) (1 / 2) r = 1 / 2 ↔ _
      rw [e]
      constructor
      · rintro ((h | h) | h)
        exacts [Or.inl (by linarith), absurd h (by linarith [hr.2]), Or.inr (by linarith)]
      · rintro (h | h)
        exacts [Or.inl (Or.inl (by linarith)), Or.inr (by linarith)]
    · have e : affineTime (1 / 2 : ℝ) 1 r = 1 / 2 + r / 2 := by simp only [affineTime]; ring
      show (affineTime (1 / 2 : ℝ) 1 r = 0 ∨ affineTime (1 / 2 : ℝ) 1 r = 1) ∨
        affineTime (1 / 2 : ℝ) 1 r = 1 / 2 ↔ _
      rw [e]
      constructor
      · rintro ((h | h) | h)
        exacts [absurd h (by linarith [hr.1]), Or.inr (by linarith), Or.inl (by linarith)]
      · rintro (h | h)
        exacts [Or.inr (by linarith), Or.inl (Or.inr (by linarith))]
  -- the arc
  have hsepS : RiseArcs.IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => c) (fun _ _ => (0 : ℝ))
      fun _ _ => False := by
    refine isSeparated_of_ne contDiffOn_const (connectedComponentIn_ne
      (isBoundaryEdge_side hbase (fun e => hx (congrArg Prod.snd e))
        fun e => hf (congrArg Prod.fst e))
      (isBoundaryEdge_side hbase (fun e => hf (congrArg Prod.fst e).symm)
        fun e => hy (congrArg Prod.snd e)) (fun e => ?_) h0 h1)
    rcases hbase (f₁, x) (f₂, y) e with e | ⟨e, -⟩ | ⟨e, -⟩
    exacts [hf (congrArg Prod.fst e), hx (congrArg Prod.snd e), hf (congrArg Prod.fst e)]
  set V : FramedWeb (𝓡∂ 2) S n := RiseArcs.riseWeb hc hsepS fun _ b => bif b then t else s with hV
  refine ⟨V, RiseArcs.isSimpleArc_riseWeb hc hsepS _ h0 h1, ?_⟩
  have hfr : V.frames = framedPoints (verticalCurve (𝓡∂ 2) c fun _ => 0) (Icc 0 1) := by
    show webFrames _ _ = _
    rw [webFrames, iUnion_of_empty, empty_union, iUnion_const]
  have hv : V.vertices = ∅ := by
    refine eq_empty_of_forall_notMem fun p ⟨hp, z, hz⟩ => ?_
    rw [← hz, ← (𝓡∂ 2).compl_boundary] at hp
    exact hp ((hc.mem_boundary_iff 0 _ (endTime_mem_Icc z.2)).2 (by cases z.2 <;> simp [endTime]))
  have hlifts := hP.lifts_eq_image hj hc contDiffOn_const hgA (hsep _ fun _ => contDiffOn_const)
    hfr hv
  have hb : ∀ b : Bool, c (endTime b) ∈ (𝓡∂ 2).boundary S := fun b =>
    (hc.mem_boundary_iff 0 _ (endTime_mem_Icc b)).2 (by cases b <;> simp [endTime])
  have hs : ∀ b : Bool, (c (endTime b), (0 : ℝ)) ∈ V.states (bif b then t else s) := fun b =>
    ⟨hb b, (0, b), rfl, rfl⟩
  let σ : Fin n → Fin 2 → Bool → Fin n := fun k j b => ![bif b then k else s, bif b then t else k] j
  have hσ : {σ' : Fin 2 → Bool → Fin n | (∀ j b, pr (g j (endTime b)) ∈ (𝓡∂ 2).boundary S →
      (pr (g j (endTime b)), (0 : ℝ)) ∈ V.states (σ' j b)) ∧
      ∀ j b j' b', pr (g j (endTime b)) = pr (g j' (endTime b')) → σ' j b = σ' j' b'} =
      range σ := by
    let T : Fin 2 → Bool → ℝ := fun j b => ![bif b then 1 / 2 else 0, bif b then 1 else 1 / 2] j
    have hT : ∀ j b, T j b ∈ Icc (0 : ℝ) 1 := fun j b => by
      fin_cases j <;> cases b <;> norm_num [T]
    have hprT : ∀ j b, pr (g j (endTime b)) = c (T j b) := fun j b =>
      (hP.map j _ (endTime_mem_Icc b)).trans (congrArg c (by
        fin_cases j <;> cases b <;> norm_num [T, affineTime, endTime]))
    ext σ'
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : ∀ j b, T j b = endTime b → (bif b then t else s) = σ' j b := fun j b e => by
        have h4 := h1 j b (by rw [hprT, e]; exact hb b)
        rw [hprT, e] at h4
        exact (V.existsUnique_states (V.states_subset (hs b)).1 (hb b)).unique (hs b) h4
      refine ⟨σ' 0 true, funext fun j => funext fun b => ?_⟩
      fin_cases j <;> cases b
      · exact h3 0 false rfl
      · rfl
      · exact h2 0 true 1 false (by rw [hprT, hprT]; rfl)
      · exact h3 1 true rfl
    · rintro ⟨k, rfl⟩
      refine ⟨fun j b hS => ?_, fun j b j' b' e => ?_⟩
      · rw [hprT] at hS ⊢
        have h3 := (hc.mem_boundary_iff 0 _ (hT j b)).1 hS
        fin_cases j <;> cases b
        · exact hs false
        · norm_num [T] at h3
        · norm_num [T] at h3
        · exact hs true
      · rw [hprT, hprT] at e
        have h3 := hc.injOn 0 (hT j b) (hT j' b') e
        fin_cases j <;> fin_cases j' <;> cases b <;> cases b' <;>
          first | rfl | exact absurd h3 (by norm_num [T])
  rw [hσ, ← range_comp] at hlifts
  rw [hsum V ⟨_, hlifts ▸ mem_range_self s⟩, hlifts, finsum_mem_range, finsum_eq_sum_of_fintype,
    Matrix.mul_apply]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hup := hsep (fun j _ => ![1, 0] j) fun _ => contDiffOn_const
    rw [comp_apply, StatedSLnSkein.mk_eq_of_isotopic (RiseArcs.isotopic_riseWeb hgA _ hup
        (fun p q e => by obtain rfl := hcomp p q e; simp) (σ k)),
      RiseArcs.mk_riseWeb_eq_mul oD R (w ^ n) hgA hup (σ k) 0 (fun j hj r _ r' _ => by
        fin_cases j
        · exact absurd rfl hj
        · exact zero_lt_one), map_mul, map_mul]
    exact congrArg₂ (· * ·)
      (toFaceTorus_mk_of_isSimpleArc (hTr.isSLnTriangleMap hτ hinj f₁) hx
        (RiseArcs.isSimpleArc_riseWeb _ _ _ hm₀ hm₀'))
      (toFaceTorus_mk_of_isSimpleArc (hTr.isSLnTriangleMap hτ hinj f₂) (Ne.symm hy)
        (RiseArcs.isSimpleArc_riseWeb _ _ _ hm₁ hm₁'))
  · exact (riseWeb_injective _ _).comp fun k k' e => congrFun (congrFun e 0) true

end Trace

end FurtherTheorems.QuantumTraceNaturality
