/-
The quantum trace of an arc of one triangle.
-/
import Canon.Lemmas.FurtherTheorems.QuantumTraceNaturality.SquareEdge

/-!
# The quantum trace of an arc of one triangle

When only the two sides of a diagonal are glued, an arc which joins two other sides of one triangle
and does not meet the diagonal has one lift to the disjoint triangles for every value of its states.
Its quantum trace is in the torus of the faces an entry of an arc matrix of the triangle.

## Main results

* `FurtherTheorems.QuantumTraceNaturality.toFaceTorus_mk_of_isSimpleArc_face`: arcs off the diagonal.
* `FurtherTheorems.QuantumTraceNaturality.toFaceTorus_mk_of_isSimpleArc_other`: arcs of the triangles
  off the square.
-/

open scoped Manifold ContDiff
open Set Function Surface Surface.IdealTriangulation

universe u v t

noncomputable section

namespace FurtherTheorems.QuantumTraceNaturality

open Skein SLnTriangle SLnNaturality

variable {n : ℕ} {R : Type*} [CommRing R] {w : Rˣ} {F : Type v} [Fintype F]
  {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o → (StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w lam n)}
  {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {E : Type t}
  {lam : IdealTriangulation S F E} {f₁ f₂ : F} {k₁ k₂ : Fin 3}

/-- **The quantum trace of an arc of one triangle** off the diagonal. -/
theorem toFaceTorus_mk_of_isSimpleArc_face (hn : 2 ≤ n) (hTr : IsSLnQuantumTrace n w Tr)
    (h : lam.IsSmooth (𝓡∂ 2) o) (hf : f₁ ≠ f₂) (hd : lam.side f₁ k₁ = lam.side f₂ k₂)
    (hbase : ∀ p q : F × Fin 3, lam.side p.1 p.2 = lam.side q.1 q.2 → p = q ∨
      (p = (f₁, k₁) ∧ q = (f₂, k₂)) ∨ (p = (f₂, k₂) ∧ q = (f₁, k₁)))
    {f : F} {x y : Fin 3} (hxy : x ≠ y) (hx : lam.IsBoundaryEdge (lam.side f x))
    (hy : lam.IsBoundaryEdge (lam.side f y)) {W : FramedWeb (𝓡∂ 2) S n} {s t : Fin n}
    (hW : W.IsSimpleArc (lam.edgeSet (lam.side f x)) (lam.edgeSet (lam.side f y)) s t)
    (hoff : ∀ p ∈ W.carrier, p.1 ∉ lam.edgeSet (lam.side f₁ k₁)) :
    toFaceTorus n lam w (Tr S o F E lam h (StatedSLnSkein.mk o R (w ^ n) W)) =
      arcMatrix (faceFamily n w f) x y s t := by
  obtain ⟨D, _, _, _, oD, E₀, τ, hτ, pr, hpr, hinj, hj, hsum⟩ :=
    exists_triangles_sum_lifts hn hTr h hf hd hbase
  have := τ.t2Space
  obtain ⟨c, η, hc, hη, hfr, hv, hmem, h0, h1, hs⟩ := exists_isArcs_of_isSimpleArc hW
    (edgeSet_subset_boundary hx) (edgeSet_subset_boundary hy)
  have hoff' : ∀ r ∈ Icc (0 : ℝ) 1, c r ∉ lam.edgeSet (lam.side f₁ k₁) := fun r hr =>
    hoff _ (hmem r hr)
  obtain ⟨g, hg, hgc⟩ := exists_piece hj (lo := 0) (hi := 1) one_pos (hc.contMDiffOn 0)
    fun r hr => hoff' r (Ioo_subset_Icc_self hr)
  have haff : ∀ r : ℝ, affineTime 0 1 r = r := fun r => by simp [affineTime]
  have hP : IsPieces pr c (fun _ : Fin 1 => 0) (fun _ => 1) fun _ => g :=
    ⟨fun _ => one_pos, fun _ => le_rfl, fun _ => hg, fun _ => hgc, fun z ⟨r, hr, hz⟩ =>
      ⟨0, r, hr, hj.eq_of_notMem_wall ((hgc r hr).trans (by rw [haff, hz])) (by
        rw [hgc r hr, haff]
        exact hoff' r hr)⟩⟩
  have hend : ∀ {b : Bool} {k : Fin 3}, lam.IsBoundaryEdge (lam.side f k) →
      c (endTime b) ∈ lam.edgeSet (lam.side f k) → g (endTime b) ∈ τ.edgeSet (τ.side f k) := by
    intro b k hk hb
    obtain ⟨f', k', hk', hz⟩ := exists_side_of_apply_mem hpr (z := g (endTime b)) (by
      rwa [hgc _ (endTime_mem_Icc b), haff])
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hk.unique (y₁ := (f', k')) (y₂ := (f, k)) hk' rfl)
    exact hz
  have hm₀ : g 0 ∈ τ.edgeSet (τ.side f x) := hend (b := false) hx h0
  have hm₁ : g 1 ∈ τ.edgeSet (τ.side f y) := hend (b := true) hy h1
  have hne := connectedComponentIn_ne (isBoundaryEdge_of_injective hinj _)
    (isBoundaryEdge_of_injective hinj _)
    (fun e => hxy (congrArg Prod.snd (hinj (a₁ := (f, x)) (a₂ := (f, y)) e))) hm₀ hm₁
  have hsep : RiseArcs.IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => g)
      (fun _ => η ∘ affineTime 0 1) fun _ _ => False :=
    isSeparated_of_ne (hη.congr fun r _ => congrArg η (haff r)) hne
  have hgA : RiseArcs.IsArcs (𝓡∂ 2) fun _ : Fin 1 => g := hP.isArcs hj hc fun _ r hr => by
    rw [haff, or_iff_left (hoff' r hr), hc.mem_boundary_iff 0 r hr]
  have hlifts := hP.lifts_eq_image hj hc hη hgA hsep hfr hv
  have hσ : {σ : Fin 1 → Bool → Fin n | (∀ j b, pr (g (endTime b)) ∈ (𝓡∂ 2).boundary S →
      (pr (g (endTime b)), η (affineTime 0 1 (endTime b))) ∈ W.states (σ j b)) ∧
      ∀ (j : Fin 1) b (j' : Fin 1) b', pr (g (endTime b)) = pr (g (endTime b')) →
        σ j b = σ j' b'} = {fun _ b => bif b then t else s} := by
    have hprg : ∀ b, pr (g (endTime b)) = c (endTime b) := fun b =>
      (hgc _ (endTime_mem_Icc b)).trans (congrArg c (haff _))
    have hb : ∀ b : Bool, c (endTime b) ∈ (𝓡∂ 2).boundary S := fun b =>
      (hc.mem_boundary_iff 0 _ (endTime_mem_Icc b)).2 (by cases b <;> simp [endTime])
    ext σ
    rw [mem_singleton_iff]
    constructor
    · rintro ⟨h1, -⟩
      refine funext fun j => funext fun b => ?_
      have h2 := h1 j b (hprg b ▸ hb b)
      rw [hprg, haff] at h2
      exact (W.existsUnique_states (W.states_subset (hs b)).1 (hb b)).unique h2 (hs b)
    · rintro rfl
      refine ⟨fun j b _ => ?_, fun j b j' b' e => ?_⟩
      · rw [hprg, haff]
        exact hs b
      · rw [hprg, hprg] at e
        have h3 := hc.injOn 0 (endTime_mem_Icc b) (endTime_mem_Icc b') e
        cases b <;> cases b'
        exacts [rfl, absurd h3 zero_ne_one, absurd h3 one_ne_zero, rfl]
  rw [hσ, image_singleton] at hlifts
  rw [hsum W (hlifts ▸ singleton_nonempty _), hlifts, finsum_mem_singleton]
  exact toFaceTorus_mk_of_isSimpleArc (hTr.isSLnTriangleMap hτ hinj f) hxy
    (RiseArcs.isSimpleArc_riseWeb _ _ _ hm₀ hm₁)

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [Fintype F] in
/-- The triangles off the square do not meet the diagonal. -/
theorem notMem_edgeSet_of_mem_faceSet
    (hbase : ∀ p q : F × Fin 3, lam.side p.1 p.2 = lam.side q.1 q.2 → p = q ∨
      (p = (f₁, k₁) ∧ q = (f₂, k₂)) ∨ (p = (f₂, k₂) ∧ q = (f₁, k₁)))
    {f : F} (h₁ : f ≠ f₁) (h₂ : f ≠ f₂) {z : S} (hz : z ∈ lam.faceSet f) :
    z ∉ lam.edgeSet (lam.side f₁ k₁) := by
  obtain ⟨x, rfl⟩ := hz
  rw [lam.faceMap_mem_edgeSet_iff]
  rintro ⟨k, hk, -⟩
  obtain e | ⟨e, -⟩ | ⟨e, -⟩ := hbase (f, k) (f₁, k₁) hk
  exacts [h₁ (congrArg Prod.fst e), h₁ (congrArg Prod.fst e), h₂ (congrArg Prod.fst e)]

/-- **The quantum trace of an arc of a triangle off the square.** -/
theorem toFaceTorus_mk_of_isSimpleArc_other (hn : 2 ≤ n) (hTr : IsSLnQuantumTrace n w Tr)
    (h : lam.IsSmooth (𝓡∂ 2) o) (hf : f₁ ≠ f₂) (hd : lam.side f₁ k₁ = lam.side f₂ k₂)
    (hbase : ∀ p q : F × Fin 3, lam.side p.1 p.2 = lam.side q.1 q.2 → p = q ∨
      (p = (f₁, k₁) ∧ q = (f₂, k₂)) ∨ (p = (f₂, k₂) ∧ q = (f₁, k₁)))
    {f : F} (h₁ : f ≠ f₁) (h₂ : f ≠ f₂) {x y : Fin 3} (hxy : x ≠ y) {W : FramedWeb (𝓡∂ 2) S n}
    {s t : Fin n}
    (hW : W.IsSimpleArc (lam.edgeSet (lam.side f x)) (lam.edgeSet (lam.side f y)) s t) :
    toFaceTorus n lam w (Tr S o F E lam h (StatedSLnSkein.mk o R (w ^ n) W)) =
      arcMatrix (faceFamily n w f) x y s t := by
  have hb : ∀ k, lam.IsBoundaryEdge (lam.side f k) := fun k =>
    isBoundaryEdge_side hbase (fun e => h₁ (congrArg Prod.fst e)) fun e => h₂ (congrArg Prod.fst e)
  refine toFaceTorus_mk_of_isSimpleArc_face hn hTr h hf hd hbase hxy (hb x) (hb y) hW
    fun p hp => notMem_edgeSet_of_mem_faceSet hbase h₁ h₂ ?_
  have hclopen : IsClopen (lam.faceSet f) := by
    have h3 := lam.isClopen_iUnion_faceSet (A := {f}) fun g hg g' ⟨k, l, hkl⟩ => by
      obtain rfl : g = f := hg
      obtain e | ⟨e, -⟩ | ⟨e, -⟩ := hbase (g, k) (g', l) hkl
      exacts [(congrArg Prod.fst e).symm, absurd (congrArg Prod.fst e) h₁,
        absurd (congrArg Prod.fst e) h₂]
    rwa [biUnion_singleton] at h3
  obtain ⟨γ, hγ, hfr, -, -, h0, -⟩ := hW
  obtain ⟨⟨i, -⟩⟩ | ⟨-, r, hr, rfl⟩ := (FramedWeb.mem_carrier_iff_of_frames_eq hfr).1 hp
  · exact i.elim0
  · have hc : ContinuousOn (fun r => (γ r).proj.1) (Icc 0 1) :=
      continuous_fst.comp_continuousOn (hγ.2.1 0).1.1.continuousOn
    exact (isPreconnected_Icc.image _ hc).subset_isClopen hclopen
      ⟨_, mem_image_of_mem _ (left_mem_Icc.2 zero_le_one),
        lam.edgeSet_side_subset_faceSet _ _ h0⟩ (mem_image_of_mem _ hr)

end FurtherTheorems.QuantumTraceNaturality
