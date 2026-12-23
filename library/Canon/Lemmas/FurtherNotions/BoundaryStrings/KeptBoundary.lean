/-
The boundary of a glued space without some of its cells.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.MiddleCharts
import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.VertexChart
import Canon.Lemmas.FurtherTheorems.WalkerWang.GluedRegion
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Double

/-!
# The boundary of a glued space without some of its cells

We glue tetrahedra along changes of flags and leave out the open cells round some of the last
vertices. If the rest is a three-manifold, its boundary consists of the triangles opposite to these
vertices.

## Main results

* `FurtherNotions.BoundaryStrings.isClosed_keptPart`: the rest is closed.
* `FurtherNotions.BoundaryStrings.mem_boundary_keptPart_iff`: its boundary for plaquette curves.
-/

open LatticeConjectures SimplexGluing Topology Set TopManifold FurtherTheorems.WalkerWang

namespace FurtherNotions.BoundaryStrings

section Gluing

variable {Φ : Type*} {c : Fin 4 → Φ → Φ} {O : Set Φ}

variable (c O) in
/-- The space without the open cells of some flags is closed. -/
theorem isClosed_keptPart [Finite Φ] : IsClosed (keptPart c O) := by
  have h : keptPart c O = ⋃ f, mk c f '' {t | f ∈ O → t.1 3 = 0} := by
    ext y
    simp only [keptPart, mem_iUnion, mem_image]
    exact exists_congr fun f => exists_congr fun t => by tauto
  rw [h]
  refine isClosed_iUnion_of_finite fun f =>
    (IsCompact.image (IsClosed.isCompact ?_) (continuous_mk c f)).isClosed
  by_cases hf : f ∈ O
  · simp only [hf, forall_const]
    exact isClosed_eq (continuous_simplexCoord (3 : Fin 4)) continuous_const
  · simp [hf]

/-- The triangles opposite to the vertices that are left out lie in the boundary. -/
theorem mk_mem_boundary (hO : ∀ i ≠ 3, ∀ f, c i f ∈ O ↔ f ∈ O) (h3 : Function.Involutive (c 3))
    (hR : IsTopologicalManifold 3 (keptPart c O)) {f : Φ} (hf : f ∈ O) {t : stdSimplex ℝ (Fin 4)}
    (ht : t.1 3 = 0) (hy : mk c f t ∈ keptPart c O) :
    (⟨mk c f t, hy⟩ : keptPart c O) ∈ boundary 3 (keptPart c O) := by
  by_contra hn
  -- then some point inside the triangle is not in the boundary either
  obtain ⟨t, ht3, ht, hy, hn⟩ : ∃ t : stdSimplex ℝ (Fin 4), t.1 3 = 0 ∧ (∀ i ≠ 3, 0 < t.1 i) ∧
      ∃ hy : mk c f t ∈ keptPart c O, (⟨mk c f t, hy⟩ : keptPart c O) ∉ boundary 3 _ := by
    let b : Fin 4 → ℝ := fun i => if i = 3 then 0 else 1 / 3
    have hb : b ∈ stdSimplex ℝ (Fin 4) :=
      ⟨fun i => by simp only [b]; split_ifs <;> norm_num, by simp [b, Fin.sum_univ_four]; norm_num⟩
    let γ : unitInterval → stdSimplex ℝ (Fin 4) := fun r =>
      ⟨(1 - r.1) • t.1 + r.1 • b, convex_stdSimplex ℝ (Fin 4) t.2 hb (sub_nonneg.2 r.2.2) r.2.1
        (by ring)⟩
    have hγ : Continuous γ := by fun_prop
    have hγ3 : ∀ r, (γ r).1 3 = 0 := fun r => by simp [γ, b, ht]
    let δ : unitInterval → keptPart c O := fun r => ⟨mk c f (γ r), f, γ r, rfl, fun _ => hγ3 r⟩
    have hδ : Continuous δ := ((continuous_mk c f).comp hγ).subtype_mk _
    have hopen : IsOpen (δ ⁻¹' (boundary 3 (keptPart c O))ᶜ) :=
      (isClosed_boundary_of_forall_exists_chart hR.exists_halfSpace_chart).isOpen_compl.preimage hδ
    have h0 : (0 : unitInterval) ∈ δ ⁻¹' (boundary 3 (keptPart c O))ᶜ := by
      have : γ 0 = t := Subtype.ext (by simp [γ])
      simpa [δ, this] using hn
    have := nhdsGT_neBot_of_exists_gt (a := (0 : unitInterval)) ⟨1, zero_lt_one⟩
    obtain ⟨r, hr, hr0 : 0 < r⟩ := ((hopen.eventually_mem h0).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0)) |>.and self_mem_nhdsWithin).exists
    refine ⟨γ r, hγ3 r, fun i hi => ?_, _, hr⟩
    have h1 := mul_nonneg (sub_nonneg.2 r.2.2) (t.2.1 i)
    have h2 : 0 < r.1 := hr0
    simp only [γ, b, Pi.add_apply, Pi.smul_apply, smul_eq_mul, if_neg hi]
    positivity
  obtain ⟨Ψ, hΨ⟩ := (not_not.1 fun h => hn ((hR.mem_boundary_iff _).2 h) :
    ∃ Ψ : OpenPartialHomeomorph (keptPart c O) (EuclideanSpace ℝ (Fin 3)), _ ∈ Ψ.source)
  -- near this point three coordinates of the tetrahedra are an open map on a chart
  let W : Set (EuclideanSpace ℝ (Fin 3)) :=
    Ψ.target ∩ Ψ.symm ⁻¹' (Subtype.val ⁻¹' triangleStar c f)
  have hW : IsOpen W := Ψ.isOpen_inter_preimage_symm
    ((isOpen_triangleStar f).preimage continuous_subtype_val)
  let G : keptPart c O → ℝ × ℝ × ℝ := fun y =>
    (coordinate 0 y.1, coordinate 1 y.1, coordinate 3 y.1)
  have hG : Continuous G := by
    have h (i) : Continuous fun y : keptPart c O => coordinate i y.1 :=
      (continuous_coordinate i).comp continuous_subtype_val
    exact (h 0).prodMk ((h 1).prodMk (h 3))
  have hrep : ∀ y : keptPart c O, y.1 ∈ triangleStar c f → ∃ s, y.1 = mk c (c 3 f) s := by
    rintro ⟨y, hyR⟩ hyf
    obtain ⟨g, s, rfl⟩ := exists_mk_eq c y
    obtain ⟨rfl | rfl, -⟩ := (mk_mem_triangleStar_iff h3 f g s).1 hyf
    · exact ⟨s, (mk_eq_iff c _ _ _ _).2
        ⟨rfl, changeSetoid_change c ((mk_mem_keptPart_iff hO g s).1 hyR hf) g⟩⟩
    · exact ⟨s, rfl⟩
  have hGi : InjOn (fun x => G (Ψ.symm x)) W := by
    rintro x ⟨hx, hxf⟩ x' ⟨hx', hxf'⟩ h
    obtain ⟨s, hs⟩ := hrep _ hxf
    obtain ⟨s', hs'⟩ := hrep _ hxf'
    refine Ψ.symm.injOn hx hx' (Subtype.ext (hs.trans (Eq.trans ?_ hs'.symm)))
    simp only [G, hs, hs', coordinate_mk, Prod.mk.injEq] at h
    have hsum := s.2.2.trans s'.2.2.symm
    rw [Fin.sum_univ_four, Fin.sum_univ_four] at hsum
    refine congrArg (mk c _) (Subtype.ext (funext fun i => ?_))
    fin_cases i
    · exact h.1
    · exact h.2.1
    · change s.1 2 = s'.1 2
      change s.1 0 + s.1 1 + s.1 2 + s.1 3 = s'.1 0 + s'.1 1 + s'.1 2 + s'.1 3 at hsum
      linarith [h.1, h.2.1, h.2.2]
    · exact h.2.2
  have himage := Brouwer.isOpen_image_of_injOn_of_finrank_eq (by simp) hW
    (hG.comp_continuousOn (Ψ.continuousOn_symm.mono inter_subset_left)) hGi
  have hmem : ((t.1 0, t.1 1, 0) : ℝ × ℝ × ℝ) ∈ (fun x => G (Ψ.symm x)) '' W := by
    refine ⟨Ψ ⟨_, hy⟩, ⟨Ψ.map_source hΨ, ?_⟩, ?_⟩
    · rw [mem_preimage, Ψ.left_inv hΨ]
      exact (mk_mem_triangleStar_iff h3 f f t).2
        ⟨Or.inl rfl, ht 0 (by decide), ht 1 (by decide), ht 2 (by decide)⟩
    · simp only [Ψ.left_inv hΨ, G, coordinate_mk, ht3]
  -- but the last one is nowhere negative
  have hline : Continuous fun r : ℝ => ((t.1 0, t.1 1, r) : ℝ × ℝ × ℝ) := by fun_prop
  obtain ⟨r, ⟨x, -, hx⟩, hr : r < 0⟩ := (((himage.preimage hline).eventually_mem hmem).filter_mono
    (nhdsWithin_le_nhds (s := Iio 0)) |>.and self_mem_nhdsWithin).exists
  have hneg : coordinate 3 (Ψ.symm x).1 = r := congrArg (fun p => p.2.2) hx
  obtain ⟨g, s, hs⟩ := exists_mk_eq c (Ψ.symm x).1
  rw [← hs, coordinate_mk] at hneg
  exact hr.not_ge (hneg ▸ s.2.1 3)

end Gluing

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} {P : Type*} (L : PlaquetteCurves Γ P)

/-- The space of plaquette curves whose vertices have connected links has charts at all points but
the centres of the three-cells. -/
theorem finite_boundary (h : ∀ d, L.HasPassage d) : (boundary 3 (Space L.change)).Finite := by
  classical
  have : Finite V := Finite.of_surjective Γ.vert Γ.vert_surjective
  refine (finite_range fun f : L.Flag => mk L.change f
    ⟨Pi.single 3 1, single_mem_stdSimplex ℝ 3⟩).subset fun y hy => ?_
  obtain ⟨f, t, rfl⟩ := exists_mk_eq L.change y
  have hno : ¬ ∃ b : EuclideanSpace ℝ (Fin 3) → Space L.change,
      IsOpenEmbedding b ∧ mk L.change f t ∈ range b := fun ⟨b, hb, h⟩ =>
    notMem_boundary_of_mem_source (hb.toOpenPartialHomeomorph b).symm (by simpa using h) hy
  have h0 : ∀ i ≠ 3, t.1 i = 0 := fun i hi => (t.2.1 i).eq_of_not_lt' fun hpos => hno (by
    fin_cases i
    · exact L.exists_vertexChart h f t hpos
    · exact L.exists_middleChart f t (Or.inl hpos)
    · exact L.exists_middleChart f t (Or.inr hpos)
    · exact absurd rfl hi)
  refine ⟨f, congrArg (mk L.change f) (Subtype.ext (funext fun i => ?_))⟩
  have h3 := t.2.2
  rw [Fintype.sum_eq_single 3 h0] at h3
  change (Pi.single 3 1 : Fin 4 → ℝ) i = t.1 i
  by_cases hi : i = 3
  · rw [hi, h3, Pi.single_eq_same]
  · rw [h0 i hi, Pi.single_eq_of_ne hi]

/-- If the space without the open cells of some flags is a three-manifold, its boundary consists of
the triangles opposite to the vertices that are left out. -/
theorem mem_boundary_keptPart_iff (h : ∀ d, L.HasPassage d) {O : Set L.Flag}
    (hO : ∀ i ≠ 3, ∀ f, L.change i f ∈ O ↔ f ∈ O)
    (hR : IsTopologicalManifold 3 (keptPart L.change O)) (y : keptPart L.change O) :
    y ∈ boundary 3 (keptPart L.change O) ↔
      ∃ f ∈ O, ∃ t : stdSimplex ℝ (Fin 4), t.1 3 = 0 ∧ y.1 = mk L.change f t := by
  constructor
  · intro hy
    by_contra hn
    -- the tetrahedra that are left out form a closed set, and `y` is not in it
    let U : Set (Space L.change) := (⋃ f ∈ O, range (mk L.change f))ᶜ
    have hU : IsOpen U := ((toFinite _).isClosed_biUnion fun f _ =>
      (isCompact_range (continuous_mk L.change f)).isClosed).isOpen_compl
    have hUR : U ⊆ keptPart L.change O := fun z hz => by
      obtain ⟨f, t, rfl⟩ := exists_mk_eq L.change z
      exact ⟨f, t, rfl, fun hf => (hz (mem_iUnion₂.2 ⟨f, hf, mem_range_self t⟩)).elim⟩
    have hyU : y.1 ∈ U := fun hy => by
      obtain ⟨f, hf, t, ht⟩ := mem_iUnion₂.1 hy
      exact hn ⟨f, hf, t, (mk_mem_keptPart_iff hO f t).1 (ht ▸ y.2) hf, ht.symm⟩
    -- so it is an isolated point of the boundary, which is a surface
    let N : Set (boundary 3 (keptPart L.change O)) := {z | z.1.1 ∈ U}
    have hN : N.Finite := ((finite_boundary L h).preimage
        (Subtype.val_injective.comp Subtype.val_injective).injOn).subset fun z hz => by
      have h := mem_boundary_iff_of_isOpenEmbedding (n := 3)
        (.inclusion hUR (hU.preimage continuous_subtype_val)) ⟨z.1.1, hz⟩
      exact (mem_boundary_iff_of_isOpenEmbedding hU.isOpenEmbedding_subtypeVal ⟨z.1.1, hz⟩).2
        (h.1 z.2)
    have := hN.to_subtype
    have : Nonempty N := ⟨⟨y, hy⟩, hyU⟩
    exact not_isTopologicalManifold_of_discreteTopology (hR.boundary.1.of_isOpen (U := N)
      (hU.preimage (continuous_subtype_val.comp continuous_subtype_val)))
  · obtain ⟨y, hy⟩ := y
    rintro ⟨f, hf, t, ht, rfl⟩
    exact mk_mem_boundary hO (L.involutive_change 3) hR hf ht hy

end FurtherNotions.BoundaryStrings
