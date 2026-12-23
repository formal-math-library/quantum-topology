/-
The dual cellulation of glued tetrahedra cellulates their realisation.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.FlagClasses
import Canon.Lemmas.LatticeConjectures.CraneYetter.PieceGeometry
import Canon.Lemmas.Triangulation.Realization

/-!
# The realisation of glued tetrahedra as the space of the dual cellulation

The tetrahedron of a flag of the dual cellulation lies in the realisation of its tetrahedron by
vertices: its coordinates weigh the vertex of the cellulation, the barycentres of the simplices
dual to the edge and to the two-cell, and the vertex dual to the three-cell. Flags that share a
facet agree on it, and the point determines the coordinates and, by the connected stars, the
class of the flag. So the cellulated space is the union of the tetrahedra.

## Main results

* `LatticeConjectures.DualCellulation.Gluing.nonempty_homeomorph_realisation`: the homeomorphism.
-/

namespace LatticeConjectures.DualCellulation.Gluing

open AbstractSimplicialComplex SimplexGluing

universe u v w x

noncomputable section

variable {Tet : Type u} {Tri : Type v} {Q : Type w} (G : Gluing Tet Tri Q) [Finite Tet]
  [DecidableEq Tet] {V : Type x} [DecidableEq V]

/-- The point of the realisation with coordinates `t` in the tetrahedron of a flag. -/
def realisedPoint (vert : Tet → Fin 4 → V) (f : G.dualCurves.Flag) (t : Fin 4 → ℝ) (v : V) : ℝ :=
  ∑ a, if vert (G.flagEquiv f).1.1 a = v then
    flagPoint (G.pos (G.flagEquiv f).1.1) ((G.flagEquiv f).1.2, (G.flagEquiv f).2) t a else 0

variable {G} {vert : Tet → Fin 4 → V}

/-- The coordinate at a vertex of the tetrahedron. -/
theorem realisedPoint_vert (hr : G.IsRealisation vert) (f : G.dualCurves.Flag) (t : Fin 4 → ℝ)
    (a : Fin 4) : G.realisedPoint vert f t (vert (G.flagEquiv f).1.1 a) =
      flagPoint (G.pos (G.flagEquiv f).1.1) ((G.flagEquiv f).1.2, (G.flagEquiv f).2) t a := by
  simp [realisedPoint, (hr.injective _).eq_iff]

/-- Off the tetrahedron the coordinates vanish. -/
theorem realisedPoint_eq_zero (f : G.dualCurves.Flag) (t : Fin 4 → ℝ) {v : V}
    (hv : v ∉ Finset.univ.image (vert (G.flagEquiv f).1.1)) : G.realisedPoint vert f t v = 0 :=
  Finset.sum_eq_zero fun a _ => if_neg fun h => hv (by simp [← h])

/-- The point is the weighted vertex of the cellulation and the point of the chain of the simplices
dual to the other entries. -/
theorem realisedPoint_eq (hr : G.IsRealisation vert) (f : G.dualCurves.Flag) (t : Fin 4 → ℝ)
    (v : V) : G.realisedPoint vert f t v =
      t 0 * (∑ a, if vert (G.flagEquiv f).1.1 a = v then
          axisPoint (G.pos (G.flagEquiv f).1.1) (G.flagEquiv f).1.2 a else 0) +
        chainPoint (G.cellSupport vert f) (G.cellPair vert f) (G.cellVertex vert f) t v := by
  have hi := hr.injective (G.flagEquiv f).1.1
  by_cases hv : v ∈ Finset.univ.image (vert (G.flagEquiv f).1.1)
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hv
    rw [realisedPoint_vert hr]
    simp [flagPoint, piecePoint, chainPoint, cellSupport, cellPair, cellVertex, hi.eq_iff,
      Finset.card_image_of_injective, hi]
  · have hne : ∀ a, vert (G.flagEquiv f).1.1 a ≠ v := fun a h => hv (by simp [← h])
    rw [realisedPoint_eq_zero f t hv]
    simp [chainPoint, cellSupport, cellPair, cellVertex, hne, fun a => (hne a).symm]

/-- The coordinates of a point are those of its piece, pushed to the vertices. -/
theorem realisedPoint_mem [Fintype V] (f : G.dualCurves.Flag) {t : Fin 4 → ℝ}
    (ht : t ∈ stdSimplex ℝ (Fin 4)) :
    G.realisedPoint vert f t ∈ closedFace (Finset.univ.image (vert (G.flagEquiv f).1.1)) := by
  have hp := flagPoint_mem (G.pos (G.flagEquiv f).1.1)
    ((G.flagEquiv f).1.2, (G.flagEquiv f).2) ht
  refine ⟨⟨fun v => Finset.sum_nonneg fun a _ => ?_, ?_⟩, fun v => realisedPoint_eq_zero f t⟩
  · split_ifs
    exacts [hp.1 a, le_rfl]
  · simp only [realisedPoint]
    rw [Finset.sum_comm]
    simpa using hp.2

/-- Flags that agree in the entries of nonzero weight have one point. -/
theorem realisedPoint_congr (hr : G.IsRealisation vert) {f g : G.dualCurves.Flag} {t : Fin 4 → ℝ}
    (h : G.Agree vert {i | t i ≠ 0} f g) :
    G.realisedPoint vert f t = G.realisedPoint vert g t := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  funext v
  rw [realisedPoint_eq hr, realisedPoint_eq hr, chainPoint_congr h1 h2 h3]
  congr 1
  by_cases ht : t 0 = 0
  · simp [ht]
  · rw [h0 ht]

/-- The point determines the weight at the vertex of the cellulation and, when it is positive,
the vertex. -/
theorem eq_vertex_of_realisedPoint_eq (hr : G.IsRealisation vert)
    {f g : G.dualCurves.Flag} {t u : Fin 4 → ℝ} (ht : t ∈ stdSimplex ℝ (Fin 4))
    (hu : u ∈ stdSimplex ℝ (Fin 4))
    (h : G.realisedPoint vert f t = G.realisedPoint vert g u) (h0 : 0 < t 0) :
    t 0 = u 0 ∧ (G.flagEquiv f).1 = (G.flagEquiv g).1 := by
  have hσ : (G.flagEquiv f).1.1 = (G.flagEquiv g).1.1 := by
    refine hr.image_injective (Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_)
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hv
      by_contra hna
      have := flagPoint_pos (pos := G.pos (G.flagEquiv f).1.1)
        (p := ((G.flagEquiv f).1.2, (G.flagEquiv f).2)) ht h0 a
      rw [← realisedPoint_vert hr, h, realisedPoint_eq_zero g u hna] at this
      exact lt_irrefl 0 this
    · simp [Finset.card_image_of_injective, hr.injective]
  have hp : flagPoint (G.pos (G.flagEquiv f).1.1) ((G.flagEquiv f).1.2, (G.flagEquiv f).2) t =
      flagPoint (G.pos (G.flagEquiv f).1.1) ((G.flagEquiv g).1.2, (G.flagEquiv g).2) u := by
    funext a
    rw [← realisedPoint_vert hr, h, hσ, realisedPoint_vert hr]
  obtain ⟨e0, es⟩ := eq_of_flagPoint_eq _ ht hu hp
  exact ⟨congrFun e0 0, Prod.ext hσ (es.1 h0)⟩

/-- The point determines the coordinates and the entries of positive weight. -/
theorem agree_of_realisedPoint_eq (hr : G.IsRealisation vert)
    {f g : G.dualCurves.Flag} {t u : Fin 4 → ℝ} (ht : t ∈ stdSimplex ℝ (Fin 4))
    (hu : u ∈ stdSimplex ℝ (Fin 4))
    (h : G.realisedPoint vert f t = G.realisedPoint vert g u) :
    t = u ∧ G.Agree vert {i | t i ≠ 0} f g := by
  have hpos : ∀ i, t i ≠ 0 → 0 < t i := fun i hi => (ht.1 i).lt_of_ne' hi
  have h0 : t 0 = u 0 := by
    rcases (ht.1 0).eq_or_lt' with e | e
    · rcases (hu.1 0).eq_or_lt' with e' | e'
      · rw [e, e']
      · exact (eq_vertex_of_realisedPoint_eq hr hu ht h.symm e').1.symm
    · exact (eq_vertex_of_realisedPoint_eq hr ht hu h e).1
  have hv : t 0 ≠ 0 → (G.flagEquiv f).1 = (G.flagEquiv g).1 := fun e =>
    (eq_vertex_of_realisedPoint_eq hr ht hu h (hpos 0 e)).2
  have hc : chainPoint (G.cellSupport vert f) (G.cellPair vert f) (G.cellVertex vert f) t =
      chainPoint (G.cellSupport vert g) (G.cellPair vert g) (G.cellVertex vert g) u := by
    funext v
    have e := congrFun h v
    rw [realisedPoint_eq hr, realisedPoint_eq hr, h0] at e
    by_cases ht0 : t 0 = 0
    · simpa [← h0, ht0] using e
    · rw [hv ht0] at e
      exact add_left_cancel e
  have hsub : ∀ f : G.dualCurves.Flag, 3 ≤ (G.cellSupport vert f).card ∧
      G.cellPair vert f ⊆ G.cellSupport vert f ∧ (G.cellPair vert f).card = 2 ∧
      G.cellVertex vert f ∈ G.cellPair vert f := fun f => by
    obtain ⟨e1, e2, e3⟩ := flagPair_subset (G.pos (G.flagEquiv f).1.1) (G.flagEquiv f).1.2
      (G.flagEquiv f).2
    simp only [cellSupport, cellPair, cellVertex,
      Finset.card_image_of_injective _ (hr.injective _)]
    refine ⟨?_, Finset.image_subset_image e1, e2, Finset.mem_image_of_mem _ e3⟩
    unfold flagSupport
    cases flagFace _ _ _ <;> simp
  obtain ⟨a1, a2, a3, a4⟩ := hsub f
  obtain ⟨b1, b2, b3, b4⟩ := hsub g
  obtain ⟨e1, e2, e3, eF, eP, ec⟩ := chainPoint_eq a1 a2 a3 a4 b1 b2 b3 b4 ht.1 hu.1 hc
  refine ⟨funext fun i => by fin_cases i <;> assumption, hv, fun e => eF (hpos 1 e),
    fun e => eP (hpos 2 e), fun e => ec (hpos 3 e)⟩

/-- **The dual cellulation of glued tetrahedra cellulates their realisation.** -/
theorem nonempty_homeomorph_realisation [Fintype V] (hr : G.IsRealisation vert) :
    Nonempty (↥(⋃ σ : Tet, closedFace (Finset.univ.image (vert σ))) ≃ₜ
      G.dualCurves.cellulatedSpace) := by
  have : Finite G.dualCurves.Flag := Finite.of_equiv _ G.flagEquiv.symm
  let R : Set (V → ℝ) := ⋃ σ : Tet, closedFace (Finset.univ.image (vert σ))
  let φ : Space G.dualCurves.change → ↥R := Quot.lift
    (fun y => ⟨G.realisedPoint vert y.1 y.2.1,
      Set.mem_iUnion.2 ⟨_, realisedPoint_mem y.1 y.2.2⟩⟩) (by
    rintro ⟨f, t⟩ ⟨g, u⟩ ⟨i, rfl, rfl, hi⟩
    refine Subtype.ext (realisedPoint_congr hr ?_).symm
    obtain ⟨h0, h1, h2, h3⟩ := G.agree_change hr i f
    exact ⟨fun e => h0 fun h => e (h ▸ hi), fun e => h1 fun h => e (h ▸ hi),
      fun e => h2 fun h => e (h ▸ hi), fun e => h3 fun h => e (h ▸ hi)⟩)
  have hcont : Continuous φ := by
    refine continuous_quot_lift _ (Continuous.subtype_mk (continuous_sigma fun f => ?_) _)
    have hc : Continuous (G.realisedPoint vert f) := by
      refine continuous_pi fun v => ?_
      simp only [realisedPoint, flagPoint, piecePoint, chainPoint]
      refine continuous_finsetSum _ fun a _ => ?_
      split_ifs <;> fun_prop
    exact hc.comp continuous_subtype_val
  have hinj : Function.Injective φ := by
    intro y z h
    obtain ⟨f, t, rfl⟩ := exists_mk_eq _ y
    obtain ⟨g, u, rfl⟩ := exists_mk_eq _ z
    obtain ⟨e, hag⟩ := agree_of_realisedPoint_eq hr t.2 u.2 (congrArg Subtype.val h)
    obtain rfl : t = u := Subtype.ext e
    refine (mk_eq_iff _ f g t t).2 ⟨rfl, ?_⟩
    have hne : {i | (t : Fin 4 → ℝ) i ≠ 0}.Nonempty := by
      by_contra hn
      have h1 : ∑ i, (t : Fin 4 → ℝ) i = 0 :=
        Finset.sum_eq_zero fun i _ => by_contra fun hi => hn ⟨i, hi⟩
      exact zero_ne_one (h1.symm.trans t.2.2)
    have hS : {i | (t : Fin 4 → ℝ) i ≠ 0}ᶜ = {i | (t : Fin 4 → ℝ) i = 0} :=
      Set.ext fun i => not_not
    exact hS ▸ changeSetoid_of_agree hr hne hag
  have hsurj : Function.Surjective φ := by
    rintro ⟨x, hx⟩
    obtain ⟨σ, hσ⟩ := Set.mem_iUnion.1 hx
    have hy : (fun a => x (vert σ a)) ∈ stdSimplex ℝ (Fin 4) := by
      refine ⟨fun a => hσ.1.1 _, ?_⟩
      rw [← Finset.sum_image fun a _ b _ h => hr.injective σ h]
      exact (Finset.sum_subset (Finset.subset_univ _) fun v _ hv => hσ.2 v hv).trans hσ.1.2
    obtain ⟨p, t, ht, hp⟩ := exists_flagPoint_eq (G.pos σ) hy
    refine ⟨SimplexGluing.mk _ (G.flagAt σ p) ⟨t, ht⟩, Subtype.ext (funext fun v => ?_)⟩
    change G.realisedPoint vert (G.flagAt σ p) t v = x v
    have he : G.flagEquiv (G.flagAt σ p) = ((σ, p.1), p.2) := G.flagEquiv.apply_symm_apply _
    simp only [realisedPoint, he, Prod.mk.eta, hp]
    by_cases hv : v ∈ Finset.univ.image (vert σ)
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hv
      simp [(hr.injective σ).eq_iff]
    · rw [hσ.2 v hv]
      exact Finset.sum_eq_zero fun a _ => if_neg fun h => hv (by simp [← h])
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hinj, hsurj⟩)
    hcont).symm⟩

end

end LatticeConjectures.DualCellulation.Gluing
