/-
Renumberings of the graph and roots of unity act on the charts of graphs.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.GraphAutomorphisms
import Canon.Lemmas.GromovWitten.VirtualClass.ChartMap
import Canon.Lemmas.GromovWitten.VirtualClass.GraphUnique
import Canon.Lemmas.GromovWitten.VirtualClass.PointSymmetry

/-!
# The symmetries of the chart of a graph

A renumbering `ρ` of the vertices and edges of a graph and a root of unity for every edge carry the
polar maps at the vertices of the graph to those of the new graph: the poles get new labels, and the
root vectors are multiplied.  This is a continuous map of the charts.

## Main definitions

* `GromovWitten.FixedMaps.GraphChart.IsCarried`: a renumbering and roots of unity carry one point to
  another.

## Main results

* `GromovWitten.FixedMaps.hasSymmetry_graphModel`: the symmetries at a vertex.
* `GromovWitten.FixedMaps.exists_isCarried`: they are continuous maps of the charts.
* `GromovWitten.FixedMaps.GraphChart.IsCarried.mul`: they can be composed.
-/

open Function Set StableMappingClass.Moduli StableMappingClass.Recon GromovWitten.TorusKnotBrane
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold Nat

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

/-- A vector is determined by its polar map with root vectors. -/
theorem VertexModel.IsComplete.eq_of_isMap {g n m r k : ℕ} {μ : Fin k → ℕ}
    {X : VertexModel g n m r μ} (hX : X.IsComplete) {x y P t} (h : X.IsMap x P t)
    (h' : X.IsMap y P t) : x = y := by
  exact (hX.eq_iff h h').2 ⟨biholRefl _, ⟨by simp [biholRefl], fun _ => rfl, fun _ => rfl⟩,
    fun i => congrArg (· (t i)) (mfderiv_id (I := 𝓘(ℂ)) (x := P.curve.mark i))⟩

namespace FixedMaps

variable {g d a b e : ℕ} {Γ Γ' : FixedGraph g d 0 a b e} {hd : 0 < d} {ρ : Renumbering a b e}
  (hρ : IsRenumbering ρ Γ ![] Γ' ![])

variable (hd) in
/-- **The symmetries at a vertex** of a graph. -/
theorem hasSymmetry_graphModel (v : Fin a ⊕ Fin b) {ξ : Fin (slots Γ ![] v).length → Circle}
    (hξ : ∀ i, ξ i ^ placeDegree Γ v i = 1) : (graphModel Γ hd v).HasSymmetry
      (graphModel Γ' hd (ρ.vertex v)) (hρ.placeDegree_place v) fun i => ξ i := by
  by_cases hv : IsPoint Γ ![] v
  · have hv' := hρ.isPoint_iff.2 hv
    by_cases h1 : (slots Γ ![] v).length = 1
    · have h1' := (hρ.length_slots v).trans h1
      obtain ⟨hg, hn, hr, h⟩ := vertexModel_of_length_eq_one hd d.factorial_pos
        (degree_dvd_factorial Γ) (isMarkCoordinates_markCoordinates _ _ _) hv h1
      obtain ⟨hg', hn', hr', h'⟩ := vertexModel_of_length_eq_one hd d.factorial_pos
        (degree_dvd_factorial Γ') (isMarkCoordinates_markCoordinates _ _ _) hv' h1'
      rw [graphModel, graphModel, h, h']
      exact .reindex _ _ _ (VertexModel.hasSymmetry_cover _
        (ζ := fun i => ξ ((finCongr h1).symm i)) fun i => hξ _)
    · have h2 : (slots Γ ![] v).length = 2 := by
        have := length_slots_pos (Γ := Γ) (v := v) hd
        rw [IsPoint] at hv
        omega
      have h2' := (hρ.length_slots v).trans h2
      obtain ⟨hg, hn, hr, h⟩ := vertexModel_of_length_eq_two hd d.factorial_pos
        (degree_dvd_factorial Γ) (isMarkCoordinates_markCoordinates _ _ _) hv h2
      obtain ⟨hg', hn', hr', h'⟩ := vertexModel_of_length_eq_two hd d.factorial_pos
        (degree_dvd_factorial Γ') (isMarkCoordinates_markCoordinates _ _ _) hv' h2'
      rw [graphModel, graphModel, h, h']
      exact .reindex _ _ _ (VertexModel.hasSymmetry_node _
        (ζ := fun i => ξ ((finCongr h2).symm i)) fun i => hξ _)
  · obtain ⟨hg, hN, hr, hn, h⟩ := vertexModel_of_not_isPoint hd d.factorial_pos
      (degree_dvd_factorial Γ) (isMarkCoordinates_markCoordinates _ _ _) hv
    obtain ⟨hg', hN', hr', hn', h'⟩ := vertexModel_of_not_isPoint hd d.factorial_pos
      (degree_dvd_factorial Γ') (isMarkCoordinates_markCoordinates _ _ _) (mt hρ.isPoint_iff.1 hv)
    rw [graphModel, graphModel, h, h']
    exact .reindex _ _ _ (VertexModel.hasSymmetry_stable
      (Z := fun g n => markCoordinates g n d !) (fun _ _ => markCoordinates_relabelMarks)
        (congrArg Fin.val (hρ.genus v).symm) _ (ζ := fun i => ξ ((finCongr hn).symm i))
          fun i => hξ _)

/-- The renumbering `ρ` and the roots of unity `ζ` **carry** the point `y` of a chart to `y'`: the
polar maps at the vertices get new labels, and their root vectors are multiplied. -/
def GraphChart.IsCarried (y : GraphChart Γ hd) (y' : GraphChart Γ' hd) (ζ : Fin e → ℂ) : Prop :=
  ∀ v {P t}, (graphModel Γ hd v).IsMap (y.1 v) P t →
    (graphModel Γ' hd (ρ.vertex v)).IsMap (y'.1 (ρ.vertex v)) (P.relabel (hρ.placeDegree_place v))
      fun i => placeRoot Γ ζ v ((hρ.place v).symm i) * t ((hρ.place v).symm i)

/-- **The symmetries are continuous maps** of the charts. -/
theorem exists_isCarried (hX : ∀ v, (graphModel Γ hd v).IsComplete)
    (hX' : ∀ v, (graphModel Γ' hd v).IsComplete) {ζ : Fin e → ℂ}
    (hζ : ∀ k, ζ k ^ (Γ.degree k : ℕ) = 1) : ∃ H : C(GraphChart Γ hd, GraphChart Γ' hd),
      ∀ y, GraphChart.IsCarried hρ y (H y) ζ := by
  have hξ (v i) : ∃ ξ : Circle, (ξ : ℂ) = placeRoot Γ ζ v i ∧ ξ ^ placeDegree Γ v i = 1 := by
    have h1 : placeRoot Γ ζ v i ^ placeDegree Γ v i = 1 := by
      rw [← degree_slotEdge, placeRoot]
      cases v.isRight <;> simp [hζ]
    exact ⟨⟨_, mem_sphere_zero_iff_norm.2 (Complex.norm_eq_one_of_pow_eq_one h1
      (placeDegree_pos _).ne')⟩, rfl, Circle.ext h1⟩
  choose ξ hξ hξ1 using hξ
  choose h hh using fun v => hasSymmetry_graphModel hd hρ v (hξ1 v)
  let H : C(∀ v, (graphModel Γ hd v).bundle.Total, ∀ v, (graphModel Γ' hd v).bundle.Total) :=
    ⟨fun y => Homeomorph.piCongrLeft (Y := fun v => (graphModel Γ' hd v).bundle.Total) ρ.vertex
      fun v => h v (y v), (Homeomorph.continuous _).comp (continuous_pi fun v =>
        (h v).continuous.comp (continuous_apply v))⟩
  have hH y v : H y (ρ.vertex v) = h v (y v) := Equiv.piCongrLeft_apply_apply _ _ _ _
  refine ⟨⟨fun y => ⟨H y.1, ρ.vertex.surjective.forall.2 fun v => ?_⟩,
    (H.continuous.comp continuous_subtype_val).subtype_mk _⟩, fun y v P t hy => ?_⟩
  · obtain ⟨P, t, hP⟩ := (hX v).exists_isMap _ (y.2 v).1
    rw [hH]
    refine ⟨(hX' _).mem_zeros (hh v hP), ?_⟩
    have h1 := (hX' _).branchPoints_eq (hh v hP)
    have h2 := (hX v).branchPoints_eq hP
    have h3 := Multiset.map_injective OnePoint.coe_injective (h2.symm.trans h1)
    rw [← h3]
    exact (y.2 v).2
  · have h1 := hh v hy
    simp only [hξ] at h1
    change (graphModel Γ' hd (ρ.vertex v)).IsMap (H y.1 (ρ.vertex v)) _ _
    rw [hH]
    exact h1

namespace GraphChart.IsCarried

variable {Γ'' : FixedGraph g d 0 a b e} {ρ' : Renumbering a b e} {y : GraphChart Γ hd}
  {y' z' : GraphChart Γ' hd} {y'' : GraphChart Γ'' hd} {ζ ζ' : Fin e → ℂ}

/-- There is at most one point to which a point is carried. -/
theorem unique (hX : ∀ v, (graphModel Γ hd v).IsComplete)
    (hX' : ∀ v, (graphModel Γ' hd v).IsComplete) (h : IsCarried hρ y y' ζ)
    (h' : IsCarried hρ y z' ζ) : y' = z' := by
  refine Subtype.ext (funext (ρ.vertex.surjective.forall.2 fun v => ?_))
  obtain ⟨P, t, hP⟩ := (hX v).exists_isMap _ (y.2 v).1
  exact (hX' _).eq_of_isMap (h v hP) (h' v hP)

/-- The new places at a vertex can be given in another way. -/
private theorem isMap_place {v w : Fin a ⊕ Fin b} (hw : ρ.vertex v = w)
    (τ : Fin (slots Γ ![] v).length ≃ Fin (slots Γ' ![] w).length)
    (hτ : ∀ i, (slots Γ' ![] w)[τ i] = ρ.slot (slots Γ ![] v)[i])
    (hτ' : ∀ i, placeDegree Γ' w (τ i) = placeDegree Γ v i)
    {P : PolarMap fun i : Fin (slots Γ ![] v).length => placeDegree Γ v i}
    {t : Fin (slots Γ ![] v).length → ℂ}
    (h : (graphModel Γ' hd w).IsMap (y'.1 w) (P.relabel hτ') fun i => t (τ.symm i)) :
    (graphModel Γ' hd (ρ.vertex v)).IsMap (y'.1 (ρ.vertex v)) (P.relabel (hρ.placeDegree_place v))
      fun i => t ((hρ.place v).symm i) := by
  subst hw
  obtain rfl : hρ.place v = τ := Equiv.ext fun i => hρ.place_eq_iff.2 (hτ i)
  exact h

/-- Renumberings can be done one after the other. -/
theorem mul (hρ' : IsRenumbering ρ' Γ' ![] Γ'' ![]) (h : IsCarried hρ y y' ζ)
    (h' : IsCarried hρ' y' y'' ζ') :
    IsCarried (hρ'.mul hρ) y y'' fun k => ζ' (ρ.2.2 k) * ζ k := by
  refine fun v P t hP => isMap_place (t := fun i => placeRoot Γ _ v i * t i) (hρ'.mul hρ)
    (Renumbering.vertex_mul v) ((hρ.place v).trans (hρ'.place _)) (fun i => ?_)
    (fun i => (hρ'.placeDegree_place _ _).trans (hρ.placeDegree_place v i))
    ((congrArg _ (funext fun i => ?_)).mp (h' _ (h v hP)))
  · rw [Renumbering.slot_mul, ← hρ.getElem_slots_place, ← hρ'.getElem_slots_place]
    rfl
  · obtain ⟨i, rfl⟩ := ((hρ.place v).trans (hρ'.place _)).surjective i
    simp only [Equiv.symm_apply_apply, Equiv.trans_apply, placeRoot, slotEdge_place hρ v i,
      Renumbering.isRight_vertex, Equiv.symm_trans_apply]
    cases v.isRight <;> simp [mul_assoc, mul_comm]

/-- The identity carries every point to itself. -/
theorem one (y : GraphChart Γ hd) : IsCarried (.one : IsRenumbering 1 Γ ![] Γ ![]) y y 1 := by
  refine fun v P t hP => isMap_place (t := fun i => placeRoot Γ _ v i * t i) .one
    (by cases v <;> rfl) (.refl _) (fun i => ?_) (fun i => rfl)
    ((congrArg _ (funext fun i => ?_)).mp hP)
  · rw [show (1 : Renumbering a b e).slot (slots Γ ![] v)[i] = (slots Γ ![] v)[i] by
      cases (slots Γ ![] v)[i] <;> rfl]
    rfl
  · simp [placeRoot]

end GraphChart.IsCarried

end FixedMaps

end GromovWitten
