/-
The infinitesimal automorphisms of a joined curve that a torus moves.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.DomainBundles
import Canon.Lemmas.GromovWitten.CurveGraph.TorusField

/-!
# The moving infinitesimal automorphisms of a joined curve

A curve is put together along a graph from stable curves at the vertices and spheres at the edges.
A torus turns the spheres, and so it acts on the infinitesimal automorphisms of the marked curve.
Those that it moves are given by their values at the free ends of the edges.  So they are the fibres
of `autBundle`.

## Main definition

* `GromovWitten.CurveGraph.automorphisms`: the infinitesimal automorphisms of the joined curves.

## Main results

* `GromovWitten.CurveGraph.IsJoined.cover_notMem_specialSet_iff`: the free ends.
* `GromovWitten.CurveGraph.hasBundle_automorphisms`
-/

open Canon.Models.RiemannSphereOnePoint Filter GromovWitten.FixedMaps RiemannSurface
  StableMappingClass.Moduli Topology
open StableMappingClass.Recon (curveDeriv)
open scoped OnePoint

noncomputable section

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

namespace GromovWitten.CurveGraph

variable {V E : Type} [DecidableEq V] {n : ℕ} {Γ : CurveGraph V E n}

/-- **The free ends of edges**: an end of an edge is a node or a marked point, or it is alone at its
vertex, which is a point. -/
theorem IsJoined.cover_notMem_specialSet_iff
    {C : ∀ v, StableNodalCurve (Γ.genus v) (Γ.numPoints v)} {D : NodalCurve n}
    {i : ∀ v, (C v).carrier → D.carrier} {j : E → OnePoint ℂ → D.carrier}
    (hD : Γ.IsJoined C D i j) (hΓ : Γ.IsConnected) {s : E × Bool} :
    j s.1 (endPoint s.2) ∉ D.specialSet ↔ Γ.IsPoint (Γ.slotVertex (.inl s)) ∧
      (Γ.slots (Γ.slotVertex (.inl s))).length = 1 := by
  have hb : j s.1 (endPoint s.2) ∈ D.branchSet ↔ ¬ Γ.IsPoint (Γ.slotVertex (.inl s)) ∨
      ∃ t, s ≠ t ∧ Γ.slotVertex (.inl s) = Γ.slotVertex (.inl t) := by
    rw [NodalCurve.mem_branchSet_iff_exists_pair, ← mem_branches_iff]
    exact hD.mem_branches_cover
  have hs : Sum.inl s ∈ Γ.slots (Γ.slotVertex (.inl s)) := mem_slots.2 rfl
  constructor
  · intro h
    obtain ⟨hp, hne⟩ := not_or.1 (hb.not.1 fun h' => h (.inl h'))
    rw [not_not] at hp
    refine ⟨hp, ((List.perm_ext_iff_of_nodup nodup_slots (List.nodup_singleton (.inl s))).2
      fun x => ⟨fun hx => List.mem_singleton.2 ?_, fun hx => ?_⟩).length_eq⟩
    · rcases x with t | y
      · by_contra hst
        exact hne ⟨t, fun h' => hst (h' ▸ rfl), (mem_slots.1 hx).symm⟩
      · exact absurd (.inr ⟨y, hD.mark_cover y s (mem_slots.1 hx) hp⟩) h
    · rwa [List.mem_singleton.1 hx]
  · rintro ⟨hp, hl⟩
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 hl
    have hx' {y : E × Bool ⊕ Fin n} (hy : Γ.slotVertex y = Γ.slotVertex (.inl s)) : y = .inl s := by
      rw [← mem_slots, hx, List.mem_singleton] at hy
      rw [hx, List.mem_singleton] at hs
      rw [hy, hs]
    rintro (h | ⟨y, hy⟩)
    · obtain ⟨t, ht, hst⟩ := (hb.1 h).resolve_left (not_not.2 hp)
      exact ht (Sum.inl_injective (hx' hst.symm)).symm
    · by_cases hv : Γ.IsPoint (Γ.slotVertex (.inr y))
      · obtain ⟨t, ht⟩ := hΓ.exists_ends_eq s.1 (Γ.slotVertex (.inr y))
        obtain rfl := hD.end_injective (hy.symm.trans
          (hD.mark_cover y t ht.symm (by rwa [slotVertex_inl, ht])))
        exact Sum.inr_ne_inl (hx' ht.symm)
      · obtain ⟨k, hk, hky⟩ := exists_getElem?_slots (Γ := Γ) (.inr y)
        rw [← numPoints_of_not_isPoint hv] at hk
        exact hD.curve_ne_cover hv _ _ _ ((hD.mark_curve _ ⟨k, hk⟩ y hv hky).symm.trans hy)

variable (hΓ : Γ.IsConnected)

/-- The **infinitesimal automorphisms of the marked joined curves**: the vector fields that vanish
at the nodes and the marked points.  The torus turns the sphere of the edge `k` with the weight
`c k` at its first end.  The fields are zero on the curves at the vertices, so they converge when
their values on the spheres do so, in the coordinates of these. -/
def automorphisms [Finite E] (c : E → ℂ) : Γ.joinedCurves.Representation where
  space A := vectorFieldsVanishing A.domain.specialSet
  action A := fieldAction ⟨A.torusField c, (A.isRotation hΓ c).mem⟩
  map I := I.symm.pullFields
  map_action I v := (I.symm.fieldAction_pullFields hΓ c v).symm
  TendsTo {A D} _ v v₀ := ∀ k z, Tendsto
    (fun l => (curveDeriv ((D l).cover k) z 1)⁻¹ * fieldValue ((D l).cover k z) (v l).1) atTop
    (𝓝 ((curveDeriv (A.cover k) z 1)⁻¹ * fieldValue (A.cover k z) v₀.1))

/-- **The infinitesimal automorphisms of the joined curves that the torus moves** are the fibres of
`autBundle`: they are given by their values at the free ends of the edges. -/
theorem hasBundle_automorphisms [Fintype E] {c : E → ℂ} (hc : ∀ k, c k ≠ 0) :
    (automorphisms hΓ c).moving.HasBundle (Γ.autBundle c) := by
  have h0 (A : JoinedCurve Γ) (s) := A.isJoined.cover_notMem_specialSet_iff hΓ (s := s)
  refine (CurveObjects.Representation.HasBundle.pi fun s : Γ.FreeEnd =>
    .line Γ.joinedCurves (Γ.slotVertex (.inl s.1)) (endWeight c s.1)).congr
    (fun A => (A.isRotation hΓ c).movingEquiv hc ≪≫ₗ
      .funCongrLeft ℂ ℂ (.subtypeEquivRight fun s => (h0 A s).symm))
    (fun A v => funext fun s => (A.isRotation hΓ c).endValue_fieldAction s.1 v.1)
    (fun {A A'} I v => funext fun s => (A.isRotation hΓ c).endValue_map (A'.isRotation hΓ c)
      I.domain.mdifferentiable_toFun I.domain_cover (I.fieldValue_pullFields_symm v.1) s.1)
    fun {A D h} H x x₀ => ?_
  have h1 (A : JoinedCurve Γ) (v : (automorphisms hΓ c).moving.space A) :=
    (A.isRotation hΓ c).inv_curveDeriv_mul v.1.2.1
  constructor
  · intro hx s
    exact ((hx s.1.1 (endPoint s.1.2)).congr fun l => h1 (D l) (x l) _ _).trans_eq
      (congrArg 𝓝 (h1 A x₀ _ _))
  · intro hx k z
    have h2 (s : E × Bool) : Tendsto (fun l => ((D l).isRotation hΓ c).endValue s (x l).1) atTop
        (𝓝 ((A.isRotation hΓ c).endValue s x₀.1)) := by
      by_cases hs : Γ.IsPoint (Γ.slotVertex (.inl s)) ∧
        (Γ.slots (Γ.slotVertex (.inl s))).length = 1
      · exact hx ⟨s, hs⟩
      · have h2 (A : JoinedCurve Γ) (v) : (A.isRotation hΓ c).endValue s v = 0 :=
          (A.isRotation hΓ c).endValue_eq_zero (not_not.1 ((h0 A s).not.2 hs)) v
        exact (h2 A x₀.1).symm ▸ tendsto_const_nhds.congr fun l => (h2 (D l) (x l).1).symm
    rw [h1 A x₀, (A.isRotation hΓ c).tensorMap_of_mem_range x₀.2]
    refine Tendsto.congr (fun l => ((h1 (D l) (x l) k z).trans (congrArg (fieldValue z)
      (((D l).isRotation hΓ c).tensorMap_of_mem_range (x l).2 k))).symm) ?_
    change Tendsto (fun k => sphereField _ _ _ _ _) atTop (𝓝 (sphereField _ _ _ _ _))
    simp only [sphereField]
    split_ifs
    · exact ((h2 (k, false)).add_const _).add ((h2 (k, true)).neg.mul_const _)
    · exact (((h2 (k, true)).neg.add_const _).add ((h2 (k, false)).mul_const _)).neg

end GromovWitten.CurveGraph
