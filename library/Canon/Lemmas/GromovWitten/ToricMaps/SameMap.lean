/-
A map to a toric threefold that is put together along two graphs.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.Automorphisms
import Canon.Lemmas.GromovWitten.ToricMaps.Existence
import Canon.Lemmas.GromovWitten.ToricMaps.Renumber

/-!
# A map put together in two ways

A map from a curve with nodes to a toric threefold is constant on the curves at the vertices of a
graph, and a cover of an invariant line on the spheres.  The map determines the graph, up to a
renumbering, and the curves at the vertices, up to isomorphism.

## Main results

* `GromovWitten.ToricTriangulation.MapGraph.IsRenumbering.coverMap_turnRound`: what a renumbering
  does to the covers.
* `GromovWitten.ToricTriangulation.MapGraph.IsAssembly.exists_isRenumbering`: a map determines its
  graph and its curves.
* `GromovWitten.ToricTriangulation.MapGraph.IsRenumbering.isAssembly`: a map is put together along a
  renumbered graph, too.
-/

open Function Set Topology Canon.Models.RiemannSphereOnePoint
open StableMappingClass.Moduli
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.ToricTriangulation.MapGraph

open CurveGraph (Renumbering turnRound turnRound_true map_pow_turnRound)
open FixedMaps (endPoint map_pow_eq_endPoint_iff ncard_pow_eq)

variable {X : ToricTriangulation} {V E V' E' : Type} {n : ℕ} {Γ : X.MapGraph V E n}
  {Γ' : X.MapGraph V' E' n} {ρ : Renumbering V E V' E'}

/-- A renumbering carries over the sides, some of which are turned round. -/
theorem IsRenumbering.side_edge (hρ : IsRenumbering ρ Γ Γ') (k : E) :
    Γ'.side (ρ.edge k) = if ρ.turned k then (Γ.side k).swap else Γ.side k := by
  have h (s) : (Γ'.place (Γ'.ends (ρ.edge k) (s ^^ ρ.turned k)),
      Γ'.axis (ρ.edge k) (s ^^ ρ.turned k)) = (Γ.place (Γ.ends k s), Γ.axis k s) :=
    Prod.ext ((congrArg Γ'.place (hρ.slotVertex (.inl (k, s)))).trans (hρ.place _)) (hρ.axis k s)
  have h₀ := h false
  have h₁ := h true
  cases hk : ρ.turned k
  · rw [hk] at h₀ h₁
    exact Subtype.ext (Prod.ext h₀ h₁)
  · rw [hk] at h₀ h₁
    exact Subtype.ext (Prod.ext h₁ h₀)

/-- **A renumbering carries over the covers**, some of which are turned round. -/
theorem IsRenumbering.coverMap_turnRound (hρ : IsRenumbering ρ Γ Γ') (k : E) (z : OnePoint ℂ) :
    Γ'.coverMap (ρ.edge k) (turnRound (ρ.turned k) z) = Γ.coverMap k z := by
  rw [coverMap, coverMap, hρ.side_edge, hρ.degree, map_pow_turnRound _ (Γ.degree_pos k).ne']
  cases ρ.turned k
  · rfl
  · rw [turnRound_true, if_pos rfl, InteriorSide.line_swap]

/-- Only the ends of a cover lie over fixed points. -/
theorem coverMap_mem_range_fixedPoint {k : E} {z : OnePoint ℂ} :
    Γ.coverMap k z ∈ range X.fixedPoint ↔ ∃ s, z = endPoint s := by
  rw [coverMap, InteriorSide.line_mem_range_fixedPoint_iff]
  change _ = endPoint false ∨ _ = endPoint true ↔ _
  rw [map_pow_eq_endPoint_iff (Γ.degree_pos k), map_pow_eq_endPoint_iff (Γ.degree_pos k),
    Bool.exists_bool]

/-- The degree of a cover is the number of points over a point that the torus does not fix. -/
theorem ncard_coverMap_eq {k : E} {z : OnePoint ℂ}
    (hz : Γ.coverMap k z ∉ range X.fixedPoint) :
    {w | Γ.coverMap k w = Γ.coverMap k z}.ncard = Γ.degree k := by
  rw [coverMap_mem_range_fixedPoint, Bool.exists_bool, not_or] at hz
  obtain ⟨u, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hz.2
  have hu : u ≠ 0 := fun h => hz.1 (congrArg _ h)
  rw [← ncard_pow_eq (Γ.degree_pos k) (pow_ne_zero (Γ.degree k) hu),
    ← ncard_image_of_injective {v : ℂ | v ^ Γ.degree k = u ^ Γ.degree k} OnePoint.coe_injective]
  refine congrArg ncard (Set.ext fun w => ?_)
  have h : Γ.coverMap k w = Γ.coverMap k u ↔ w.map (· ^ Γ.degree k) = ↑(u ^ Γ.degree k) :=
    (Γ.side k).injective_line.eq_iff
  rw [mem_ofPred_eq, h]
  induction w using OnePoint.rec with
  | infty => simp
  | coe w => simp [OnePoint.coe_injective.eq_iff]

variable [DecidableEq V] [DecidableEq V']
  {C : ∀ v, StableNodalCurve (Γ.genus v) (Γ.numPoints v)}
  {C' : ∀ v, StableNodalCurve (Γ'.genus v) (Γ'.numPoints v)} {D : NodalCurve n}
  {F : D.carrier → X.ComplexPoints}
  {i : ∀ v, (C v).carrier → D.carrier} {j : E → OnePoint ℂ → D.carrier}
  {i' : ∀ v, (C' v).carrier → D.carrier} {j' : E' → OnePoint ℂ → D.carrier}

namespace IsAssembly

theorem apply_endPoint (hA : Γ.IsAssembly C D F i j) (s : E × Bool) :
    F (j s.1 (endPoint s.2)) = X.fixedPoint (Γ.place (Γ.slotVertex (.inl s))) :=
  (hA.apply_cover _ _).trans (coverMap_endPoint _ _)

/-- The ends of the spheres are the points over fixed points on whose components the map is not
constant. -/
theorem range_endPoint (hA : Γ.IsAssembly C D F i j) :
    (range fun s : E × Bool => j s.1 (endPoint s.2)) =
      {x | F x ∈ range X.fixedPoint ∧ ∃ y ∈ connectedComponent x, F y ≠ F x} := by
  ext x
  constructor
  · rintro ⟨⟨k, s⟩, rfl⟩
    refine ⟨⟨_, (hA.apply_endPoint (k, s)).symm⟩, j k (endPoint !s), ?_, ?_⟩
    · rw [hA.connectedComponent_cover]
      exact mem_range_self _
    · cases s
      exacts [(hA.apply_endPoint_ne k).symm, hA.apply_endPoint_ne k]
  · rintro ⟨hx, y, hy, hxy⟩
    obtain ⟨v, hv, x, rfl⟩ | ⟨k, z, rfl⟩ := hA.exists_apply_eq x
    · obtain ⟨y, rfl⟩ := hA.connectedComponent_curve_subset hv x hy
      rw [hA.apply_curve v hv, hA.apply_curve v hv] at hxy
      exact absurd rfl hxy
    · rw [hA.apply_cover, coverMap_mem_range_fixedPoint] at hx
      obtain ⟨s, rfl⟩ := hx
      exact ⟨(k, s), rfl⟩

/-- The degree of a sphere is the number of its points over a point that the torus does not fix. -/
theorem ncard_component_eq (hA : Γ.IsAssembly C D F i j) {k : E} {x : D.carrier}
    (hx : x ∈ range (j k)) (hF : F x ∉ range X.fixedPoint) :
    {y ∈ connectedComponent x | F y = F x}.ncard = Γ.degree k := by
  obtain ⟨z, rfl⟩ := hx
  rw [hA.apply_cover] at hF
  rw [← ncard_coverMap_eq hF, ← ncard_image_of_injective _ (hA.cover k).2.injective,
    hA.connectedComponent_cover]
  refine congrArg ncard (Set.ext fun y => ?_)
  constructor
  · rintro ⟨⟨w, rfl⟩, hw⟩
    rw [hA.apply_cover, hA.apply_cover] at hw
    exact ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨mem_range_self w, ?_⟩
    rw [hA.apply_cover, hA.apply_cover]
    exact hw

/-- **A map determines its graph and its curves**: if a map is put together in two ways, then the
graphs differ by a renumbering, and the curves at the vertices are isomorphic. -/
theorem exists_isRenumbering (hA : Γ.IsAssembly C D F i j) (hA' : Γ'.IsAssembly C' D F i' j')
    (hp : ∀ v, Γ.IsPoint v → ∃ s, Γ.slotVertex (.inl s) = v)
    (hp' : ∀ v, Γ'.IsPoint v → ∃ s, Γ'.slotVertex (.inl s) = v) :
    ∃ (ρ : Renumbering V E V' E') (hρ : IsRenumbering ρ Γ Γ'),
      (∀ s, j' (ρ.newEnd s).1 (endPoint (ρ.newEnd s).2) = j s.1 (endPoint s.2)) ∧
      ∀ v, ¬ Γ.IsPoint v → ∃ φ : RiemannSurface.Biholomorph (C v).carrier (C' (ρ.vertex v)).carrier,
        (∀ x, i' _ (φ.toEquiv x) = i v x) ∧
        Sym2.map φ.toEquiv '' (C v).nodePairs = (C' (ρ.vertex v)).nodePairs ∧
        ∀ x, (C' (ρ.vertex v)).mark (hρ.label v x) = φ.toEquiv ((C v).mark x) := by
  obtain ⟨ρ, hρ, hj, hi⟩ := hA.toIsJoined.exists_isRenumbering hA'.toIsJoined hp hp'
    (hA.range_endPoint.trans hA'.range_endPoint.symm)
  have hplace (v) : Γ'.place (ρ.vertex v) = Γ.place v := by
    refine injective_fixedPoint ?_
    by_cases hv : Γ.IsPoint v
    · obtain ⟨s, rfl⟩ := hp v hv
      rw [← hA.apply_endPoint, ← hj, hA'.apply_endPoint, ← hρ.slotVertex]
      rfl
    · obtain ⟨u⟩ := nonempty_carrier (C v)
      obtain ⟨φ, hφ, -⟩ := hi v hv
      rw [← hA.apply_curve v hv u, ← hφ, hA'.apply_curve]
      exact mt hρ.isPoint_iff.1 hv
  have hends (k s) : Γ'.place (Γ'.ends (ρ.edge k) (s ^^ ρ.turned k)) = Γ.place (Γ.ends k s) :=
    (congrArg Γ'.place (hρ.slotVertex (.inl (k, s)))).trans (hplace _)
  have hk (k) : (∀ s, Γ'.axis (ρ.edge k) (s ^^ ρ.turned k) = Γ.axis k s) ∧
      Γ'.degree (ρ.edge k) = Γ.degree k := by
    have h1 : Γ.coverMap k ((1 : ℂ) : OnePoint ℂ) ∉ range X.fixedPoint := by
      rw [coverMap_mem_range_fixedPoint, Bool.exists_bool]
      simp [endPoint]
    have h2 : j k ((1 : ℂ) : OnePoint ℂ) ∈ range (j' (ρ.edge k)) := by
      have h := hj (k, false)
      rw [← hA'.connectedComponent_cover (ρ.edge k) (endPoint (ρ.newEnd (k, false)).2)]
      change _ ∈ connectedComponent (j' (ρ.newEnd (k, false)).1 _)
      rw [h, hA.connectedComponent_cover]
      exact mem_range_self _
    rw [← hA.apply_cover] at h1
    refine ⟨?_, by rw [← hA'.ncard_component_eq h2 h1, hA.ncard_component_eq (mem_range_self _) h1]⟩
    obtain ⟨w, hw⟩ := h2
    have h3 : Γ'.coverMap (ρ.edge k) w = Γ.coverMap k ((1 : ℂ) : OnePoint ℂ) := by
      rw [← hA'.apply_cover, hw, hA.apply_cover]
    have h := hends k
    rw [hA.apply_cover] at h1
    cases ht : ρ.turned k
    · rw [ht] at h
      have h4 : Γ.side k = Γ'.side (ρ.edge k) :=
        InteriorSide.eq_of_line_eq (h false).symm (h true).symm h3.symm h1
      rintro (_ | _)
      exacts [congrArg (fun e => e.1.1.2) h4.symm, congrArg (fun e => e.1.2.2) h4.symm]
    · rw [ht] at h
      have h4 : (Γ.side k).swap = Γ'.side (ρ.edge k) :=
        InteriorSide.eq_of_line_eq (h true).symm (h false).symm
          (((Γ.side k).line_swap _).trans h3.symm) (by rwa [InteriorSide.line_swap])
      rintro (_ | _)
      exacts [congrArg (fun e => e.1.2.2) h4.symm, congrArg (fun e => e.1.1.2) h4.symm]
  exact ⟨ρ, ⟨hρ, hplace, fun k => (hk k).1, fun k => (hk k).2⟩, hj, hi⟩

/-- An isomorphism carries the parts of a map to parts. -/
theorem map (hA : Γ.IsAssembly C D F i j) {D' : NodalCurve n} {F' : D'.carrier → X.ComplexPoints}
    {H : RiemannSurface.Biholomorph D.carrier D'.carrier}
    (hn : Sym2.map H.toEquiv '' D.nodePairs = D'.nodePairs)
    (hm : ∀ y, H.toEquiv (D.mark y) = D'.mark y) (hF : ∀ x, F' (H.toEquiv x) = F x) :
    Γ.IsAssembly C D' F' (fun v => H.toEquiv ∘ i v) fun k => H.toEquiv ∘ j k where
  toIsJoined := hA.toIsJoined.map hn hm
  apply_curve v hv x := (hF _).trans (hA.apply_curve v hv x)
  apply_cover k z := (hF _).trans (hA.apply_cover k z)

end IsAssembly

/-- **A map that is put together along a graph** is put together along the graph with other vertices
and edges, too. -/
theorem IsRenumbering.isAssembly (hρ : IsRenumbering ρ Γ Γ') (hA : Γ'.IsAssembly C' D F i' j')
    {φ : ∀ v, (C v).carrier → (C' (ρ.vertex v)).carrier}
    (hφ : ∀ v, ¬ Γ.IsPoint v →
      ∃ e : RiemannSurface.Biholomorph (C v).carrier (C' (ρ.vertex v)).carrier,
        Sym2.map e.toEquiv '' (C v).nodePairs = (C' (ρ.vertex v)).nodePairs ∧
        (∀ x, (C' (ρ.vertex v)).mark (hρ.label v x) = e.toEquiv ((C v).mark x)) ∧
        ⇑e.toEquiv = φ v) :
    Γ.IsAssembly C D F (fun v => i' (ρ.vertex v) ∘ φ v)
      fun k => j' (ρ.edge k) ∘ turnRound (ρ.turned k) where
  toIsJoined := hρ.toIsRenumbering.isJoined hA.toIsJoined hφ
  apply_curve v hv _ := (hA.apply_curve _ (mt hρ.isPoint_iff.1 hv) _).trans
    (congrArg X.fixedPoint (hρ.place v))
  apply_cover k z := (hA.apply_cover _ _).trans (hρ.coverMap_turnRound k z)

end GromovWitten.ToricTriangulation.MapGraph
