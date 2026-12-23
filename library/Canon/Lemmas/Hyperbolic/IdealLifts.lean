/-
Idealizations of tetrahedra mapped off their vertices.
-/
import Canon.Hyperbolic.BlochInvariant
import Canon.Lemmas.Hyperbolic.IdealMoebius
import Canon.Lemmas.Hyperbolic.InfinityStabiliser
import Canon.Lemmas.Hyperbolic.StructureTransport
import Canon.Lemmas.Topology.SimplexVertices
import Canon.Lemmas.Triangulation.OrderedGluingCycle

/-!
# Lifts of glued tetrahedra with ideal vertices

Let tetrahedra without their vertices be mapped to hyperbolic 3-space, so that the maps lie over one
map of the glued space to a complete hyperbolic manifold and tend to points at infinity at the
vertices. Over a common triangle two of these maps differ by an element of the group, which then
carries the points at infinity of the one to those of the other. So the maps form an idealization;
the map of the glued space need not extend to the vertices.

## Main definitions and results

* `Hyperbolic.CompleteStructure.exists_glue_of_lifts`
* `Hyperbolic.IdealizationData.ofLifts`
-/

noncomputable section

open Filter Set Topology
open scoped MatrixGroups

namespace Hyperbolic

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {K : OrderedGluing}
  {f : K.Space → CuspCompactification S.Γ}

/-- Maps of a connected set to hyperbolic space that lie over one map to the manifold differ by an
element of the group. -/
theorem CompleteStructure.exists_smul_eqOn (S : CompleteStructure X) {Y : Type*}
    [TopologicalSpace Y] {U : Set Y} (hU : IsPreconnected U) {p q : Y → UpperHalfSpace}
    (hp : ContinuousOn p U) (hq : ContinuousOn q U) (h : ∀ x ∈ U, S.proj (p x) = S.proj (q x)) :
    ∃ γ : S.Γ, ∀ x ∈ U, γ • p x = q x := by
  have hS := S.proj_isQuotientCoveringMap
  obtain rfl | ⟨x₀, hx₀⟩ := U.eq_empty_or_nonempty
  · exact ⟨1, fun x hx => hx.elim⟩
  obtain ⟨γ, hγ⟩ := hS.apply_eq_iff_mem_orbit.1 (h x₀ hx₀).symm
  exact ⟨γ, hS.isCoveringMap.eqOn_of_comp_eqOn hU (γ.1.continuous.comp_continuousOn hp) hq
    (fun x hx => (hS.apply_eq_iff_mem_orbit.2 ⟨γ, rfl⟩).trans (h x hx)) hx₀ hγ⟩

/-- **The lifts of a glued triangle** differ by an element of the group, at its vertices too. -/
theorem CompleteStructure.exists_glue_of_lifts (hΓ : S.IsOriented)
    (L : Fin K.numTet → stdSimplex ℝ (Fin 4) → UpperHalfSpace)
    (hc : ∀ t, ContinuousOn (L t) {x | ∀ i, x ≠ stdSimplex.vertex i})
    (hL : ∀ t x, (∀ i, x ≠ stdSimplex.vertex i) →
      CuspCompactification.mk (CuspidalHalfSpace.ofPoint (L t x)) = f (K.toSpace t x))
    (v : Fin K.numTet → Fin 4 → OnePoint ℂ)
    (hv : ∀ t i, Tendsto (L t) (𝓝[≠] stdSimplex.vertex i) (idealNhds (v t i)))
    (a : Fin K.numTet × Fin 4) :
    ∃ g : SL(2, ℂ), moebius g ∈ S.Γ ∧
      (∀ x : stdSimplex ℝ (Fin 3), (∀ j, x ≠ stdSimplex.vertex j) →
        moebius g (L a.1 (stdSimplex.map a.2.succAbove x)) =
          L (K.partner a).1 (stdSimplex.map (K.partner a).2.succAbove x)) ∧
      ∀ j, moebiusAtInfinity g (v a.1 (a.2.succAbove j)) =
        v (K.partner a).1 ((K.partner a).2.succAbove j) := by
  set U : Set (stdSimplex ℝ (Fin 3)) := {x | ∀ i, x ≠ stdSimplex.vertex i} with hU
  have hm (i : Fin 4) : MapsTo (stdSimplex.map (S := ℝ) i.succAbove) U
      {x | ∀ i, x ≠ stdSimplex.vertex i} := fun x hx =>
    stdSimplex.map_ne_vertex Fin.succAbove_right_injective hx
  have hcont (a : Fin K.numTet × Fin 4) :
      ContinuousOn (fun x => L a.1 (stdSimplex.map a.2.succAbove x)) U :=
    (hc a.1).comp (stdSimplex.continuous_map _).continuousOn (hm a.2)
  have hproj (x) (hx : x ∈ U) : S.proj (L a.1 (stdSimplex.map a.2.succAbove x)) =
      S.proj (L (K.partner a).1 (stdSimplex.map (K.partner a).2.succAbove x)) := by
    obtain ⟨γ, hγ, e⟩ := (CuspCompactification.mk_ofPoint_eq_mk_ofPoint_iff _ _).1
      ((hL _ _ (hm _ hx)).trans ((congrArg f (K.toSpace_face_partner a x)).trans
        (hL _ _ (hm _ hx)).symm))
    exact (S.proj_apply_of_mem hγ _).symm.trans (congrArg S.proj e)
  obtain ⟨γ, heq⟩ := S.exists_smul_eqOn (stdSimplex.isPreconnected_ne_vertex 3) (hcont a)
    (hcont (K.partner a)) hproj
  have hg (q : UpperHalfSpace) : moebius ((lift hΓ).toFun γ) q = γ • q :=
    DFunLike.congr_fun (moebius_lift hΓ γ) q
  refine ⟨(lift hΓ).toFun γ, moebius_lift_mem hΓ γ, fun x hx => (hg _).trans (heq _ hx),
    fun j => ?_⟩
  have hne : ∀ᶠ x in 𝓝[≠] (stdSimplex.vertex j : stdSimplex ℝ (Fin 3)), x ∈ U :=
    stdSimplex.eventually_ne_vertex j
  have hlim (a : Fin K.numTet × Fin 4) :
      Tendsto (fun x => L a.1 (stdSimplex.map a.2.succAbove x)) (𝓝[≠] stdSimplex.vertex j)
        (idealNhds (v a.1 (a.2.succAbove j))) :=
    (hv a.1 _).comp (tendsto_nhdsWithin_iff.2
      ⟨((stdSimplex.continuous_map _).tendsto' _ _ (stdSimplex.map_vertex _ j)).mono_left
        nhdsWithin_le_nhds, hne.mono fun x hx => hm _ hx _⟩)
  refine eq_of_tendsto_idealNhds (l := 𝓝[≠] stdSimplex.vertex j) ?_ (hlim (K.partner a))
  refine ((tendsto_smul_idealNhds ((lift hΓ).toFun γ) _).comp (hlim a)).congr' ?_
  filter_upwards [hne] with x hx
  exact (hg _).trans (heq _ hx)

/-- **An idealization from lifts that tend to points at infinity.** The map of the glued space need
not extend to the vertices. -/
def IdealizationData.ofLifts (hΓ : S.IsOriented)
    (L : Fin K.numTet → stdSimplex ℝ (Fin 4) → UpperHalfSpace)
    (hc : ∀ t, ContinuousOn (L t) {x | ∀ i, x ≠ stdSimplex.vertex i})
    (hL : ∀ t x, (∀ i, x ≠ stdSimplex.vertex i) →
      CuspCompactification.mk (CuspidalHalfSpace.ofPoint (L t x)) = f (K.toSpace t x))
    (v : Fin K.numTet → Fin 4 → OnePoint ℂ) (hd : ∀ t, Function.Injective (v t))
    (hv : ∀ t i, Tendsto (L t) (𝓝[≠] stdSimplex.vertex i) (idealNhds (v t i))) :
    IdealizationData S.Γ K f where
  regime := ⟨hΓ, S.free, S.properlyDiscontinuous⟩
  lift := L
  continuousOn_lift := hc
  lift_spec := hL
  point := v
  distinct := hd
  tendsto_lift t i := .inl (hv t i)
  exists_glue := S.exists_glue_of_lifts hΓ L hc hL v hv

end Hyperbolic

end
