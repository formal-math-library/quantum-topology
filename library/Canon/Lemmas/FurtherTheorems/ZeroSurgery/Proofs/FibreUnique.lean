/-
The fibre of a fibred zero surgery.
-/
import Canon.Lemmas.Manifold3.DehnSurgeryManifold
import Canon.Lemmas.Manifold3.SurgeryHomology
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.FibreAlexander
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.SmoothFibration
import Canon.Lemmas.FurtherProofs.ContactClass.BindingSurgery.Proofs.FibreType
import Canon.Lemmas.Surface.ClosedSmoothStructure
import Canon.Lemmas.TopManifold.Corner
import Canon.Manifold3.FibredOverCircle

/-!
# The fibre of a fibred zero surgery

A compact connected surface that is the fibre of a bundle over the circle with a closed oriented
3-manifold as total space is a closed orientable surface.  For the zero surgery on a knot its genus
does not depend on the bundle: the commutator subgroup of the fundamental group of the surgery is
the fundamental group of the fibre.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_isOfType_fibre`
* `FurtherTheorems.ZeroSurgery.exists_isOfType_of_isFiberBundle`
* `FurtherTheorems.ZeroSurgery.nonempty_homeomorph_of_isFiberBundle`
-/

open Bundle Metric Set TopManifold Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.ZeroSurgery

/-- The fibre of a bundle over the circle has no boundary if the total space has none. -/
theorem isClosedManifold_fibre {M Φ : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [TopologicalSpace Φ] [CompactSpace Φ]
    (hΦ : IsTopologicalManifold 2 Φ) {p : C(M, Circle)} (hp : IsFiberBundle Φ p) :
    IsClosedManifold 2 Φ := by
  refine isClosedManifold_iff_isTopologicalManifold.2 ⟨hΦ, inferInstance,
    eq_empty_iff_forall_notMem.2 fun y hy => ?_⟩
  obtain ⟨e, he⟩ := hp 1
  have ht : ((1 : Circle), y) ∈ e.target := e.mem_target.2 he
  set x := e.toOpenPartialHomeomorph.symm (1, y)
  have hx : x ∈ e.toOpenPartialHomeomorph.source := e.toOpenPartialHomeomorph.map_target ht
  have hex : e.toOpenPartialHomeomorph x = (1, y) := e.toOpenPartialHomeomorph.right_inv ht
  have hM : boundary 3 M = ∅ := (IsClosedManifold.of_chartedSpace (n := 3)).boundary_eq_empty
  refine eq_empty_iff_forall_notMem.1 hM x ?_
  rw [← mem_boundary_iff_of_mem_openPartialHomeomorph_source e.toOpenPartialHomeomorph hx, hex]
  exact (mem_boundary_prod_iff' (k := 2) (m := 1) (exists_chart_circle 1)
    (hΦ.exists_halfSpace_chart y)).2 hy

/-- **The fibre of an oriented bundle.**  A compact connected surface that is the fibre of a bundle
over the circle with a closed oriented 3-manifold as total space is a closed orientable surface. -/
theorem exists_isOfType_fibre {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) {Φ : Type*} [TopologicalSpace Φ] [CompactSpace Φ]
    [ConnectedSpace Φ] (hΦ : IsTopologicalManifold 2 Φ) {p : C(M, Circle)}
    (hp : IsFiberBundle Φ p) : ∃ g, Surface.IsOfType Φ g 0 0 := by
  obtain ⟨e, he⟩ := hp 1
  let ε : Φ ≃ₜ ↥(p ⁻¹' {1}) := (e.preimageSingletonHomeomorph he).symm
  have hS : IsClosedManifold 2 ↥(p ⁻¹' {1}) := (isClosedManifold_fibre hΦ hp).of_homeomorph ε
  have := hS.compactSpace
  obtain ⟨_, _⟩ := Surface.exists_chartedSpace_isManifold_of_isClosedManifold hS
  obtain ⟨q, -, hq, hreg, hqΦ⟩ := exists_smooth_fibration_of_isManifold ε hp
  obtain ⟨ι⟩ := hqΦ 1
  have hset : q ⁻¹' {1} = {x | (q x : ℂ) = 1} := by
    ext x
    exact Subtype.ext_iff
  obtain ⟨g, hg⟩ := FurtherProofs.ContactClass.exists_isOfType_of_isConnected o hq
    (fun x => Circle.norm_coe _) hreg (hset ▸ isConnected_iff_connectedSpace.2
      (ι.surjective.connectedSpace ι.continuous))
  exact ⟨g, hg.of_homeomorph ((Homeomorph.setCongr hset.symm).trans ι.symm)⟩

open Knot

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Tube K}
  {W : Type*} [TopologicalSpace W]

/-- **The fibre of a fibred zero surgery** is a closed orientable surface. -/
theorem exists_isOfType_of_isFiberBundle
    (hW : Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) W) {Φ : Type*} [TopologicalSpace Φ]
    [CompactSpace Φ] [ConnectedSpace Φ] (hΦ : IsTopologicalManifold 2 Φ) {p : C(W, Circle)}
    (hp : IsFiberBundle Φ p) : ∃ g, Surface.IsOfType Φ g 0 0 := by
  obtain ⟨-, N, _, _, _, o, -, ⟨e⟩⟩ :=
    hW.exists_isOrientedDehnSurgery_knot (Manifold.sphereOrientation 3)
  have hN := hW.of_homeomorph e
  obtain ⟨_, _⟩ := hN.compactSpace_and_t2Space
  have := hN.pathConnectedSpace_of_sphere
  refine exists_isOfType_fibre o hΦ (p := p.comp (e.symm : C(N, W))) fun b => ?_
  obtain ⟨t, ht⟩ := hp b
  exact ⟨t.compHomeomorph e.symm, ht⟩

/-- **The fibre of a fibred zero surgery is unique.**  If the zero surgery on a knot has two bundles
over the circle whose fibres are compact connected surfaces, the fibres are homeomorphic. -/
theorem nonempty_homeomorph_of_isFiberBundle (hT : T.IsZeroFramed)
    (hW : Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) W) {Φ Ψ : Type*}
    [TopologicalSpace Φ] [CompactSpace Φ] [ConnectedSpace Φ] [TopologicalSpace Ψ] [CompactSpace Ψ]
    [ConnectedSpace Ψ] (hΦ : IsTopologicalManifold 2 Φ) (hΨ : IsTopologicalManifold 2 Ψ)
    {p q : C(W, Circle)} (hp : IsFiberBundle Φ p) (hq : IsFiberBundle Ψ q) :
    Nonempty (Φ ≃ₜ Ψ) := by
  obtain ⟨g, hg⟩ := exists_isOfType_of_isFiberBundle hW hΦ hp
  obtain ⟨g', hg'⟩ := exists_isOfType_of_isFiberBundle hW hΨ hq
  have := hW.pathConnectedSpace_of_sphere
  obtain ⟨x⟩ : Nonempty W := inferInstance
  obtain ⟨E⟩ := hW.nonempty_abelianization_mulEquiv_zmod
    (T.isZeroFramed_iff_forall_hasFraming_zero.1 hT 0) x
  let E' : Abelianization (FundamentalGroup W x) ≃* Multiplicative ℤ := E
  let φ : FundamentalGroup W x →* Multiplicative ℤ := E'.toMonoidHom.comp Abelianization.of
  have hφ : Function.Surjective φ := E'.surjective.comp (QuotientGroup.mk_surjective)
  have hker : φ.ker = commutator (FundamentalGroup W x) := by
    rw [← Abelianization.ker_of]
    ext a
    exact map_eq_one_iff E' E'.injective
  obtain ⟨a⟩ := nonempty_addEquiv_abelianization_ker hg hp hφ hker
  obtain ⟨b⟩ := nonempty_addEquiv_abelianization_ker hg' hq hφ hker
  have h := (a.symm.trans b).toIntLinearEquiv.finrank_eq
  rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at h
  obtain rfl : g = g' := by omega
  exact Surface.nonempty_homeomorph_of_isOfType hg hg'

end FurtherTheorems.ZeroSurgery
