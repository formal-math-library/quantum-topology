/-
The fibres of the bundles of the virtual normal bundle of the fixed stable maps.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.AutFibre
import Canon.Lemmas.GromovWitten.FixedMaps.ObstructionLimit
import Canon.Lemmas.GromovWitten.FixedMaps.SectionFibre
import Canon.Lemmas.GromovWitten.FixedMaps.SectionLimit
import Canon.Lemmas.GromovWitten.FixedMaps.TorusRepresentations
import Canon.Lemmas.GromovWitten.VirtualClass.PolarVectorLimit

/-!
# The fibres of the virtual normal bundle

The fixed stable maps with a numbered graph are given by the curves at its vertices.  The torus acts
on the cohomology of the pulled back tangent bundle of the target, and on the deformations and
automorphisms of the domain.  Here we show that these are the fibres of torus bundles over the
product of the moduli spaces of the curves.

## Main results

* `GromovWitten.FixedMaps.hasFibres_sectionBundle`
* `GromovWitten.FixedMaps.hasFibres_tangentObstruction`
* `GromovWitten.FixedMaps.hasFibres_autBundle`
-/

open Filter Topology RiemannSurface GromovWitten.TorusKnotBrane Canon.Models.RiemannSphereOnePoint
open StableMappingClass.Recon (curveDeriv)

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

variable {g d h n a b e : ℕ} (Γ : FixedGraph g d h a b e) (m : Fin n → Fin a ⊕ Fin b) {t : ℂ}

/-- **The spaces `H⁰(C, f^*O(l))`** are the fibres of `sectionBundle`. -/
theorem hasFibres_sectionBundle {l : ℤ} (hl : e = 0 ∨ 0 < l) (t w : ℂ) :
    (sectionBundle Γ m t w l).HasFibres (.sections Γ m t w l) := by
  refine ⟨fun A => A.isAssembly.sectionEquiv hl t w,
    fun A => A.isAssembly.sectionEquiv_sectionAction hl (A.isTorusField t) w, fun {A A'} I σ => ?_,
    fun {A D h} H x x₀ => (tendsto_section_iff hl h x x₀).trans ?_⟩
  · refine (A.isAssembly.map_sectionEquiv A'.isAssembly hl t w I.isIso
      (fun v hv x => ⟨_, (I.domain_curve v hv x).symm⟩) I.domain_cover I.isNodalIso
      (I.symm.isIso.pullSections l σ)).symm.trans (congrArg _ (congrArg _ (Subtype.ext ?_)))
    exact funext₂ fun b y => congrArg (σ.1 b) (I.domain.toEquiv.symm_apply_apply y)
  · refine ⟨fun hx => ?_, fun hx => .prodMk_nhds
      (tendsto_pi_nhds.2 fun v => tendsto_pi_nhds.1 ((CurveBundle.tendsToVector_trivial_iff (H _)).1
        (hx ⟨false, v, ()⟩)) ())
      (tendsto_pi_nhds.2 fun k => tendsto_pi_nhds.2 fun r => tendsto_pi_nhds.1
        ((CurveBundle.tendsToVector_trivial_iff (H _)).1 (hx ⟨true, k, r, ()⟩)) ())⟩
    rintro ⟨_ | _, i⟩
    · exact (CurveBundle.tendsToVector_trivial_iff (H _)).2 (tendsto_pi_nhds.2 fun _ =>
        tendsto_pi_nhds.1 hx.fst_nhds i.1)
    · exact (CurveBundle.tendsToVector_trivial_iff (H _)).2 (tendsto_pi_nhds.2 fun _ =>
        tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hx.snd_nhds i.1) i.2.1)

/-- **The spaces `H¹(C, f^*O(2))`** are the fibres of `tangentObstruction`. -/
theorem hasFibres_tangentObstruction (t : ℂ) :
    (tangentObstruction Γ m t).HasFibres (.obstructions Γ m t t 2) :=
  ⟨fun A => A.isAssembly.tangentEquiv t, fun A =>
    A.isAssembly.tangentEquiv_obstructionAction (A.isTorusField t) (A.isRotation t).eq_zero,
    fun {A A'} I φ => (A.isAssembly.map_tangentEquiv A'.isAssembly t I.isIso I.isNodalIso
      I.domain_curve φ).symm, fun H _ _ => tendsToObstruction_two_iff t H⟩

/-- **The infinitesimal automorphisms of the domains that the torus moves** are the fibres of
`autBundle`. -/
theorem hasFibres_autBundle (ht : t ≠ 0) :
    (autBundle Γ m t).HasFibres (NaturalRepresentation.automorphisms Γ m t).moving := by
  refine ⟨fun A => A.isAssembly.autEquiv ht (A.isRotation t), fun A =>
    A.isAssembly.autEquiv_fieldAction ht (A.isRotation t), fun {A A'} I v =>
    A.isAssembly.autEquiv_map A'.isAssembly ht (A.isRotation t) (A'.isRotation t) I.domain_cover
      I.isNodalIso (I.fieldValue_pullFields_symm v.1), fun {A D h} H x x₀ => ?_⟩
  have h1 (A : AssembledMap Γ m) (v : (NaturalRepresentation.automorphisms Γ m t).moving.space A)
      (i z) : (curveDeriv (A.cover i) z 1)⁻¹ * fieldValue (A.cover i z) v.1.1 = fieldValue z
        (sphereField ((A.isRotation t).endValue (i, false) v.1) 0
          (-(A.isRotation t).endValue (i, true) v.1)) := by
    rw [(A.isRotation t).inv_curveDeriv_mul v.1.2.1, (A.isRotation t).tensorMap_of_mem_range v.2]
  have h2 : (NaturalRepresentation.automorphisms Γ m t).moving.TendsTo h x x₀ ↔ ∀ s,
      Tendsto (fun k => ((D k).isRotation t).endValue s (x k).1) atTop
        (𝓝 ((A.isRotation t).endValue s x₀.1)) := by
    constructor
    · intro hx s
      have h3 (A : AssembledMap Γ m)
          (v : (NaturalRepresentation.automorphisms Γ m t).moving.space A) :=
        (A.isRotation t).inv_curveDeriv_mul v.1.2.1 s.1 (endPoint s.2)
      exact h3 A x₀ ▸ (hx s.1 (endPoint s.2)).congr fun k => h3 (D k) (x k)
    · intro hx i z
      refine Tendsto.congr (fun k => (h1 (D k) (x k) i z).symm) ((h1 A x₀ i z).symm ▸ ?_)
      change Tendsto (fun k => sphereField _ _ _ _ _) atTop (𝓝 (sphereField _ _ _ _ _))
      simp only [sphereField]
      split_ifs
      · exact ((hx (i, false)).add_const _).add ((hx (i, true)).neg.mul_const _)
      · exact (((hx (i, true)).neg.add_const _).add ((hx (i, false)).mul_const _)).neg
  rw [h2]
  refine ⟨fun hx s => (CurveBundle.tendsToVector_trivial_iff (H _)).2
    (tendsto_pi_nhds.2 fun _ => hx s.1.1), fun hx s => ?_⟩
  by_cases hs : IsPoint Γ m (slotVertex Γ m (.inl s)) ∧
    (slots Γ m (slotVertex Γ m (.inl s))).length = 1
  · exact tendsto_pi_nhds.1 ((CurveBundle.tendsToVector_trivial_iff (H _)).1 (hx ⟨⟨s, hs⟩, ()⟩)) ()
  · have h3 (A : AssembledMap Γ m) (v) : (A.isRotation t).endValue s v = 0 :=
      (A.isRotation t).endValue_eq_zero
        (not_not.1 (A.isAssembly.cover_notMem_specialSet_iff.not.2 hs)) v
    exact (h3 A x₀.1).symm ▸ tendsto_const_nhds.congr fun k => (h3 (D k) (x k).1).symm

end GromovWitten.FixedMaps
