/-
The Euler class of the virtual normal bundle of the fixed maps with one graph, by its fibres.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.AutFibre
import Canon.Lemmas.GromovWitten.CurveGraph.DefRepresentation
import Canon.Lemmas.GromovWitten.ToricMaps.EndResidues
import Canon.Lemmas.GromovWitten.ToricMaps.FormWeights
import Canon.Lemmas.GromovWitten.ToricMaps.NormalClass
import Canon.Lemmas.GromovWitten.ToricMaps.ObstructionBundle
import Canon.Lemmas.GromovWitten.ToricMaps.ResiduePairing
import Canon.Lemmas.GromovWitten.ToricMaps.SectionBundle
import Canon.Lemmas.GromovWitten.ToricMaps.VirtualTangent

/-!
# The fibres of the virtual normal bundle

Let a torus fix a stable map `f : C → X` to a toric threefold.  The spaces `H⁰(C, f^*TX) + Def C`
and `H¹(C, f^*TX) + Aut C` form bundles over the space of all maps with the graph of `f`.  We show
that the quotient of the Euler classes of the parts that the torus moves is the one that the
normalisation sequence gives.

## Main results

* `GromovWitten.ToricTriangulation.MapGraph.eulerClass_moving_edgeObstructions_mul`: the exact
  sequence of the values and the residues at the ends of the edges.
* `GromovWitten.ToricTriangulation.MapGraph.exists_normalClass`: the virtual normal bundle.
-/

open Canon.Models.RiemannSphereOnePoint Finset Module FurtherNotions FurtherNotions.EdgeWeights
  RiemannSurface StableMappingClass.Moduli

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

open FixedMaps CurveGraph

/-- The Euler class of trivial lines with the weights of an endomorphism is the product of those
that are not zero. -/
theorem FixedMaps.TorusBundle.prod_eulerClass_moving_line {V ι K : Type} {g n : V → ℕ}
    (hg : ∀ v, 2 < 2 * g v + n v) [Fintype ι] [AddCommGroup K] [Module ℂ K] (b : Basis ι ℂ K)
    {f : End ℂ K} {w : ι → ℂ} (h : ∀ i, f (b i) = w i • b i) (v : ι → V) :
    ∏ i, (line (v i) (w i) : TorusBundle g n).moving.eulerClass hg =
      algebraMap ℂ _ (movingDet f) := by
  classical
  rw [movingDet_eq_prod b f w h, prod_filter, map_prod]
  exact prod_congr rfl fun i _ => by rw [eulerClass_moving_line, ite_not]

namespace ToricTriangulation.MapGraph

variable {X : ToricTriangulation} {V E : Type} {n : ℕ} [DecidableEq V] [Fintype V] [Fintype E]

section

variable (Γ : X.MapGraph V E n) (u : Fin 3 → ℂ)

/-- The vectors at the vertices and the sections on the edges. -/
theorem eulerClass_moving_sections :
    (Γ.vertexSections (Γ.weight u)).moving.eulerClass Γ.two_lt_numPoints *
        (Γ.edgeSections (Γ.weight u) (Γ.speed u) Γ.lineDegree).moving.eulerClass
          Γ.two_lt_numPoints =
      algebraMap ℂ _ (movingDet (Γ.partAction u)) := by
  obtain ⟨b, hb⟩ := Γ.exists_partBasis u
  rw [← TorusBundle.prod_eulerClass_moving_line Γ.two_lt_numPoints b hb
    (Sum.elim (·.1) fun p => Γ.ends p.1 false), Fintype.prod_sum_type]
  simp only [vertexSections, edgeSections, TorusBundle.eulerClass_moving_pi, Fintype.prod_sigma]
  rfl

omit [Fintype V] in
/-- The values at the ends of the edges. -/
theorem eulerClass_moving_endValues :
    (Γ.endValues (Γ.weight u)).moving.eulerClass Γ.two_lt_numPoints =
      algebraMap ℂ _ (movingDet (Γ.endAction u)) := by
  obtain ⟨b, hb⟩ := Γ.exists_endBasis u
  rw [← TorusBundle.prod_eulerClass_moving_line Γ.two_lt_numPoints b hb fun p =>
    Γ.ends p.1.1 p.1.2]
  simp only [endValues, TorusBundle.eulerClass_moving_pi, Fintype.prod_sigma]

/-- **The exact sequence at the ends of the edges.**  Its terms are the sections and the dual of the
differentials on the edges, with the vectors at the vertices and the values at the ends. -/
theorem eulerClass_moving_edgeObstructions_mul :
    (Γ.edgeObstructions (Γ.weight u) (Γ.speed u) Γ.lineDegree).moving.eulerClass
        Γ.two_lt_numPoints * ((Γ.endValues (Γ.weight u)).moving.eulerClass Γ.two_lt_numPoints *
          algebraMap ℂ _ (movingDet (V := LinearMap.ker Γ.endDifference) (Γ.kernelAction u))) =
      algebraMap ℂ _ (movingDet (-(Γ.coverFormAction u).dualMap)) *
        ((Γ.vertexSections (Γ.weight u)).moving.eulerClass Γ.two_lt_numPoints *
          (Γ.edgeSections (Γ.weight u) (Γ.speed u) Γ.lineDegree).moving.eulerClass
            Γ.two_lt_numPoints) := by
  classical
  obtain ⟨b, hb⟩ := Γ.exists_partBasis u
  obtain ⟨c, hc⟩ := Γ.exists_endBasis u
  obtain ⟨a, ha⟩ := End.exists_eigenbasis (Γ.iSup_eigenspace_sphereFormAction u)
  choose d hd using Γ.exists_coverFormBasis u
  have h := movingDet_neg_dualMap_mul_of_residues (disjoint_ker_range b hb)
    (disjoint_ker_range c hc) (disjoint_ker_range a ha) (Γ.endDifference_partAction u)
    (Γ.residuePairing_sphereFormAction u) Γ.dualAnnihilator_endDifference_le
    (fun η => Γ.mem_coverForms_iff_residuePairing (η := η))
    (fun x hx => (Γ.kernelAction u ⟨x, hx⟩).2) (fun η hη => (Γ.coverFormAction u ⟨η, hη⟩).2)
    Γ.toSphereForms_injective Γ.range_toSphereForms (Pi.basis d) fun p =>
      (Γ.pi_sphereFormAction_toSphereForms u _).trans
        ((congrArg Γ.toSphereForms (LinearMap.pi_comp_proj_basis hd p)).trans (map_smul _ _ _))
  rw [eulerClass_moving_sections, eulerClass_moving_endValues]
  refine Eq.trans ?_ ((congrArg (algebraMap ℂ _) h).symm.trans (map_mul _ _ _))
  rw [map_mul, map_mul]
  refine congrArg (· * _) ?_
  rw [prod_filter, Fintype.prod_sigma]
  simp only [edgeObstructions, TorusBundle.eulerClass_moving_pi,
    TorusBundle.eulerClass_moving_line, Fintype.prod_sigma, map_prod, ite_not, ne_eq]

end

variable {Γ : X.MapGraph V E n} {u : Fin 3 → ℂ}

/-- **The virtual normal bundle of the fixed maps with one graph**, for generic parameters: the
parts of `H⁰(C, f^*TX) + Def C` and `H¹(C, f^*TX) + Aut C` that the torus moves form bundles over
the space of these maps `f : C → X`, and the quotient of their Euler classes is `normalClass`. -/
theorem exists_normalClass [Nonempty V]
    (hp : ∀ v, Γ.IsPoint v → ∃ s, Γ.slotVertex (.inl s) = v) (hΓ : Γ.IsConnected)
    (hu : X.IsGeneric u) : ∃ B B' : TorusBundle Γ.genus Γ.numPoints,
      ((Γ.sections hΓ u).moving.prod (movingDeformations hΓ (Γ.speed u))).HasBundle B ∧
      ((Γ.obstructions hΓ u).moving.prod (automorphisms hΓ (Γ.speed u)).moving).HasBundle B' ∧
      B.eulerClass Γ.two_lt_numPoints * Ring.inverse (B'.eulerClass Γ.two_lt_numPoints) =
        Γ.normalClass u := by
  have key {R : Type 1} [CommRing R] {a b c d : R} (hb : IsUnit b) (hd : IsUnit d)
      (h : a * d = c * b) : a * Ring.inverse b = c * Ring.inverse d := by
    rw [Ring.eq_mul_inverse_iff_mul_eq _ _ _ hd, mul_right_comm, h,
      Ring.mul_inverse_cancel_right _ _ hb]
  obtain ⟨v⟩ := ‹Nonempty V›
  have hg := Γ.two_lt_numPoints
  have hc := endWeight_speed_ne_zero (Γ := Γ) hu
  have hd := (Γ.defBundle (Γ.speed u)).eulerClass_moving_of_ne_zero hg <| by
    rintro ⟨_ | _, i, _⟩
    exacts [hc _, sum_endWeight_ne_zero hu i.2.2]
  have ha := (Γ.autBundle (Γ.speed u)).eulerClass_moving_of_ne_zero hg fun i => hc _
  have hw := End.iSup_eigenspace_neg_dualMap (W := Γ.coverForms)
    (Γ.iSup_eigenspace_coverFormAction u)
  refine ⟨_, _, (hasBundle_sections u hp hΓ v).moving.prod
    (hasBundle_movingDeformations hΓ (Γ.nodeWeight_speed_ne_zero hu)),
    (Γ.hasBundle_obstructions hΓ u (.const v hw)).moving.prod
      (hasBundle_automorphisms hΓ fun k => hc (k, false)),
    key ?_ (TorusBundle.isUnit_eulerClass_moving _ _) ?_⟩
  · rw [TorusBundle.eulerClass_sum, ← ha]
    exact (TorusBundle.isUnit_eulerClass_moving _ _).mul (TorusBundle.isUnit_eulerClass_moving _ _)
  · simp only [TorusBundle.eulerClass_sum, TorusBundle.eulerClass_moving_sum]
    rw [TorusBundle.eulerClass_moving_const v hg (Γ.iSup_eigenspace_kernelAction u),
      TorusBundle.eulerClass_moving_const v hg hw, hd, ha]
    linear_combination ((Γ.defBundle (Γ.speed u)).eulerClass hg *
      (Γ.vertexObstructions (Γ.weight u)).moving.eulerClass hg *
        (Γ.autBundle (Γ.speed u)).eulerClass hg) * Γ.eulerClass_moving_edgeObstructions_mul u

end ToricTriangulation.MapGraph

end GromovWitten
