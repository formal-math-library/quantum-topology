/-
Vertical annuli in the product of a surface and an interval.
-/
import Canon.Lemmas.FurtherTheory.Manifold3.BoundaryEmbedding
import Canon.Lemmas.Manifold3.ParallelAnnuli
import Canon.Lemmas.TopManifold.Double

/-!
# Vertical annuli

Over a curve of a surface with a product neighbourhood stands an annulus in the product of the
surface and an interval.  It runs from one end of the product to the other, so it is not parallel
into the ends, and it is essential as soon as it is incompressible.

## Main results

* `FurtherTheory.exists_neighbourhood_vertical`.
-/

open Set Topology TopManifold Manifold3

namespace FurtherTheory

/-- The open annulus is a surface without boundary. -/
theorem exists_chart_openAnnulus (x : Circle × ℝ) :
    ∃ φ : OpenPartialHomeomorph (Circle × ℝ) (EuclideanSpace ℝ (Fin 2)), x ∈ φ.source :=
  exists_chart_prod (k := 1) (m := 1) (exists_chart_circle x.1)
    ⟨((Homeomorph.funUnique (Fin 1) ℝ).symm.trans
      (PiLp.homeomorph 2 _).symm).toOpenPartialHomeomorph, trivial⟩

/-- **Vertical annuli** have a product neighbourhood, are incompressible and are not parallel into
the part `P` of the ends, if `P` contains all of the ends near them, and if a loop on the curve that
bounds a disc in the surface is trivial. -/
theorem exists_neighbourhood_vertical {F : Type*} [TopologicalSpace F]
    (hF : IsTopologicalManifold 2 F) {P : Set (F × unitInterval)}
    (hP : P ⊆ CharacteristicPairExamples.ends F) {κ : Circle × ℝ → F} (hκ : Continuous κ)
    (hinj : Function.Injective κ) {U : Set F} (hU : IsOpen U) (hκU : ∀ p, κ p ∈ U)
    (hUP : ∀ x ∈ U, ∀ t : unitInterval, t = 0 ∨ t = 1 → (x, t) ∈ P)
    (hdisc : ∀ (d : Metric.closedBall (0 : ℂ) 1 → F) (ζ : Circle → Circle), Continuous d →
      Continuous ζ → (∀ z, d (Circle.toClosedBall z) = κ (ζ z, 0)) →
      ∃ Z : Metric.closedBall (0 : ℂ) 1 → Circle, Continuous Z ∧
        ∀ z, Z (Circle.toClosedBall z) = ζ z) :
    ∃ c : (Circle × unitInterval) × ℝ → F × unitInterval, IsOpenEmbedding c ∧
      range (fun p => c (p, 0)) = range (fun p : Circle × unitInterval => (κ (p.1, 0), p.2)) ∧
      (∀ z : Circle, c ((z, 0), 0) ∈ P \ closure (boundary 3 (F × unitInterval) \ P) ∧
        c ((z, 1), 0) ∈ P \ closure (boundary 3 (F × unitInterval) \ P)) ∧
      IsPi1Injective (range fun p : Circle × unitInterval => (κ (p.1, 0), p.2)) ∧
      ¬ ∃ g : (Circle × unitInterval) × unitInterval → F × unitInterval, IsEmbedding g ∧
        (∀ p, g (p, 0) = c (p, 0)) ∧ (∀ p s, (p.2 = 0 ∨ p.2 = 1) → g (p, s) ∈ P) ∧
        ∀ p, g (p, 1) ∈ P := by
  have hb : ∀ x, x ∉ boundary 2 (Circle × ℝ) := fun x =>
    (exists_chart_openAnnulus x).elim fun φ hφ => notMem_boundary_of_mem_source φ hφ
  have hκo : IsOpenEmbedding κ := isOpenEmbedding_of_mapsTo_boundary (n := 2)
    ⟨inferInstance, inferInstance, fun x => Or.inl (exists_chart_openAnnulus x)⟩ hF hκ hinj
    fun x hx => (hb x hx).elim
  let c : (Circle × unitInterval) × ℝ → F × unitInterval := fun p => (κ (p.1.1, p.2), p.1.2)
  let s : (Circle × unitInterval) × ℝ ≃ₜ (Circle × ℝ) × unitInterval :=
    { toFun := fun p => ((p.1.1, p.2), p.1.2)
      invFun := fun p => ((p.1.1, p.2), p.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hc : IsOpenEmbedding c := (hκo.prodMap IsOpenEmbedding.id).comp s.isOpenEmbedding
  refine ⟨c, hc, rfl, fun z => ?_, ?_, ?_⟩
  · have hcl : ∀ t, c ((z, t), 0) ∉ closure (boundary 3 (F × unitInterval) \ P) := fun t ht => by
      have hK := ((isClosed_boundary_of_forall_exists_chart hF.exists_halfSpace_chart).preimage
        (f := fun p : F × unitInterval => p.1) continuous_fst).union
        (hU.isClosed_compl.preimage (f := fun p : F × unitInterval => p.1) continuous_fst)
      refine (closure_minimal (fun p hp => ?_) hK ht).elim
        (fun h => hb _ ((mem_boundary_iff_of_isOpenEmbedding hκo _).1 h)) fun h => h (hκU _)
      have h3 := hF.boundary_prod_unitInterval
      change boundary 3 (F × unitInterval) = _ at h3
      rw [h3] at hp
      rcases hp with ⟨h | h, hne⟩
      exacts [Or.inl h, Or.inr fun h' => hne (hUP _ h' _ h)]
    exact ⟨⟨hUP _ (hκU _) _ (Or.inl rfl), hcl 0⟩, ⟨hUP _ (hκU _) _ (Or.inr rfl), hcl 1⟩⟩
  · refine isPi1Injective_of_forall_exists_extension fun d hd hb => ?_
    choose p hp using fun z : Circle => hb (Circle.toClosedBall z) (Circle.norm_coe z)
    have hζ : Continuous fun z => (p z).1 := by
      have : Continuous fun z => ((p z).1, (0 : ℝ)) := hκo.isEmbedding.continuous_iff.2 (by
        have h1 : (κ ∘ fun z => ((p z).1, (0 : ℝ))) = fun z => (d (Circle.toClosedBall z)).1 :=
          funext fun z => congrArg Prod.fst (hp z)
        rw [h1]
        exact (continuous_fst.comp hd).comp Circle.toClosedBall.continuous)
      exact this.fst
    obtain ⟨Z, hZ, hZζ⟩ := hdisc (fun x => (d x).1) (fun z => (p z).1) (by fun_prop) hζ
      fun z => (congrArg Prod.fst (hp z)).symm
    refine ⟨fun x => c ((Z x, (d x).2), 0), hc.continuous.comp (by fun_prop), ?_, fun z hz => ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨_, rfl⟩
    · rw [← Circle.toClosedBall_ofNormOne z hz]
      refine Eq.trans ?_ (hp _)
      show c ((Z _, _), 0) = c (p _, 0)
      rw [hZζ]
      exact congrArg (fun t => c (((p _).1, t), 0)) (congrArg Prod.snd (hp _)).symm
  · rintro ⟨g, hg, hg0, hside, htop⟩
    exact ParallelAnnuli.not_parallel_into_ends (fun p => c (p, 0)) (fun p => rfl)
      ⟨g, hg, hg0, fun p s h => hP (hside p s h), fun p => hP (htop p)⟩

end FurtherTheory
