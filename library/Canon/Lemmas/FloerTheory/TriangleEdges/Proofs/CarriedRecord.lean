/-
The output pair of a triangle step as a diagram with analytic data.
-/
import Canon.Lemmas.FloerTheory.GradingDefect.CrossingCongr
import Canon.Lemmas.FloerTheory.TriangleEdges.Proofs.OutputPair
import Canon.Lemmas.FloerTheory.TriangleEdges.StepTriple
import Canon.Lemmas.FloerAnalysis.CONT.Transport.SymmetricMap
import Canon.Lemmas.FloerAnalysis.Naturality.BasedDiffeomorphism
import Canon.Lemmas.HeegaardFloer.SmoothCircle
import Canon.FloerAnalysis.Naturality.TriangleStep

/-!
# The record of the output pair

The circles of the second diagram of a triangle step, taken on the surface of the first with the
marked points, open set and metric of the triangle data, form a diagram with analytic data, and
the second diagram with its path is the transport of it with the path of the output corner.

## Main definitions

* `FloerTheory.TriangleEdges.upperOutput`, `FloerTheory.TriangleEdges.lowerOutput`: the records.

## Main results

* `FloerTheory.TriangleEdges.isTransport_upperOutput`,
  `FloerTheory.TriangleEdges.isTransport_lowerOutput`: the second diagram is their transport.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.TriangleEdges

section Sphere

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']

/-- A biholomorphism of surfaces carries back the absence of spheres through two tori. -/
theorem sphere_eq_const_carried {n n' : ℕ} (hn : n' = n) {e : S ≃ₜ S'}
    (he : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e) (he' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm)
    {a b : Fin n → Set S} {a' b' : Fin n' → Set S'} {τ σ : Fin n ≃ Fin n'}
    (ha : ∀ i, a' (τ i) = e '' a i) (hb : ∀ i, b' (σ i) = e '' b i)
    (h : ∀ u v : ℂ → SymmetricProductSpace S' n', MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin n' → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin n' → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus a' ∩ torus b' → ∀ z, u z = u 0)
    {u v : ℂ → SymmetricProductSpace S n} (hu : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin n → ℂ) u)
    (hv : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin n → ℂ) v) (huv : ∀ z : ℂ, z ≠ 0 → u z = v z⁻¹)
    (h0 : u 0 ∈ torus a ∩ torus b) (z : ℂ) : u z = u 0 := by
  subst hn
  let φ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S' :=
    ⟨e.toEquiv, (Transport.contMDiff_omega he).of_le le_top,
      (Transport.contMDiff_omega he').of_le le_top⟩
  have hF : MDifferentiable 𝓘(ℂ, Fin n' → ℂ) 𝓘(ℂ, Fin n' → ℂ) (Transport.symMap (d := n') φ) :=
    (Transport.symMap φ).mdifferentiable (by simp)
  have hA : ∀ k, a' k = φ '' a (τ.symm k) := fun k =>
    (congrArg a' (τ.apply_symm_apply k).symm).trans (ha _)
  have hB : ∀ k, b' k = φ '' b (σ.symm k) := fun k =>
    (congrArg b' (σ.apply_symm_apply k).symm).trans (hb _)
  refine (Transport.symMap (d := n') φ).injective (h (fun w => Transport.symMap φ (u w))
    (fun w => Transport.symMap φ (v w)) (hF.comp hu) (hF.comp hv)
    (fun w hw => congrArg _ (huv w hw))
    ⟨Transport.mapsTo_symMap hA h0.1, Transport.mapsTo_symMap hB h0.2⟩ z)

end Sphere

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D D' : AnalyticDiagram o}

/-- A smoothly embedded circle of the surface is one of the manifold. -/
theorem isSmoothEmbedding_inclusion_comp {c : Circle → D.Surface}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (D.inclusion ∘ c) := by
  have := SmoothEmbedding.isManifold_real D.Surface
  have hι := D.isDiagram.complexStructure
  have : T2Space D.Surface := hι.isEmbedding.t2Space
  obtain ⟨hs, hi, hd⟩ := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 hc
  refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
    ⟨hι.contMDiff.comp hs, hι.isEmbedding.injective.comp hi, fun x => ?_⟩
  rw [mfderiv_comp x (hι.contMDiff.mdifferentiable (by simp) _) (hs.mdifferentiable (by simp) x)]
  exact (hι.injective_mfderiv (c x)).comp (hd x)

variable {A B : Fin (D.genus + 1 - 1) → Circle → D.Surface} {e : D.Surface ≃ₜ D'.Surface}
  (hA : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (A i))
  (hB : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (B i))
  (hAd : Pairwise fun i j => Disjoint (range (A i)) (range (A j)))
  (hBd : Pairwise fun i j => Disjoint (range (B i)) (range (B j)))
  (he : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm)
  (hι : D'.inclusion ∘ e = D.inclusion) (hz : e D.basepoint = D'.basepoint)
  (hbody : D'.lowerBody = D.lowerBody ∧ D'.upperBody = D.upperBody)
  (hA' : (range fun i => range (e ∘ A i)) = range (range ∘ D'.lower))
  (hB' : (range fun i => range (e ∘ B i)) = range (range ∘ D'.upper))

include hA hB hAd hBd hι hz hbody hA' hB' in
/-- **The output pair is in general position.** -/
theorem isComplexHeegaardDiagram_carried :
    IsComplexHeegaardDiagram o D.genus 1 D.lowerBody D.upperBody (fun i => D.inclusion ∘ A i)
      (fun i => D.inclusion ∘ B i) (fun _ => D.inclusion D.basepoint) D.inclusion where
  isPointed := isPointedHeegaardDiagram_carried (fun i => (hA i).isEmbedding)
    (fun i => (hB i).isEmbedding) hAd hBd hι hz hbody hA' hB'
  complexStructure := D.isDiagram.complexStructure
  lower_isSmoothEmbedding i := isSmoothEmbedding_inclusion_comp (hA i)
  upper_isSmoothEmbedding i := isSmoothEmbedding_inclusion_comp (hB i)
  exists_crossing i j s t hst := by
    have hp := D'.isDiagram.isPointed
    obtain ⟨τ, hτ⟩ := exists_matching hι hAd hp.lower_disjoint hA'
    obtain ⟨σ, hσ⟩ := exists_matching hι hBd hp.upper_disjoint hB'
    obtain ⟨s', hs'⟩ : (D.inclusion ∘ A i) s ∈ range (D'.inclusion ∘ D'.lower (τ i)) :=
      hτ i ▸ mem_range_self s
    obtain ⟨t', ht'⟩ : (D.inclusion ∘ B j) t ∈ range (D'.inclusion ∘ D'.upper (σ j)) :=
      hσ j ▸ mem_range_self t
    obtain ⟨ε, hε⟩ := D'.isDiagram.exists_crossing (τ i) (σ j) s' t'
      (hs'.trans (hst.trans ht'.symm))
    rw [hbody.1, hbody.2] at hε
    have hemb := D.isDiagram.complexStructure.isEmbedding
    exact FloerTheory.GradingDefect.exists_isHeegaardCrossing_of_range_eq hε
      (hemb.comp (hA i).isEmbedding) (hemb.comp (hB j).isEmbedding) (hτ i) (hσ j) hs'.symm
      ht'.symm

include hAd hBd he hι hA' hB' in
/-- **No sphere passes through the output pair.** -/
theorem sphere_eq_const_output {u v : ℂ → D.SymProduct}
    (hu : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (D.genus + 1 - 1) → ℂ) u)
    (hv : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (D.genus + 1 - 1) → ℂ) v)
    (huv : ∀ z : ℂ, z ≠ 0 → u z = v z⁻¹)
    (h0 : u 0 ∈ torus (range ∘ A) ∩ torus (range ∘ B)) (z : ℂ) : u z = u 0 := by
  have hp := D'.isDiagram.isPointed
  obtain ⟨τ, hτ⟩ := exists_matching hι hAd hp.lower_disjoint hA'
  obtain ⟨σ, hσ⟩ := exists_matching hι hBd hp.upper_disjoint hB'
  have key : ∀ {c : Circle → D.Surface} {c' : Circle → D'.Surface},
      range (D.inclusion ∘ c) = range (D'.inclusion ∘ c') → range c' = e '' range c := by
    intro c c' h
    rw [← hι, comp_assoc, range_comp D'.inclusion, range_comp D'.inclusion] at h
    rw [← D'.isDiagram.complexStructure.isEmbedding.injective.image_injective h, range_comp]
  exact sphere_eq_const_carried (by rw [genus_eq_of_homeomorph e]) he.1 he.2 (fun i => key (hτ i))
    (fun i => key (hσ i)) D'.sphere_eq_const hu hv huv h0 z

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {E E' : AnalyticDiagram X.orientation} {J : E.StructurePath} {J' : E'.StructurePath}

variable (hd : 0 < E.genus + 1 - 1)

/-- The diagram of the output pair of a change of the upper circles, on the first surface. -/
abbrev upperOutput (τ : UpperTriangleStep f s E J E' J') : AnalyticDiagram X.orientation :=
  { E with
    upper := τ.third
    isDiagram := isComplexHeegaardDiagram_carried
      (AnalyticBridge.pointed E hd).lower_isSmoothEmbedding τ.third_isSmoothEmbedding
      (AnalyticBridge.pointed E hd).lower_disjoint τ.third_disjoint
      τ.inclusion_eq.1 τ.inclusion_eq.2 τ.bodies_eq τ.lower_eq τ.upper_eq
    sphere_eq_const := fun _ _ hu hv huv h0 => sphere_eq_const_output
      (AnalyticBridge.pointed E hd).lower_disjoint τ.third_disjoint τ.holomorphic τ.inclusion_eq.1
      τ.lower_eq τ.upper_eq hu hv huv h0
    marked := τ.marked
    nearDiagonal := τ.nearDiagonal
    metric := τ.metric
    exists_isNearlySymmetric :=
      (tripleData τ.toTripleData hd).exists_isNearlySymmetric.imp fun _ h => h 0 2
    meetsEveryRegion :=
      ((tripleData τ.toTripleData hd).pairData 0 2 (by decide)).meetsEveryRegion
    basepoint_mem_marked := τ.basepoint_mem
    disjoint_closure :=
      ((tripleData τ.toTripleData hd).pairData 0 2 (by decide)).disjoint_closure }

/-- The diagram of the output pair of a change of the lower circles, on the first surface. -/
abbrev lowerOutput (τ : LowerTriangleStep f s E J E' J') : AnalyticDiagram X.orientation :=
  { E with
    lower := τ.third
    isDiagram := isComplexHeegaardDiagram_carried τ.third_isSmoothEmbedding
      (AnalyticBridge.pointed E hd).upper_isSmoothEmbedding τ.third_disjoint
      (AnalyticBridge.pointed E hd).upper_disjoint
      τ.inclusion_eq.1 τ.inclusion_eq.2 τ.bodies_eq τ.lower_eq τ.upper_eq
    sphere_eq_const := fun _ _ hu hv huv h0 => sphere_eq_const_output
      τ.third_disjoint (AnalyticBridge.pointed E hd).upper_disjoint τ.holomorphic τ.inclusion_eq.1
      τ.lower_eq τ.upper_eq hu hv huv h0
    marked := τ.marked
    nearDiagonal := τ.nearDiagonal
    metric := τ.metric
    exists_isNearlySymmetric :=
      (tripleData τ.toTripleData hd).exists_isNearlySymmetric.imp fun _ h => h 2 1
    meetsEveryRegion :=
      ((tripleData τ.toTripleData hd).pairData 2 1 (by decide)).meetsEveryRegion
    basepoint_mem_marked := τ.basepoint_mem
    disjoint_closure :=
      ((tripleData τ.toTripleData hd).pairData 2 1 (by decide)).disjoint_closure }

/-- The identity of the manifold carries the circles of a family over the identification of two
surfaces to those of the other family. -/
theorem image_family_eq {S S' : Type*} {ι : S → X.carrier} {ι' : S' → X.carrier} {h : S → S'}
    (hι : ι' ∘ h = ι) {n n' : ℕ} {c : Fin n → Circle → S} {c' : Fin n' → Circle → S'}
    (e : (range fun i => range (h ∘ c i)) = range (range ∘ c')) :
    (range fun i => (Diffeomorph.refl (𝓡 3) X.carrier ∞) '' range (ι ∘ c i)) =
      range fun i => range (ι' ∘ c' i) := by
  have h1 : (range fun i => range (ι' ∘ c' i)) = (ι' '' ·) '' range (range ∘ c') := by
    rw [← range_comp]
    exact congrArg range (funext fun i => range_comp _ _)
  rw [h1, ← e, ← range_comp]
  exact congrArg range (funext fun i => by
    rw [Diffeomorph.coe_refl, image_id, comp_apply, ← range_comp, ← comp_assoc, hι])

/-- The second diagram of a change of the upper circles is an image of the output pair. -/
theorem isTransport_upperOutput (τ : UpperTriangleStep f s E J E' J') :
    IsTransport (BasedDiffeomorphism.id X).toDiffeomorph (upperOutput hd τ) τ.output E' J'
      τ.surfaceEquiv := by
  refine ⟨⟨genus_eq_of_homeomorph τ.surfaceEquiv, ?_, ?_, ?_, ?_, ?_, τ.inclusion_eq.2⟩,
    τ.holomorphic.1, τ.holomorphic.2, τ.intertwines⟩
  · exact (image_id _).trans τ.bodies_eq.1.symm
  · exact (image_id _).trans τ.bodies_eq.2.symm
  · exact τ.inclusion_eq.1
  · exact image_family_eq τ.inclusion_eq.1 τ.lower_eq
  · exact image_family_eq τ.inclusion_eq.1 τ.upper_eq

/-- The second diagram of a change of the lower circles is an image of the output pair. -/
theorem isTransport_lowerOutput (τ : LowerTriangleStep f s E J E' J') :
    IsTransport (BasedDiffeomorphism.id X).toDiffeomorph (lowerOutput hd τ) τ.output E' J'
      τ.surfaceEquiv := by
  refine ⟨⟨genus_eq_of_homeomorph τ.surfaceEquiv, ?_, ?_, ?_, ?_, ?_, τ.inclusion_eq.2⟩,
    τ.holomorphic.1, τ.holomorphic.2, τ.intertwines⟩
  · exact (image_id _).trans τ.bodies_eq.1.symm
  · exact (image_id _).trans τ.bodies_eq.2.symm
  · exact τ.inclusion_eq.1
  · exact image_family_eq τ.inclusion_eq.1 τ.lower_eq
  · exact image_family_eq τ.inclusion_eq.1 τ.upper_eq

end FloerTheory.TriangleEdges

end
