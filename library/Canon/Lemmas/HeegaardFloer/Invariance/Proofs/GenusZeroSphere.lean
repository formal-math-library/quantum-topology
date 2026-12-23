/-
A diagram of genus one of a manifold split into two balls.
-/
import Canon.Bridge.Proofs.Heegaard.SideBicollar
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.DiagramData
import Canon.Lemmas.FloerAnalysis.Diagram.CliffordPointed
import Canon.Lemmas.FloerAnalysis.Grid.DiagramDiffeomorph
import Canon.Lemmas.Manifold.Orientation.DiffeomorphSign
import Canon.Lemmas.Manifold.Orientation.SphereNeg

/-!
# Manifolds split into two balls

A three-manifold split into two balls is diffeomorphic to the three-sphere, with its orientation
after a reflection of the sphere.  So it has the image of the standard diagram of genus one of the
sphere, whose two circles cross once.

## Main results

* `HeegaardFloer.exists_diffeomorph_sphere_preserves`: the diffeomorphism.
* `HeegaardFloer.exists_genus_one_of_isHeegaardSplitting_zero`: the diagram.
-/

open scoped Manifold ContDiff Real
open Set Metric FloerAnalysis

namespace HeegaardFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {H₁ H₂ : Set Y}

/-- **A manifold split into two balls is the three-sphere** with its orientation. -/
theorem exists_diffeomorph_sphere_preserves (h : Manifold3.IsHeegaardSplitting 0 H₁ H₂) :
    ∃ Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y,
      (Manifold.sphereOrientation 3).Preserves o Φ := by
  have : ConnectedSpace Y := h.connectedSpace
  obtain ⟨G⟩ := h.nonempty_homeomorph_sphere
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    G.surjective.connectedSpace G.continuous
  obtain ⟨Φ⟩ := Canon.nonempty_diffeomorph_of_homeomorph
    (Manifold.sphereOrientation 3).toOther o.toOther G.symm
  rcases (Manifold.sphereOrientation 3).preserves_or_neg_of_diffeomorph o Φ with hΦ | hΦ
  · exact ⟨Φ, hΦ⟩
  · obtain ⟨R, hR⟩ := Manifold.Orientation.diffeomorphic_neg_sphere three_pos
      (Manifold.sphereOrientation 3)
    refine ⟨R.trans Φ, hR.diffeomorph_trans ?_⟩
    rw [← Manifold.Orientation.preserves_neg_neg_iff, Manifold.Orientation.neg_neg]
    exact hΦ

omit [CompactSpace Y] in
/-- A diagram of genus one has at most one generator if its two circles meet at most once. -/
theorem subsingleton_generator_of_genus_eq_one {E : AnalyticDiagram o} (hE : E.genus = 1)
    (h : ∀ i j, (range (E.lower i) ∩ range (E.upper j)).Subsingleton) :
    Subsingleton E.Generator := by
  have : Subsingleton (Fin (E.genus + 1 - 1)) := by
    rw [hE]
    exact Fin.subsingleton_one
  refine ⟨fun ⟨_, ⟨p, hp, rfl⟩, r, hr, hrp⟩ ⟨_, ⟨q, hq, rfl⟩, t, ht, htq⟩ => Subtype.ext ?_⟩
  have key : ∀ {a b : Fin (E.genus + 1 - 1) → E.Surface},
      SymmetricProductSpace.mk b = SymmetricProductSpace.mk a → b = a := fun {a b} hab => by
    obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hab
    exact funext fun i => congrArg b (Subsingleton.elim _ _)
  obtain rfl := key hrp
  obtain rfl := key htq
  exact congrArg SymmetricProductSpace.mk (funext fun i => h i i ⟨hp i, hr i⟩ ⟨hq i, ht i⟩)

/-- **A manifold split into two balls has a diagram of genus one with one generator at most.** -/
theorem exists_genus_one_of_isHeegaardSplitting_zero (h : Manifold3.IsHeegaardSplitting 0 H₁ H₂) :
    ∃ E : AnalyticDiagram o, E.genus = 1 ∧ Subsingleton E.Generator := by
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_sphere_preserves (o := o) h
  have hC := CliffordDiagram.isComplexHeegaardDiagram
  obtain ⟨E, hE, -, -, -, hα, hβ⟩ :=
    FloerTheory.exists_analyticDiagram_of_isComplexHeegaardDiagram
      (z := Φ (CliffordDiagram.inclusion (CliffordDiagram.diagram.w 0)))
      (hC.map_diffeomorph Φ hΦ)
  refine ⟨E, hE, subsingleton_generator_of_genus_eq_one hE ?_⟩
  obtain ⟨g, L, U, S, ι, a, b, z, hd, B, V, η, h₁, h₂, h₃, h₄, h₅⟩ := E
  dsimp only at hE hα hβ ⊢
  subst hE
  have hs : ∀ i j s t, a i s = b j t → s = Circle.exp π := fun i j s t hst => by
    have h1 := congrFun (congrFun (eq_of_heq hα) i) s
    have h2 := congrFun (congrFun (eq_of_heq hβ) j) t
    exact congrArg Prod.fst (hC.complexStructure.isEmbedding.injective
      (Φ.injective (h1.symm.trans ((congrArg ι hst).trans h2))))
  rintro i j _ ⟨⟨s, rfl⟩, t, ht⟩ _ ⟨⟨s', rfl⟩, t', ht'⟩
  rw [hs i j s t ht.symm, hs i j s' t' ht'.symm]

end HeegaardFloer
