/-
Lemmas only: rigid triangles under renumbering of the circles and places.
-/
import Canon.FloerAnalysis.TriangleMap
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.Swap
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.UpperStep
import Canon.Lemmas.FloerAnalysis.MINUS.Degeneration.Renumber
import Canon.Lemmas.FloerAnalysis.Stab.SplitTriangleIndex
import Canon.Lemmas.FloerAnalysis.Stab.TangentLines

/-!
# Renumbered triples

The blocks of triangles list the circles and the places with the piece first, the glued diagram
does not.  The tori, the classes, their indices and so the rigid triangles see the order neither of
the places nor, family by family, of the circles; and the glued circles are the two families of a
block, each circle once.

## Main results

* `FloerTheory.BorderedUniqueness.ncard_rigidTriangles_renumber`: the counts do not change.
* `FloerTheory.BorderedUniqueness.Cap.exists_equiv_lower`,
  `FloerTheory.BorderedUniqueness.Cap.exists_equiv_upper`: the numberings of the glued circles.
-/

open scoped Manifold ContDiff
open Set SymmetricProductSpace HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The index of a triangle does not see the order of any of the three families. -/
theorem hasTriangleIndex_renumber {a b c : Fin d → Set S} (σa σb σc : Equiv.Perm (Fin d))
    {x y v : SymmetricProductSpace S d}
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {μ : ℤ}
    (h : HasTriangleIndex SymmetricProductSpace.mk a b c x y v u μ) :
    HasTriangleIndex SymmetricProductSpace.mk (a ∘ σa) (b ∘ σb) (c ∘ σc) x y v u μ := by
  have hcor : ∀ {a b : Fin d → Set S} (σ τ : Equiv.Perm (Fin d)) {z : SymmetricProductSpace S d}
      {Θ : ℝ}, IsCornerAngle SymmetricProductSpace.mk a b z Θ →
        IsCornerAngle SymmetricProductSpace.mk (a ∘ σ) (b ∘ τ) z Θ := fun {a b} σ τ z Θ hz => by
    obtain ⟨p, ta, tb, hp, hk, hΘ⟩ := isCornerAngle_comp_perm σ hz
    refine ⟨p, ta, tb, hp, fun k => ?_, hΘ⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hk k
    refine ⟨h1, h2, h3, ?_, h5⟩
    rwa [show (⋃ j, (b ∘ τ) j) = ⋃ j, (b ∘ σ) j from
      (τ.surjective.iUnion_comp b).trans (σ.surjective.iUnion_comp b).symm]
  obtain ⟨Ψ, ϑa, ϑb, ϑc, Θx, Θy, Θv, hΨ, h1, h2, h3, h4, h5, h6, hμ⟩ := h
  exact ⟨Ψ, ϑa, ϑb, ϑc, Θx, Θy, Θv, hΨ, isBoundaryAngle_comp_perm σa h1,
    isBoundaryAngle_comp_perm σc h2, isBoundaryAngle_comp_perm σb h3, hcor σa σb h4,
    hcor σb σc h5, hcor σa σc h6, hμ⟩

omit [Nonempty S] [ChartedSpace ℂ S] [RiemannSurface S] in
/-- A class for equal tori with the same representatives. -/
theorem exists_class_of_eq {X : Type*} [TopologicalSpace X] {A B C A' B' C' : Set X}
    (hA : A = A') (hB : B = B') (hC : C = C') {x y v : X} (ψ : TriangleClass A B C x y v) :
    ∃ ψ' : TriangleClass A' B' C' x y v, ∀ u (h : IsWhitneyTriangle A B C x y v u)
      (h' : IsWhitneyTriangle A' B' C' x y v u), Quot.mk _ ⟨u, h⟩ = ψ ↔ Quot.mk _ ⟨u, h'⟩ = ψ' := by
  subst hA hB hC
  exact ⟨ψ, fun _ _ _ => Iff.rfl⟩

/-- The rigid triangles do not see the order of any of the three families. -/
theorem rigidTriangles_renumber {a b c : Fin d → Set S} (σa σb σc : Equiv.Perm (Fin d)) {k : ℕ}
    (w : Fin k → S) (J : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (x y v : SymmetricProductSpace S d) :
    rigidTriangles (a ∘ σa) (b ∘ σb) (c ∘ σc) w J x y v = rigidTriangles a b c w J x y v := by
  suffices key : ∀ {a b c : Fin d → Set S} (σa σb σc : Equiv.Perm (Fin d)),
      rigidTriangles a b c w J x y v ⊆ rigidTriangles (a ∘ σa) (b ∘ σb) (c ∘ σc) w J x y v by
    refine Subset.antisymm ?_ (key σa σb σc)
    refine (key σa.symm σb.symm σc.symm).trans_eq ?_
    simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  intro a b c σa σb σc u hu
  obtain ⟨ψ, hψw, hind, hW, hq, hsm, hhol⟩ := hu
  have hA := (torus_comp_perm a σa).symm
  have hB := (torus_comp_perm b σb).symm
  have hC := (torus_comp_perm c σc).symm
  obtain ⟨ψ', hψ'⟩ := exists_class_of_eq hA hB hC ψ
  have hiff : ∀ {u'}, IsWhitneyTriangle (torus a) (torus b) (torus c) x y v u' ↔
      IsWhitneyTriangle (torus (a ∘ σa)) (torus (b ∘ σb)) (torus (c ∘ σc)) x y v u' := fun {u'} =>
    by rw [← hA, ← hB, ← hC]
  refine ⟨ψ', fun i n => ⟨fun ⟨u', h', he, hm⟩ => ?_, fun hn => ?_⟩, fun μ => ⟨?_, fun hμ => ?_⟩,
    hiff.1 hW, (hψ' u hW _).1 hq, hsm, hhol⟩
  · exact (hψw i n).1 ⟨u', hiff.2 h', (hψ' u' _ h').2 he, hm⟩
  · obtain ⟨u', h', he, hm⟩ := (hψw i n).2 hn
    exact ⟨u', hiff.1 h', (hψ' u' h' _).1 he, hm⟩
  · rintro ⟨u', h', he, hm⟩
    refine (hind μ).1 ⟨u', hiff.2 h', (hψ' u' _ h').2 he, ?_⟩
    have h := hasTriangleIndex_renumber σa.symm σb.symm σc.symm hm
    simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using h
  · obtain ⟨u', h', he, hm⟩ := (hind μ).2 hμ
    exact ⟨u', hiff.1 h', (hψ' u' h' _).1 he, hasTriangleIndex_renumber σa σb σc hm⟩

/-- **Renumbered counts.**  Renumbered places and, family by family, renumbered circles give as
many rigid triangles. -/
theorem ncard_rigidTriangles_renumber {n n' : ℕ} (h : n = n') {A B C : Fin n → Circle → S}
    {A' B' C' : Fin n' → Circle → S}
    (hA : ∃ σ : Fin n' ≃ Fin n, ∀ i, range (A' i) = range (A (σ i)))
    (hB : ∃ σ : Fin n' ≃ Fin n, ∀ i, range (B' i) = range (B (σ i)))
    (hC : ∃ σ : Fin n' ≃ Fin n, ∀ i, range (C' i) = range (C (σ i))) {k : ℕ} (w : Fin k → S)
    (J : ℂ → ∀ x : SymmetricProductSpace S n,
      TangentSpace 𝓘(ℝ, Fin n → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) x)
    (x y v : SymmetricProductSpace S n) :
    (rigidTriangles (range ∘ A') (range ∘ B') (range ∘ C') w (fun z => castStructure h (J z))
        (castTuple h x) (castTuple h y) (castTuple h v)).ncard =
      (rigidTriangles (range ∘ A) (range ∘ B) (range ∘ C) w J x y v).ncard := by
  subst h
  obtain ⟨σa, ha⟩ := hA
  obtain ⟨σb, hb⟩ := hB
  obtain ⟨σc, hc⟩ := hC
  rw [show range ∘ A' = (range ∘ A) ∘ σa from funext ha,
    show range ∘ B' = (range ∘ B) ∘ σb from funext hb,
    show range ∘ C' = (range ∘ C) ∘ σc from funext hc]
  exact congrArg Set.ncard (rigidTriangles_renumber σa σb σc w J x y v)

/-- Renumbering there and back. -/
theorem castStructure_castStructure {n n' : ℕ} (h : n = n')
    (J : ∀ x : SymmetricProductSpace S n,
      TangentSpace 𝓘(ℝ, Fin n → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) x) :
    castStructure h.symm (castStructure h J) = J := by
  subst h
  rfl

namespace Cap

open Manifold3 BorderedFloer BorderedFloer.Gluing

variable {W : PointedMatchedCircle 1} (L : AnalyticBorderedDiagram W.reverse)
  (H : AnalyticBorderedDiagram W) (i : Fin 2)

/-- The glued lower circles are those of a capped piece and the others, each once. -/
theorem exists_equiv_lower :
    ∃ σ : Fin (gluedBased L H).d ≃ Fin (H.genus + L.genus), ∀ k,
      (gluedBased L H).lower k =
        Fin.append (cappedBased L H i).lower (leftLower L H i) (σ k) := by
  have hbij := (lowerPlace_bijective L H i).comp
    (((Equiv.sumComm (Fin H.genus) (Fin L.genus)).bijective).comp
      (finSumFinEquiv (m := H.genus) (n := L.genus)).symm.bijective)
  refine ⟨(lowerIndex L H).trans ((Equiv.ofBijective _ hbij).symm), fun k => ?_⟩
  rw [append_lower, Function.comp_apply]
  exact (congrArg (lowerCircle L H)
    ((Equiv.ofBijective _ hbij).apply_symm_apply (lowerIndex L H k))).symm

/-- The glued upper circles are those of the capped pieces and the others, each once. -/
theorem exists_equiv_upper :
    ∃ σ : Fin (gluedBased L H).d ≃ Fin (H.genus + L.genus), ∀ k,
      (gluedBased L H).upper k =
        Fin.append (cappedBased L H i).upper (leftUpper L H) (σ k) := by
  refine ⟨(upperIndex L H).trans ((Equiv.sumComm _ _).trans finSumFinEquiv), fun k => ?_⟩
  rw [append_upper]
  show upperCircle L H (upperIndex L H k) = upperCircle L H (Sum.swap (finSumFinEquiv.symm
    (finSumFinEquiv ((upperIndex L H k).swap))))
  rw [Equiv.symm_apply_apply, Sum.swap_swap]

end Cap

end FloerTheory.BorderedUniqueness

end
