/-
Characteristic vectors of a pointed triple are those of its four-manifold.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep.Admissible
import Canon.Lemmas.HeegaardFloer.TripleManifold.Proofs.DomainHomology

/-!
# Characteristic vectors of the four-manifold of a pointed triple

The second homology of the four-manifold of a pointed triple is the group of its triply periodic
domains, with their intersection numbers.  So the characteristic vectors of the triple are the
linear functions on the second homology that are characteristic for the intersection form.

## Main results

* `FloerAnalysis.exists_equiv_characteristicVector`.
-/

open Set HeegaardFloer FloerTheory.AbsoluteGrading
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

open TripleManifold

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S} {ι : Fin 3 → S → Manifold3.handlebody d} {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
  {o : Manifold.Orientation (𝓡∂ 4) X} {h : Space ι ≃ₜ X}

/-- **The characteristic vectors of a pointed triple** are the linear functions `κ` on the second
homology of its four-manifold with `κ(x) ≡ x · x` modulo two. -/
theorem exists_equiv_characteristicVector (hT : IsPointedTriple a b c z)
    (hX : IsTripleManifold a b c o h) {Q : LinearMap.BilinForm ℤ (H₂ X)}
    (hQ : Manifold.IsHomologyIntersectionForm o Q) :
    ∃ e : CharacteristicVector a b c z ≃ {κ : H₂ X →+ ℤ // ∀ x, Even (κ x - Q x x)},
      ∀ K P x, IsDomainClass h a b c z P x → (e K).1 x = K P := by
  classical
  have hι := hX.isHandlebodyOf
  choose R hR hRx using exists_isTriplyPeriodicDomain (h := h) hT hι
  choose! y hy using fun P => exists_isDomainClass (h := h) (P := P) hT hι
  have hy' : ∀ {P x}, IsTriplyPeriodicDomain a b c z P → IsDomainClass h a b c z P x → y P = x :=
    fun hP hx => ((hy _ hP).eq_iff hT hι hx).2 fun _ _ => rfl
  have hK : ∀ (K : CharacteristicVector a b c z) {P x}, IsDomainClass h a b c z P x →
      K (R x) = K P := fun K P x hx => K.congr _ _ (hR x) (by
    obtain ⟨j, ζ, hP, -⟩ := hx
    exact ⟨_, _, _, hP⟩) (((hRx x).eq_iff hT hι hx).1 rfl)
  have hext : ∀ K K' : CharacteristicVector a b c z, (∀ P, K P = K' P) → K = K' := fun K K' hP => by
    cases K
    cases K'
    congr 1
    exact funext hP
  refine ⟨⟨fun K => ⟨AddMonoidHom.mk' (fun x => K (R x)) fun x x' => ?_, fun x => ?_⟩, fun κ =>
    ⟨fun P => if IsTriplyPeriodicDomain a b c z P then κ.1 (y P) else 0, fun P hP => if_neg hP,
      fun P P' hP hP' => ?_, fun P P' hP hP' he => ?_, fun P q hq => ?_⟩, fun K => ?_, fun κ => ?_⟩,
    fun K P x hx => hK K hx⟩
  · exact (hK K ((hRx x).add hT hι (hRx x'))).trans (K.map_add _ _ (hR x) (hR x'))
  · exact K.even_sub _ _
      ((hasIntersectionPairing_iff_intersectionForm hT hX hQ (hRx x) (hRx x)).2 rfl)
  · have h1 := (hy P hP).add hT hι (hy P' hP')
    have h2 : IsTriplyPeriodicDomain a b c z (P + P') := by
      obtain ⟨j, ζ, h2, -⟩ := h1
      exact ⟨_, _, _, h2⟩
    rw [if_pos h2, if_pos hP, if_pos hP', hy' h2 h1, map_add]
  · rw [if_pos hP, if_pos hP', ((hy P hP).eq_iff hT hι (hy P' hP')).2 he]
  · have hP : IsTriplyPeriodicDomain a b c z P := by
      obtain ⟨_, _, _, _, _, _, hP, -⟩ := hq
      exact ⟨_, _, _, hP⟩
    rw [if_pos hP, (hasIntersectionPairing_iff_intersectionForm hT hX hQ (hy P hP) (hy P hP)).1 hq]
    exact κ.2 (y P)
  · refine hext _ _ fun P => ?_
    by_cases hP : IsTriplyPeriodicDomain a b c z P
    · exact (if_pos hP).trans (hK K (hy P hP))
    · exact (if_neg hP).trans (K.eq_zero P hP).symm
  · refine Subtype.ext (AddMonoidHom.ext fun x => ?_)
    exact (if_pos (hR x)).trans (congrArg κ.1 (hy' (hR x) (hRx x)))

end FloerAnalysis
