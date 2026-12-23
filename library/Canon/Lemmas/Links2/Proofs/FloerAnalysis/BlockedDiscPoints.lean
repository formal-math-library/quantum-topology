import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SignedEnds
import Canon.Published2.IndexOneDisks

/-!
# The discs of the blocked differential

The blocked differential of the proofs counts the discs of Maslov index one that avoid the
basepoints `w` of a multi-diagram and the points of a finite set `z`. For two different families of
circles these are the official unparametrised disks of Maslov index one with multiplicity zero at
all basepoints, for the basepoints `w` followed by the points of `z`. If the two families are the
same, the latter are those discs whose class has no second Maslov index.

## Main results

* `Published2.Links.FloerAnalysis.exists_blockedDiscPoints_equiv`: the discs agree for two different
  families.
* `Published2.Links.FloerAnalysis.exists_blockedDiscPoints_subtype_equiv`: the comparison for all
  families.
-/

open Set HeegaardFloer FloerAnalysis
open scoped Manifold

namespace Published2.Links.FloerAnalysis

variable {n l : ℕ} {D : MultiDiagram n} {i j : Fin n} {z : Finset D.Surface} {v : Fin l → D.Surface}

/-- For any two families of circles, equal or not, and every list `v` of the points of the finite
set `z`, the unparametrised disks of Maslov index one with multiplicity zero at the basepoints `w`
and at the points `v` are the blocked discs whose class has no second Maslov index, with the same
classes and orbits. -/
theorem exists_blockedDiscPoints_subtype_equiv (hv : range v = z)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (x y : D.Generator i j) :
    ∃ e : {p : FarFloer.Signs.BlockedDiscPoints z J x y //
        ∀ μ, IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) p.1.1.1 μ → μ = 1} ≃
          IndexOneDisks.DisksOver (range ∘ D.curve i) (range ∘ D.curve j) J (Fin.append D.w v)
            x.1 y.1 0,
      ∀ p, (e p).1.1 = p.1.1.1.1 ∧ Subtype.val (e p).2 = p.1.1.2.1 := by
  have hz (φ : D.DiscClass x y) : (∀ u ∈ z, ∀ m,
      IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve j) u φ m ↔ m = 0) ↔
        ∀ k m, IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve j) (v k) φ m ↔ m = 0 := by
    simp [← Finset.mem_coe, ← hv]
  refine ⟨{
    toFun := fun p =>
      ⟨⟨p.1.1.1.1, fun μ => ⟨p.2 μ, fun h => h ▸ p.1.1.1.2.2⟩, fun k => ?_⟩, p.1.1.2⟩
    invFun := fun p => ⟨⟨⟨⟨p.1.1, fun k => ?_, (p.1.2.1 1).2 rfl⟩, p.2⟩, (hz _).2 fun k => ?_⟩,
      fun μ => (p.1.2.1 μ).1⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }, fun _ => ⟨rfl, rfl⟩⟩
  · refine k.addCases (fun k => ?_) fun k => ?_
    · rw [Fin.append_left]
      exact p.1.1.1.2.1 k
    · rw [Fin.append_right]
      exact (hz _).1 p.1.2 k
  · have := p.1.2.2 (k.castAdd l)
    rwa [Fin.append_left] at this
  · have := p.1.2.2 (k.natAdd _)
    rwa [Fin.append_right] at this

/-- **The blocked discs agree.** For two different families of circles and every list `v` of the
points of the finite set `z`, the discs that the blocked differential counts are the unparametrised
disks of Maslov index one with multiplicity zero at the basepoints `w` and at the points `v`, with
the same classes and orbits. -/
theorem exists_blockedDiscPoints_equiv (hij : i ≠ j) (hv : range v = z)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (x y : D.Generator i j) :
    ∃ e : FarFloer.Signs.BlockedDiscPoints z J x y ≃
        IndexOneDisks.DisksOver (range ∘ D.curve i) (range ∘ D.curve j) J (Fin.append D.w v)
          x.1 y.1 0,
      ∀ p, (e p).1.1 = p.1.1.1 ∧ Subtype.val (e p).2 = p.1.2.1 := by
  obtain ⟨e, he⟩ := exists_blockedDiscPoints_subtype_equiv hv J x y
  refine ⟨(Equiv.subtypeUnivEquiv fun p μ hμ => ?_).symm.trans e, fun p => he _⟩
  exact (DiagramClasses.existsUnique_hasClassMaslovIndex (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.transverse i j hij) p.1.1.1).unique hμ p.1.1.2.2

end Published2.Links.FloerAnalysis
