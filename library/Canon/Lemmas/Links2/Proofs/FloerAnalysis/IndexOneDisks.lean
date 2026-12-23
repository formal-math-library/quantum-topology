/-
The discs that the proofs on the minus differential count are the rigid disks of Heegaard Floer
homology.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Differential
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Published2.IndexOneDisks

/-!
# Holomorphic disks of Maslov index one

The proofs count discs up to translation in the symmetric product of a surface: the discs in the
classes that have one as a Maslov index, and those with given multiplicities at the basepoints.
With prescribed multiplicities their discs are the rigid disks of the differential, whatever the
curves.  Without them the proofs' discs are the rigid disks as soon as every class has only one
Maslov index, so for transverse closed curves; in general the rigid disks are the proofs' discs in
the classes with no second index.

## Main results

* `Published2.Links.IndexOneDisks.exists_equiv_disksOver`: the discs that give one monomial.
* `Published2.Links.IndexOneDisks.exists_equiv_disks`: the discs of index one, for crossing
  families of closed curves.
* `Published2.Links.IndexOneDisks.exists_equiv_subtype`: the discs of index one, for any curves.
-/

open scoped Manifold

open FloerAnalysis.MinusDifferential HeegaardFloer HeegaardFloer.CurveFamily

namespace Published2.Links.IndexOneDisks

open Published2.IndexOneDisks

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d l : ℕ}
  (J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  (x y : SymmetricProductSpace S d)

/-- The discs that the proofs count for the monomial with exponents `k` are the unparametrised
disks of Maslov index one with multiplicities `k`: the two families correspond, with the same
homotopy classes and the same orbits of holomorphic maps. -/
theorem exists_equiv_disksOver (a b : Fin d → Set S) (w : Fin l → S) (k : Fin l →₀ ℕ) :
    ∃ e : Discs SymmetricProductSpace.mk a b w J k x y ≃ DisksOver a b J w x y k,
      ∀ p, (e p).1.1 = p.1.1 ∧ Subtype.val (e p).2 = p.2.1 :=
  ⟨{  toFun := fun p => ⟨⟨p.1.1, fun μ => ⟨p.1.2.2.1 μ, fun h => h ▸ p.1.2.1⟩, p.1.2.2.2⟩, p.2⟩
      invFun := fun p => ⟨⟨p.1.1, (p.1.2.1 1).2 rfl, fun μ => (p.1.2.1 μ).1, p.1.2.2⟩, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }, fun _ => ⟨rfl, rfl⟩⟩

/-- The unparametrised disks of Maslov index one are the discs of index one of the proofs whose
class has no second Maslov index, with the same classes and orbits, for any two families of
subsets of the surface. -/
theorem exists_equiv_subtype (a b : Fin d → Set S) :
    ∃ e : {p : IndexOneDiscs SymmetricProductSpace.mk a b J x y //
        ∀ μ, IsMaslovIndex a b p.1.1 μ → μ = 1} ≃ Disks a b J x y,
      ∀ p, (e p).1.1 = p.1.1.1 ∧ Subtype.val (e p).2 = p.1.2.1 :=
  ⟨{  toFun := fun p => ⟨⟨p.1.1.1, fun μ => ⟨p.2 μ, fun h => h ▸ p.1.1.2⟩⟩, p.1.2⟩
      invFun := fun p => ⟨⟨⟨p.1.1, (p.1.2 1).2 rfl⟩, p.2⟩, fun μ => (p.1.2 μ).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }, fun _ => ⟨rfl, rfl⟩⟩

/-- For two crossing families of closed curves on a Riemann surface the discs of index one of the
proofs are the unparametrised disks of Maslov index one, with the same classes and orbits. -/
theorem exists_equiv_disks {a b : Fin d → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Crosses a b) :
    ∃ e : IndexOneDiscs SymmetricProductSpace.mk (fun k => Set.range (a k))
        (fun k => Set.range (b k)) J x y ≃
          Disks (fun k => Set.range (a k)) (fun k => Set.range (b k)) J x y,
      ∀ p, (e p).1.1 = p.1.1 ∧ Subtype.val (e p).2 = p.2.1 := by
  obtain ⟨e, he⟩ := exists_equiv_subtype J x y (fun k => Set.range (a k)) fun k => Set.range (b k)
  refine ⟨(Equiv.subtypeUnivEquiv fun p μ hμ => ?_).symm.trans e, fun p => he _⟩
  exact (DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab p.1.1).unique hμ p.1.2

end Published2.Links.IndexOneDisks
