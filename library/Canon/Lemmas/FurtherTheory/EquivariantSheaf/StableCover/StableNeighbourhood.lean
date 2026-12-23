import Canon.Lemmas.FurtherTheory.EquivariantSheaf.StableCover.HomogeneousEquation
import Canon.Lemmas.FurtherTheory.EquivariantSheaf.StableCover.LocalEquation
import Canon.Lemmas.FurtherTheory.EquivariantSheaf.StableCover.StableLocus

/-!
# Small stable affine neighbourhoods

Let the multiplicative group act on a smooth separated scheme over the complex numbers. A point of a
stable affine open has a small stable affine neighbourhood that meets each of finitely many stable
affine opens in the locus where one function does not vanish.

## Main results

* `FurtherTheory.EquivariantSheaf.exists_stable_basicOpen`
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmoothLifting
open LaurentPolynomial LaurentCoaction

noncomputable section

namespace FurtherTheory.EquivariantSheaf

variable {X : Over (Spec (.of ℂ))} [ModObj multiplicativeGroup X] {U : X.left.Opens}

/-- **Small stable affine neighbourhoods**: a point of a stable affine open `U` lies in the locus
where a function `f` on `U` does not vanish, stable as well, in which each of the given stable
affine opens is the locus where one function does not vanish. -/
theorem exists_stable_basicOpen [Smooth X.hom] [IsSeparated X.hom] (hU : IsAffineOpen U)
    (hs : IsStableOpen multiplicativeGroup U) {ι : Type*} [Finite ι] (V : ι → X.left.Opens)
    (hV : ∀ i, IsAffineOpen (V i)) (hVs : ∀ i, IsStableOpen multiplicativeGroup (V i))
    {y : X.left} (hy : y ∈ U) : ∃ f : Γ(X.left, U), y ∈ X.left.basicOpen f ∧
      IsStableOpen multiplicativeGroup (X.left.basicOpen f) ∧
        ∀ i, ∃ g : Γ(X.left, X.left.basicOpen f),
          X.left.basicOpen g = X.left.basicOpen f ⊓ V i := by
  have hsep : IsSeparated (terminal.from X.left) := by
    rw [← terminal.comp_from X.hom]
    infer_instance
  let A := Functions X.hom U
  have hsm : Algebra.Smooth ℂ A := smooth_functions hU
  let a := affineCoaction (stableAction hU hs)
  have ha : IsCoaction a := isCoaction_affineCoaction _ (stableAction_affineOver hU hs)
  obtain ⟨p, rfl⟩ : ∃ p : PrimeSpectrum A, hU.fromSpec p = y := hU.range_fromSpec.ge hy
  have key (i : ι) : ∃ (e : ℤ) (g : A), g ∈ piece a e ∧ g ∉ p.asIdeal ∧ ∃ f : A,
      X.left.basicOpen (U := U) f ≤ V i ∧ ∀ x : A, X.left.basicOpen (U := U) x ≤ V i →
        ∃ c, g * x = c * f := by
    let _ : Algebra ℂ Γ(X.left, U) := inferInstanceAs (Algebra ℂ A)
    have : Algebra.Smooth ℂ Γ(X.left, U) := hsm
    let q : Ideal Γ(X.left, U) := p.asIdeal
    have : q.IsPrime := p.isPrime
    obtain ⟨g, hg, f, hf, h⟩ := exists_localEquation hU ℂ ((hV i).inf hU) q
    have mem := mem_vanishingIdeal_compl_iff (V i) ⟨U, hU⟩
    obtain ⟨-, f', -, hf', e, g', hg', hg'p, h'⟩ := exists_homogeneous_equation ha
      (fun r hr d => (mem _).2 (basicOpen_coeff_le hU hs (hVs i) ((mem r).1 hr) d))
      ((mem f).2 hf) hg fun x hx => h x ((mem x).1 hx)
    exact ⟨e, g', hg', hg'p, f', (mem f').1 hf', fun x hx => h' x ((mem x).2 hx)⟩
  choose e g hg hgp f hf h using key
  have := Fintype.ofFinite ι
  let b : A := ∏ i, g i
  have hb : b ∈ piece a (∑ i, e i) := SetLike.prod_mem_graded _ _ _ fun i _ => hg i
  have hbp : b ∉ p.asIdeal := fun hq => by
    obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.1 hq
    exact hgp i hi
  refine ⟨b, ?_, isStableOpen_basicOpen hU hs hb, fun i =>
    ⟨X.left.presheaf.map (homOfLE (X.left.basicOpen_le (U := U) b)).op (f i), ?_⟩⟩
  · exact (hU.fromSpec_preimage_basicOpen b).ge hbp
  · exact basicOpen_map_eq_inf hU (Finset.dvd_prod_of_mem g (Finset.mem_univ i)) (hf i) (h i)

end FurtherTheory.EquivariantSheaf
