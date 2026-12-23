import Canon.DerivedGeometry.DG.Perfect
import Canon.Lemmas.DerivedGeometry.AffineOpenPoints
import Canon.Lemmas.DerivedGeometry.ToDeRham
import Canon.Lemmas.DerivedGeometry.ZariskiOpenEdges
import Canon.Lemmas.FurtherTheory.DerivedGeometry.PerfectQC.NilpotentLocus
import Canon.Lemmas.InfinityCat.FullyFaithfulEdges
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Affine opens of a formal completion

The formal completion of the line at the origin is a derived stack with a point over a field, and
its affine opens are empty: a fixed power of the coordinate would vanish on such an open, which
would contain the spectra of all truncated polynomial algebras.  So it is no derived scheme.

## Main results

* `DerivedGeometry.FurtherTheory.subsingleton_of_isAffineOpenPoint_completion`.
* `DerivedGeometry.FurtherTheory.isField_completionPoint`.
* `DerivedGeometry.FurtherTheory.isPerfectOfTorAmplitude_of_subsingleton`: over an algebra without
  components every dg module is perfect.
-/

universe u v

open CategoryTheory Simplicial Opposite SSet InfinityCat Polynomial

noncomputable section

namespace DerivedGeometry.FurtherTheory

/-- The completion of the line at the origin, over the line. -/
abbrev lineCompletion : Prestack.{0} ℚ[X] :=
  nilpotentLocus (X : ℚ[X])

/-- The truncated polynomial algebra `ℚ[X] / X ^ n`. -/
abbrev truncated (n : ℕ) : CommAlgCat.{0} ℚ[X] :=
  CommAlgCat.of ℚ[X] (ℚ[X] ⧸ Ideal.span {(X : ℚ[X]) ^ n})

/-- The coordinate is nilpotent there. -/
theorem isNilpotent_truncated (n : ℕ) : IsNilpotent (algebraMap ℚ[X] (truncated n) X) :=
  ⟨n, (map_pow _ _ _).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _))⟩

/-- The spectrum of a truncated polynomial algebra has at most one point. -/
theorem subsingleton_primeSpectrum_truncated (n : ℕ) :
    Subsingleton (PrimeSpectrum (truncated n)) := by
  have key : ∀ (p : PrimeSpectrum (truncated n)) (f : ℚ[X]),
      algebraMap ℚ[X] (truncated n) f ∈ p.asIdeal ↔ f.coeff 0 = 0 := by
    intro p f
    have hX : algebraMap ℚ[X] (truncated n) (f.divX * X) ∈ p.asIdeal := by
      rw [map_mul]
      exact Ideal.mul_mem_left _ _ (nilpotent_iff_mem_prime.1 (isNilpotent_truncated n) _ p.isPrime)
    rw [← f.divX_mul_X_add, map_add, Ideal.add_mem_iff_right _ hX]
    simp only [coeff_add, mul_coeff_zero, coeff_X_zero, mul_zero, coeff_C_zero, zero_add]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra h0
      exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h
        (((Ne.isUnit h0).map C).map (algebraMap ℚ[X] (truncated n))))
    · rw [h, map_zero, map_zero]
      exact zero_mem _
  refine ⟨fun p q => PrimeSpectrum.ext (Ideal.ext fun a => ?_)⟩
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact (key p f).trans (key q f).symm

/-- Powers below the truncation do not vanish. -/
theorem algebraMap_truncated_ne_zero (n : ℕ) :
    algebraMap ℚ[X] (truncated (n + 1)) X ^ n ≠ 0 := by
  intro h
  have h' : (X : ℚ[X]) ^ (n + 1) ∣ X ^ n := Ideal.mem_span_singleton.1
    (Ideal.Quotient.eq_zero_iff_mem.1 ((map_pow (algebraMap ℚ[X] (truncated (n + 1))) X n).trans h))
  exact absurd ((pow_dvd_pow_iff X_ne_zero not_isUnit_X).1 h') (by omega)

/-- They map to every algebra in which a lower power vanishes. -/
theorem nonempty_truncated_hom {R : CommAlgCat.{0} ℚ[X]} {n : ℕ}
    (h : algebraMap ℚ[X] R X ^ n = 0) : Nonempty (truncated (n + 1) ⟶ R) :=
  ⟨CommAlgCat.ofHom (Ideal.Quotient.liftₐ _ (Algebra.ofId ℚ[X] R) fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
    rw [map_mul, map_pow, pow_succ, Algebra.ofId_apply, h, zero_mul, zero_mul])⟩

/-- The point of the completion over an algebra in which the coordinate is nilpotent. -/
abbrev completionPoint (R : CommAlgCat.{0} ℚ[X]) (h : IsNilpotent (algebraMap ℚ[X] R X)) :
    lineCompletion.points _⦋0⦌ :=
  ⟨AffineOpenPoints.discrete R, (vertex_mem_fullSubcomplex_iff _).2
    (isNilpotent_algebraMap_of_hom _ (piZeroOfAlgebraIso R).inv h)⟩

/-- The first truncation is a field. -/
theorem isField_truncated_one : IsField (truncated 1) := by
  have : (Ideal.span {(X : ℚ[X]) ^ 1}).IsMaximal := by
    rw [pow_one]
    exact PrincipalIdealRing.isMaximal_of_irreducible irreducible_X
  exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1 this

/-- The components at the point over a field are a field. -/
theorem isField_completionPoint {R : CommAlgCat.{0} ℚ[X]} (h : IsNilpotent (algebraMap ℚ[X] R X))
    (hR : IsField R) : IsField (pointRing (animatedAlgebras.piZero ℚ[X]) lineCompletion.proj
      (completionPoint R h)) := by
  obtain ⟨E⟩ := AffineOpenPoints.nonempty_algEquiv_of_proj_eq lineCompletion (completionPoint R h)
    R rfl
  exact MulEquiv.isField hR E.toRingEquiv.toMulEquiv

/-- **The affine opens of the completion are empty.** -/
theorem subsingleton_of_isAffineOpenPoint_completion {y : lineCompletion.points _⦋0⦌}
    (hy : Prestack.IsAffineOpenPoint lineCompletion y) :
    Subsingleton (pointRing (animatedAlgebras.piZero ℚ[X]) lineCompletion.proj y) := by
  by_contra hne
  have := not_subsingleton_iff_nontrivial.1 hne
  obtain ⟨P, hP, hmem, hinit⟩ := hy
  have hyP := (vertex_mem_fullSubcomplex_iff _).1 hmem
  let π := animatedAlgebras.piZero ℚ[X]
  let R : CommAlgCat.{0} ℚ[X] := pointRing π lineCompletion.proj y
  have hR : IsNilpotent (algebraMap ℚ[X] R X) := (vertex_mem_fullSubcomplex_iff _).1 y.2
  obtain ⟨n, hn⟩ := id hR
  let w : lineCompletion.points _⦋0⦌ := completionPoint R hR
  let z : lineCompletion.points _⦋0⦌ :=
    completionPoint (truncated (n + 1)) (isNilpotent_truncated _)
  obtain ⟨adj⟩ := nonempty_adjunction_piZero ℚ[X]
  have u : Edge (X := animatedAlgebras ℚ[X]) y.1 (AffineOpenPoints.discrete R) := by
    have e : Edge (X := animatedAlgebras ℚ[X]) y.1 ((animatedAlgebras.ofAlgebraFunctor ℚ[X]).app _
      ((animatedAlgebras.piZero ℚ[X]).app _ y.1)) :=
        MapEdge.component adj.unit adj.ι₀_unit adj.ι₁_unit y.1
    rwa [show (animatedAlgebras.piZero ℚ[X]).app _ y.1 = algebraNerveVertex R from
      ComposableArrows.ext₀ rfl] at e
  obtain ⟨f⟩ := nonempty_truncated_hom hn
  obtain ⟨e, -⟩ := exists_map_ι_eq (x := y) (y := w) u
  obtain ⟨e', -⟩ := exists_map_ι_eq (x := z) (y := w)
    ((nerve.edgeMk f).map (animatedAlgebras.ofAlgebraFunctor ℚ[X]))
  have hwP : w ∈ P := hP.mem_of_edge e hyP
  obtain ⟨E⟩ := AffineOpenPoints.nonempty_algEquiv_of_proj_eq lineCompletion w R rfl
  obtain ⟨E'⟩ := AffineOpenPoints.nonempty_algEquiv_of_proj_eq lineCompletion z
    (truncated (n + 1)) rfl
  have : Nontrivial (pointRing π lineCompletion.proj w) := E.toEquiv.nontrivial
  have : Subsingleton (PrimeSpectrum (pointRing π lineCompletion.proj z)) :=
    @Equiv.subsingleton _ _ (PrimeSpectrum.comapEquiv E'.toRingEquiv).toEquiv
      (subsingleton_primeSpectrum_truncated (n + 1))
  have hzP : z ∈ P := AffineOpenPoints.mem_of_subsingleton_spectrum _ _ hP hwP e' (Edge.id z)
  obtain ⟨g⟩ := hinit.nonempty_edge ⟨z, (vertex_mem_fullSubcomplex_iff _).2 hzP⟩
  let φ : R →ₐ[ℚ[X]] truncated (n + 1) := E'.toAlgHom.comp
    (pointMap π lineCompletion.proj (g.map (InfinityCat.fullSubcomplex _ P).ι)).hom
  exact algebraMap_truncated_ne_zero n ((congrArg (· ^ n) (φ.commutes X).symm).trans
    ((map_pow φ _ n).symm.trans ((congrArg φ hn).trans (map_zero φ))))

section Acyclic

variable {k : Type v} [CommRing k] {A : CommDGAlgCat.{u} k} [Subsingleton A.zeroHomology]
  (M : DGModule A.obj)

/-- Over a dg algebra without components every dg module is acyclic. -/
theorem homologyVanishes_of_subsingleton (n : ℤ) : M.HomologyVanishes n := fun z hz => by
  obtain ⟨h, hh, hd⟩ := Ideal.Quotient.eq_zero_iff_mem.1
    (Subsingleton.elim (A.toZeroHomology 1) 0)
  refine ⟨h • z, add_comm (1 : ℤ) n ▸ M.smul_mem hh hz.1, ?_⟩
  rw [M.d_smul z hh, hd, (hz.2 : M.d z = 0), smul_zero, smul_zero, add_zero]
  exact one_smul _ z

/-- Over a dg algebra without components every dg module is perfect, of any Tor amplitude. -/
theorem isPerfectOfTorAmplitude_of_subsingleton (a b : ℤ) : M.IsPerfectOfTorAmplitude a b := by
  let Q : SemifreeModule A.obj := SemifreeModule.free A.obj fun e : PEmpty.{u + 1} => e.elim
  have hQ : ∀ x : Q.toDGModule.carrier, x = 0 := fun x => Finsupp.ext fun e : PEmpty => e.elim
  refine ⟨Q, ⟨0, zero_mem _, fun n => ⟨fun y hy => ⟨0, zero_mem _, ?_⟩, fun x _ _ => ?_⟩⟩,
    ⟨Q, inferInstanceAs (Finite PEmpty), 0, zero_mem _, 0, zero_mem _, ?_⟩, fun B φ _ n _ x _ => ?_⟩
  · refine QuotientAddGroup.eq.2 ?_
    rw [AddMonoidHom.zero_apply, neg_zero, zero_add]
    exact homologyVanishes_of_subsingleton M n hy
  · rw [hQ x]
    exact zero_mem _
  · rw [show AddMonoidHom.id Q.toDGModule.carrier - _ = 0 from
      AddMonoidHom.ext fun x => (hQ _).trans (hQ _).symm]
    exact zero_mem _
  · rw [show x = 0 from Finsupp.ext fun e : PEmpty => e.elim]
    exact zero_mem _

end Acyclic

end DerivedGeometry.FurtherTheory

end
