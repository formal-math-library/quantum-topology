/-
The points of the Azumaya locus with residue field the base field.
-/
import Canon.Lemmas.Checks.AzumayaLocus.IrreducibleForm

/-!
# Matrix quotients over the base field and the Azumaya locus

Let `A` be an algebra over a field `k`, with centre `Z` and PI-degree `D > 0`, and let `m` be a
maximal ideal of `Z`. The Azumaya locus compares the fibre of `A` at `m` with matrices over the
residue field `Z ⧸ m`. When the matrices are taken over `k` instead, the points that remain are
those of the locus with residue field `k`. Over an algebraically closed field `k` this makes no
difference if `Z` is of finite type.

## Main results

* `FurtherNotions.AzumayaLocus.surjective_algebraMap_quotient_iff`: the maximal ideals with residue
  field `k` are the kernels of the characters.
* `FurtherNotions.AzumayaLocus.exists_surjective_iff`: `A ⧸ m A` is the algebra of `D × D` matrices
  over `k` exactly when `m` lies in the Azumaya locus and has residue field `k`.
-/

namespace FurtherNotions.AzumayaLocus

variable (k : Type*) [Field k]

/-- A maximal ideal of a commutative `k`-algebra has residue field `k` exactly when it is the kernel
of a character. -/
theorem surjective_algebraMap_quotient_iff {Z : Type*} [CommRing Z] [Algebra k Z]
    (m : MaximalSpectrum Z) :
    Function.Surjective (algebraMap k (Z ⧸ m.asIdeal)) ↔ ∃ τ, AlgHom.kerMaximal k Z τ = m := by
  refine ⟨fun h => ?_, ?_⟩
  · have := Ideal.Quotient.nontrivial_iff.2 m.isMaximal.ne_top
    let σ := AlgEquiv.ofBijective (Algebra.ofId k (Z ⧸ m.asIdeal))
      ⟨(algebraMap k (Z ⧸ m.asIdeal)).injective, h⟩
    refine ⟨(σ.symm : (Z ⧸ m.asIdeal) →ₐ[k] k).comp (Ideal.Quotient.mkₐ k m.asIdeal), ?_⟩
    refine MaximalSpectrum.ext (Ideal.ext fun z => ?_)
    change σ.symm (Ideal.Quotient.mk m.asIdeal z) = 0 ↔ _
    rw [map_eq_zero_iff _ σ.symm.injective, Ideal.Quotient.eq_zero_iff_mem]
  · rintro ⟨τ, rfl⟩
    exact (AlgHom.bijective_algebraMap_quotient_ker k τ).2

variable {A : Type*} [Ring A] [Algebra k A]

/-- Let `D > 0` be the PI-degree of `A` and `m` a maximal ideal of its centre. The quotient of `A`
by the ideal that `m` generates is the algebra of `D × D` matrices over `k` exactly when `m` lies in
the Azumaya locus of `A` and has residue field `k`. -/
theorem exists_surjective_iff (hD : Ring.piDegreeB A ≠ 0)
    (m : MaximalSpectrum (Subalgebra.center k A)) :
    (∃ ρ : A →ₐ[k] Matrix (Fin (Ring.piDegreeB A)) (Fin (Ring.piDegreeB A)) k,
      Function.Surjective ρ ∧
        RingHom.ker (ρ : A →+* Matrix (Fin (Ring.piDegreeB A)) (Fin (Ring.piDegreeB A)) k) =
          Ideal.span ((↑) '' (m.asIdeal : Set (Subalgebra.center k A)))) ↔
      m ∈ Algebra.azumayaLocus k A ∧
        Function.Surjective (algebraMap k (Subalgebra.center k A ⧸ m.asIdeal)) := by
  refine ⟨fun h => ?_, fun ⟨hm, hs⟩ => ?_⟩
  · suffices hs : Function.Surjective (algebraMap k (Subalgebra.center k A ⧸ m.asIdeal)) by
      refine ⟨?_, hs⟩
      obtain ⟨τ, rfl⟩ := (surjective_algebraMap_quotient_iff k m).1 hs
      exact (Checks.AzumayaLocus.kerMaximal_mem_azumayaLocus_iff k τ).2 h
    obtain ⟨ρ, hρ, hker⟩ := h
    have : NeZero (Ring.piDegreeB A) := ⟨hD⟩
    have h0 : ∀ z ∈ m.asIdeal, ρ z = 0 := fun z hz =>
      hker.ge (Ideal.subset_span ⟨z, hz, rfl⟩)
    intro q
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨c, hc⟩ : ρ z ∈ Set.range (Matrix.scalar _) :=
      Matrix.mem_range_scalar_iff_commute_single'.2 fun i j => by
        obtain ⟨a, ha⟩ := hρ (Matrix.single i j 1)
        have hz : Commute a (z : A) := Subalgebra.mem_center_iff.1 z.2 a
        exact ha ▸ hz.map ρ
    have h1 : ρ (algebraMap k (Subalgebra.center k A) c - z : Subalgebra.center k A) = 0 :=
      (map_sub ρ (algebraMap k A c) z).trans
        (sub_eq_zero.2 ((ρ.commutes c).trans ((Matrix.algebraMap_eq_diagonal c).trans hc)))
    refine ⟨c, Ideal.Quotient.eq.2 ?_⟩
    by_contra hz
    obtain ⟨b, a, ha, hab⟩ := m.isMaximal.exists_inv hz
    have h2 : ρ (b * (algebraMap k (Subalgebra.center k A) c - z : Subalgebra.center k A) + a) =
        ρ 1 := congrArg (fun t : Subalgebra.center k A => ρ t) hab
    rw [map_add, map_mul, h1, h0 a ha, mul_zero, add_zero, map_one] at h2
    exact zero_ne_one h2
  · obtain ⟨τ, rfl⟩ := (surjective_algebraMap_quotient_iff k m).1 hs
    exact (Checks.AzumayaLocus.kerMaximal_mem_azumayaLocus_iff k τ).1 hm

end FurtherNotions.AzumayaLocus
