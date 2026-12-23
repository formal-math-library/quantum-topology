/-
The completed algebra of trivalent graphs as the inverse limit of the truncated ones.
-/
import Canon.Lemmas.SharedLemmasB.TrivalentDegrees
import Canon.Lemmas.Jacobi.Truncation
import Canon.Lemmas.RingTheory.GradedCompletion.InverseLimit

/-!
# The completed algebra of trivalent graphs is an inverse limit

* `Jacobi.Space.isInternal_degreePart`: the degree is a grading of the algebra `A(∅)`.
* `Jacobi.Space.Completed.exists_algHom_existsUnique`: the completed algebra is the inverse limit of
  the truncated algebras `A(∅)/D_{>n}`.
-/

noncomputable section

namespace Jacobi.Space

variable (R : Type*) [CommRing R]

/-- A graph without legs lies in the part whose degree is half the number of its vertices. -/
theorem exists_of_mem_degreePart (n : ℕ) (D : Diagram (Fin n) Empty) :
    ∃ d, n = 2 * d ∧ of R n D ∈ degreePart R d := by
  obtain ⟨d, hd⟩ := SharedLemmasB.TrivalentDegrees.even_card D
  obtain rfl : n = 2 * d := hd.trans (two_mul d).symm
  exact ⟨d, rfl, of_mem_trivalentPart R _ D⟩

/-- **The degree is a grading** of the algebra of trivalent graphs. -/
theorem isInternal_degreePart : DirectSum.IsInternal (degreePart R) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun d => Submodule.disjoint_def.2 fun x hx hx' => ?_, eq_top_iff.2 fun x _ => ?_⟩
  · have h : (⨆ e, ⨆ (_ : e ≠ d), degreePart R e) ≤
        LinearMap.ker (vertexProj R Empty (2 * d)) := iSup₂_le fun e he x hx =>
      LinearMap.mem_ker.2 (vertexProj_of_mem_ne R (by omega : 2 * e ≠ 2 * d) hx)
    exact (vertexProj_of_mem R (2 * d) hx).symm.trans (LinearMap.mem_ker.1 (h hx'))
  · induction x using Space.induction_on with
    | h0 => exact zero_mem _
    | hof n D =>
      obtain ⟨d, -, hD⟩ := exists_of_mem_degreePart R n D
      exact Submodule.mem_iSup_of_mem d hD
    | hadd x y hx hy => exact add_mem (hx trivial) (hy trivial)
    | hsmul r x hx => exact Submodule.smul_mem _ r (hx trivial)

/-- The elements that vanish in `A(∅)/D_{>n}` are those of degree greater than `n`. -/
theorem Truncated.mk_eq_zero_iff_mem_iSup (n : ℕ) (x : Space R Empty) :
    Truncated.mk R n x = 0 ↔ x ∈ ⨆ d > n, degreePart R d := by
  constructor
  · intro h
    have h : x ∈ vertexGT R (2 * n) := Ideal.Quotient.eq_zero_iff_mem.1 h
    refine Submodule.span_le.2 ?_ ((mem_vertexGT_iff R _ x).1 h)
    rintro _ ⟨m, hm, D, rfl⟩
    obtain ⟨d, rfl, hD⟩ := exists_of_mem_degreePart R m D
    exact Submodule.mem_iSup_of_mem d (Submodule.mem_iSup_of_mem (by omega) hD)
  · intro h
    exact (iSup₂_le fun d hd y hy => LinearMap.mem_ker.2 (Truncated.mk_eq_zero_of_mem R
      (by omega : 2 * n < 2 * d) hy) :
        ⨆ d > n, degreePart R d ≤ LinearMap.ker (Truncated.mk R n).toLinearMap) h

/-- **The completed algebra of trivalent graphs is the inverse limit** of the truncated algebras
`A(∅)/D_{>n}`: the formal series of graphs cut after degree `n` map to them as algebras, and every
compatible sequence of elements comes from exactly one formal series. -/
theorem Completed.exists_algHom_existsUnique :
    ∃ (t : ∀ n, Truncated R (n + 1) →ₐ[R] Truncated R n)
      (π : ∀ n, Completed R →ₐ[R] Truncated R n),
      (∀ n x, t n (Truncated.mk R (n + 1) x) = Truncated.mk R n x) ∧
      (∀ n x, π n x = Truncated.mk R n (∑ d ∈ Finset.range (n + 1),
        GradedCompletion.component (degreePart R) d x)) ∧
      ∀ y : ∀ n, Truncated R n, (∀ n, t n (y (n + 1)) = y n) → ∃! x, ∀ n, π n x = y n := by
  have hle : ∀ n, degreeGT R (n + 1) ≤ degreeGT R n := fun n =>
    Ideal.span_mono fun _ ⟨m, hm, h⟩ => ⟨m, by omega, h⟩
  obtain ⟨π, hπ⟩ := GradedCompletion.exists_algHom_existsUnique (isInternal_degreePart R)
    (Truncated.mk R) (fun n => Ideal.Quotient.mkₐ_surjective R (degreeGT R n))
    (Truncated.mk_eq_zero_iff_mem_iSup R) (fun n => Ideal.Quotient.factorₐ R (hle n))
    fun _ _ => rfl
  exact ⟨_, π, fun _ _ => rfl, hπ⟩

end Jacobi.Space

end
