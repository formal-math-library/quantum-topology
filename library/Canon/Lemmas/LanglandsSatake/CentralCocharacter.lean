import Canon.Lemmas.ClassicalLanglands.LoopQuotientSheaf.Descent
import Canon.Lemmas.LanglandsStatement.Satake.BoundaryBound
import Canon.Lemmas.LanglandsStatement.Satake.CellDimension
import Canon.Lemmas.LanglandsStatement.Satake.CellIntersectionCohomology
import Canon.Lemmas.LanglandsStatement.Satake.CellStrata
import Canon.Lemmas.LanglandsStatement.Satake.LongestArc

/-!
# The orbits of cocharacters orthogonal to the roots

For a dominant `l` the translations `t^l` and `t^(w l)`, `w` the longest element of the Weyl
group, lie in the orbit of `l`; if they coincide then `l` pairs to zero with every root.  For
such an `l` the orbit is a point.

## Main results

* `LanglandsSatake.exists_ne_grassmannianPoint_mem_arcOrbit`: two translations in the orbit,
  unless central.
* `LanglandsSatake.subsingleton_closure_arcOrbit`: a central orbit is a point.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology TopologicalSpace

universe u

namespace LanglandsSatake

open LanglandsStatement

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X)
include hG

omit hG [ConnectedSpace (PrimeSpectrum H)] [CharZero k] in
/-- The translation by a cocharacter lies in the closure of its orbit. -/
theorem grassmannianPoint_mem_closure_arcOrbit (l : X →+ ℤ) :
    P.grassmannianPoint l ∈ closure (P.arcOrbit l) :=
  subset_closure ⟨1, congrArg _ ((congrArg (· * _) (map_one _)).trans (one_mul _))⟩

/-- Unless a dominant cocharacter pairs to zero with all positive roots, a second translation
lies in its orbit. -/
theorem exists_ne_grassmannianPoint_mem_arcOrbit {l : X →+ ℤ} (hl : P.IsDominant l)
    (hne : ∃ α ∈ P.positiveRoots, l α ≠ 0) :
    ∃ m : X →+ ℤ, m ≠ l ∧ P.grassmannianPoint m ∈ P.arcOrbit l := by
  have := hG.1
  obtain ⟨a, w, hw, hρ, -⟩ := P.exists_longestArc hG
  refine ⟨w l, fun he => ?_, ⟨a, ?_⟩⟩
  · have h0 : l P.twoRho = 0 := by
      have := hρ l
      rw [he] at this
      omega
    have hfin := P.finite_positiveRoots
    rw [HopfAlgebra.BorelTorus.twoRho, l.map_finsum_mem _ hfin,
      finsum_mem_eq_finite_toFinset_sum _ hfin] at h0
    obtain ⟨α, hα, hα0⟩ := hne
    exact hα0 ((Finset.sum_eq_zero_iff_of_nonneg
      fun β hβ => hl β (hfin.mem_toFinset.1 hβ)).1 h0 α (hfin.mem_toFinset.2 hα))
  · rw [HopfAlgebra.BorelTorus.grassmannianPoint, hw l]
    refine ((loopQuotientPoint_eq_iff k H (CommAlgCat.of k k) _ _).2 ⟨a, ?_⟩).symm
    group

/-- Unless a dominant cocharacter pairs to zero with all positive roots, a second translation
lies in the closure of its orbit. -/
theorem exists_ne_grassmannianPoint_mem {l : X →+ ℤ} (hl : P.IsDominant l)
    (hne : ∃ α ∈ P.positiveRoots, l α ≠ 0) :
    ∃ m : X →+ ℤ, m ≠ l ∧ P.grassmannianPoint m ∈ closure (P.arcOrbit l) :=
  (exists_ne_grassmannianPoint_mem_arcOrbit hG P hl hne).imp
    fun _ => And.imp_right fun h => subset_closure h

omit hG [ConnectedSpace (PrimeSpectrum H)] [CharZero k] in
/-- A cocharacter orthogonal to the positive roots is dominant, and so is its negative. -/
theorem isDominant_neg_of_orthogonal {l : X →+ ℤ} (hl : ∀ α ∈ P.positiveRoots, l α = 0) :
    P.IsDominant l ∧ P.IsDominant (-l) :=
  ⟨fun α hα => (hl α hα).ge, fun α hα => by rw [AddMonoidHom.neg_apply, hl α hα, neg_zero]⟩

omit hG [ConnectedSpace (PrimeSpectrum H)] in
/-- A cocharacter orthogonal to the positive roots pairs to zero with `2ρ`. -/
theorem twoRho_eq_zero_of_orthogonal [Algebra.FiniteType k H]
    {l : X →+ ℤ} (hl : ∀ α ∈ P.positiveRoots, l α = 0) : l P.twoRho = 0 := by
  rw [HopfAlgebra.BorelTorus.twoRho, l.map_finsum_mem _ P.finite_positiveRoots]
  exact finsum_mem_eq_zero_of_forall_eq_zero hl

variable (ρ : MatrixRealisation k H) {N : ℕ}

/-- **The orbit of a cocharacter orthogonal to the roots is a point.** -/
theorem subsingleton_closure_arcOrbit {c : X →+ ℤ} (hc : ∀ α ∈ P.positiveRoots, c α = 0)
    (hb : ρ.IsBounded N (P.loopPoint c)) : (closure (P.arcOrbit c)).Subsingleton := by
  have := hG.1
  have hdom := (isDominant_neg_of_orthogonal P hc).1
  have hne := (ρ.schubertPoints_nonempty_iff P).2 hb
  have hdim := ρ.topologicalKrullDim_schubertVariety_le hG P hdom hne (d := 0)
    (by rw [twoRho_eq_zero_of_orthogonal P hc]; rfl)
  have hirr : IsIrreducible (ρ.schubertVariety P N c) :=
    ρ.closure_schubertCell hG P hdom ▸ (ρ.isIrreducible_schubertCell hG P hdom hb).closure
  have hone : ∀ x ∈ ρ.schubertVariety P N c, IsClosed {x} →
      ρ.schubertVariety P N c ⊆ {x} := by
    intro x hx hxc y hy
    by_contra hyx
    let e : Set ↥(ρ.schubertVariety P N c) := {⟨x, hx⟩}
    have he : IsClosed e := isClosed_induced_iff.2 ⟨{x}, hxc, by ext; simp [e, Subtype.ext_iff]⟩
    have hu : IsIrreducible (Set.univ : Set ↥(ρ.schubertVariety P N c)) := by
      refine ⟨⟨⟨x, hx⟩, trivial⟩, ?_⟩
      rintro _ _ ⟨U, hU, rfl⟩ ⟨V, hV, rfl⟩ ⟨u, -, hu⟩ ⟨v, -, hv⟩
      obtain ⟨z, hz, hzU, hzV⟩ := hirr.2 U V hU hV ⟨u, u.2, hu⟩ ⟨v, v.2, hv⟩
      exact ⟨⟨z, hz⟩, trivial, hzU, hzV⟩
    let a : IrreducibleCloseds ↥(ρ.schubertVariety P N c) := ⟨e, isIrreducible_singleton, he⟩
    let b : IrreducibleCloseds ↥(ρ.schubertVariety P N c) := ⟨Set.univ, hu, isClosed_univ⟩
    have hab : a < b := lt_of_le_of_ne (fun _ _ => trivial) fun h =>
      hyx (congrArg Subtype.val (((Set.ext_iff.1 (congrArg (fun Z : IrreducibleCloseds
        ↥(ρ.schubertVariety P N c) => (Z : Set ↥(ρ.schubertVariety P N c))) h) ⟨y, hy⟩).2
          trivial : (⟨y, hy⟩ : ↥(ρ.schubertVariety P N c)) ∈ e)))
    have h1 : ((1 : ℕ) : WithBot ℕ∞) ≤ ((0 : ℕ) : WithBot ℕ∞) :=
      (le_iSup_of_le (⟨1, ![a, b], fun i => by fin_cases i; exact hab⟩ :
        LTSeries (IrreducibleCloseds _)) le_rfl).trans hdim
    exact absurd (Nat.cast_le.1 h1) (by decide)
  intro y hy y' hy'
  obtain ⟨g, hg, rfl⟩ := ρ.exists_isBounded_of_mem_closure hG P hne hy
  obtain ⟨g', hg', rfl⟩ := ρ.exists_isBounded_of_mem_closure hG P hne hy'
  have hmem := (ρ.schubertVariety_inter_closedPoints hG P hne).superset ⟨g, ⟨hg, hy⟩, rfl⟩
  have hmem' := (ρ.schubertVariety_inter_closedPoints hG P hne).superset ⟨g', ⟨hg', hy'⟩, rfl⟩
  exact ((ρ.loopClosedPoint_eq_iff_class hG P hg' hg).1 (hone _ hmem.1 hmem.2 hmem'.1)).symm

end LanglandsSatake
