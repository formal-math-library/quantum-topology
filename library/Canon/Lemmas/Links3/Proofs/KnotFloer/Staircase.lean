import Canon.FloerAnalysis.HatSurgeryComplex
import Canon.Lemmas.FloerAnalysis.ALG.KnotComplexStaircase
import Canon.Lemmas.KnotFloer.SurgeryFormula.InfinityMap
import Canon.Lemmas.KnotFloer.SurgeryFormula.SwapNormalisation
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.LSpaceEndgame

/-!
# Staircases of a knot are knot complexes with hooks of rank one

`IsStaircaseOf K D A M` speaks of a differential `D` of the full complex and asks that the
homology of every hook `max (i, j - s) = 0` be one-dimensional and that the line `i = 0` be a model
of the hat grid complexes of `K`. Such a differential is that of exactly one knot complex `C`, and
the ranks asked are those of `FloerAnalysis.hatSurgeryHomology C s`. The line `i = 0` is the
complex `KnotFloer.region C {(i, j) | i = 0}`.

## Main results

* `Published3.Links.isStaircaseOf_iff_finrank_hatSurgeryHomology`
* `Published3.Links.isStaircaseOf_iff_existsUnique_knotComplex`
* `Published3.Links.exists_equiv_region_knotColumn`
-/

open scoped Manifold ContDiff
open KnotFloer Finsupp Module
open FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

namespace Published3.Links

section Full

variable {G : Type*} {D : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)}

/-- A map of the full complex that commutes with the translation and does not raise the first
level comes from a map over `F₂[U]`. -/
theorem exists_infinityDifferential_eq (hle : ∀ p q, D (single p 1) q ≠ 0 → q.2 ≤ p.2)
    (hU : ∀ x y a b, D (single (x, a + 1) 1) (y, b + 1) = D (single (x, a) 1) (y, b)) :
    ∃ δ : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
      (G →₀ MvPolynomial (Fin 1) (ZMod 2)), infinityDifferential δ = D := by
  classical
  have hU' : ∀ (x y : G) (a b c : ℤ),
      D (single (x, a + c) 1) (y, b + c) = D (single (x, a) 1) (y, b) := by
    intro x y a b c
    induction c using Int.induction_on with
    | zero => simp
    | succ i ih => rw [← ih, ← add_assoc, ← add_assoc, hU]
    | pred i ih => rw [← ih, ← hU x y (a + (-i - 1)), add_assoc, add_assoc, sub_add_cancel]
  refine ⟨linearCombination _ fun x => (D (single (x, 0) 1)).sum fun q c =>
    single q.1 (MvPolynomial.monomial (single 0 (-q.2).toNat) c), lhom_ext_one fun p => ?_⟩
  obtain ⟨x, a⟩ := p
  rw [infinityDifferential_single, linearCombination_single, one_smul, Finsupp.sum, map_sum]
  have h : ∀ q ∈ (D (single (x, 0) 1)).support, toInfinity a (single q.1 (MvPolynomial.monomial
      (single 0 (-q.2).toNat) (D (single (x, 0) 1) q))) =
      single (q.1, q.2 + a) (D (single (x, 0) 1) q) := fun q hq => by
    have := hle _ _ (mem_support_iff.1 hq)
    rw [toInfinity_single_monomial, single_eq_same, Int.toNat_of_nonneg (by simpa using this),
      sub_neg_eq_add, add_comm a]
  rw [Finset.sum_congr rfl h]
  have hinj : Function.Injective fun q : G × ℤ => (q.1, q.2 + a) := fun q q' hq =>
    Prod.ext (Prod.ext_iff.1 hq).1 (add_right_cancel (Prod.ext_iff.1 hq).2)
  refine Finsupp.ext fun q => ?_
  obtain ⟨q, rfl⟩ : ∃ q' : G × ℤ, (q'.1, q'.2 + a) = q := ⟨(q.1, q.2 - a), by simp⟩
  have := hU' x q.1 0 q.2 a
  rw [zero_add] at this
  rw [this]
  exact mapDomain_apply hinj (D (single (x, 0) 1)) q

/-- Full differentials with the two levels and the grading are the same as knot complexes. -/
theorem existsUnique_knotComplex [Finite G] {A M : G → ℤ} (sq : D ∘ₗ D = 0)
    (fil : ∀ p q, D (single p 1) q ≠ 0 → q.2 ≤ p.2 ∧ q.2 + A q.1 ≤ p.2 + A p.1)
    (shift : ∀ x y a b, D (single (x, a + 1) 1) (y, b + 1) = D (single (x, a) 1) (y, b))
    (deg : ∀ p q, D (single p 1) q ≠ 0 → M q.1 + 2 * q.2 = M p.1 + 2 * p.2 - 1) :
    ∃! C : KnotComplex G,
      infinityDifferential C.differential = D ∧ C.alexander = A ∧ C.maslov = M := by
  obtain ⟨δ, rfl⟩ := exists_infinityDifferential_eq (fun p q h => (fil p q h).1) shift
  have h : ∀ x y, ∀ m ∈ (δ (single x 1) y).support,
      infinityDifferential δ (single (x, (0 : ℤ)) 1) (y, 0 - (m 0 : ℕ)) ≠ 0 := fun x y m hm => by
    rw [infinityDifferential_single, toInfinity_apply, ← MvPolynomial.mem_support_iff]
    convert hm
    exact Finsupp.ext fun j => by simp [Subsingleton.elim j 0]
  refine ⟨⟨δ, M, A, ‹_›, ?_, fun x y m hm => ?_, fun x y m hm => ?_⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
  · refine infinityDifferential_injective ?_
    rw [infinityDifferential_comp, sq]
    exact lhom_ext_one fun p => by simp [infinityDifferential_single]
  · have := deg _ _ (h x y m hm)
    dsimp only at this
    omega
  · have := (fil _ _ (h x y m hm)).2
    dsimp only at this
    omega
  · rintro ⟨δ', M', A', _, _, _, _⟩ ⟨hδ, rfl, rfl⟩
    obtain rfl := infinityDifferential_injective hδ
    rfl

end Full

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The full complex of a knot complex is a staircase** of the knot `K` iff the homology of each
of its hook complexes has rank one and its line `i = 0` is a model of the hat complexes of `K`. -/
theorem isStaircaseOf_iff_finrank_hatSurgeryHomology {G : Type} [Fintype G] (C : KnotComplex G) :
    IsStaircaseOf K (infinityDifferential C.differential) C.alexander C.maslov ↔
      (∀ s, finrank (ZMod 2) (FloerAnalysis.hatSurgeryHomology C s) = 1) ∧
        GridConcordance.IsHatKnotComplex K (SurgeryFormula.knotColumn C) :=
  ⟨fun h => ⟨h.hook, h.model⟩, fun h => ⟨C.infinityDifferential_sq,
    FloerAnalysis.infinityDifferential_le C, FloerAnalysis.infinityDifferential_translate C,
    FloerAnalysis.infinityDifferential_grading C, h.1, h.2⟩⟩

/-- **A staircase of a knot is a knot complex** whose hook complexes have homology of rank one and
whose line `i = 0` is a model of the hat complexes of the knot; the knot complex is unique. -/
theorem isStaircaseOf_iff_existsUnique_knotComplex {G : Type} [Fintype G]
    {D : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)} {A M : G → ℤ} :
    IsStaircaseOf K D A M ↔ ∃! C : KnotComplex G,
      (infinityDifferential C.differential = D ∧ C.alexander = A ∧ C.maslov = M) ∧
        (∀ s, finrank (ZMod 2) (FloerAnalysis.hatSurgeryHomology C s) = 1) ∧
          GridConcordance.IsHatKnotComplex K (SurgeryFormula.knotColumn C) := by
  constructor
  · intro h
    obtain ⟨C, hC, hu⟩ := existsUnique_knotComplex h.sq h.fil h.shift h.deg
    refine ⟨C, ⟨hC, ?_⟩, fun C' hC' => hu C' hC'.1⟩
    obtain ⟨rfl, rfl, rfl⟩ := hC
    exact (isStaircaseOf_iff_finrank_hatSurgeryHomology C).1 h
  · rintro ⟨C, ⟨⟨rfl, rfl, rfl⟩, h⟩, -⟩
    exact (isStaircaseOf_iff_finrank_hatSurgeryHomology C).2 h

/-- The levels with `i = 0` are convex. -/
theorem ordConnected_line : {p : ℤ × ℤ | p.1 = 0}.OrdConnected :=
  ⟨fun _ hx _ hy _ hz => le_antisymm (hz.2.1.trans_eq hy) (hx.symm.le.trans hz.1.1)⟩

/-- The line `i = 0` of a knot complex, as a filtered complex on its generators, is the region of
the levels `(0, j)`. -/
theorem exists_equiv_region_knotColumn {G : Type} (C : KnotComplex G) :
    ∃ e : G ≃ (region C {p | p.1 = 0} ordConnected_line).basis, ∀ x : G,
      (e x : G × ℤ) = (x, 0) ∧
      (region C {p | p.1 = 0} ordConnected_line).grading (e x) = C.maslov x ∧
      ∀ y : G, (region C {p | p.1 = 0} ordConnected_line).differential (single (e x) 1) (e y) =
        (SurgeryFormula.knotColumn C).d (single x 1) y := by
  refine ⟨⟨fun x => ⟨(x, 0), rfl⟩, fun p => p.1.1, fun _ => rfl, fun p =>
    Subtype.ext (Prod.ext rfl p.2.symm)⟩, fun x => ⟨rfl, ?_, fun y => ?_⟩⟩
  · simp [infinityGrading]
  · exact (projection_apply_single _ _ _ _ _).trans
      (FloerAnalysis.Surgery.columnDifferential_single _ x y).symm

end Published3.Links
