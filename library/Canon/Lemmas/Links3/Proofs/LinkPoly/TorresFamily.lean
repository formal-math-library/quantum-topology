/-
Families of potential functions are Torres families.
-/
import Canon.Lemmas.Lescop.PotentialFamily
import Canon.Lemmas.Links3.LinkPoly.TorresPair

/-!
# Families of potential functions

A `Lescop.PotentialFamily e` consists of exponential sums `∑ c exp (v · u)` with rational exponent
vectors that satisfy Torres's formula.  The Laurent polynomials of a `Published3.IsTorresFamily`
become such sums by `t = exp (u / 2)`, which halves the exponents.  The Laurent polynomials form a
Torres family exactly if these sums form a family of the other kind and the remaining Torres
conditions hold, on the parity of the exponents and on the symmetry for several components.

## Main results

* `Published3.Links.TorresFamily.isTorresFamily_iff`: the two notions agree for Laurent polynomials
  with the parity and the symmetry of the Torres conditions.
-/

namespace Published3.Links.TorresFamily

open Lescop

variable {ι : Type*}

/-- The exponents of a Laurent polynomial in `t`, halved: those of `u` for `t = exp (u / 2)`. -/
noncomputable def halfExponents : (ι → ℤ) →+ (ι → ℚ) where
  toFun v := (1 / 2 : ℚ) • fun i => (v i : ℚ)
  map_zero' := by ext; simp
  map_add' v w := by ext; simp [mul_add]

/-- The exponential sum of a Laurent polynomial in `t = exp (u / 2)`. -/
noncomputable def expSum : AddMonoidAlgebra ℤ (ι → ℤ) →+* AddMonoidAlgebra ℤ (ι → ℚ) :=
  AddMonoidAlgebra.mapDomainRingHom ℤ halfExponents

/-- An exponent vanishes exactly if its half does. -/
theorem halfExponents_apply_eq_zero {v : ι → ℤ} {i : ι} : halfExponents v i = 0 ↔ v i = 0 := by
  simp [halfExponents]

/-- Different exponents have different halves. -/
theorem halfExponents_injective : Function.Injective (halfExponents (ι := ι)) := fun v w h => by
  ext i
  have := congrFun h i
  simpa [halfExponents] using this

/-- Different Laurent polynomials have different exponential sums. -/
theorem expSum_injective : Function.Injective (expSum (ι := ι)) :=
  AddMonoidAlgebra.mapDomain_injective halfExponents_injective

/-- The exponential sum of `t ^ v - t ^ (-v)`. -/
theorem expSum_oddBinomial (v : ι → ℤ) : expSum (oddBinomial v) = bracket fun i => (v i : ℚ) := by
  rw [oddBinomial, map_sub, expSum, AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
    AddMonoidAlgebra.mapDomain_single, map_neg]
  rfl

/-- Renaming the exponents before and after halving them. -/
theorem mapDomain_expSum {f : (ι → ℤ) → ι → ℤ} {g : (ι → ℚ) → ι → ℚ}
    (h : ∀ v, halfExponents (f v) = g (halfExponents v)) (p : AddMonoidAlgebra ℤ (ι → ℤ)) :
    expSum (p.mapDomain f) = (expSum p).mapDomain g := by
  refine congrArg AddMonoidAlgebra.ofCoeff (Finsupp.mapDomain_comp.symm.trans
    (Eq.trans ?_ Finsupp.mapDomain_comp))
  exact congrArg (Finsupp.mapDomain · p.coeff) (funext h)

/-- The sum of the coefficients. -/
theorem sum_expSum (p : AddMonoidAlgebra ℤ (ι → ℤ)) :
    ((expSum p).coeff.sum fun _ c => c) = p.coeff.sum fun _ c => c :=
  Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl

variable [DecidableEq ι]

/-- A variable is set to one in a Laurent polynomial by setting its logarithm to zero. -/
theorem expSum_setVariableOne (i : ι) (p : AddMonoidAlgebra ℤ (ι → ℤ)) :
    expSum (setVariableOne i p) = setZero i (expSum p) :=
  mapDomain_expSum (fun v => by
    ext j
    rcases eq_or_ne j i with rfl | hj
    · simp [halfExponents]
    · simp [halfExponents, hj]) p

/-- The relation of Torres in its two forms, for the sublink on `J` and one more component `i`. -/
theorem torres_iff {E : Matrix ι ι ℤ} {N : Finset ι → AddMonoidAlgebra ℤ (ι → ℤ)} (J : Finset ι)
    (i : ι) : setZero i (expSum (N (insert i J))) * denominator J =
        bracket (linkVector E i J) * expSum (N J) ↔
      setVariableOne i (N (insert i J)) *
          (if J.card = 1 then oddBinomial (fun j => if j ∈ J then 1 else 0) else 1) =
        oddBinomial (fun j => if j ∈ J then E i j else 0) * N J := by
  have hd : denominator J =
      expSum (if J.card = 1 then oddBinomial (fun j => if j ∈ J then 1 else 0) else 1) := by
    rw [denominator]
    split_ifs
    · rw [expSum_oddBinomial]
      congr 1
      ext j
      simp [indicatorVector]
    · exact (map_one _).symm
  have hl : bracket (linkVector E i J) =
      expSum (oddBinomial fun j => if j ∈ J then E i j else 0) := by
    rw [expSum_oddBinomial]
    congr 1
    ext j
    simp [linkVector]
  rw [hd, hl, ← expSum_setVariableOne, ← map_mul, ← map_mul, expSum_injective.eq_iff]

/-- **Laurent polynomials form a Torres family exactly if their exponential sums form a family of
potential functions** and they have the parity and the symmetry of the Torres conditions. -/
theorem isTorresFamily_iff {E : Matrix ι ι ℤ} {N : Finset ι → AddMonoidAlgebra ℤ (ι → ℤ)} :
    Published3.IsTorresFamily E N ↔
      (∃ F : Lescop.PotentialFamily E, ∀ J, F.poly J = expSum (N J)) ∧
      (∀ i, ∀ v ∈ (N {i}).coeff.support, Even (v i)) ∧
      (∀ J : Finset ι, 2 ≤ J.card → ∀ v ∈ (N J).coeff.support, ∀ i ∈ J,
        Odd (v i + ∑ j ∈ J.erase i, E i j)) ∧
      ∀ J : Finset ι, 2 ≤ J.card → (N J).mapDomain (fun v => -v) = (-1) ^ J.card * N J := by
  have hsingle : ∀ (j : ι) (f : ι → ℤ),
      (fun k => if k ∈ ({j} : Finset ι) then f k else 0) = Pi.single j (f j) := fun j f => by
    ext k
    rcases eq_or_ne k j with rfl | hk
    · simp
    · simp [hk]
  classical
  constructor
  · intro h
    refine ⟨⟨⟨fun J => expSum (N J), fun J v hv i hi => ?_,
      fun i => (sum_expSum _).trans (h.sum_knot i), fun i => ?_,
      fun J i hi hJ => (torres_iff J i).2 ?_⟩, fun _ => rfl⟩, h.even_knot, h.odd_link, h.neg_link⟩
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hv)
      exact halfExponents_apply_eq_zero.2 (h.eq_zero_of_notMem J w hw i hi)
    · rw [← mapDomain_expSum (f := fun v => -v) fun v => map_neg _ v, h.neg_knot]
    · split_ifs with h1
      · obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 h1
        rw [hsingle j fun _ => 1, hsingle j (E i)]
        exact h.torres_pair i j (by simpa using hi)
      · rw [mul_one]
        exact h.torres J i hi (by have := hJ.card_pos; omega)
  · rintro ⟨⟨F, hF⟩, heven, hodd, hneg⟩
    have hsum : ∀ i, ((N {i}).coeff.sum fun _ c => c) = 1 := fun i => by
      rw [← sum_expSum, ← hF]
      exact F.total i
    have hpair : ∀ i j, i ≠ j → setVariableOne i (N {i, j}) * oddBinomial (Pi.single j 1) =
        oddBinomial (Pi.single j (E i j)) * N {j} := fun i j hij => by
      have h := F.torres {j} i (by simpa using hij) (Finset.singleton_nonempty j)
      rwa [hF, hF, torres_iff, if_pos (Finset.card_singleton j), hsingle j fun _ => 1,
        hsingle j (E i)] at h
    refine ⟨.ext fun i j => ?_, fun J v hv i hi => ?_, hsum, heven, fun i => ?_, hodd, hneg, hpair,
      fun J i hi hJ => ?_⟩
    · rcases eq_or_ne i j with rfl | hij
      · rfl
      · rw [← sum_eq_of_torres_pair (hsum i) (hpair j i hij.symm), Finset.pair_comm,
          sum_eq_of_torres_pair (hsum j) (hpair i j hij)]
    · refine halfExponents_apply_eq_zero.1 (F.supported J _ ?_ i hi)
      rw [hF]
      exact Finsupp.mem_support_iff.2
        ((Finsupp.mapDomain_apply halfExponents_injective _ v).trans_ne
          (Finsupp.mem_support_iff.1 hv))
    · refine expSum_injective ?_
      rw [mapDomain_expSum (g := fun v => -v) fun v => map_neg _ v, ← hF]
      exact F.symmetric i
    · have h := F.torres J i hi (Finset.card_pos.1 (by omega))
      rwa [hF, hF, torres_iff, if_neg (by omega), mul_one] at h

end Published3.Links.TorresFamily
