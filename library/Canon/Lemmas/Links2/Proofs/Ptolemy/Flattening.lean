import Canon.Lemmas.Ptolemy.RegulatorChange
import Canon.Lemmas.Links2.Proofs.Ptolemy.Coordinates
import Canon.Published2.Ptolemy.Element

/-!
# Flattenings of subsimplices

For numbers at the integral points of a tetrahedron, the proofs write the flattening of a subsimplex
in several ways, sum the classes and the regulators of the flattenings, and call elements at the
points of glued tetrahedra matched when they agree at identified points. The official versions are
`Published2.Ptolemy.flattening`, `element`, `regulator` and the lifts `Ptolemy.IsLogarithm`.

The official element and regulator belong to four cosets with logarithms of their Ptolemy
coordinates, which makes every pair that occurs a flattening of the extended Bloch group. The proofs
define the sums for any four cosets and any numbers, and leave out the pairs that are not
flattenings.

## Main results

* `Published2.Links.Ptolemy.flattening_eq`, `pairFlattening_eq`, `pointFlattening_eq`: flattenings.
* `Published2.Links.Ptolemy.cosetClass_eq_sum`, `cosetClass_eq`: the element of the extended
  pre-Bloch group, for any four cosets and for generic ones.
* `Published2.Links.Ptolemy.logRegulator_eq_sum`, `logRegulator_eq`: the regulator, for any numbers
  and for logarithms of Ptolemy coordinates.
* `Published2.Links.Ptolemy.isMatched_iff`: elements that agree on identified faces.
-/

open _root_.Ptolemy

namespace Published2.Links.Ptolemy

variable {n : ℕ}

/-- **The two entries of the proofs are the official flattening** of a subsimplex of a tetrahedron,
for numbers in any abelian group. -/
theorem flattening_eq {A : Type*} [AddCommGroup A] (x : _root_.Ptolemy.Index n → A)
    (α : SubsimplexIndex n) : (flatFst x α, flatSnd x α) =
      Ptolemy.flattening (k := 3) x (fun i => α.1 i) α.2 (.refl _) :=
  rfl

/-- **Six numbers at the edges of a tetrahedron give the official flattening** of every subsimplex
with these numbers at the middles of the edges. -/
theorem pairFlattening_eq {k : ℕ} {L : Fin 4 → Fin 4 → ℂ} {ℓ : Ptolemy.Index k n → ℂ}
    {α : Fin (k + 1) → ℕ} (hα : ∑ i, α i + 2 = n) (e : Fin 4 ↪ Fin (k + 1))
    (h : ∀ i j (hij : i < j),
      L i j = ℓ (Ptolemy.edgePoint α hα (e i) (e j) (e.injective.ne hij.ne))) :
    pairFlattening L = Ptolemy.flattening ℓ α hα e := by
  rw [pairFlattening, h 0 1 (by decide), h 0 2 (by decide), h 0 3 (by decide), h 1 2 (by decide),
    h 1 3 (by decide), h 2 3 (by decide)]
  rfl

/-- **The flattening of a function on exponents is the official flattening** of its values at the
integral points that are not vertices. -/
theorem pointFlattening_eq {k : ℕ} (L : (Fin (k + 1) → ℕ) → ℂ) (e : Fin 4 ↪ Fin (k + 1))
    {α : Fin (k + 1) → ℕ} (hα : ∑ i, α i + 2 = n) :
    pointFlattening L e α = Ptolemy.flattening (fun t : Ptolemy.Index k n => L t.1) α hα e :=
  pairFlattening_eq hα e fun i j hij => congrArg L (funext fun l => by
    simp [Ptolemy.edgePoint, Pi.single_apply])

open scoped Classical in
/-- The class of a pair of numbers in the proofs is the symbol of the pair if it is a flattening of
the extended Bloch group, and zero otherwise. -/
theorem flatClass_eq_dite (w : ℂ × ℂ) : flatClass w =
    if h : Complex.exp w.1 + Complex.exp w.2 = 1 then
      ExtendedBloch.PreBlochGroup.symbol ⟨w, h⟩ else 0 :=
  rfl

/-- Simplices of size `0` and `1` have no subsimplices, and the proofs give the class zero to their
cosets. -/
theorem cosetClass_of_lt_two (hn : n < 2) (q : Fin 4 → Coset n) : cosetClass q = 0 := by
  have h (t : Fin 4 → ℕ) (ht : ∑ i, t i = 2) : cosetDet q t = 1 := by
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · exact Matrix.det_isEmpty
    · obtain ⟨i, j, hj, hij⟩ := exists_start_add (t := t) (k := 0) (by omega)
      have e := blockCol_start_add (cosetCols q) hj
      rw [← hij, show j = 0 by omega] at e
      have hd := (q i).out.2
      rw [Matrix.det_fin_one] at hd
      rw [cosetDet, blockDet, seqDet, Matrix.det_fin_one]
      exact (congrFun e 0).trans hd
  refine Finset.sum_eq_zero fun α hα => ?_
  have hL (a b : Fin 4) : pairValue (fun t => Complex.log (cosetDet q t)) α a b = 0 := by
    rw [pairValue, h _ (by rw [sum_add_single_add_single hα]; omega), Complex.log_one]
  rw [flatClass_eq_dite, dif_neg]
  simp [pointFlattening, pairFlattening, hL]

/-- **The class of any four cosets in the proofs** is the sum of the classes of the official
flattenings of all subsimplices, for the principal logarithms of the Ptolemy coordinates. A
coordinate that is zero has the logarithm zero here. -/
theorem cosetClass_eq_sum (q : Fin 4 → Coset n) : cosetClass q =
    ∑ α : SubsimplexIndex n, flatClass (Ptolemy.flattening (k := 3)
      (fun t => Complex.log (Ptolemy.coordinate q t.1 t.2.1)) (fun i => α.1 i) α.2 (.refl _)) := by
  rcases lt_or_ge n 2 with hn | hn
  · have : IsEmpty (SubsimplexIndex n) := ⟨fun α => by have := α.2; omega⟩
    rw [cosetClass_of_lt_two hn, Finset.univ_eq_empty, Finset.sum_empty]
  refine (Finset.sum_bij (fun α _ k => (α.1 k : ℕ)) (fun α _ => ?_) (fun α _ β _ hαβ => ?_)
    (fun β hβ => ?_) fun α _ => ?_).symm
  · rw [Finset.Nat.mem_antidiagonalTuple]
    have := α.2
    omega
  · exact Subtype.ext (funext fun k => Fin.ext (congrFun hαβ k))
  · rw [Finset.Nat.mem_antidiagonalTuple] at hβ
    refine ⟨⟨fun k => ⟨β k, ?_⟩, by simp only; omega⟩, Finset.mem_univ _, rfl⟩
    have := Finset.single_le_sum (f := β) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    omega
  · simp only [← cosetDet_eq]
    exact congrArg flatClass (pointFlattening_eq (k := 3) (fun t => Complex.log (cosetDet q t))
      (.refl _) α.2).symm

/-- **The class of four generic cosets in the proofs is the official element** for the principal
logarithms of the Ptolemy coordinates. -/
theorem cosetClass_eq {q : Fin 4 → Coset n}
    (h : Ptolemy.IsLift (k := 3) q fun t => Complex.log (Ptolemy.coordinate q t.1 t.2.1)) :
    cosetClass q = Ptolemy.element h := by
  rw [cosetClass_eq_sum]
  exact Finset.sum_congr rfl fun α _ => flatClass_eq (h.exp_flattening _ α.2)

open scoped Classical in
/-- **The sum of regulators in the proofs, for any numbers**, runs over the subsimplices whose
official flattening is one of the extended Bloch group, and consists of the regulators of these
flattenings. -/
theorem logRegulator_eq_sum (ℓ : Ptolemy.Index 3 n → ℂ) : logRegulator ℓ =
    ∑ α : SubsimplexIndex n,
      let w := Ptolemy.flattening ℓ (fun i => α.1 i) α.2 (.refl _)
      if h : Complex.exp w.1 + Complex.exp w.2 = 1 then ExtendedBloch.regulator ⟨w, h⟩ else 0 := by
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [flattening_eq, flatClass_eq_dite]
  dsimp only
  split_ifs with h
  · rw [ExtendedBloch.PreBlochGroup.symbol, ExtendedBloch.regulatorHom_mk,
      Finsupp.sum_single_index (zero_zsmul _), one_zsmul]
  · exact map_zero _

/-- **The sum of regulators in the proofs is the official regulator** of four cosets with the given
logarithms of their Ptolemy coordinates. -/
theorem logRegulator_eq {q : Fin 4 → Coset n} {ℓ : Ptolemy.Index 3 n → ℂ}
    (h : Ptolemy.IsLift (k := 3) q ℓ) : logRegulator ℓ = Ptolemy.regulator h := by
  rw [logRegulator_eq_sum]
  exact Finset.sum_congr rfl fun α _ => dif_pos (h.exp_flattening _ α.2)

/-- **Matched elements**: elements at the points of glued tetrahedra agree on identified faces
exactly when every complex function of them is a lift of its exponential to logarithms in the
official sense; for complex numbers the identity is enough. -/
theorem isMatched_iff {τ X : Type*} (g : TetrahedralGluing τ) (x : τ → _root_.Ptolemy.Index n → X) :
    IsMatched g x ↔
      ∀ φ : X → ℂ, IsLogarithm g (fun t p => Complex.exp (φ (x t p))) fun t p => φ (x t p) := by
  classical
  refine ⟨fun h φ => ⟨fun _ _ => rfl, fun f p q hp hpq => congrArg φ (h f p q hp hpq)⟩,
    fun h f p q hp hpq => ?_⟩
  by_contra hne
  have := (h fun y => if y = x f.1 p then 0 else 1).2 f p q hp hpq
  dsimp only at this
  rw [if_pos rfl, if_neg (Ne.symm hne)] at this
  exact zero_ne_one this

/-- Complex numbers at the points of glued tetrahedra are matched exactly when they are a lift of
their exponentials to logarithms in the official sense. -/
theorem isMatched_iff_isLogarithm {τ : Type*} (g : TetrahedralGluing τ)
    (ℓ : τ → _root_.Ptolemy.Index n → ℂ) :
    IsMatched g ℓ ↔ IsLogarithm g (fun t p => Complex.exp (ℓ t p)) ℓ :=
  (and_iff_right fun _ _ => rfl).symm

end Published2.Links.Ptolemy
