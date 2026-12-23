import Canon.Lemmas.FurtherTheory.MarkedWeb.HomologyMaps
import Canon.Lemmas.FoamCategories.ColouredKR.UnionPolynomial
import Canon.Lemmas.FoamCategories.Comparison.PowerSumDerivative
import Canon.Lemmas.FoamCategories.CrossingLine.NilpotentAlphabet
import Mathlib.RingTheory.Polynomial.Nilpotent

/-!
# The homology of a web has finite dimension

The entries of the rows act by zero on the homology of a web, since multiplication by them is
null-homotopic, and modulo these entries the variables of all segments are nilpotent.  So the
homology is a finitely generated module over an algebra of finite dimension.

## Main results

* `FurtherTheory.MarkedWeb.isNilpotent_mk_X`: the variables are nilpotent.
* `FurtherTheory.MarkedWeb.finite_homology`: the homology has finite dimension.
-/

open MvPolynomial FoamCat FoamCat.MarkedWeb

namespace FurtherTheory.MarkedWeb

variable {B : Type} {col : B → ℕ} (W : FoamCat.MarkedWeb B col) {K : Type} [Field K] [CharZero K]
  {N : ℕ}


/-- **Modulo the entries of the rows the variables of a web are nilpotent**, for every segment that
leaves a vertex. -/
theorem isNilpotent_mk_X {J : Ideal (MvPolynomial W.Var K)} (hL : ∀ r, W.rowLeft K N r ∈ J)
    (hR : ∀ r, W.rowRight K r ∈ J) {v : Fin W.numVertices} {s : B ⊕ W.Inner} (hs : s ∈ W.outs v)
    (i : Fin (W.colour s)) : IsNilpotent (Ideal.Quotient.mk J (X ⟨s, i⟩)) := by
  let φ := Ideal.Quotient.mkₐ K J
  have hφ : ∀ p, p ∈ J → φ p = 0 := fun p hp => Ideal.Quotient.eq_zero_iff_mem.2 hp
  have hE : ∀ j : Fin (W.size v), φ (W.esymmUnion K (W.outs v) (j + 1)) =
      φ (W.esymmUnion K (W.ins v) (j + 1)) := fun j => by
    have h := hφ _ (hR (W.rowAt v j))
    rwa [rowRight, row_rowAt, map_sub, sub_eq_zero] at h
  have hnil : ∀ j, j ≠ 0 → IsNilpotent (((W.unionPoly K (W.outs v)).map φ.toRingHom).coeff j) := by
    intro j hj
    rw [Polynomial.coeff_map]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    by_cases hv : j < W.size v
    · refine isNilpotent_of_telescopingQuotient_eq_zero (k := K) (N := N)
        (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (Nat.succ_ne_zero N)))
        (fun j : Fin (W.size v) => φ (W.esymmUnion K (W.outs v) (j + 1))) (fun j => ?_) ⟨j, hv⟩
      have h := hφ _ (hL (W.rowAt v j))
      rw [rowLeft, row_rowAt, map_telescopingQuotient] at h
      conv_lhs => arg 4; rw [funext hE]
      exact h
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt, map_zero]
      · exact IsNilpotent.zero
      · exact (W.natDegree_unionPoly_le K _).trans_lt (by rw [size] at hv; omega)
  have hunit : IsUnit ((W.unionPoly K (W.outs v)).map φ.toRingHom) :=
    Polynomial.isUnit_iff_coeff_isUnit_isNilpotent.2
      ⟨by rw [Polynomial.coeff_map, coeff_zero_unionPoly, map_one]; exact isUnit_one, hnil⟩
  have hdvd : segmentPoly W.colour K s ∣ W.unionPoly K (W.outs v) :=
    List.dvd_prod (List.mem_map_of_mem hs)
  have h := (Polynomial.isUnit_iff_coeff_isUnit_isNilpotent.1
    (isUnit_of_dvd_unit (Polynomial.map_dvd φ.toRingHom hdvd) hunit)).2 (i + 1) (by omega)
  rw [Polynomial.coeff_map, coeff_succ_segmentPoly, dif_pos i.isLt] at h
  exact h

/-- If an ideal contains the entries of the rows and the variables of the boundary, the quotient by
it has finite dimension. -/
theorem finite_quotient [Finite B] {J : Ideal (MvPolynomial W.Var K)}
    (hL : ∀ r, W.rowLeft K N r ∈ J) (hR : ∀ r, W.rowRight K r ∈ J)
    (hB : ∀ v : W.BoundaryVar, W.boundaryInclusion K (X v) ∈ J) :
    Module.Finite K (MvPolynomial W.Var K ⧸ J) := by
  have hX : ∀ v : W.Var, IsNilpotent (Ideal.Quotient.mk J (X v)) := by
    rintro ⟨b | s, i⟩
    · have h := hB ⟨b, i⟩
      rw [boundaryInclusion, rename_X] at h
      rw [Ideal.Quotient.eq_zero_iff_mem.2 h]
      exact IsNilpotent.zero
    · obtain ⟨l, hl, hs⟩ := List.mem_flatten.1 (W.inner_mem s).1
      obtain ⟨v, rfl⟩ := List.mem_ofFn.1 hl
      exact isNilpotent_mk_X W hL hR hs i
  have : Algebra.IsIntegral K (MvPolynomial W.Var K ⧸ J) := ⟨fun a => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    induction p using MvPolynomial.induction_on with
    | C c => exact isIntegral_algebraMap
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p v hp =>
      rw [map_mul]
      obtain ⟨m, hm⟩ := hX v
      exact hp.mul ⟨Polynomial.X ^ m, Polynomial.monic_X_pow m, by simp [hm]⟩⟩
  exact Algebra.IsIntegral.finite

variable (K N)

/-- **The homology of a web has finite dimension.** -/
theorem finite_homology [Finite B] :
    Module.Finite K ↥((W.cycles K N).map (W.boundaries K N).mkQ) := by
  let P := MvPolynomial W.Var K
  let M : Submodule P (W.Space K) := (idealOfVars W.BoundaryVar K).map (W.boundaryInclusion K) • ⊤
  let C : Submodule P (W.Space K) := M.comap (W.differential K N)
  let J : Ideal P :=
    { carrier := {p | ∀ x ∈ W.cycles K N, p • x ∈ W.boundaries K N}
      add_mem' := fun hp hq x hx => by rw [add_smul]; exact add_mem (hp x hx) (hq x hx)
      zero_mem' := fun x _ => by rw [zero_smul]; exact zero_mem _
      smul_mem' := fun a p hp x hx => by
        rw [smul_assoc, ← smul_comm]
        exact hp _ (C.smul_mem a hx) }
  have hJ : Module.Finite K (P ⧸ J) := by
    refine finite_quotient W (N := N) (fun r x hx => ?_) (fun r x hx => ?_) fun v x _ => ?_
    · exact mem_boundaries_of_isNullHomotopic (isNullHomotopic_rowLeft W N r) hx
    · exact mem_boundaries_of_isNullHomotopic (isNullHomotopic_rowRight W N r) hx
    · have h : W.boundaryInclusion K (X v) • x ∈ M :=
        Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨v, rfl⟩))
          Submodule.mem_top
      exact Submodule.mem_sup_right (show _ ∈ W.boundaryMultiples K from h)
  obtain ⟨s, hs⟩ : C.FG := IsNoetherian.noetherian C
  obtain ⟨σ, hσ⟩ := (Ideal.Quotient.mkₐ K J).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 Ideal.Quotient.mk_surjective)
  let g : W.Space K → P ⧸ J →ₗ[K] W.Space K ⧸ W.boundaries K N := fun z =>
    (W.boundaries K N).mkQ ∘ₗ (LinearMap.toSpanSingleton P (W.Space K) z).restrictScalars K ∘ₗ σ
  have hle : (W.cycles K N).map (W.boundaries K N).mkQ ≤ s.sup fun z => LinearMap.range (g z) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, -, rfl⟩ := Submodule.mem_span_finset.1 (hs ▸ (show x ∈ C from hx))
    rw [map_sum]
    refine sum_mem fun z hz => (Finset.le_sup (f := fun z => LinearMap.range (g z)) hz)
      ⟨Ideal.Quotient.mk J (c z), ?_⟩
    refine (Submodule.Quotient.eq _).2 ?_
    have hc : σ (Ideal.Quotient.mk J (c z)) - c z ∈ J :=
      Ideal.Quotient.eq.1 (LinearMap.congr_fun hσ (Ideal.Quotient.mk J (c z)))
    have h := hc z (show z ∈ C from hs ▸ Submodule.subset_span hz)
    rwa [sub_smul] at h
  exact Submodule.finiteDimensional_of_le hle

end FurtherTheory.MarkedWeb
