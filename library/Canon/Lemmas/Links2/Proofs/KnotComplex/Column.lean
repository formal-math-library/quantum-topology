import Canon.Lemmas.FloerAnalysis.ALG.KnotComplexStaircase
import Canon.Lemmas.FloerAnalysis.ALG.MinusCriterion
import Canon.Published2.KnotComplex.Column

/-!
# The line `i = 0` of a full knot complex

`FloerAnalysis.Surgery.columnComplex` is the filtered complex on the basis elements `[x, 0]` of a
full complex, given by its differential and the two gradings. For the full complex of a knot complex
it is the official column `Published2.KnotComplex.column`, with the same generators, gradings and
differential. The proofs do not ask that the differential of the full complex commutes with `U`, but
this gives no other filtered complexes: each of them is the column of a knot complex.

## Main results

* `Published2.Links.KnotComplex.equivMapDomain_columnDifferential`: the differentials agree.
* `Published2.Links.KnotComplex.isFilteredIso_columnComplex`: the filtered complexes agree, for
  every knot complex.
* `Published2.Links.KnotComplex.exists_isFilteredIso_columnComplex`: each filtered complex of the
  proofs is the column of a knot complex.
-/

noncomputable section

open Finsupp KnotFloer FloerAnalysis FloerAnalysis.Surgery
open Published2.KnotComplex (column)

namespace Published2.Links.KnotComplex

variable {G : Type}

/-- The generators of the official column are the generators of the knot complex. -/
def generatorEquiv (C : KnotFloer.KnotComplex G) : G ≃ (column C).Generator where
  toFun x := ⟨(x, 0), rfl⟩
  invFun p := p.1.1
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl (Eq.symm p.2))

/-- **The differential of the line `i = 0`** of the full complex of a knot complex is the
differential of the official column. -/
theorem equivMapDomain_columnDifferential (C : KnotFloer.KnotComplex G) (v : G →₀ ZMod 2) :
    equivMapDomain (generatorEquiv C)
        (columnDifferential (infinityDifferential C.differential) v) =
      (column C).d (equivMapDomain (generatorEquiv C) v) := by
  have h : (Finsupp.domLCongr (generatorEquiv C)).toLinearMap ∘ₗ
      columnDifferential (infinityDifferential C.differential) =
        (column C).d ∘ₗ (Finsupp.domLCongr (R := ZMod 2) (generatorEquiv C)).toLinearMap := by
    refine lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun p => ?_)
    obtain ⟨y, rfl⟩ := (generatorEquiv C).surjective p
    simp only [LinearMap.comp_apply, lsingle_apply, LinearEquiv.coe_coe, domLCongr_apply,
      domCongr_apply, equivMapDomain_apply, Equiv.symm_apply_apply, equivMapDomain_single,
      columnDifferential_single]
    exact ((projection_apply_single _ _ _ (generatorEquiv C x) (generatorEquiv C y)).trans rfl).symm
  exact LinearMap.congr_fun h v

/-- A bijection of the generators of two filtered complexes that respects the two gradings and the
differentials. -/
def IsFilteredIso {C C' : GridConcordance.FilteredComplex} (e : C.Generator ≃ C'.Generator) :
    Prop :=
  (∀ x, C'.maslov (e x) = C.maslov x) ∧ (∀ x, C'.level (e x) = C.level x) ∧
    ∀ v, equivMapDomain e (C.d v) = C'.d (equivMapDomain e v)

/-- The extension of a map over the constants to the free module over the polynomials squares to
zero when the map does. -/
theorem extend_comp_self {k : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} (hk : k ∘ₗ k = 0) :
    MinusCriterion.extend (l := 1) k ∘ₗ MinusCriterion.extend k = 0 := by
  have key : ∀ w : G →₀ ZMod 2, MinusCriterion.extend (l := 1) k
      (mapRange.addMonoidHom MvPolynomial.C.toAddMonoidHom w) =
        mapRange.addMonoidHom MvPolynomial.C.toAddMonoidHom (k w) := fun w => by
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp only [map_add, hv, hw]
    | single x c =>
      refine Finsupp.ext fun y => ?_
      rw [mapRange.addMonoidHom_apply, mapRange_single, ← smul_single_one x c, map_smul,
        ← smul_single_one x (MvPolynomial.C.toAddMonoidHom c), map_smul, Finsupp.smul_apply,
        MinusCriterion.extend_single_apply]
      simp
  refine lhom_ext' fun x => LinearMap.ext_ring ?_
  have h1 : MinusCriterion.extend (l := 1) k (single x 1) =
      mapRange.addMonoidHom MvPolynomial.C.toAddMonoidHom (k (single x 1)) :=
    Finsupp.ext fun y => MinusCriterion.extend_single_apply k x y
  have h2 : k (k (single x 1)) = 0 := LinearMap.congr_fun hk _
  simp only [LinearMap.comp_apply, lsingle_apply, LinearMap.zero_apply]
  rw [h1, key, h2, map_zero]

variable [Finite G]

/-- **The line `i = 0` of the full complex of a knot complex is the official column**: the bijection
of the generators respects the Maslov gradings, the filtration levels and the differentials. -/
theorem isFilteredIso_columnComplex (C : KnotFloer.KnotComplex G) :
    IsFilteredIso (C := columnComplex (infinityDifferential C.differential) C.alexander C.maslov
      C.infinityDifferential_sq (infinityDifferential_le C) (infinityDifferential_grading C))
      (C' := column C) (generatorEquiv C) :=
  ⟨fun x => add_zero (C.maslov x), fun x => zero_add (C.alexander x),
    equivMapDomain_columnDifferential C⟩

variable {D : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)} {A M : G → ℤ}

/-- **Every filtered complex of the proofs is an official column**: for a differential of a full
complex that need not commute with `U`, there is a knot complex with the same gradings whose column
is the line `i = 0` of the given one. -/
theorem exists_isFilteredIso_columnComplex (hD : D ∘ₗ D = 0)
    (hfil : ∀ p q, D (single p 1) q ≠ 0 → q.2 ≤ p.2 ∧ q.2 + A q.1 ≤ p.2 + A p.1)
    (hdeg : ∀ p q, D (single p 1) q ≠ 0 → M q.1 + 2 * q.2 = M p.1 + 2 * p.2 - 1) :
    ∃ (C : KnotFloer.KnotComplex G), C.maslov = M ∧ C.alexander = A ∧
      IsFilteredIso (C := columnComplex D A M hD hfil hdeg) (C' := column C) (generatorEquiv C) := by
  have h0 : ∀ x y : G, ∀ m ∈ (MinusCriterion.extend (l := 1) (columnDifferential D)
      (single x 1) y).support, m = 0 ∧ D (single (x, 0) 1) (y, 0) ≠ 0 := fun x y m hm => by
    rw [← columnDifferential_single]
    exact MinusCriterion.of_mem_support_extend hm
  let C : KnotFloer.KnotComplex G :=
    { differential := MinusCriterion.extend (columnDifferential D)
      maslov := M
      alexander := A
      finite_generator := inferInstance
      differential_sq := extend_comp_self (columnDifferential_sq D A hD hfil)
      maslov_differential := fun x y m hm => by
        obtain ⟨rfl, h⟩ := h0 x y m hm
        simpa using hdeg _ _ h
      alexander_differential := fun x y m hm => by
        obtain ⟨rfl, h⟩ := h0 x y m hm
        simpa using (hfil _ _ h).2 }
  refine ⟨C, rfl, rfl, fun x => add_zero (M x), fun x => zero_add (A x), fun v => ?_⟩
  have h : columnDifferential (infinityDifferential C.differential) = columnDifferential D :=
    (columnDifferential_eq C).trans (MinusCriterion.constantPart_extend _)
  exact (congrArg (fun f => equivMapDomain (generatorEquiv C) (f v)) h.symm).trans
    (equivMapDomain_columnDifferential C v)

end Published2.Links.KnotComplex
