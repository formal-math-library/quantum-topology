/-
The foam step of a crossing among further strands.
-/
import Canon.Lemmas.FoamCategories.Comparison.CrossingDegrees

/-!
# The foam step of a crossing among further strands

Let two words be read as two neighbouring resolutions of a crossing with further strands, so that
their modules are polynomials in the variables of the strands over those of the resolutions.  The
map of a foam between them has coefficients that are maps of the modules of the resolutions, each
of the degree of the foam less that of its monomial.  These vanish below degree `1`: so a non-zero
map has degree at least `1`, and at degree `1` it does not see the strands and acts by a multiple
of the differential of the crossing.

* `FoamCat.exists_spreadCoefficients`: the coefficients of the map of a foam.
* `FoamCat.one_le_degree_spreadStep`: **the degree of a step among further strands**.
* `FoamCat.exists_unit_spreadStep`: **the step is the differential of the crossing**.
-/

noncomputable section

namespace FoamCat

open MvPolynomial PresentedBicategory

variable {k : Type} [Field k] [CharZero k] {a b N n : ℕ} {t t' : CrossingState a b}
  {w w' : List WebStep} {l l' : List ℕ} {h : wordAct (webAct n) w (some l) = some l'}
  {h' : wordAct (webAct n) w' (some l) = some l'} {ι : Type} {wt : ι → ℤ}

variable (h h' t t' wt) in
/-- Two words read as two resolutions of a crossing among strands with variables `ι`: maps of the
variables of the resolutions into those of the words, and of those of the second word back to
polynomials in the strands with coefficients in those of the second resolution. -/
structure SpreadStep (k : Type) [Field k] [CharZero k] where
  /-- The boundary of the crossing among the ends of the words. -/
  ends : MvPolynomial (crossingWeb a b t).BoundaryVar k →ₐ[k]
    MvPolynomial (Σ e, Fin (endColour l l' e)) k
  /-- The first resolution in the first word. -/
  source : MvPolynomial (crossingWeb a b t).Var k →ₐ[k] MvPolynomial (wordWeb h).Var k
  /-- The second resolution in the second word. -/
  target : MvPolynomial (crossingWeb a b t').Var k →ₐ[k] MvPolynomial (wordWeb h').Var k
  /-- The second word over the strands and the second resolution. -/
  split : MvPolynomial (wordWeb h').Var k →ₐ[k]
    MvPolynomial ι (MvPolynomial (crossingWeb a b t').Var k)
  /-- The boundary is kept on the source. -/
  source_ends : ∀ r, source ((crossingWeb a b t).boundaryInclusion k r) =
    (wordWeb h).boundaryInclusion k (ends r)
  /-- The boundary is kept on the target. -/
  split_ends : ∀ r, split ((wordWeb h').boundaryInclusion k (ends r)) =
    C ((crossingWeb a b t').boundaryInclusion k r)
  /-- The rows go to the rows on the source. -/
  source_rows : ∀ P ∈ Ideal.span (Set.range ((crossingWeb a b t).rowRight k)),
    source P ∈ Ideal.span (Set.range ((wordWeb h).rowRight k))
  /-- The rows are exactly what has all coefficients in the rows. -/
  mem_rows_iff : ∀ Q, Q ∈ Ideal.span (Set.range ((wordWeb h').rowRight k)) ↔
    ∀ μ, (split Q).coeff μ ∈ Ideal.span (Set.range ((crossingWeb a b t').rowRight k))
  /-- The second resolution is free of the strands modulo the rows. -/
  split_target : ∀ Q μ, (split (target Q) - C Q).coeff μ ∈
    Ideal.span (Set.range ((crossingWeb a b t').rowRight k))
  /-- The first resolution generates over the ends. -/
  span_source : ∀ P : MvPolynomial (wordWeb h).Var k,
    bimoduleClass h N P ∈ Submodule.span (MvPolynomial (Σ e, Fin (endColour l l' e)) k)
      (Set.range fun P' => bimoduleClass h N (source P'))
  /-- Degrees are kept on the source. -/
  source_degree : ∀ P j, IsWeightedHomogeneous MarkedWeb.varDegree P j →
    IsWeightedHomogeneous MarkedWeb.varDegree (source P) j
  /-- Degrees are kept on the target, strands weighted. -/
  split_degree : ∀ Q j, IsWeightedHomogeneous MarkedWeb.varDegree Q j → ∀ μ,
    IsWeightedHomogeneous MarkedWeb.varDegree ((split Q).coeff μ) (j - Finsupp.weight wt μ)
  /-- The strands have positive degree. -/
  weight_pos : ∀ i, 0 < wt i

variable {K : Type} [Field K] [Algebra k K] {x : Fin n → K} {m : FoamCell k}
  {hx : AlgebraicIndependent k x} {hl : l.sum ≤ n}
  (S : SpreadStep (N := N) (h := h) (h' := h') (t := t) (t' := t') (wt := wt) k)
  (hm : m ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some l) w w')

/-- **The coefficients of the map of a foam** are maps of the modules of the resolutions; where
all of them vanish the map does. -/
theorem exists_spreadCoefficients :
    ∃ φ : (ι →₀ ℕ) → ((crossingStabilisation k N t).Quot →ₗ[MvPolynomial
        (crossingWeb a b t).BoundaryVar k] (crossingStabilisation k N t').Quot),
      (∀ μ P Q, foamQuotMap h h' hx hl N m hm (bimoduleClass h N (S.source P)) =
          bimoduleClass h' N Q →
        φ μ (Submodule.Quotient.mk (show (crossingStabilisation k N t).P from P)) =
          Submodule.Quotient.mk
            (show (crossingStabilisation k N t').P from (S.split Q).coeff μ)) ∧
        ((∀ μ, φ μ = 0) → foamQuotMap h h' hx hl N m hm = 0) := by
  classical
  have key : ∀ μ, ∃ φ : (crossingStabilisation k N t).Quot →ₗ[MvPolynomial
      (crossingWeb a b t).BoundaryVar k] (crossingStabilisation k N t').Quot,
      ∀ P Q, foamQuotMap h h' hx hl N m hm (bimoduleClass h N (S.source P)) =
          bimoduleClass h' N Q →
        φ (Submodule.Quotient.mk (show (crossingStabilisation k N t).P from P)) =
          Submodule.Quotient.mk
            (show (crossingStabilisation k N t').P from (S.split Q).coeff μ) := fun μ =>
    exists_transportedQuotMap (N := N) h h' (hx := hx) (hl := hl) hm
      (hexact := isExact_crossingWeb t) (hW := sum_rowLeft_mul_rowRight_crossingWeb N t)
      (hexact' := isExact_crossingWeb t') (hW' := sum_rowLeft_mul_rowRight_crossingWeb N t')
      S.ends S.source ((lcoeff (MvPolynomial (crossingWeb a b t').Var k) μ).restrictScalars k ∘ₗ
        S.split.toLinearMap)
      S.source_ends (fun r Q => by simp [S.split_ends])
      S.source_rows (fun Q hQ => (S.mem_rows_iff Q).1 hQ μ)
  choose φ hφ using key
  refine ⟨φ, hφ, fun h0 => LinearMap.ext fun q => ?_⟩
  obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [LinearMap.zero_apply]
  refine Submodule.span_induction (p := fun q _ => foamQuotMap h h' hx hl N m hm q = 0)
    ?_ (map_zero _) (fun _ _ _ _ e e' => by rw [map_add, e, e', add_zero])
    (fun r _ _ e => by rw [map_smul, e, smul_zero]) (S.span_source P)
  rintro _ ⟨P', rfl⟩
  obtain ⟨Q, hQ⟩ := Submodule.Quotient.mk_surjective _
    (foamQuotMap h h' hx hl N m hm (bimoduleClass h N (S.source P')))
  refine hQ.symm.trans ((Submodule.Quotient.mk_eq_zero _).2 ((S.mem_rows_iff Q).2 fun μ => ?_))
  exact (Submodule.Quotient.mk_eq_zero _).1 ((hφ μ P' Q hQ.symm).symm.trans (by rw [h0]; rfl))

variable {S hm} {d : ℤ}

/-- A coefficient is graded, of the degree of the foam less that of its monomial. -/
theorem exists_homogeneous_spreadCoefficient
    (hdeg : m ∈ PreCell.homogeneousPart k FoamGen.degree d) {μ : ι →₀ ℕ}
    {φ : (crossingStabilisation k N t).Quot →ₗ[MvPolynomial (crossingWeb a b t).BoundaryVar k]
      (crossingStabilisation k N t').Quot}
    (hφ : ∀ P Q, foamQuotMap h h' hx hl N m hm (bimoduleClass h N (S.source P)) =
        bimoduleClass h' N Q →
      φ (Submodule.Quotient.mk (show (crossingStabilisation k N t).P from P)) =
        Submodule.Quotient.mk (show (crossingStabilisation k N t').P from (S.split Q).coeff μ))
    (P : MvPolynomial (crossingWeb a b t).Var k) (j : ℤ)
    (hP : IsWeightedHomogeneous MarkedWeb.varDegree P (j - (crossingWeb a b t).shift)) :
    ∃ Q : MvPolynomial (crossingWeb a b t').Var k,
      IsWeightedHomogeneous MarkedWeb.varDegree Q (j + ((wordWeb h).shift -
          (crossingWeb a b t).shift + d - ((wordWeb h').shift - (crossingWeb a b t').shift) -
            Finsupp.weight wt μ) - (crossingWeb a b t').shift) ∧
        φ (Submodule.Quotient.mk (show (crossingStabilisation k N t).P from P)) =
          Submodule.Quotient.mk (show (crossingStabilisation k N t').P from Q) := by
  obtain ⟨Q, hQ, e⟩ := exists_homogeneous_foamQuotMap h h' (hx := hx) (hl := hl) N (hm := hm)
    hdeg (P := S.source P) (j := j - (crossingWeb a b t).shift + (wordWeb h).shift)
    (by rw [add_sub_cancel_right]; exact S.source_degree P _ hP)
  refine ⟨_, ?_, hφ P Q e⟩
  have hdeg' := S.split_degree Q _ hQ μ
  refine (congrArg (IsWeightedHomogeneous MarkedWeb.varDegree _) ?_).mpr hdeg'
  ring

/-- Monomials of the strands have degree `≥ 0`, and `0` only for the empty one. -/
theorem weight_nonneg_and_eq_zero (hwt : ∀ i, 0 < wt i) (μ : ι →₀ ℕ) :
    0 ≤ Finsupp.weight wt μ ∧ (Finsupp.weight wt μ = 0 → μ = 0) := by
  rw [Finsupp.weight_apply]
  have hpos : ∀ i ∈ μ.support, 0 < μ i • wt i := fun i hi =>
    nsmul_pos (hwt i) (Finsupp.mem_support_iff.1 hi)
  refine ⟨Finset.sum_nonneg fun i hi => (hpos i hi).le, fun h0 => ?_⟩
  by_contra hμ
  exact (Finset.sum_pos hpos (Finsupp.support_nonempty_iff.2 hμ)).ne' h0

/-- **A step among further strands with non-zero map has degree at least `1`.** -/
theorem one_le_degree_spreadStep {positive : Bool} (hs : CrossingStep positive t t')
    (hdeg : m ∈ PreCell.homogeneousPart k FoamGen.degree d)
    (hne : foamQuotMap h h' hx hl N m hm ≠ 0)
    (S : SpreadStep (N := N) (h := h) (h' := h') (t := t) (t' := t') (wt := wt) k) :
    1 ≤ (wordWeb h).shift - (crossingWeb a b t).shift + d -
      ((wordWeb h').shift - (crossingWeb a b t').shift) := by
  obtain ⟨φ, hφ, hzero⟩ := exists_spreadCoefficients (hx := hx) (hl := hl) S hm
  obtain ⟨μ, hμ⟩ : ∃ μ, φ μ ≠ 0 := by
    by_contra! h0
    exact hne (hzero h0)
  have h₁ := one_le_degree_of_ne_zero hs (φ μ) _
    (exists_homogeneous_spreadCoefficient hdeg (hφ μ)) hμ
  have h₂ := (weight_nonneg_and_eq_zero S.weight_pos μ).1
  omega

/-- **A step of degree `1` among further strands is the differential of the crossing**: its map
is a multiple by a unit of the map of rings of the differential and does not see the strands. -/
theorem exists_unit_spreadStep {positive : Bool} (hs : CrossingStep positive t t')
    (hN : a + t.1 ≤ N) (hN' : a + t'.1 ≤ N)
    (hdeg : m ∈ PreCell.homogeneousPart k FoamGen.degree d)
    (hd : (wordWeb h).shift - (crossingWeb a b t).shift + d -
      ((wordWeb h').shift - (crossingWeb a b t').shift) = 1)
    (hne : foamQuotMap h h' hx hl N m hm ≠ 0)
    (S : SpreadStep (N := N) (h := h) (h' := h') (t := t) (t' := t') (wt := wt) k) :
    ∃ c : kˣ, ∀ P : MvPolynomial (crossingWeb a b t).Var k,
      foamQuotMap h h' hx hl N m hm (bimoduleClass h N (S.source P)) =
        bimoduleClass h' N (S.target ((c : k) •
          ColouredKR.crossingDifferential k N a b positive t t' (Finsupp.single ∅ P) ∅)) := by
  classical
  obtain ⟨φ, hφ, hzero⟩ := exists_spreadCoefficients (hx := hx) (hl := hl) S hm
  have hvan : ∀ μ, μ ≠ 0 → φ μ = 0 := fun μ hμ => by
    by_contra h0
    have h₁ := one_le_degree_of_ne_zero hs (φ μ) _
      (exists_homogeneous_spreadCoefficient hdeg (hφ μ)) h0
    obtain ⟨h₂, h₃⟩ := weight_nonneg_and_eq_zero S.weight_pos μ
    exact hμ (h₃ (by omega))
  obtain ⟨c, hc⟩ := exists_unit_stepValue hs hN hN' (φ 0)
    (fun P j hP => by
      obtain ⟨Q, hQ, e⟩ := exists_homogeneous_spreadCoefficient hdeg (hφ 0) P j hP
      exact ⟨Q, by rwa [hd, map_zero, sub_zero] at hQ, e⟩)
    fun h0 => hne (hzero fun μ => by
      by_cases hμ : μ = 0
      · exact hμ ▸ h0
      · exact hvan μ hμ)
  refine ⟨c, fun P => ?_⟩
  have e := hc P
  set Q : MvPolynomial (crossingWeb a b t').Var k := (c : k) •
    ColouredKR.crossingDifferential k N a b positive t t' (Finsupp.single ∅ P) ∅
  obtain ⟨Q₁, hQ₁⟩ : ∃ Q₁ : MvPolynomial (wordWeb h').Var k, bimoduleClass h' N Q₁ =
      foamQuotMap h h' hx hl N m hm (bimoduleClass h N (S.source P)) :=
    match Submodule.Quotient.mk_surjective _
      (foamQuotMap h h' hx hl N m hm (bimoduleClass h N (S.source P))) with
    | ⟨Q₁, hQ₁⟩ => ⟨Q₁, hQ₁⟩
  refine hQ₁.symm.trans ((Submodule.Quotient.eq _).2 ((S.mem_rows_iff _).2 fun μ => ?_))
  have e₁ := hφ μ P Q₁ hQ₁.symm
  have e₂ : (S.split Q₁).coeff μ - (C Q : MvPolynomial ι _).coeff μ ∈
      Ideal.span (Set.range ((crossingWeb a b t').rowRight k)) := by
    by_cases hμ : μ = 0
    · subst hμ
      rw [coeff_zero_C]
      exact (Submodule.Quotient.eq _).1 (e₁.symm.trans e)
    · rw [coeff_C, if_neg (Ne.symm hμ), sub_zero]
      exact (Submodule.Quotient.mk_eq_zero _).1 (e₁.symm.trans (by rw [hvan μ hμ]; rfl))
  have e₃ := S.split_target Q μ
  rw [coeff_sub] at e₃
  convert sub_mem e₂ e₃ using 1
  show (S.split (Q₁ - S.target Q)).coeff μ = _
  rw [map_sub, coeff_sub]
  abel

end FoamCat

end
