/-
The row of the thick merges of a half slide contracts.
-/
import Canon.Lemmas.FoamCategories.Invariance.ExtendedColumns
import Canon.Lemmas.FoamCategories.Invariance.SlideComplexes
import Canon.Lemmas.FoamCategories.Invariance.StrandBesideString

/-!
# The collapse of a half slide

The terms `E_j E_i^(l+q+1) F_i^(r+q)` form a string beside a strand, with the cups as
differentials (`FoamCat.SlideCase.diffHom_lowL`).  It contracts when `r = 0`, so the cone of the
crossing is then homotopy equivalent to the complex of the terms `E_i^(l+q+1) E_j F_i^(r+q)`
(`FoamCat.SlideCase.coneEquivLowW`); otherwise it is homotopy equivalent to the term
`E_j F_i^(r-1)` in front of it, and the cone is that of a map out of this one term
(`FoamCat.SlideCase.nonempty_coneEquivFront`).

## Main results

* `FoamCat.SlideCase.coneEquivLowW`, `FoamCat.SlideCase.nonempty_coneEquivFront`.
-/

universe u v w

open CategoryTheory Limits CochainComplex CategoryTheory.Bicategory PresentedBicategory KacMoody
  KLRAlgebra
  MulOpposite

noncomputable section

namespace FoamCat

/-- The differential of the terms `E_j E_i^(p+1) F_i^(s)` is the scaled cup beside the strand. -/
theorem SlideData.diff_lowL_eq {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w}
    [CommRing k] {α : I → X}
    {R : X → List (Letter I) → List (Letter I) →
      Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
    {Q : I → I → MvPolynomial (Fin 2) k} [HasCoreRel α Q R] (D : SlideData α R Q)
    (hl : D.left = []) (hr : D.right = [])
    (hc : ∀ μ, D.scalar (μ + α D.i) D.i = D.scalar μ D.i) {mu : X} (p s : ℕ)
    (hv : D.base + QuantumGroup.Udot.wtDiv α (strandWord D.i D.j (p + 1) s) = mu)
    (hv₁ : D.base + QuantumGroup.Udot.wtDiv α (strandWord D.i D.j (p + 1 + 1) (s + 1)) = mu) :
    opOf (KacMoody.divIdem _ D.base mu hv ≫
      ((((D.scalar D.base D.i)⁻¹ : kˣ) : k) • strandCupCell (R := R) hv hv₁) ≫
        KacMoody.divIdem _ D.base mu hv₁) = D.diff .lowL p s := by
  have hD : slideDiffDiagram k α D.scalar D.base D.i D.j .lowL p s =
      (((D.scalar D.base D.i)⁻¹ : kˣ) : k) • strandCup k α D.base D.i D.j (p + 1) s := by
    unfold slideDiffDiagram
    rw [scalar_replicate_down D.base D.i hc]
    simp only [mul_one]
    rw [strandCup, cupDiagram, whisk_gen_of_eq (lam := D.base) (mu := D.base) _ _ _ _ _ rfl]
    simp [cupGen, markedWord, SlideTerm.place]
  have e3 := D.P_mul_diagOp_diffDiagram hl hr .lowL p s
  rw [hD] at e3
  have e4 : opOf ((((D.scalar D.base D.i)⁻¹ : kˣ) : k) • strandCupCell (R := R) hv hv₁) =
      P D.base [] (plainWord (slideWord .lowL D.i D.j p s)) * (D.cup (p + 1) s *
        D.middle .lowL p s) := by
    rw [← e3, opOf_smul, diagOp, map_smul, mul_smul_comm]
    refine congrArg _ ?_
    refine (opOf_cell
      (f := (divHom _ D.base mu hv : (PresentedBicategory.mk D.base : PresentedBicategory k (act α)
        (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶ PresentedBicategory.mk mu))
      (g := divHom _ D.base mu hv₁) (strandCup_mem_cells D.base D.i D.j (p + 1) s)).trans ?_
    rfl
  have e1 : opOf (KacMoody.divIdem (regEx := leftReg) (domEx := leftDom) (codEx := leftCod)
      (R := R) _ D.base mu hv) = D.idem .lowL p s := D.opOf_divIdem hl hr .lowL p s hv
  have e2 : opOf (KacMoody.divIdem (regEx := leftReg) (domEx := leftDom) (codEx := leftCod)
      (R := R) _ D.base mu hv₁) = D.idem .lowL (p + 1) (s + 1) :=
    D.opOf_divIdem hl hr .lowL (p + 1) (s + 1) hv₁
  rw [opOf_comp, opOf_comp, e1, e2, e4, SlideData.diff]
  simp only [← mul_assoc, D.idem_mul_P hl hr]

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)]
  {C : QuantumGroup.CartanDatum I} (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

variable (k α h Q c) in
/-- The idempotent of a product of divided powers, on the presented 1-morphism of `KacMoody.U`. -/
abbrev uIdem (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    (divHom w lam mu hw : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
      (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      (fun lam x y => coreRel (Ex := LeftGen I X) k α Q lam x y ∪ extendedRel k α h c lam x y)) ⟶
        PresentedBicategory.mk mu) ⟶ divHom w lam mu hw :=
  KacMoody.divIdem w lam mu hw

/-- The idempotent of a product of divided powers is an idempotent. -/
theorem uIdem_comp_self (hQ0 : ∀ i, Q i i = 0) (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    uIdem k α h Q c w lam mu hw ≫ uIdem k α h Q c w lam mu hw = uIdem k α h Q c w lam mu hw :=
  U.divIdem_comp_self k α h Q c hQ0 w lam mu hw

/-- A homogeneous span of diagrams cut by two idempotents is a morphism between the two products
of divided powers. -/
theorem exists_cutDivMap {w w' : List (ℤˣ × I × ℕ)} {lam mu : X}
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) (hw' : lam + QuantumGroup.Udot.wtDiv α w' = mu)
    {m : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hm : m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
      (plainWord w) (plainWord w'))
    {n : ℤ} (hmn : m ∈ PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h)) n) {t t' : ℤ}
    (hn : n = divShift C w + t - (divShift C w' + t')) (r : k) :
    ∃ φ : U.divPowObj k α h Q c C hα hQ0 hQ w lam mu hw t ⟶
        U.divPowObj k α h Q c C hα hQ0 hQ w' lam mu hw' t',
      divOp φ = opOf (uIdem k α h Q c w lam mu hw ≫
        (r • cell (divHom w lam mu hw) (divHom w' lam mu hw') m hm) ≫
          uIdem k α h Q c w' lam mu hw') := by
  refine exists_divMap _ ?_ (idem_sandwich_idem _ (U.divIdem_comp_self k α h Q c hQ0 w lam mu hw)
    (U.divIdem_comp_self k α h Q c hQ0 w' lam mu hw')) hn
  have h0 := fun (w : List (ℤˣ × I × ℕ)) =>
    Hom₂.mk_mem_degree
      (R := fun lam x y => coreRel (Ex := LeftGen I X) k α Q lam x y ∪ extendedRel k α h c lam x y)
      (x := plainWord w) (y := plainWord w)
      (seqIdem_mem_cells (k := k) (α := α) (regEx := leftReg) (domEx := leftDom)
        (codEx := leftCod) lam w [])
      (seqIdem_mem_homogeneousPart C (h := h) (leftDeg C h) hα lam w [])
  have h1 := Hom₂.comp_mem_degree (h0 w)
    (Hom₂.comp_mem_degree (Submodule.smul_mem _ r (Hom₂.mk_mem_degree
      (R := fun lam x y => coreRel (Ex := LeftGen I X) k α Q lam x y ∪ extendedRel k α h c lam x y)
      hm hmn)) (h0 w'))
  rw [add_zero, zero_add] at h1
  exact h1

namespace SlideCase

variable (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
  (S : SlideCase h Q C)

/-- Two exponents of a string beside the strand. -/
def IsStringPair (m m' : ℕ) : Prop :=
  (m : ℤ) - m' = (S.l : ℤ) + 1 - S.r

variable {S} in
/-- The next pair of exponents of a string. -/
theorem IsStringPair.succ {m m' m₁ m₁' : ℕ} (hm : S.IsStringPair m m') (e : m + 1 = m₁)
    (e' : m' + 1 = m₁') : S.IsStringPair m₁ m₁' := by
  subst e e'
  unfold IsStringPair at hm ⊢
  omega

/-- The exponents of the terms `E_j E_i^(l+q+1) F_i^(r+q)`. -/
theorem isStringPair_lowL (q : ℕ) : S.IsStringPair (S.l + q + 1) (S.r + q) := by
  unfold IsStringPair
  omega

variable {S} in
/-- A string beside the strand leads from the weight on the right to that on the left. -/
theorem IsStringPair.add_wtDiv {m m' : ℕ} (hm : S.IsStringPair m m') :
    S.base + QuantumGroup.Udot.wtDiv α (strandWord S.i S.j m m') = S.target α := by
  rw [wtDiv_strandWord, hm, target]

variable {S} in
/-- The weight on the right is that of the string. -/
theorem IsStringPair.coroot {m m' : ℕ} (hm : S.IsStringPair m m') :
    h S.i S.base = 1 - (m : ℤ) + m' := by
  rw [S.hbase]
  unfold IsStringPair at hm
  omega

/-- A term `E_j E_i^(m) F_i^(m')` of the string with its shift. -/
abbrev stringObj {m m' : ℕ} (hm : S.IsStringPair m m') : S.Hom (c := c) (α := α) hα hQ0 hQ :=
  U.divPowObj k α h Q c C hα hQ0 hQ (strandWord S.i S.j m m') S.base (S.target α) hm.add_wtDiv
    (S.shift + (C.d S.i : ℤ) * S.l)

variable {m m' m₁ m₁' : ℕ}

/-- The scaled cup between two terms of a string is a morphism. -/
theorem exists_upHom (hm : S.IsStringPair m m') :
    ∃ φ : S.stringObj (c := c) (α := α) hα hQ0 hQ hm ⟶ S.stringObj hα hQ0 hQ (hm.succ rfl rfl),
      divOp φ = opOf (uIdem k α h Q c _ S.base (S.target α) hm.add_wtDiv ≫
        ((((c S.base S.i)⁻¹ : kˣ) : k) • strandCupCell hm.add_wtDiv (hm.succ rfl rfl).add_wtDiv) ≫
          uIdem k α h Q c _ S.base (S.target α) (hm.succ rfl rfl).add_wtDiv) := by
  obtain ⟨φ, hφ⟩ := exists_cutDivMap (c := c) hα hQ0 hQ hm.add_wtDiv
    (hm.succ rfl rfl).add_wtDiv
    (strandCup_mem_cells S.base S.i S.j m m')
    (strandCup_mem_homogeneousPart C hα S.base S.i S.j hm.coroot)
    (t := S.shift + (C.d S.i : ℤ) * S.l) (t' := S.shift + (C.d S.i : ℤ) * S.l) (by
      simp [divShift, twoBlock, Nat.choose_succ_succ', Nat.choose_one_right]
      ring) (((c S.base S.i)⁻¹ : kˣ) : k)
  exact ⟨φ, hφ⟩

/-- The signed cap between two terms of a string is a morphism. -/
theorem exists_downHom (hm : S.IsStringPair m m') :
    ∃ φ : S.stringObj (c := c) (α := α) hα hQ0 hQ (hm.succ rfl rfl) ⟶ S.stringObj hα hQ0 hQ hm,
      divOp φ = opOf (uIdem k α h Q c _ S.base (S.target α) (hm.succ rfl rfl).add_wtDiv ≫
        ((-1 : k) ^ m • strandCapCell (hm.succ rfl rfl).add_wtDiv hm.add_wtDiv) ≫
          uIdem k α h Q c _ S.base (S.target α) hm.add_wtDiv) := by
  obtain ⟨φ, hφ⟩ := exists_cutDivMap (c := c) hα hQ0 hQ (hm.succ rfl rfl).add_wtDiv
    hm.add_wtDiv
    (strandCap_mem_cells S.base S.i S.j m m')
    (strandCap_mem_homogeneousPart C hα S.base S.i S.j hm.coroot)
    (t := S.shift + (C.d S.i : ℤ) * S.l) (t' := S.shift + (C.d S.i : ℤ) * S.l) (by
      simp [divShift, twoBlock, Nat.choose_succ_succ', Nat.choose_one_right]
      ring) ((-1 : k) ^ m)
  exact ⟨φ, hφ⟩

/-- The scaled cup of a string, as a morphism. -/
def upHom (hm : S.IsStringPair m m') (e : m + 1 = m₁) (e' : m' + 1 = m₁') :
    S.stringObj (c := c) (α := α) hα hQ0 hQ hm ⟶ S.stringObj hα hQ0 hQ (hm.succ e e') :=
  match m₁, m₁', e, e' with
  | _, _, rfl, rfl => (S.exists_upHom hα hQ0 hQ hm).choose

/-- The signed cap of a string, as a morphism. -/
def downHom (hm : S.IsStringPair m m') (e : m + 1 = m₁) (e' : m' + 1 = m₁') :
    S.stringObj (c := c) (α := α) hα hQ0 hQ (hm.succ e e') ⟶ S.stringObj hα hQ0 hQ hm :=
  match m₁, m₁', e, e' with
  | _, _, rfl, rfl => (S.exists_downHom hα hQ0 hQ hm).choose

include hQs in
/-- The differential of the string is the scaled cup. -/
theorem diffHom_lowL (q : ℕ) :
    S.diffHom (c := c) (α := α) hα hQ0 hQ hQs .lowL q =
      S.upHom hα hQ0 hQ (S.isStringPair_lowL q) rfl rfl := by
  have hc := (Fact.out : IsBubbleCompatible α h Q c).1
  refine divOp_injective ((S.op_diffHom hα hQ0 hQ hQs .lowL q).trans (Eq.trans ?_
    (S.exists_upHom hα hQ0 hQ (S.isStringPair_lowL q)).choose_spec.symm))
  exact ((S.data α c hQ0 hQs).diff_lowL_eq rfl rfl (fun μ => hc μ S.i) (S.l + q) (S.r + q)
    (S.isStringPair_lowL q).add_wtDiv ((S.isStringPair_lowL q).succ rfl rfl).add_wtDiv).symm

/-- Two cups of a string compose to zero. -/
theorem upHom_upHom {m₂ m₂' : ℕ} (hm : S.IsStringPair m m') (e : m + 1 = m₁) (e' : m' + 1 = m₁')
    (f : m₁ + 1 = m₂) (f' : m₁' + 1 = m₂') :
    S.upHom (c := c) (α := α) hα hQ0 hQ hm e e' ≫ S.upHom hα hQ0 hQ (hm.succ e e') f f' = 0 := by
  subst e e' f f'
  refine divOp_injective ((divOp_comp _ _).trans (Eq.trans ?_ divOp_zero.symm))
  rw [upHom, upHom, (S.exists_upHom hα hQ0 hQ hm).choose_spec,
    (S.exists_upHom hα hQ0 hQ (hm.succ rfl rfl)).choose_spec, ← opOf_comp]
  refine (congrArg opOf ?_).trans opOf_zero
  simp only [Category.assoc, Linear.smul_comp, Linear.comp_smul]
  rw [← Category.assoc (uIdem k α h Q c _ _ _ (hm.succ rfl rfl).add_wtDiv),
    uIdem_comp_self hQ0]
  have e0 := strandCup_comp_strandCup (k := k) (α := α) (h := h) (Q := Q) (c := c)
    (R := fun lam x y => coreRel (Ex := LeftGen I X) k α Q lam x y ∪ extendedRel k α h c lam x y)
    (hQ0 S.i) hm.add_wtDiv (hm.succ rfl rfl).add_wtDiv ((hm.succ rfl rfl).succ rfl rfl).add_wtDiv
  refine Eq.trans (congrArg (fun x => (((c S.base S.i)⁻¹ : kˣ) : k) •
    (((c S.base S.i)⁻¹ : kˣ) : k) • (uIdem k α h Q c _ _ _ hm.add_wtDiv ≫ x)) e0) ?_
  simp

/-- At the end of a string the cup, then the cap, is the identity. -/
theorem upHom_downHom (hm : S.IsStringPair m m') (h0 : m = 0 ∨ m' = 0) (e : m + 1 = m₁)
    (e' : m' + 1 = m₁') :
    S.upHom (c := c) (α := α) hα hQ0 hQ hm e e' ≫ S.downHom hα hQ0 hQ hm e e' = 𝟙 _ := by
  subst e e'
  have hc := (Fact.out : IsBubbleCompatible α h Q c).1
  refine divOp_injective ((divOp_comp _ _).trans (Eq.trans ?_ divOp_id.symm))
  rw [upHom, downHom, (S.exists_upHom hα hQ0 hQ hm).choose_spec,
    (S.exists_downHom hα hQ0 hQ hm).choose_spec, ← opOf_comp]
  refine congrArg opOf ?_
  simp only [Category.assoc, Linear.smul_comp, Linear.comp_smul, smul_smul]
  rw [← Category.assoc (uIdem k α h Q c _ _ _ (hm.succ rfl rfl).add_wtDiv),
    uIdem_comp_self hQ0]
  have e0 := strandCup_strandCap_zero (k := k) (h := h) (Q := Q) (c := c) (i := S.i) (j := S.j)
    (R := fun lam x y => coreRel (Ex := LeftGen I X) k α Q lam x y ∪ extendedRel k α h c lam x y)
    (hQ0 S.i) (by simp [hα, C.cartan_diag]) (fun μ => hc μ S.i) h0 hm.coroot hm.add_wtDiv
    (hm.succ rfl rfl).add_wtDiv
  simp only [Linear.smul_comp, Linear.comp_smul] at e0
  exact e0

/-- Further on, the cup then the cap plus the cap then the cup is the identity. -/
theorem upHom_downHom_add {m₂ m₂' : ℕ} (hm : S.IsStringPair m m') (e : m + 1 = m₁)
    (e' : m' + 1 = m₁') (f : m₁ + 1 = m₂) (f' : m₁' + 1 = m₂') :
    S.upHom (c := c) (α := α) hα hQ0 hQ (hm.succ e e') f f' ≫
        S.downHom hα hQ0 hQ (hm.succ e e') f f' +
      S.downHom hα hQ0 hQ hm e e' ≫ S.upHom hα hQ0 hQ hm e e' = 𝟙 _ := by
  subst e e' f f'
  have hc := (Fact.out : IsBubbleCompatible α h Q c).1
  refine divOp_injective ((divOp_add _ _).trans (Eq.trans ?_ divOp_id.symm))
  rw [divOp_comp, divOp_comp, upHom, upHom, downHom, downHom,
    (S.exists_upHom hα hQ0 hQ (hm.succ rfl rfl)).choose_spec,
    (S.exists_downHom hα hQ0 hQ (hm.succ rfl rfl)).choose_spec,
    (S.exists_upHom hα hQ0 hQ hm).choose_spec,
    (S.exists_downHom hα hQ0 hQ hm).choose_spec, ← opOf_comp, ← opOf_comp, ← opOf_add]
  refine congrArg opOf ?_
  simp only [Category.assoc, Linear.smul_comp, Linear.comp_smul, smul_smul]
  rw [← Category.assoc (uIdem k α h Q c _ _ _ ((hm.succ rfl rfl).succ rfl rfl).add_wtDiv),
    uIdem_comp_self hQ0,
    ← Category.assoc (uIdem k α h Q c _ _ _ hm.add_wtDiv),
    uIdem_comp_self hQ0]
  have e0 := strandCup_strandCap_succ (k := k) (h := h) (Q := Q) (c := c) (i := S.i) (j := S.j)
    (R := fun lam x y => coreRel (Ex := LeftGen I X) k α Q lam x y ∪ extendedRel k α h c lam x y)
    (hQ0 S.i) (by simp [hα, C.cartan_diag]) (fun μ => hc μ S.i) hm.coroot hm.add_wtDiv
    (hm.succ rfl rfl).add_wtDiv ((hm.succ rfl rfl).succ rfl rfl).add_wtDiv
  simp only [Linear.smul_comp, Linear.comp_smul, mul_comm ((-1 : k) ^ _)] at e0 ⊢
  exact e0

include hQs in
/-- A differential of the string, then the cap back, plus the cap, then the differential. -/
theorem diffHom_lowL_downHom_add (q : ℕ) :
    S.diffHom (c := c) (α := α) hα hQ0 hQ hQs .lowL (q + 1) ≫
        S.downHom hα hQ0 hQ (S.isStringPair_lowL (q + 1)) rfl rfl +
      S.downHom hα hQ0 hQ (S.isStringPair_lowL q) rfl rfl ≫
        S.diffHom hα hQ0 hQ hQs .lowL q = 𝟙 _ := by
  rw [S.diffHom_lowL hα hQ0 hQ hQs, S.diffHom_lowL hα hQ0 hQ hQs]
  exact S.upHom_downHom_add hα hQ0 hQ (S.isStringPair_lowL q) rfl rfl rfl rfl

/-- The string is contractible when `r = 0`. -/
def lowContraction (hr : S.r = 0) :
    Homotopy (𝟙 (S.complex (c := c) (α := α) hα hQ0 hQ hQs .lowL)) 0 :=
  natContraction (S.isZero_zeroObj hα hQ0 hQ) _ _
    (fun q => S.downHom hα hQ0 hQ (S.isStringPair_lowL q) rfl rfl)
    (by
      rw [S.diffHom_lowL hα hQ0 hQ hQs]
      exact S.upHom_downHom hα hQ0 hQ _ (Or.inr (by omega)) rfl rfl)
    (S.diffHom_lowL_downHom_add hα hQ0 hQ hQs)

/-- Two 1-morphisms between the two weights have a sum. -/
instance hasBinaryBiproducts_hom : HasBinaryBiproducts (S.Hom (c := c) (α := α) hα hQ0 hQ) :=
  letI := U.grading k α h Q c C hα hQ0 hQ
  hasBinaryBiproducts_of_finite_biproducts _

/-- **The half slide collapses onto its thick terms when `r = 0`.** -/
def coneEquivLowW (hr : S.r = 0) :
    HomotopyEquiv (mappingCone (S.crossMap (c := c) (α := α) hα hQ0 hQ hQs))
      (S.complex hα hQ0 hQ hQs .lowW) :=
  (S.columnData hα hQ0 hQ hQs).homotopyEquiv (S.lowContraction hα hQ0 hQ hQs hr)

section Front

variable (hr : S.r ≠ 0)

include hr in
/-- The exponents of the term in front of the string. -/
theorem isStringPair_front : S.IsStringPair 0 (S.r - 1) := by
  have := S.hlr
  unfold IsStringPair
  omega

include hr in
/-- The first exponent of the string is one above that of the term in front. -/
theorem front_succ : 0 + 1 = S.l + 0 + 1 ∧ S.r - 1 + 1 = S.r + 0 := by
  have := S.hlr
  omega

/-- The term `E_j F_i^(r-1)` in front of the string. -/
abbrev frontObj : S.Hom (c := c) (α := α) hα hQ0 hQ :=
  S.stringObj hα hQ0 hQ (S.isStringPair_front hr)

/-- The map out of the term in front. -/
def frontHom : S.frontObj (c := c) (α := α) hα hQ0 hQ hr ⟶ S.obj hα hQ0 hQ .lowL 0 :=
  S.upHom hα hQ0 hQ (S.isStringPair_front hr) (S.front_succ hr).1 (S.front_succ hr).2

include hQs in
/-- The map out of the term in front, then the differential, is zero. -/
theorem frontHom_diffHom :
    S.frontHom (c := c) (α := α) hα hQ0 hQ hr ≫ S.diffHom hα hQ0 hQ hQs .lowL 0 = 0 := by
  rw [frontHom, S.diffHom_lowL hα hQ0 hQ hQs]
  exact S.upHom_upHom hα hQ0 hQ _ _ _ rfl rfl

/-- The term in front is homotopy equivalent to the string. -/
def frontEquiv :
    HomotopyEquiv ((HomologicalComplex.single (S.Hom (c := c) (α := α) hα hQ0 hQ)
      (ComplexShape.up ℤ) 0).obj (S.frontObj hα hQ0 hQ hr))
      (S.complex hα hQ0 hQ hQs .lowL) :=
  natSingleEquiv (S.isZero_zeroObj hα hQ0 hQ) _ _ (S.frontHom hα hQ0 hQ hr)
    (S.frontHom_diffHom hα hQ0 hQ hQs hr)
    (S.downHom hα hQ0 hQ (S.isStringPair_front hr) (S.front_succ hr).1 (S.front_succ hr).2)
    (fun q => S.downHom hα hQ0 hQ (S.isStringPair_lowL q) rfl rfl)
    (S.upHom_downHom hα hQ0 hQ _ (Or.inl rfl) _ _)
    (by
      rw [S.diffHom_lowL hα hQ0 hQ hQs, frontHom]
      exact S.upHom_downHom_add hα hQ0 hQ (S.isStringPair_front hr) _ _ rfl rfl)
    (S.diffHom_lowL_downHom_add hα hQ0 hQ hQs)

/-- **The half slide collapses onto its thick terms with `E_j F_i^(r-1)` in front when
`r ≠ 0`.** -/
theorem nonempty_coneEquivFront :
    Nonempty (HomotopyEquiv (mappingCone (S.crossMap (c := c) (α := α) hα hQ0 hQ hQs))
      (mappingCone ((S.frontEquiv hα hQ0 hQ hQs hr).hom ≫
        (S.columnData hα hQ0 hQ hQs).low))) :=
  (nonempty_coneEquiv_of_source (S.frontEquiv hα hQ0 hQ hQs hr)
    (S.columnData hα hQ0 hQ hQs).low).map fun e =>
      (S.columnData hα hQ0 hQ hQs).lowEquiv.trans e.symm

end Front

end SlideCase

end FoamCat

end
