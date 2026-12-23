/-
The terms of a half slide as composites.
-/
import Canon.Lemmas.FoamCategories.Invariance.DivPowComposite
import Canon.Lemmas.FoamCategories.Invariance.SidewaysWord
import Canon.Lemmas.FoamCategories.Invariance.SlideEntries
import Canon.Lemmas.FoamCategories.Invariance.StringRickard

/-!
# The terms of a half slide as composites

The operators of the differentials and of the crossing of a half slide as diagrams between the
idempotents (`FoamCat.SlideCase.op_diffHom_cut`, `FoamCat.SlideCase.op_cross_cut`,
`FoamCat.SlideCase.op_front_low`, `FoamCat.SlideCase.op_diffHom_lowW`) and those of a morphism
of one factor of a composite of products of divided powers beside the identity of the other
(`FoamCat.divOp_compLeft`, `FoamCat.divOp_compRight`).
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody KLRAlgebra

noncomputable section

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)]
  {C : QuantumGroup.CartanDatum I} (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

section Composite

omit [AddCommGroup X] in
/-- The plain word of a concatenation is the concatenation of the plain words. -/
theorem plainWord_concat (w w' : List (ℤˣ × I × ℕ)) :
    plainWord (w ++ w') = plainWord w ++ plainWord w' :=
  List.flatMap_append

variable {hα hQ0 hQ} {W W₁ V V₁ : List (ℤˣ × I × ℕ)} {lam mu nu : X}
  {hW : lam + QuantumGroup.Udot.wtDiv α W = mu} {hV : mu + QuantumGroup.Udot.wtDiv α V = nu}
  {t t' t₁ t₁' : ℤ}

/-- The operator of a diagram on the first factor beside the identity of the second. -/
theorem divOp_compLeft {hW₁ : lam + QuantumGroup.Udot.wtDiv α W₁ = mu}
    (φ : U.divPowObj k α h Q c C hα hQ0 hQ W lam mu hW t ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ W₁ lam mu hW₁ t₁)
    {M : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hM : M ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
      (plainWord W) (plainWord W₁)) (r : k)
    (hφ : divOp φ = opOf (uIdem k α h Q c W lam mu hW ≫
      (r • cell (divHom W lam mu hW) (divHom W₁ lam mu hW₁) M hM) ≫
        uIdem k α h Q c W₁ lam mu hW₁)) :
    divOp (divCompMap hα hQ0 hQ hW hV φ (𝟙 (U.divPowObj k α h Q c C hα hQ0 hQ V mu nu hV t'))) =
      opOf (uIdem k α h Q c (V ++ W) lam nu (add_wtDiv_append hW hV)) *
        (r • (P lam [] (plainWord (V ++ W)) *
          diagOp α _ lam (whisk k (plainWord V) [] M))) *
        opOf (uIdem k α h Q c (V ++ W₁) lam nu (add_wtDiv_append hW₁ hV)) := by
  have hM' : r • whisk k (plainWord V) [] M ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) lam (plainWord (V ++ W)) (plainWord (V ++ W₁)) := by
    refine Submodule.smul_mem _ r ?_
    rw [plainWord_concat, plainWord_concat]
    simpa using whisk_mem_cells (a := lam) (plainWord V) ([] : List (Letter I))
      (by simpa using hM)
  have e : divEntry φ = KacMoody.divIdem W lam mu hW ≫
      cell (seqHom (relU α h Q c) W lam mu hW) (seqHom (relU α h Q c) W₁ lam mu hW₁) (r • M)
        (Submodule.smul_mem _ r hM) ≫ KacMoody.divIdem W₁ lam mu hW₁ := opOf_injective hφ
  have e' := divEntry_compLeft (hV := hV) (t' := t') φ (Submodule.smul_mem _ r hM)
    (by rw [map_smul]; exact hM') e
  rw [divOp, e']
  simp only [map_smul]
  exact opOf_cut _ _ (by
    rw [plainWord_concat, plainWord_concat]
    simpa using whisk_mem_cells (a := lam) (plainWord V) ([] : List (Letter I))
      (by simpa using hM)) r

/-- The operator of a diagram on the second factor beside the identity of the first. -/
theorem divOp_compRight {hV₁ : mu + QuantumGroup.Udot.wtDiv α V₁ = nu}
    (ψ : U.divPowObj k α h Q c C hα hQ0 hQ V mu nu hV t' ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ V₁ mu nu hV₁ t₁')
    {N : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hN : N ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) mu
      (plainWord V) (plainWord V₁)) (r : k)
    (hψ : divOp ψ = opOf (uIdem k α h Q c V mu nu hV ≫
      (r • cell (divHom V mu nu hV) (divHom V₁ mu nu hV₁) N hN) ≫
        uIdem k α h Q c V₁ mu nu hV₁)) :
    divOp (divCompMap hα hQ0 hQ hW hV (𝟙 (U.divPowObj k α h Q c C hα hQ0 hQ W lam mu hW t)) ψ) =
      opOf (uIdem k α h Q c (V ++ W) lam nu (add_wtDiv_append hW hV)) *
        (r • (P lam [] (plainWord (V ++ W)) *
          diagOp α _ lam (whisk k [] (plainWord W) N))) *
        opOf (uIdem k α h Q c (V₁ ++ W) lam nu (add_wtDiv_append hW hV₁)) := by
  have hN₀ : whisk k [] (plainWord W) N ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) lam (plainWord (V ++ W)) (plainWord (V₁ ++ W)) := by
    rw [plainWord_concat, plainWord_concat]
    simpa using whisk_mem_cells (a := lam) ([] : List (Letter I)) (plainWord W)
      (by rw [wordAct_plainWord, hW]; exact hN)
  have e : divEntry ψ = KacMoody.divIdem V mu nu hV ≫
      cell (seqHom (relU α h Q c) V mu nu hV) (seqHom (relU α h Q c) V₁ mu nu hV₁) (r • N)
        (Submodule.smul_mem _ r hN) ≫ KacMoody.divIdem V₁ mu nu hV₁ := opOf_injective hψ
  have e' := divEntry_compRight (hW := hW) (t := t) ψ (Submodule.smul_mem _ r hN)
    (by rw [map_smul]; exact Submodule.smul_mem _ r hN₀) e
  rw [divOp, e']
  simp only [map_smul]
  exact opOf_cut _ _ hN₀ r

end Composite

/-- The scaled cup into the first thick column, then its crossing, is the cup right of the strand
with the crossing, between the idempotents. -/
theorem SlideData.front_low
    {R : X → List (Letter I) → List (Letter I) →
      Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))} [HasCoreRel α Q R]
    (D : SlideData α R Q) (hl : D.left = []) (hr : D.right = []) {p s r : ℕ} (hp : p = 0)
    (hs : s = r + 1) (e : Module.End k (UFam k α R D.base)) (x : k) :
    e * (x • (P D.base [] (plainWord (strandWord D.i D.j 0 r)) *
        diagOp α R D.base (strandCup k α D.base D.i D.j 0 r))) *
          D.idem .lowL p s * D.mapOp MergedColumn.low p s =
      e * (x • rightCup k α R D.base D.i D.j 0 r) * D.idem .lowW p s := by
  subst hp hs
  rw [D.mapOp_low_zero hl hr, ← P_mul_diagOp_rightCup (α := α) (R := R) D.base D.i D.j 0 r]
  have hm : strandCup k α D.base D.i D.j 0 r ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) D.base
      (plainWord (strandWord D.i D.j 0 r))
      (plainWord (slideWord .lowL D.i D.j 0 (r + 1))) :=
    strandCup_mem_cells (k := k) (α := α) D.base D.i D.j 0 r
  set Y := P D.base [] (plainWord (slideWord .lowL D.i D.j 0 (r + 1))) * diagOp α R D.base
    (gen k α D.base [] (Gen.cross D.j D.i) (List.replicate (r + 1) (-1, D.i)))
  have hY : D.idem .lowL 0 (r + 1) * Y = Y * D.idem .lowW 0 (r + 1) :=
    D.idem_lowL_mul_cross hl hr (r + 1)
  set C' := P D.base [] (plainWord (strandWord D.i D.j 0 r)) *
    diagOp α R D.base (strandCup k α D.base D.i D.j 0 r)
  set L := D.idem .lowL 0 (r + 1)
  set W := D.idem .lowW 0 (r + 1)
  have hC : C' * Y =
      P D.base [] (List.replicate 0 (1, D.i) ++ (1, D.j) :: List.replicate r (-1, D.i)) *
        diagOp α R D.base
          (gen k α D.base (List.replicate 0 (1, D.i) ++ [(1, D.j)]) (Gen.lunit D.i)
              (List.replicate r (-1, D.i)) *
            gen k α D.base (List.replicate 0 (1, D.i)) (Gen.cross D.j D.i)
              (List.replicate (r + 1) (-1, D.i))) := by
    refine (P_mul_diagOp_mul D.base hm _).trans ?_
    rw [strandCup, cupDiagram, whisk_gen_of_eq (lam := D.base) (mu := D.base) _ _ _ _ _ rfl]
    simp [cupGen, strandWord, twoBlock, plainWord]
  rw [← hC]
  simp only [mul_smul_comm, smul_mul_assoc]
  refine congrArg (x • ·) ?_
  calc e * C' * L * (L * Y * W) = e * C' * ((L * L) * Y) * W := by simp only [mul_assoc]
    _ = e * (C' * Y) * (W * W) := by
        rw [D.idem_mul_self hl hr, hY]
        simp only [mul_assoc]
    _ = e * (C' * Y) * W := by rw [D.idem_mul_self hl hr]

namespace SlideCase

variable (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
  (S : SlideCase h Q C)

attribute [local instance] fintypeWordOf

omit [Fact (IsBubbleCompatible α h Q c)] in
/-- The idempotent of a term, as the operator of its 2-morphism. -/
theorem idem_eq_opOf (t : SlideTerm) (q : ℕ) :
    (S.data α c hQ0 hQs).idem t (S.l + q) (S.r + q) =
      opOf (uIdem k α h Q c (slideWord t S.i S.j (S.l + q) (S.r + q)) S.base (S.target α)
        (S.add_wtDiv t q)) :=
  ((S.data α c hQ0 hQs).opOf_divIdem rfl rfl t _ _ (S.add_wtDiv t q)).symm

/-- The operator of a differential as a diagram between the idempotents. -/
theorem op_diffHom_cut (t : SlideTerm) (q : ℕ) :
    divOp (S.diffHom (c := c) (α := α) hα hQ0 hQ hQs t q) =
      opOf (uIdem k α h Q c _ S.base (S.target α) (S.add_wtDiv t q)) *
        (P S.base [] (plainWord (slideWord t S.i S.j (S.l + q) (S.r + q))) *
          diagOp α _ S.base
            (slideDiffDiagram k α c S.base S.i S.j t (S.l + q) (S.r + q))) *
        opOf (uIdem k α h Q c _ S.base (S.target α) (S.add_wtDiv t (q + 1))) := by
  rw [S.op_diffHom, (S.data α c hQ0 hQs).diff_eq_cut rfl rfl, ← S.idem_eq_opOf hQ0 hQs,
    ← S.idem_eq_opOf hQ0 hQs]
  rfl

/-- The crossing of a column as a diagram between the idempotents. -/
theorem op_cross_cut (q : ℕ) :
    divOp (S.homs (c := c) (α := α) hα hQ0 hQ hQs q).cross =
      opOf (uIdem k α h Q c _ S.base (S.target α) (S.add_wtDiv .srcA q)) *
        (P S.base [] (plainWord (slideWord .srcA S.i S.j (S.l + q) (S.r + q))) *
          diagOp α _ S.base (gen k α S.base [] (Gen.cross S.j S.i)
            (List.replicate (S.l + q) (1, S.i) ++ List.replicate (S.r + q) (-1, S.i)))) *
        opOf (uIdem k α h Q c _ S.base (S.target α) (S.add_wtDiv .srcB q)) := by
  rw [(S.homs hα hQ0 hQ hQs q).op_cross, columnOp, (S.data α c hQ0 hQs).mapOp_cross rfl rfl,
    ← S.idem_eq_opOf hQ0 hQs, ← S.idem_eq_opOf hQ0 hQs]
  rfl

/-- The operator of the scaled cup of a string beside the strand. -/
theorem op_upHom {m m' m₁ m₁' : ℕ} (hm : S.IsStringPair m m') (e : m + 1 = m₁)
    (e' : m' + 1 = m₁') :
    divOp (S.upHom (c := c) (α := α) hα hQ0 hQ hm e e') =
      opOf (uIdem k α h Q c _ S.base (S.target α) hm.add_wtDiv) *
        ((((c S.base S.i)⁻¹ : kˣ) : k) • (P S.base [] (plainWord (strandWord S.i S.j m m')) *
          diagOp α _ S.base (strandCup k α S.base S.i S.j m m'))) *
        opOf (uIdem k α h Q c _ S.base (S.target α) (hm.succ e e').add_wtDiv) := by
  subst e e'
  rw [upHom, (S.exists_upHom hα hQ0 hQ hm).choose_spec]
  exact opOf_cut _ _ (strandCup_mem_cells S.base S.i S.j m m') _

/-- The term in front, then the first thick crossing, is the scaled cup beside the strand
followed by the crossing, between the idempotents. -/
theorem op_front_low (hr : S.r ≠ 0) :
    divOp (S.frontHom (c := c) (α := α) hα hQ0 hQ hr ≫ (S.homs hα hQ0 hQ hQs 0).low) =
      opOf (uIdem k α h Q c _ S.base (S.target α) (S.isStringPair_front hr).add_wtDiv) *
        ((((c S.base S.i)⁻¹ : kˣ) : k) • rightCup k α _ S.base S.i S.j 0 (S.r - 1)) *
        opOf (uIdem k α h Q c _ S.base (S.target α) (S.add_wtDiv .lowW 0)) := by
  have hp : S.l + 0 = 0 := by have := S.hlr; omega
  let D := S.data α c hQ0 hQs
  have hi : (D.idem .lowL (S.l + 0) (S.r + 0) : Module.End k (UFam k α _ S.base)) =
      opOf (uIdem k α h Q c _ S.base (S.target α) (S.add_wtDiv .lowL 0)) :=
    S.idem_eq_opOf hQ0 hQs .lowL 0
  have hi' : (D.idem .lowW (S.l + 0) (S.r + 0) : Module.End k (UFam k α _ S.base)) =
      opOf (uIdem k α h Q c _ S.base (S.target α) (S.add_wtDiv .lowW 0)) :=
    S.idem_eq_opOf hQ0 hQs .lowW 0
  let e₀ := opOf (uIdem k α h Q c _ S.base (S.target α) (S.isStringPair_front hr).add_wtDiv)
  have key := D.front_low rfl rfl hp (show S.r + 0 = S.r - 1 + 1 by omega) e₀
    (((c S.base S.i)⁻¹ : kˣ) : k)
  refine (divOp_comp _ _).trans ?_
  rw [← hi']
  refine Eq.trans ?_ key
  refine congrArg₂ (fun x y : Module.End k (UFam k α _ S.base) => x * y) ?_
    ((S.homs hα hQ0 hQ hQs 0).op_low)
  exact (S.op_upHom hα hQ0 hQ (S.isStringPair_front hr) (S.front_succ hr).1
    (S.front_succ hr).2).trans (congrArg
      (fun z : Module.End k (UFam k α _ S.base) => _ * z) hi.symm)

/-- The operator of a differential of the thick terms: the cup right of the strand, with the
crossing. -/
theorem op_diffHom_lowW (q : ℕ) :
    divOp (S.diffHom (c := c) (α := α) hα hQ0 hQ hQs .lowW q) =
      opOf (uIdem k α h Q c _ S.base (S.target α) (S.add_wtDiv .lowW q)) *
        ((((c S.base S.i)⁻¹ : kˣ) : k) •
          rightCup k α _ S.base S.i S.j (S.l + q + 1) (S.r + q)) *
        opOf (uIdem k α h Q c _ S.base (S.target α) (S.add_wtDiv .lowW (q + 1))) := by
  have hc := (Fact.out : IsBubbleCompatible α h Q c).1
  rw [S.op_diffHom_cut]
  refine congrArg (_ * · * _) ?_
  rw [← P_mul_diagOp_rightCup (α := α) S.base S.i S.j (S.l + q + 1) (S.r + q)]
  simp [slideDiffDiagram, slideWord, SlideTerm.letters, SlideTerm.place, markedWord, plainWord,
    diagOp, scalar_replicate_down S.base S.i (fun μ => hc μ S.i)]

end SlideCase

end FoamCat

end
