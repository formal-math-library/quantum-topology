/-
The exchange of products of divided powers of distant colours in the completed categories.
-/
import Canon.FoamCategories.BlockCups
import Canon.Lemmas.FoamCategories.Invariance.DivPowOperator
import Canon.Lemmas.FoamCategories.Invariance.FarBlocks
import Canon.Lemmas.KacMoody.Canonical.Reflection

/-!
# Exchanging products of divided powers of distant colours

In the completed categories of 1-morphisms of `KacMoody.U` the composites of two products of
divided powers of distant colours in the two orders, between the same weights and with the shifts
exchanged, are isomorphic (`FoamCat.farExchangeIso`).  A morphism of one factor given at every
weight by spans that pass the strands of the other factor passes the exchange
(`FoamCat.farExchangeIso_natural_left`, `FoamCat.farExchangeIso_natural_right`).
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)]
  {C : QuantumGroup.CartanDatum I} {hα : ∀ i j, h i (α j) = C.cartan i j}
  {hQ0 : ∀ i, Q i i = 0}
  {hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j))}
  {W W₁ V V₁ : List (ℤˣ × I × ℕ)} {lam mu mu' nu : X}

variable (C hα) in
include hα in
omit [Fact (IsBubbleCompatible α h Q c)] in
/-- The idempotents of two distant sequences commute with the crossing of their words. -/
theorem divIdem_comp_farWord (hWV : IsDistantSeq Q C W V)
    (hW : lam + QuantumGroup.Udot.wtDiv α W = mu) (hV : mu + QuantumGroup.Udot.wtDiv α V = nu)
    (hV' : lam + QuantumGroup.Udot.wtDiv α V = mu') (hW' : mu' + QuantumGroup.Udot.wtDiv α W = nu)
    {θ : seqHom (relU α h Q c) W lam mu hW ≫ seqHom (relU α h Q c) V mu nu hV ⟶
      seqHom (relU α h Q c) V lam mu' hV' ≫ seqHom (relU α h Q c) W mu' nu hW'}
    (hθ : opOf θ = farRect lam [] (plainWord V) (plainWord W) []) :
    hcomp₂B (KacMoody.divIdem W lam mu hW) (KacMoody.divIdem V mu nu hV) ≫ θ =
      θ ≫ hcomp₂B (KacMoody.divIdem V lam mu' hV') (KacMoody.divIdem W mu' nu hW') :=
  hcomp₂B_comp_farWord (M := fun μ => seqIdem k α μ W []) (N := fun μ => seqIdem k α μ V [])
    (h := h) (c := c) hα hWV hW hV hV' hW' hW hV hV' hW' hWV
    (fun μ => seqIdem_mem_cells μ W [])
    (fun l hl => (cellPasses_seqIdem (h := h) (c := c) W [] fun s hs => by
      obtain ⟨t, ht, e⟩ := exists_of_mem_plainWord hl
      rw [e]
      exact (hWV s hs t ht).toIsFarPair).congr (List.nil_append _) (List.nil_append _))
    (fun μ => seqIdem_mem_cells μ V [])
    (fun l hl => (cellPasses_seqIdem (h := h) (c := c) V [] fun t ht => by
      obtain ⟨s, hs, e⟩ := exists_of_mem_plainWord hl
      rw [e]
      exact (hWV s hs t ht).toIsFarPair.symm).congr (List.nil_append _) (List.nil_append _))
    hθ hθ

variable (hWV : IsDistantSeq Q C W V) (hW : lam + QuantumGroup.Udot.wtDiv α W = mu)
  (hV : mu + QuantumGroup.Udot.wtDiv α V = nu) (hV' : lam + QuantumGroup.Udot.wtDiv α V = mu')
  (hW' : mu' + QuantumGroup.Udot.wtDiv α W = nu) (t t' : ℤ)

variable (hα) in
/-- The invertible crossing of two distant sequences. -/
def farWordIso : seqHom (relU α h Q c) W lam mu hW ≫ seqHom (relU α h Q c) V mu nu hV ≅
    seqHom (relU α h Q c) V lam mu' hV' ≫ seqHom (relU α h Q c) W mu' nu hW' :=
  Classical.choose (exists_farWordIso (h := h) (c := c) (R := relU α h Q c) hα hWV hW hV hV' hW')

omit [Fact (IsBubbleCompatible α h Q c)] in
/-- The operator of the crossing. -/
theorem opOf_farWordIso :
    opOf (farWordIso hα hWV hW hV hV' hW').hom =
      (farRect lam [] (plainWord V) (plainWord W) [] :
        Module.End k (UFam k α (relU α h Q c) lam)) :=
  (Classical.choose_spec
    (exists_farWordIso (h := h) (c := c) (R := relU α h Q c) hα hWV hW hV hV' hW')).1

variable (C hα hQ0 hQ) in
/-- The crossing has degree `0`. -/
theorem farWordIso_mem_deg :
    letI := U.grading k α h Q c C hα hQ0 hQ
    (farWordIso hα hWV hW hV hV' hW').hom ∈ Grading.deg
        (U.word k α h Q c W lam mu hW ≫ U.word k α h Q c V mu nu hV)
        (U.word k α h Q c V lam mu' hV' ≫ U.word k α h Q c W mu' nu hW') 0 ∧
      (farWordIso hα hWV hW hV hV' hW').inv ∈ Grading.deg
        (U.word k α h Q c V lam mu' hV' ≫ U.word k α h Q c W mu' nu hW')
        (U.word k α h Q c W lam mu hW ≫ U.word k α h Q c V mu nu hV) 0 := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  obtain ⟨-, ⟨m, hm, hd, e⟩, m', hm', hd', e'⟩ := Classical.choose_spec
    (exists_farWordIso (h := h) (c := c) (R := relU α h Q c) hα hWV hW hV hV' hW')
  constructor
  · rw [show (farWordIso hα hWV hW hV hV' hW').hom = cell _ _ m hm from e]
    exact mk_mem_grading_deg _ _ _ hd
  · rw [show (farWordIso hα hWV hW hV hV' hW').inv = cell _ _ m' hm' from e']
    exact mk_mem_grading_deg _ _ _ hd'

variable (C hα hQ0 hQ) in
/-- **Two products of divided powers of distant colours exchange.** -/
def farExchangeIso :
    letI := U.grading k α h Q c C hα hQ0 hQ
    karComp (U.divPowObj k α h Q c C hα hQ0 hQ W lam mu hW t)
        (U.divPowObj k α h Q c C hα hQ0 hQ V mu nu hV t') ≅
      karComp (U.divPowObj k α h Q c C hα hQ0 hQ V lam mu' hV' t')
        (U.divPowObj k α h Q c C hα hQ0 hQ W mu' nu hW' t) :=
  letI := U.grading k α h Q c C hα hQ0 hQ
  karExchangeIso (B := Shifted (U k α h Q c)) (a := Shifted.mk (U.obj k α h Q c lam))
    (b := Shifted.mk (U.obj k α h Q c mu)) (b' := Shifted.mk (U.obj k α h Q c mu'))
    (c := Shifted.mk (U.obj k α h Q c nu))
    (f := Shifted.Hom.mk (U.word k α h Q c W lam mu hW) (divShift C W + t))
    (g := Shifted.Hom.mk (U.word k α h Q c V mu nu hV) (divShift C V + t'))
    (g' := Shifted.Hom.mk (U.word k α h Q c V lam mu' hV') (divShift C V + t'))
    (f' := Shifted.Hom.mk (U.word k α h Q c W mu' nu hW') (divShift C W + t))
    (e := ⟨U.divIdem k α h Q c W lam mu hW, Grading.mem_of_eq (sub_self _).symm
      (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ W lam mu hW)⟩)
    (d := ⟨U.divIdem k α h Q c V mu nu hV, Grading.mem_of_eq (sub_self _).symm
      (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ V mu nu hV)⟩)
    (d' := ⟨U.divIdem k α h Q c V lam mu' hV', Grading.mem_of_eq (sub_self _).symm
      (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ V lam mu' hV')⟩)
    (e' := ⟨U.divIdem k α h Q c W mu' nu hW', Grading.mem_of_eq (sub_self _).symm
      (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ W mu' nu hW')⟩)
    (Subtype.ext (U.divIdem_comp_self k α h Q c hQ0 W lam mu hW))
    (Subtype.ext (U.divIdem_comp_self k α h Q c hQ0 V mu nu hV))
    (Subtype.ext (U.divIdem_comp_self k α h Q c hQ0 V lam mu' hV'))
    (Subtype.ext (U.divIdem_comp_self k α h Q c hQ0 W mu' nu hW'))
    { hom := ⟨(farWordIso hα hWV hW hV hV' hW').hom, Grading.mem_of_eq
        (by change (0 : ℤ) = _ + _ - (_ + _); ring)
        (farWordIso_mem_deg C hα hQ0 hQ hWV hW hV hV' hW').1⟩
      inv := ⟨(farWordIso hα hWV hW hV hV' hW').inv, Grading.mem_of_eq
        (by change (0 : ℤ) = _ + _ - (_ + _); ring)
        (farWordIso_mem_deg C hα hQ0 hQ hWV hW hV hV' hW').2⟩
      hom_inv_id := Subtype.ext (farWordIso hα hWV hW hV hV' hW').hom_inv_id
      inv_hom_id := Subtype.ext (farWordIso hα hWV hW hV hV' hW').inv_hom_id }
    (Subtype.ext (divIdem_comp_farWord C hα hWV hW hV hV' hW'
      (opOf_farWordIso hWV hW hV hV' hW')))

variable {hWV hW hV hV' hW' t t'} {t₁ t₁' : ℤ}

/-- The entry of a morphism between two products is fixed by their idempotents. -/
theorem divIdem_comp_divEntry_comp_divIdem {hW₁ : lam + QuantumGroup.Udot.wtDiv α W₁ = mu}
    (φ : U.divPowObj k α h Q c C hα hQ0 hQ W lam mu hW t ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ W₁ lam mu hW₁ t₁) :
    U.divIdem k α h Q c W lam mu hW ≫ divEntry φ ≫ U.divIdem k α h Q c W₁ lam mu hW₁ =
      divEntry φ := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  conv_rhs => rw [← Category.id_comp φ, ← Category.comp_id φ]
  exact ((singleEntry_comp _ _).trans (congrArg₂ (· ≫ ·) singleEntry_id
    ((singleEntry_comp _ _).trans (congrArg₂ (· ≫ ·) rfl singleEntry_id)))).symm

/-- **A morphism of the first factor passes the exchange.** -/
theorem farExchangeIso_natural_left {hW₁V : IsDistantSeq Q C W₁ V}
    {hW₁ : lam + QuantumGroup.Udot.wtDiv α W₁ = mu}
    {hW₁' : mu' + QuantumGroup.Udot.wtDiv α W₁ = nu}
    {M : X → PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hMm : ∀ μ, M μ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) μ
      (plainWord W) (plainWord W₁))
    (hM : ∀ l ∈ plainWord V, CellPasses α (relU α h Q c) lam M (plainWord W) (plainWord W₁) l)
    {φ : U.divPowObj k α h Q c C hα hQ0 hQ W lam mu hW t ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ W₁ lam mu hW₁ t₁}
    {φ' : U.divPowObj k α h Q c C hα hQ0 hQ W mu' nu hW' t ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ W₁ mu' nu hW₁' t₁}
    (hφ : divEntry φ =
      cell (seqHom (relU α h Q c) W lam mu hW) (seqHom (relU α h Q c) W₁ lam mu hW₁) (M lam)
        (hMm lam))
    (hφ' : divEntry φ' =
      cell (seqHom (relU α h Q c) W mu' nu hW') (seqHom (relU α h Q c) W₁ mu' nu hW₁') (M mu')
        (hMm mu')) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    karCompMap φ (𝟙 (U.divPowObj k α h Q c C hα hQ0 hQ V mu nu hV t')) ≫
        (farExchangeIso C hα hQ0 hQ hW₁V hW₁ hV hV' hW₁' t₁ t').hom =
      (farExchangeIso C hα hQ0 hQ hWV hW hV hV' hW' t t').hom ≫
        karCompMap (𝟙 (U.divPowObj k α h Q c C hα hQ0 hQ V lam mu' hV' t')) φ' := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  have hd := U.divIdem_comp_self k α h Q c hQ0 V mu nu hV
  refine karExchangeIso_natural (B := Shifted (U k α h Q c)) (η := φ.f ⟨⟩ ⟨⟩)
    (η' := φ'.f ⟨⟩ ⟨⟩) (φ := φ) (φ' := φ') rfl rfl rfl rfl ?_ (Subtype.ext ?_) (Subtype.ext ?_)
  · exact Subtype.ext (divIdem_comp_divEntry_comp_divIdem φ)
  · change U.divIdem k α h Q c V mu nu hV ≫ U.divIdem k α h Q c V mu nu hV ≫
      U.divIdem k α h Q c V mu nu hV = U.divIdem k α h Q c V mu nu hV
    rw [hd, hd]
  · have key : hcomp₂B (divEntry φ) (U.divIdem k α h Q c V mu nu hV) ≫
          (farWordIso (h := h) (c := c) hα hW₁V hW₁ hV hV' hW₁').hom =
        (farWordIso (h := h) (c := c) hα hWV hW hV hV' hW').hom ≫
          hcomp₂B (U.divIdem k α h Q c V lam mu' hV') (divEntry φ') := by
      rw [hφ, hφ']
      exact hcomp₂B_comp_farWord (M := M) (N := fun μ => seqIdem k α μ V [])
        (h := h) (c := c) hα
        hWV hW hV hV' hW' hW₁ hV hV' hW₁' hW₁V hMm hM (fun μ => seqIdem_mem_cells μ V [])
        (fun l hl => (cellPasses_seqIdem (h := h) (c := c) V [] fun t ht => by
          obtain ⟨s, hs, e⟩ := exists_of_mem_plainWord hl
          rw [e]
          exact (hW₁V s hs t ht).toIsFarPair.symm).congr (List.nil_append _) (List.nil_append _))
        (opOf_farWordIso hWV hW hV hV' hW') (opOf_farWordIso hW₁V hW₁ hV hV' hW₁')
    exact key

/-- **A morphism of the second factor passes the exchange.** -/
theorem farExchangeIso_natural_right {hWV₁ : IsDistantSeq Q C W V₁}
    {hV₁ : mu + QuantumGroup.Udot.wtDiv α V₁ = nu}
    {hV₁' : lam + QuantumGroup.Udot.wtDiv α V₁ = mu'}
    {N : X → PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hNm : ∀ μ, N μ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) μ
      (plainWord V) (plainWord V₁))
    (hN : ∀ l ∈ plainWord W, CellPasses α (relU α h Q c) lam N (plainWord V) (plainWord V₁) l)
    {ψ : U.divPowObj k α h Q c C hα hQ0 hQ V mu nu hV t' ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ V₁ mu nu hV₁ t₁'}
    {ψ' : U.divPowObj k α h Q c C hα hQ0 hQ V lam mu' hV' t' ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ V₁ lam mu' hV₁' t₁'}
    (hψ : divEntry ψ =
      cell (seqHom (relU α h Q c) V mu nu hV) (seqHom (relU α h Q c) V₁ mu nu hV₁) (N mu)
        (hNm mu))
    (hψ' : divEntry ψ' =
      cell (seqHom (relU α h Q c) V lam mu' hV') (seqHom (relU α h Q c) V₁ lam mu' hV₁') (N lam)
        (hNm lam)) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    karCompMap (𝟙 (U.divPowObj k α h Q c C hα hQ0 hQ W lam mu hW t)) ψ ≫
        (farExchangeIso C hα hQ0 hQ hWV₁ hW hV₁ hV₁' hW' t t₁').hom =
      (farExchangeIso C hα hQ0 hQ hWV hW hV hV' hW' t t').hom ≫
        karCompMap ψ' (𝟙 (U.divPowObj k α h Q c C hα hQ0 hQ W mu' nu hW' t)) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  have hd := U.divIdem_comp_self k α h Q c hQ0 W lam mu hW
  refine karExchangeIso_natural (B := Shifted (U k α h Q c)) (κ := ψ.f ⟨⟩ ⟨⟩)
    (κ' := ψ'.f ⟨⟩ ⟨⟩) (ψ := ψ) (ψ' := ψ') rfl rfl rfl rfl (Subtype.ext ?_) ?_ (Subtype.ext ?_)
  · change U.divIdem k α h Q c W lam mu hW ≫ U.divIdem k α h Q c W lam mu hW ≫
      U.divIdem k α h Q c W lam mu hW = U.divIdem k α h Q c W lam mu hW
    rw [hd, hd]
  · exact Subtype.ext (divIdem_comp_divEntry_comp_divIdem ψ)
  · have key : hcomp₂B (U.divIdem k α h Q c W lam mu hW) (divEntry ψ) ≫
          (farWordIso (h := h) (c := c) hα hWV₁ hW hV₁ hV₁' hW').hom =
        (farWordIso (h := h) (c := c) hα hWV hW hV hV' hW').hom ≫
          hcomp₂B (divEntry ψ') (U.divIdem k α h Q c W mu' nu hW') := by
      rw [hψ, hψ']
      exact hcomp₂B_comp_farWord (M := fun μ => seqIdem k α μ W []) (N := N) (h := h) (c := c) hα
        hWV hW hV hV' hW' hW hV₁ hV₁' hW' hWV (fun μ => seqIdem_mem_cells μ W [])
        (fun l hl => (cellPasses_seqIdem (h := h) (c := c) W [] fun s hs => by
          obtain ⟨t, ht, e⟩ := exists_of_mem_plainWord hl
          rw [e]
          exact (hWV s hs t ht).toIsFarPair).congr (List.nil_append _) (List.nil_append _))
        hNm hN (opOf_farWordIso hWV hW hV hV' hW') (opOf_farWordIso hWV₁ hW hV₁ hV₁' hW')
    exact key

end FoamCat

end
