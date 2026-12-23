/-
The functor of the factorizations on diagrams between products of divided powers.
-/
import Canon.Lemmas.FoamCategories.Comparison.ModelValues
import Canon.Lemmas.FoamCategories.Comparison.RetractSteps
import Canon.Lemmas.FoamCategories.Invariance.DivPowComposite
import Canon.Lemmas.FoamCategories.Invariance.FarBlocks

/-!
# Diagrams between products of divided powers in the model

At the chosen retracts onto thick words, the functor of the factorizations takes a product of
divided powers to the piece of the web of its thick word in the degree moved by its shift, and a
diagram between two products, cut down by their idempotents, to the map of its foam carried to
the thick words.

* `FoamCat.IsFoamation.thickValueEquiv`: the value at a product.
* `FoamCat.IsFoamation.thickValueEquiv_map`: **diagrams act by their foams between thick words**.
-/

open CategoryTheory CategoryTheory.Bicategory MvPolynomial PresentedBicategory KacMoody
  Idempotents FoamCat.FoamHomogeneous

noncomputable section

namespace FoamCat

universe u

section Diagram

variable {k : Type u} [Field k] {m : ℕ} {lam mu : Fin m → ℤ}
  {w w' : List (ℤˣ × Fin (m - 1) × ℕ)} {hw : lam + QuantumGroup.Udot.wtDiv (glRoot m) w = mu}
  {hw' : lam + QuantumGroup.Udot.wtDiv (glRoot m) w' = mu} {t t' : ℤ} {γ : GlCell k m}

/-- A combination of diagrams cut down by two idempotents is one between the same words. -/
theorem seqIdem_mul_mul_mem (hγ : γ ∈ glCells k lam (plainWord w) (plainWord w')) :
    seqIdem k (glRoot m) lam w [] * γ * seqIdem k (glRoot m) lam w' [] ∈
      glCells k lam (plainWord w) (plainWord w') :=
  mul_mem_cells (mul_mem_cells (seqIdem_mem_cells lam w []) hγ) (seqIdem_mem_cells lam w' [])

/-- Cutting down by idempotents keeps the degree. -/
theorem seqIdem_mul_mul_mem_homogeneousPart {d : ℤ}
    (hd : γ ∈ PreCell.homogeneousPart k (glDegree m) d) :
    seqIdem k (glRoot m) lam w [] * γ * seqIdem k (glRoot m) lam w' [] ∈
      PreCell.homogeneousPart k (glDegree m) d := by
  simpa using mul_mem_homogeneousPart
    (mul_mem_homogeneousPart (seqIdem_mem_homogeneousPart_zero (k := k) lam w) hd)
    (seqIdem_mem_homogeneousPart_zero (k := k) lam w')

/-- A morphism with the entry of a diagram between two idempotents is the matrix of the diagram
cut down by them. -/
theorem glDivPowObj_hom_eq (hx : wordAct (act (glRoot m)) (plainWord w) lam = mu)
    (hy : wordAct (act (glRoot m)) (plainWord w') lam = mu)
    (f : glDivPowObj (k := k) w lam mu hw t ⟶ glDivPowObj (k := k) w' lam mu hw' t')
    (hγ : γ ∈ glCells k lam (plainWord w) (plainWord w'))
    (hd : γ ∈ PreCell.homogeneousPart k (glDegree m)
      (divShift (QuantumGroup.glCartan m) w + t - (divShift (QuantumGroup.glCartan m) w' + t')))
    (hf : divEntry f = KacMoody.divIdem w lam mu hw ≫
      cell (seqHom (relU (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m)
          (glBubble k m)) w lam mu hw)
        (seqHom (relU (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m)
          (glBubble k m)) w' lam mu hw') γ hγ ≫
      KacMoody.divIdem w' lam mu hw') :
    f.f = glMatrix (seqIdem k (glRoot m) lam w [] * γ * seqIdem k (glRoot m) lam w' [])
      (glWord k (plainWord w) lam mu hx (divShift (QuantumGroup.glCartan m) w + t))
      (glWord k (plainWord w') lam mu hy (divShift (QuantumGroup.glCartan m) w' + t')) := by
  have hm := seqIdem_mul_mul_mem hγ
  have e := hf.trans (divIdem_comp_cell_comp_divIdem (hW := hw) (hW₁ := hw')
    (D := fun _ => γ) hγ hm)
  refine Mat_.hom_ext _ _ fun p q => Subtype.ext (((glMatrix_glWord_apply
    (s := divShift (QuantumGroup.glCartan m) w + t)
    (s' := divShift (QuantumGroup.glCartan m) w' + t') hx hy hm
    (seqIdem_mul_mul_mem_homogeneousPart hd) p q).trans e.symm).symm)

end Diagram

variable {k : Type} [Field k] [CharZero k] {m M : ℕ}
  {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k M)} {ι : FoamationIso Φ}
  {lam mu : Fin m → ℤ} {l l' : List ℕ}
  (ha : eraseObject (FoamTwoCategory.label (underObj (Φ.obj (glWeight k lam)))) = some l)
  (hb : eraseObject (FoamTwoCategory.label (underObj (Φ.obj (glWeight k mu)))) = some l') {n : ℕ}
  (J : Ideal (MvPolynomial (Σ e, Fin (endColour l l' e)) k))
  {K : Type} [Field K] [Algebra k K] {x : Fin M → K} (hx : AlgebraicIndependent k x)
  (hl : l.sum ≤ M) (ε : ZMod 2) (j : ℤ)

omit [CharZero k] in
/-- The web of a product onto whose thick word it retracts, shifted by the shift of the product. -/
theorem exists_thickWebIso (hι : IsCoherent ι) {w : List (ℤˣ × Fin (m - 1) × ℕ)}
    (hw : lam + QuantumGroup.Udot.wtDiv (glRoot m) w = mu) (hbd : WordBounded M (plainWord w) lam)
    (t : ℤ) :
    ∃ e : (completedFunctor Φ lam mu).obj (glDivPowObj (k := k) w lam mu hw t) ≅
        (toKaroubi _).obj (webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu))
          (thickWord w lam) (divShift (QuantumGroup.glCartan m) w + t -
            divShift (QuantumGroup.glCartan m) w)),
      e.hom.f = (ι (plainWord w) lam mu ((wordAct_plainWord _ w lam).trans hw)
            (divShift (QuantumGroup.glCartan m) w + t)).hom ≫
          foamMatrix (retractDown k M w lam) (webSum _ _ (rungWord M (plainWord w) lam) _)
            (webSum _ _ (thickWord w lam) _) ∧
        e.inv.f = foamMatrix (retractUp k M w lam) (webSum _ _ (thickWord w lam) _)
            (webSum _ _ (rungWord M (plainWord w) lam) _) ≫
          (ι (plainWord w) lam mu ((wordAct_plainWord _ w lam).trans hw)
            (divShift (QuantumGroup.glCartan m) w + t)).inv := by
  obtain ⟨hu, hv, du, dv, h₁, h₂⟩ := retractUp_spec (k := k) respectsRelations w lam hbd
  exact exists_iso_glDivPowObj hι hw _ t hu hv du dv h₁ h₂

/-- **The value at a product of divided powers**: the piece of the web of its thick word, in the
degree moved by the shift. -/
def IsFoamation.thickValueEquiv (h : IsFoamation M Φ) (hι : IsCoherent ι)
    {w : List (ℤˣ × Fin (m - 1) × ℕ)} (hw : lam + QuantumGroup.Udot.wtDiv (glRoot m) w = mu)
    (hbd : WordBounded M (plainWord w) lam)
    (hW : wordAct (webAct M) (thickWord w lam) (some l) = some l') (t : ℤ) :
    (h.modelPiece (n := n) ha hb J hx hl ε j).obj
        ((toKilled n lam mu).obj (glDivPowObj (k := k) w lam mu hw t)) ≃ₗ[k]
      (wordWeb hW).homologyPiece n (endPotential k l l' n) (isExact_rowRight_wordWeb hW)
        (sum_rowLeft_mul_rowRight_wordWeb hW n) J ε (j - t) :=
  (h.modelValueEquiv ha hb J hx hl ε j hW (exists_thickWebIso hι hw hbd t).choose).trans
    (LinearEquiv.ofEq _ _ (congrArg (fun i => (wordWeb hW).homologyPiece n
      (endPotential k l l' n) (isExact_rowRight_wordWeb hW)
      (sum_rowLeft_mul_rowRight_wordWeb hW n) J ε i)
      (show j - (divShift (QuantumGroup.glCartan m) w + t -
        divShift (QuantumGroup.glCartan m) w) = j - t by rw [add_sub_cancel_left])))

/-- The class of the value is that of the value at the shifted web. -/
theorem IsFoamation.coe_thickValueEquiv (h : IsFoamation M Φ) (hι : IsCoherent ι)
    {w : List (ℤˣ × Fin (m - 1) × ℕ)} (hw : lam + QuantumGroup.Udot.wtDiv (glRoot m) w = mu)
    (hbd : WordBounded M (plainWord w) lam)
    (hW : wordAct (webAct M) (thickWord w lam) (some l) = some l') (t : ℤ)
    (q : (h.modelPiece (n := n) ha hb J hx hl ε j).obj
      ((toKilled n lam mu).obj (glDivPowObj (k := k) w lam mu hw t))) :
    (h.thickValueEquiv ha hb J hx hl ε j hι hw hbd hW t q).1 =
      (h.modelValueEquiv ha hb J hx hl ε j hW (exists_thickWebIso hι hw hbd t).choose q).1 :=
  rfl

omit [CharZero k] in
include ha in
/-- The foam of a diagram carried to the thick words is a combination between them. -/
theorem retract_diagramFoam_mem (hι : IsCoherent ι) {w w' : List (ℤˣ × Fin (m - 1) × ℕ)}
    (hbd : WordBounded M (plainWord w) lam) (hbd' : WordBounded M (plainWord w') lam)
    {γ : GlCell k m} (hγ : γ ∈ glCells k lam (plainWord w) (plainWord w')) :
    retractUp k M w lam * diagramFoam M k lam γ * retractDown k M w' lam ∈
      cells k (webAct M) FoamGen.reg FoamGen.dom FoamGen.cod (some l) (thickWord w lam)
        (thickWord w' lam) := by
  have e : weightLabels M lam = some l := hι.eraseObject_obj.symm.trans ha
  exact e ▸ mul_mem_cells (mul_mem_cells
    (retractUp_spec (k := k) respectsRelations w lam hbd).1 (diagramFoam_mem hγ))
    (retractUp_spec (k := k) respectsRelations w' lam hbd').2.1

/-- **A diagram between two products, cut down by their idempotents, acts by the map of its foam
carried to the thick words.** -/
theorem IsFoamation.thickValueEquiv_map (h : IsFoamation M Φ) (hι : IsCoherent ι)
    {w w' : List (ℤˣ × Fin (m - 1) × ℕ)} {hw : lam + QuantumGroup.Udot.wtDiv (glRoot m) w = mu}
    {hw' : lam + QuantumGroup.Udot.wtDiv (glRoot m) w' = mu}
    (hbd : WordBounded M (plainWord w) lam) (hbd' : WordBounded M (plainWord w') lam)
    (hW : wordAct (webAct M) (thickWord w lam) (some l) = some l')
    (hW' : wordAct (webAct M) (thickWord w' lam) (some l) = some l') {t t' : ℤ}
    (f : glDivPowObj (k := k) w lam mu hw t ⟶ glDivPowObj (k := k) w' lam mu hw' t')
    {γ : GlCell k m} (hγ : γ ∈ glCells k lam (plainWord w) (plainWord w'))
    (hd : γ ∈ PreCell.homogeneousPart k (glDegree m)
      (divShift (QuantumGroup.glCartan m) w + t - (divShift (QuantumGroup.glCartan m) w' + t')))
    (hf : divEntry f = KacMoody.divIdem w lam mu hw ≫
      cell (seqHom (relU (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m)
          (glBubble k m)) w lam mu hw)
        (seqHom (relU (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m)
          (glBubble k m)) w' lam mu hw') γ hγ ≫
      KacMoody.divIdem w' lam mu hw')
    (q : (h.modelPiece (n := n) ha hb J hx hl ε j).obj
      ((toKilled n lam mu).obj (glDivPowObj (k := k) w lam mu hw t))) :
    (h.thickValueEquiv ha hb J hx hl ε j hι hw' hbd' hW' t'
        ((h.modelPiece (n := n) ha hb J hx hl ε j).map ((toKilled n lam mu).map f) q)).1 =
      Koszul.Stabilisation.homologyMap J (foamQuotMap hW hW' hx hl n
        (retractUp k M w lam * diagramFoam M k lam γ * retractDown k M w' lam)
        (retract_diagramFoam_mem ha hι hbd hbd' hγ))
        (h.thickValueEquiv ha hb J hx hl ε j hι hw hbd hW t q).1 := by
  have hm := seqIdem_mul_mul_mem hγ
  have hd' := seqIdem_mul_mul_mem_homogeneousPart (w := w) (w' := w') (lam := lam) hd
  have hw₀ := retractUp_spec (k := k) respectsRelations w lam hbd
  have hw₁ := retractUp_spec (k := k) respectsRelations w' lam hbd'
  have key := iso_glDivPowObj_map (f := f) hι hw₀.1 hw₀.2.2.1 hw₁.2.1 hw₁.2.2.2.1 _
    (exists_thickWebIso hι hw hbd t).choose_spec.2 _
    (exists_thickWebIso hι hw' hbd' t').choose_spec.1 hm hd'
    (glDivPowObj_hom_eq _ _ f hγ hd hf)
  refine (h.coe_thickValueEquiv ha hb J hx hl ε j hι hw' hbd' hW' t' _).trans ?_
  refine (h.modelValueEquiv_map ha hb J hx hl ε j hW hW' _ _ f
    (retract_diagramFoam_mem ha hι hbd hbd' hm)
    (of_eq (isDeg_retract hbd hbd' hm hd') (by ring)).mem key q).trans ?_
  refine (LinearMap.congr_fun (congrArg (Koszul.Stabilisation.homologyMap J)
    (foamQuotMap_congr hW hW' ?_)) _).trans (congrArg _
      (h.coe_thickValueEquiv ha hb J hx hl ε j hι hw hbd hW t q).symm)
  exact (show weightLabels M lam = some l from hι.eraseObject_obj.symm.trans ha) ▸
    foamEq_retract_sandwich hbd hbd' hγ

end FoamCat

end
