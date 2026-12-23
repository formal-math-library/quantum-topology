/-
Adjunctions between the divided powers of `E_i` and `F_i`.
-/
import Canon.Lemmas.FurtherTheory.Bicategory.RetractAdjunction
import Canon.Lemmas.Bicategory.FormalSumsAdjunction
import Canon.Lemmas.Bicategory.ShiftedAdjunction
import Canon.Lemmas.Bicategory.ShiftedSumRetract
import Canon.Lemmas.KacMoody.AdjunctionDegree
import Canon.Lemmas.KacMoody.DivPowIdempotent
import Canon.Lemmas.KacMoody.DividedPowerObject

/-!
# The divided powers of `E_i` and `F_i` are adjoint

In a graded bicategory the images of two idempotents on adjoint 1-morphisms that correspond under
the adjunction are adjoint, with shifts that make up for the degree of the unit.  In
`KacMoody.U` this gives the adjunction between the divided powers of `E_i` and of `F_i`.

* `FurtherTheory.nonempty_adjunction_idemObj`: the adjunction between images.
* `FurtherTheory.nonempty_adjunction_divPowObj`: the adjunction between divided powers.
-/

open CategoryTheory Bicategory KacMoody PresentedBicategory

universe w v u

namespace FurtherTheory

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B] {a b : B}
  {f : a ⟶ b} {g : b ⟶ a}

/-- The images of two idempotents on adjoint 1-morphisms are adjoint when the counit exchanges the
idempotents. -/
theorem nonempty_adjunction_idemObj (adj : f ⊣ g) {n s t : ℤ}
    (hu : adj.unit ∈ Grading.deg _ _ n) (hc : adj.counit ∈ Grading.deg _ _ (-n))
    (hst : s + t = -n) {e : f ⟶ f} (he : e ≫ e = e) (hd : e ∈ Grading.deg f f 0) {e' : g ⟶ g}
    (he' : e' ≫ e' = e') (hd' : e' ∈ Grading.deg g g 0)
    (h : e' ▷ f ≫ adj.counit = g ◁ e ≫ adj.counit) :
    Nonempty (Bicategory.Adjunction (B := LocalIdempotentCompletion (FormalSums (Shifted B)))
      (a := (Shifted.mk a : Shifted B)) (b := (Shifted.mk b : Shifted B))
      (Shifted.idemObj f s e he hd) (Shifted.idemObj g t e' he' hd')) := by
  refine nonempty_adjunction_karoubi
    (FormalSums.adjunctionSingle (Shifted.adjunction adj hu hc hst)) _ _ ?_
  refine funext fun ⟨⟨⟩, ⟨⟩⟩ => funext fun ⟨⟩ => ?_
  erw [Mat_.comp_apply, Mat_.comp_apply,
    Fintype.sum_eq_single (PUnit.unit, PUnit.unit) (fun ⟨⟨⟩, ⟨⟩⟩ hb => absurd rfl hb),
    Fintype.sum_eq_single (PUnit.unit, PUnit.unit) (fun ⟨⟨⟩, ⟨⟩⟩ hb => absurd rfl hb)]
  refine Subtype.ext ?_
  have h1 := congrArg Subtype.val (FormalSums.id_single (Shifted.shift f s))
  have h2 := congrArg Subtype.val (FormalSums.id_single (Shifted.shift g t))
  refine (congrArg (fun z : f ⟶ f => hcomp₂B e' z ≫ adj.counit) h1).trans (Eq.trans ?_
    (congrArg (fun z : g ⟶ g => hcomp₂B z e ≫ adj.counit) h2).symm)
  show (e' ▷ f ≫ g ◁ 𝟙 f) ≫ adj.counit = (𝟙 g ▷ f ≫ g ◁ e) ≫ adj.counit
  simpa using h

/-- The images of two idempotents that factor through each other by homogeneous 2-morphisms of
opposite degrees are isomorphic up to a grading shift. -/
theorem nonempty_iso_idemObj {t t' : ℤ} {e e' : f ⟶ f} (he : e ≫ e = e)
    (hd : e ∈ Grading.deg f f 0) (he' : e' ≫ e' = e') (hd' : e' ∈ Grading.deg f f 0)
    (p q : f ⟶ f) (hp : p ∈ Grading.deg f f (t - t')) (hq : q ∈ Grading.deg f f (t' - t))
    (hpq : p ≫ q = e) (hqp : q ≫ p = e') :
    Nonempty (Shifted.idemObj f t e he hd ≅ Shifted.idemObj f t' e' he' hd') :=
  ⟨karOfIdemIso _ _ (⟨p, hp⟩ : Shifted.Hom.mk f t ⟶ Shifted.Hom.mk f t')
    ⟨q, hq⟩ (Subtype.ext hpq) (Subtype.ext hqp)⟩

/-- An isomorphism replaces the right adjoint. -/
theorem nonempty_adjunction_of_iso {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b}
    {g g' : b ⟶ a} (h : Nonempty (f ⊣ g)) (e : Nonempty (g ≅ g')) : Nonempty (f ⊣ g') := by
  obtain ⟨adj⟩ := h
  obtain ⟨e⟩ := e
  exact ⟨adjunctionOfRetracts adj (𝟙 f) (𝟙 f) (Category.comp_id _) e.inv e.hom e.inv_hom_id
    (by simp)⟩

section

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  [Fact (IsBubbleCompatible α h Q c)]

/-- The words of `a` letters `E_i` and `F_i` are adjoint in `U`, the idempotents correspond. -/
theorem exists_adjunction_word (i : I) (a : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, a)] = mu)
    (hw' : mu + QuantumGroup.Udot.wtDiv α [(-1, i, a)] = lam) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    let f := U.word k α h Q c [(1, i, a)] lam mu hw
    let g := U.word k α h Q c [(-1, i, a)] mu lam hw'
    let e : f ⟶ f := U.divIdem k α h Q c [(1, i, a)] lam mu hw
    let e' : g ⟶ g := KacMoody.divPowIdem [(-1, i, a)] mu lam hw'
    ∃ adj : f ⊣ g, adj.unit ∈ Grading.deg _ _ ((C.d i : ℤ) * (a * (h i lam + a))) ∧
      adj.counit ∈ Grading.deg _ _ (-((C.d i : ℤ) * (a * (h i lam + a)))) ∧
      e' ▷ f ≫ adj.counit = g ◁ e ≫ adj.counit := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  obtain rfl : mu = wtUp α i lam a := by
    rw [← hw, wtUp_eq]; simp [QuantumGroup.Udot.wtDiv]
  have hR : ∀ lam x y, coreRel (Ex := LeftGen I X) k α Q lam x y ⊆
      coreRel k α Q lam x y ∪ extendedRel k α h c lam x y := fun _ _ _ => Set.subset_union_left
  suffices H : ∀ (f : U.obj k α h Q c lam ⟶ U.obj k α h Q c (wtUp α i lam a))
      (g : U.obj k α h Q c (wtUp α i lam a) ⟶ U.obj k α h Q c lam)
      (e : f ⟶ f) (e' : g ⟶ g),
      f = Eb α leftReg leftDom leftCod _ i lam a → g = Fb α leftReg leftDom leftCod _ i lam a →
      e = toEnd f (blockIdem k α lam 1 i a [] []) →
      e' = toEnd g (divPowBlock k α (wtUp α i lam a) (-1) i a [] []) →
      ∃ adj : f ⊣ g, adj.unit ∈ Grading.deg _ _ ((C.d i : ℤ) * (a * (h i lam + a))) ∧
        adj.counit ∈ Grading.deg _ _ (-((C.d i : ℤ) * (a * (h i lam + a)))) ∧
        e' ▷ f ≫ adj.counit = g ◁ e ≫ adj.counit by
    intro f g e e'
    refine H f g e e' ?_ ?_ ?_ ?_
    · refine Subtype.ext ?_
      rw [Eb_val]
      show plainWord [((1 : ℤˣ), i, a)] = _
      simp [plainWord]
    · refine Subtype.ext ?_
      rw [Fb_val]
      show plainWord [((-1 : ℤˣ), i, a)] = _
      simp [plainWord]
    · have h0 : seqIdem k α lam [(1, i, a)] [] =
          blockIdem (Ex := LeftGen I X) k α lam 1 i a [] [] := by
        simp [seqIdem, plainWord]
      have h1 : blockIdem k α lam 1 i a [] [] ∈
          cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam f.1 f.1 := by
        rw [← h0]
        exact seqIdem_mem_cells lam [(1, i, a)] []
      rw [toEnd_of_mem f h1]
      exact cell_congr h0
    · have h0 : divPowSeq k α (wtUp α i lam a) [(-1, i, a)] [] =
          divPowBlock (Ex := LeftGen I X) k α (wtUp α i lam a) (-1) i a [] [] := by
        simp [divPowSeq, plainWord]
      have h1 : divPowBlock k α (wtUp α i lam a) (-1) i a [] [] ∈
          cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
            (wtUp α i lam a) g.1 g.1 := by
        rw [← h0]
        exact divPowSeq_mem_cells (wtUp α i lam a) [(-1, i, a)] []
      rw [toEnd_of_mem g h1]
      exact cell_congr h0
  rintro f g e e' rfl rfl rfl rfl
  have hRh : ∀ lam x y ρ, ρ ∈ coreRel k α Q lam x y ∪ extendedRel k α h c lam x y →
      ρ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x y →
      ∃ n, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h)) n := fun lam x y _ hρ _ =>
    hρ.elim (coreRel_homogeneous (leftDeg C h) hα (isHomogeneous_of_isWeightedHomogeneous C hQ)
      hQ0 lam x y) (extendedRel_homogeneous hα c lam x y)
  refine ⟨adjB Q hR i lam a, ?_, ?_, ?_⟩
  · exact Grading.mem_of_eq (by ring) (adjB_unit_mem hR C (leftDeg C h) hα hRh i lam a)
  · exact Grading.mem_of_eq (by ring) (adjB_counit_mem hR C (leftDeg C h) hα hRh i lam a)
  · exact (congrArg (fun z => Bicategory.whiskerRight z _ ≫ (adjB Q hR i lam a).counit)
      (conjugateEquiv_toEnd_blockIdem Q hR i lam a (hQ0 i))).symm.trans
        (conjugateEquiv_whiskerRight_counit (adjB Q hR i lam a) _)

/-- The divided powers of `E_i` and `F_i` are adjoint up to a grading shift. -/
theorem nonempty_adjunction_divPowObj (i : I) (a : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, a)] = mu)
    (hw' : mu + QuantumGroup.Udot.wtDiv α [(-1, i, a)] = lam) (s t : ℤ)
    (hst : s + t = -((C.d i : ℤ) * (a * (h i lam + a)))) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    Nonempty (Bicategory.Adjunction
      (B := LocalIdempotentCompletion (FormalSums (Shifted (U k α h Q c))))
      (a := (Shifted.mk (U.obj k α h Q c lam) : Shifted (U k α h Q c)))
      (b := (Shifted.mk (U.obj k α h Q c mu) : Shifted (U k α h Q c)))
      (U.divPowObj k α h Q c C hα hQ0 hQ [(1, i, a)] lam mu hw s)
      (U.divPowObj k α h Q c C hα hQ0 hQ [(-1, i, a)] mu lam hw' t)) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  obtain ⟨adj, hu, hc, hm⟩ := exists_adjunction_word (c := c) C hα hQ0 hQ i a lam mu hw hw'
  have hRh : ∀ lam x y ρ, ρ ∈ coreRel k α Q lam x y ∪ extendedRel k α h c lam x y →
      ρ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x y →
      ∃ n, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h)) n := fun lam x y _ hρ _ =>
    hρ.elim (coreRel_homogeneous (leftDeg C h) hα (isHomogeneous_of_isWeightedHomogeneous C hQ)
      hQ0 lam x y) (extendedRel_homogeneous hα c lam x y)
  have hR : ∀ lam x y, coreRel (Ex := LeftGen I X) k α Q lam x y ⊆
      coreRel k α Q lam x y ∪ extendedRel k α h c lam x y := fun _ _ _ => Set.subset_union_left
  have hdiv : ∀ ε : ℤˣ, divShift C [(ε, i, a)] = -((C.d i : ℤ) * (a.choose 2 : ℤ)) := by
    simp [divShift]
  refine nonempty_adjunction_of_iso (nonempty_adjunction_idemObj adj hu hc
    (s := divShift C [(1, i, a)] + s)
    (t := divShift C [(-1, i, a)] + t + 2 * ((C.d i : ℤ) * (a.choose 2 : ℤ))) ?_
    (U.divIdem_comp_self k α h Q c hQ0 [(1, i, a)] lam mu hw)
    (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ [(1, i, a)] lam mu hw)
    (divPowIdem_comp_self Q hR hQ0 [(-1, i, a)] mu lam hw')
    (divPowIdem_mem_grading_deg C (leftDeg C h) hα hRh [(-1, i, a)] mu lam hw') hm) ?_
  · rw [hdiv, hdiv, ← hst]
    ring
  · refine nonempty_iso_idemObj _ _ (U.divIdem_comp_self k α h Q c hQ0 _ mu lam hw')
      (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ _ mu lam hw') (divPowOut [(-1, i, a)] mu lam hw')
      (divPowIn [(-1, i, a)] mu lam hw')
      (Grading.mem_of_eq ?_ (divPowOut_mem_grading_deg C (leftDeg C h) hα hRh _ mu lam hw'))
      (Grading.mem_of_eq ?_ (divPowIn_mem_grading_deg C (leftDeg C h) hα hRh _ mu lam hw'))
      (divPowOut_comp_divPowIn Q hR hQ0 _ mu lam hw')
      (divPowIn_comp_divPowOut Q hR hQ0 _ mu lam hw')
    · simp only [List.map_cons, List.map_nil, List.sum_singleton]
      ring
    · simp only [List.map_cons, List.map_nil, List.sum_singleton]
      ring

end

end FurtherTheory
