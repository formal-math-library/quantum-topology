/-
Divided powers at an extremal weight: `E^(r) F^(r) 1_λ` is `1_λ` modulo the killed weights.
-/
import Canon.Lemmas.FoamCategories.Invariance.IdempotentSum
import Canon.Lemmas.FoamCategories.Invariance.WordMultiplicity
import Canon.Lemmas.KacMoody.DividedPowerObject

/-!
# Divided powers at an extremal weight

Let an additive functor on the completed category of endomorphism 1-morphisms of a weight `λ`
commute with the shifts and send the shifts of `1_λ` to a triangular family.  A product of
divided powers whose plain word has the multiplicity of `1_λ` times its divided-power factorials
is then sent to the image of `1_λ`.  These are the single terms of the zig-zag of a strand and of
the passage of a label `n` or `0` in the invariance of link complexes.

## Main results

* `FoamCat.exists_splitsInto_divIdem`: `E_{εi}^n 1_μ` splits into `[n]_i !` divided powers.
* `FoamCat.exists_splitsInto_divIdem_list`: the same for a sequence of divided powers.
* `FoamCat.wordMultiplicityIn_plainWord`: a word counted by its own divided powers.
* `FoamCat.nonempty_iso_of_wordMultiplicityIn`: cancellation in any triangular family.
* `FoamCat.nonempty_iso_of_wordMultiplicity`: a single term with the multiplicity of `1_λ`.
-/

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody QuantumGroup
  LaurentPolynomial Idempotents KLRAlgebra

universe u v w u' v'

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} {α : I → X} {h : I → X →+ ℤ}
  {C : QuantumGroup.CartanDatum I} {hα : ∀ i j, h i (α j) = C.cartan i j}

section Split

variable [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)] {hQ0 : ∀ i, Q i i = 0}
  {hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j))}

/-- `E_{εi}^n 1_λ` splits into `[n]_i !` shifts of the divided power, counted from its own shift. -/
theorem exists_splitsInto_divIdem (e : ℤˣ) (i : I) (n : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(e, i, n)] = mu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (d : ι → ℤ), Nonempty ι ∧
      SplitsInto (U.word k α h Q c [(e, i, n)] lam mu hw)
        (U.divIdem k α h Q c [(e, i, n)] lam mu hw) d ∧
      ∑ j, T (-d j - divShift C [(e, i, n)]) =
        qFactorial (colourVar C i) n := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  let _ : Grading (PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
    (Gen.cod leftCod) fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) :=
    U.grading k α h Q c C hα hQ0 hQ
  have hRh : ∀ a x y ρ, ρ ∈ coreRel k α Q a x y ∪ extendedRel k α h c a x y →
      ρ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a x y →
      ∃ n, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h)) n := fun a x y _ hρ _ =>
    hρ.elim (coreRel_homogeneous (leftDeg C h) hα (isHomogeneous_of_isWeightedHomogeneous C hQ)
      hQ0 a x y) (extendedRel_homogeneous hα c a x y)
  have hR : ∀ a x y, coreRel k α Q a x y ⊆ coreRel k α Q a x y ∪ extendedRel k α h c a x y :=
    fun _ _ _ => Set.subset_union_left
  set f := U.word k α h Q c [(e, i, n)] lam mu hw with hfdef
  obtain ⟨ι, fι, dι, eι, proj, incl, h₁, h₂, hp, hi, hc⟩ :
      ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (eι : ι → ℕ) (proj incl : ι → (f ⟶ f)),
      (∀ j j', incl j ≫ proj j' = if j = j' then U.divIdem k α h Q c [(e, i, n)] lam mu hw else 0) ∧
      ∑ j, proj j ≫ incl j = 𝟙 f ∧
      (∀ j, proj j ∈ Grading.deg f f (((n.choose 2 : ℕ) - (eι j : ℤ)) * (2 * (C.d i : ℤ)))) ∧
      (∀ j, incl j ∈ Grading.deg f f (-(((n.choose 2 : ℕ) - (eι j : ℤ)) * (2 * (C.d i : ℤ))))) ∧
      ∀ (S : Type) [CommSemiring S] (q : S),
        ∑ j, q ^ eι j = ∏ j ∈ Finset.range n, ∑ s ∈ Finset.range (j + 1), q ^ s := by
    rcases Int.units_eq_one_or e with rfl | rfl
    · have hf := divHom_single_val (k := k) (regEx := leftReg) (domEx := leftDom)
        (codEx := leftCod)
        (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) i n lam mu hw
      obtain ⟨ι, a, b, eι, proj, incl, h₁, h₂, rest⟩ := exists_factor_of_isNilHecke f
        (isNilHecke_blockUp _ i [] [] n Q hR (hQ0 i) hf) (2 * (C.d i : ℤ))
        (fun r hr => blockDot_mem_grading_deg C (leftDeg C h) hα hRh _ 1 i [] [] n hf hr)
        (nilStair_blockDot_mem_grading_deg C (leftDeg C h) hα hRh _ 1 i [] [] n hf)
        (nilLong_blockCross_mem_grading_deg C (leftDeg C h) hα hRh _ 1 i [] [] n hf)
      refine ⟨ι, a, b, eι, proj, incl, fun j j' => (h₁ j j').trans ?_, h₂, rest⟩
      split_ifs
      · exact (divIdem_single_up i n lam mu hw).symm
      · rfl
    · have hf := divHom_single_down_val (k := k) (regEx := leftReg) (domEx := leftDom)
        (codEx := leftCod)
        (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) i n lam mu hw
      let f' : (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg leftReg)
        (Gen.dom leftDom) (Gen.cod leftCod)
          fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) ⟶
          PresentedBicategory.mk mu := divHom [(-1, i, n)] lam mu hw
      have hLc := nilLong_blockCross_mem_grading_deg C (leftDeg C h) hα
        hRh f' (-1) i [] [] n hf
      have hL : ((nilLong (fun r => -blockCross f' (-1) i [] [] n r) n : End f') : f' ⟶ f') ∈
          Grading.deg f' f' ((n.choose 2 : ℕ) * -(2 * (C.d i : ℤ))) := by
        rw [nilLong_neg]
        rcases neg_one_pow_eq_or (End f') (n.choose 2) with h1 | h1
        · rw [h1, one_mul]
          exact hLc
        · rw [h1, neg_one_mul]
          exact (Grading.deg f' f' _).neg_mem hLc
      obtain ⟨ι, a, b, eι, proj, incl, h₁, h₂, rest⟩ := exists_factor_of_isNilHecke f'
        (isNilHecke_divHom_down i n lam mu hw Q hR hQ0) (2 * (C.d i : ℤ))
        (fun r hr => blockDot_mem_grading_deg C (leftDeg C h) hα hRh f' (-1) i [] [] n hf hr)
        (nilStair_blockDot_mem_grading_deg C (leftDeg C h) hα hRh f' (-1) i [] [] n hf) hL
      refine ⟨ι, a, b, eι, proj, incl, fun j j' => (h₁ j j').trans ?_, h₂, rest⟩
      split_ifs
      · exact (divIdem_single_down i n lam mu hw).symm
      · rfl
  refine ⟨ι, fι, dι, fun j => ((n.choose 2 : ℕ) - (eι j : ℤ)) * (2 * (C.d i : ℤ)), ?_,
    ⟨proj, incl, hp, hi, h₁, h₂⟩, ?_⟩
  · by_contra hne
    have : IsEmpty ι := not_nonempty_iff.1 hne
    have := hc ℕ 1
    rw [Fintype.sum_empty] at this
    exact (Finset.prod_ne_zero_iff.2 fun j _ => by simp) this.symm
  · rw [qFactorial_T_pow, ← sum_T_eq_prod_quantum (C.d i : ℤ) n eι (hc _ _)]
    refine Finset.sum_congr rfl fun j _ => congrArg T ?_
    simp [divShift]
    ring

/-- The plain sequence of `w` splits into shifts of the divided powers of `w`, counted from their
own shift, with multiplicity the product of the quantum factorials of the exponents. -/
theorem exists_splitsInto_divIdem_list (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (d : ι → ℤ), Nonempty ι ∧
      SplitsInto (U.word k α h Q c w lam mu hw) (U.divIdem k α h Q c w lam mu hw) d ∧
      ∑ j, T (-d j - divShift C w) =
        (w.map fun l => qFactorial (colourVar C l.2.1) l.2.2).prod := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  let _ : Grading (PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
    (Gen.cod leftCod) fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) :=
    U.grading k α h Q c C hα hQ0 hQ
  induction w generalizing mu with
  | nil =>
    refine ⟨PUnit, inferInstance, inferInstance, fun _ => 0, ⟨PUnit.unit⟩, ?_, by simp [divShift]⟩
    have he : U.divIdem k α h Q c [] lam mu hw = 𝟙 _ :=
      divIdem_eq_id_of_le_one [] (by simp) lam mu hw
    refine ⟨fun _ => 𝟙 _, fun _ => 𝟙 _, fun _ => Grading.id_mem _,
      fun _ => Grading.mem_of_eq neg_zero.symm (Grading.id_mem _), fun j j' => ?_, ?_⟩
    · rw [if_pos (Subsingleton.elim j j'), he, Category.comp_id]
    · rw [Fintype.sum_unique, Category.comp_id]
  | cons l w ih =>
    obtain ⟨e, i, n⟩ := l
    set nu := lam + QuantumGroup.Udot.wtDiv α w with hnu
    have hl : nu + QuantumGroup.Udot.wtDiv α [(e, i, n)] = mu := by
      rw [← hw, hnu]
      simp only [QuantumGroup.Udot.wtDiv, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]
      abel
    obtain ⟨ι₁, _, _, d₁, hne₁, hs₁, hg₁⟩ := ih nu rfl
    obtain ⟨ι₂, _, _, d₂, hne₂, hs₂, hg₂⟩ := exists_splitsInto_divIdem (C := C) (hα := hα)
      (hQ0 := hQ0) (hQ := hQ) (c := c) e i n nu mu hl
    refine ⟨ι₁ × ι₂, inferInstance, inferInstance, fun j => d₁ j.1 + d₂ j.2,
      ⟨(hne₁.some, hne₂.some)⟩, SplitsInto.of_eq (divHom_append [(e, i, n)] w lam nu mu rfl hl hw)
        (divIdem_append [(e, i, n)] w lam nu mu rfl hl hw) (hs₁.hcomp hs₂), ?_⟩
    rw [List.map_cons, List.prod_cons, ← hg₁, ← hg₂, Finset.sum_mul_sum, Finset.sum_comm,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← T_add]
    refine congrArg T ?_
    simp only [divShift, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring

end Split

variable [Field k] {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)] {hQ0 : ∀ i, Q i i = 0}
  {hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j))}
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] {lam mu : X}

omit [Linear k D] in
/-- The plain sequence of `w` has the multiplicity `∏ [n]!` over the exponents of `w` in the
family of the divided powers of `w`. -/
theorem wordMultiplicityIn_plainWord
    (G : letI := U.grading k α h Q c C hα hQ0 hQ
      Karoubi (Mat_ ((Shifted.mk (U.obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶
        Shifted.mk (U.obj k α h Q c mu))) ⥤ D)
    [G.Additive] (w : List (ℤˣ × I × ℕ)) (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    WordMultiplicityIn (idKaroubi (Shifted.mk (U.obj k α h Q c lam) : Shifted (U k α h Q c))
        (Shifted.mk (U.obj k α h Q c mu)) ⋙ G)
      (fun t => G.obj (U.divPowObj k α h Q c C hα hQ0 hQ w lam mu hw t)) (plainWord w)
      (w.map fun l => qFactorial (colourVar C l.2.1) l.2.2).prod := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  intro _ s
  obtain ⟨ι, _, _, d, -, hsplit, hg⟩ := exists_splitsInto_divIdem_list (C := C) (hα := hα)
    (hQ0 := hQ0) (hQ := hQ) (c := c) w lam mu hw
  have hee := U.divIdem_comp_self k α h Q c hQ0 w lam mu hw
  have hdd := U.divIdem_mem_deg k α h Q c C hα hQ0 hQ w lam mu hw
  obtain ⟨Δ⟩ := hsplit.nonempty_decomposition hee hdd s
  rw [← hg, Finset.mul_sum]
  refine HasMultiplicity.of_decomposition ((Δ.mapId G).congrObj fun j => eqToIso (congrArg
    (fun t => G.obj (Shifted.idemObj (U.word k α h Q c w lam mu hw) t
      (U.divIdem k α h Q c w lam mu hw) hee hdd))
    (show s - d j = divShift C w + (s + (-d j - divShift C w)) by ring))) fun j => ?_
  rw [← T_add]
  exact HasMultiplicity.member _

/-- **Cancellation for words.**  If a functor as above gives the plain sequence of `w` the
multiplicity `∏ [n]!` over the exponents of `w` in a triangular family, it sends the divided powers
of `w` to the member at level zero. -/
theorem nonempty_iso_of_wordMultiplicityIn
    (G : letI := U.grading k α h Q c C hα hQ0 hQ
      Karoubi (Mat_ ((Shifted.mk (U.obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶
        Shifted.mk (U.obj k α h Q c mu))) ⥤ D)
    [G.Additive] (F : ℤ → D ⥤ D) [∀ a, (F a).Additive]
    (hF : letI := U.grading k α h Q c C hα hQ0 hQ
      ∀ (a s : ℤ) (f : U.obj k α h Q c lam ⟶ U.obj k α h Q c mu) (p : f ⟶ f) (hp : p ≫ p = p)
        (hd : p ∈ Grading.deg f f 0),
        (F a).obj (G.obj (Shifted.idemObj f s p hp hd)) ≅
          G.obj (Shifted.idemObj f (a + s) p hp hd))
    {Y : ℤ → D} (tri : IsTriangular k Y) (eY : ∀ a b, (F a).obj (Y b) ≅ Y (a + b))
    (w : List (ℤˣ × I × ℕ)) (hw : lam + QuantumGroup.Udot.wtDiv α w = mu)
    (hmult : letI := U.grading k α h Q c C hα hQ0 hQ
      WordMultiplicityIn (idKaroubi (Shifted.mk (U.obj k α h Q c lam) : Shifted (U k α h Q c))
          (Shifted.mk (U.obj k α h Q c mu)) ⋙ G) Y (plainWord w)
        (w.map fun l => qFactorial (colourVar C l.2.1) l.2.2).prod) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    Nonempty (G.obj (U.divPowObj k α h Q c C hα hQ0 hQ w lam mu hw 0) ≅ Y 0) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  obtain ⟨ι, _, _, d, hne, hsplit, hg⟩ := exists_splitsInto_divIdem_list (C := C) (hα := hα)
    (hQ0 := hQ0) (hQ := hQ) (c := c) w lam mu hw
  have hee := U.divIdem_comp_self k α h Q c hQ0 w lam mu hw
  have hdd := U.divIdem_mem_deg k α h Q c C hα hQ0 hQ w lam mu hw
  obtain ⟨Δ⟩ := hsplit.nonempty_decomposition hee hdd 0
  let σ : ℤ := divShift C w
  let Xo : ℤ → D := fun t => G.obj (Shifted.idemObj (U.word k α h Q c w lam mu hw) t
    (U.divIdem k α h Q c w lam mu hw) hee hdd)
  have hXo : ∀ a t, (F a).obj (Xo t) ≅ Xo (a + t) := fun a t => hF a t _ _ hee hdd
  let φ : G.obj (U.divPowObj k α h Q c C hα hQ0 hQ w lam mu hw 0) ≅ Xo σ :=
    eqToIso (congrArg Xo (add_zero σ))
  let m : ι → ℤ := fun j => -d j - σ
  have : Nonempty ι := hne
  suffices H : Nonempty (Xo σ ≅ Y 0) from H.map fun ψ => φ ≪≫ ψ
  refine nonempty_iso_of_hasMultiplicity F tri eY (Xo σ)
    (fun a b => (F a).mapIso (hXo b σ) ≪≫ hXo a (b + σ) ≪≫
      eqToIso (congrArg Xo (add_assoc a b σ).symm) ≪≫ (hXo (a + b) σ).symm)
    (hXo 0 σ ≪≫ eqToIso (congrArg Xo (zero_add σ))) m
    ((Δ.mapId G).congrObj fun j => eqToIso (congrArg Xo (by simp only [m]; ring)) ≪≫
      (hXo (m j) σ).symm) ?_
  have key := hmult ((wordAct_plainWord α w lam).trans hw) 0
  rw [T_zero, one_mul, ← hg] at key
  exact key

/-- **Single terms.**  If a functor as above gives the plain sequence of `w` the multiplicity
`∏ [n]!` over the exponents of `w`, it sends the divided powers of `w` to the image of `1_λ`. -/
theorem nonempty_iso_of_wordMultiplicity
    (G : letI := U.grading k α h Q c C hα hQ0 hQ
      Karoubi (Mat_ ((Shifted.mk (U.obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶
        Shifted.mk (U.obj k α h Q c lam))) ⥤ D)
    [G.Additive] (F : ℤ → D ⥤ D) [∀ a, (F a).Additive]
    (hF : letI := U.grading k α h Q c C hα hQ0 hQ
      ∀ (a s : ℤ) (f : U.obj k α h Q c lam ⟶ U.obj k α h Q c lam) (p : f ⟶ f) (hp : p ≫ p = p)
        (hd : p ∈ Grading.deg f f 0),
        (F a).obj (G.obj (Shifted.idemObj f s p hp hd)) ≅
          G.obj (Shifted.idemObj f (a + s) p hp hd))
    (tri : IsTriangular k fun s : ℤ => letI := U.grading k α h Q c C hα hQ0 hQ
      G.obj (Shifted.shiftObj (𝟙 (U.obj k α h Q c lam)) s))
    (w : List (ℤˣ × I × ℕ)) (hw : lam + QuantumGroup.Udot.wtDiv α w = lam)
    (hmult : letI := U.grading k α h Q c C hα hQ0 hQ
      WordMultiplicity (idKaroubi (Shifted.mk (U.obj k α h Q c lam) : Shifted (U k α h Q c))
          (Shifted.mk (U.obj k α h Q c lam)) ⋙ G) (plainWord w)
        (w.map fun l => qFactorial (colourVar C l.2.1) l.2.2).prod) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    Nonempty (G.obj (U.divPowObj k α h Q c C hα hQ0 hQ w lam lam hw 0) ≅
      G.obj (Shifted.shiftObj (𝟙 (U.obj k α h Q c lam)) 0)) :=
  nonempty_iso_of_wordMultiplicityIn G F hF tri (fun a b => hF a b _ _ _ _) w hw hmult

end FoamCat
