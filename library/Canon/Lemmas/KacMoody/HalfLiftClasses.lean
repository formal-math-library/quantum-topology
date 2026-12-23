/-
The classes of the lifts of the divided powers of Rouquier's category `B` to the 2-categories
with weights.
-/
import Canon.KacMoody.DividedPower
import Canon.Lemmas.KacMoody.DividedPowerClasses
import Canon.Lemmas.KacMoody.HalfLift
import Canon.Lemmas.KacMoody.SerreRouquier
import Canon.Lemmas.KLR.NilHeckeFactorial

/-!
# The classes of the lifts of the divided powers of `B`

The arrows of Rouquier's category `B` of quiver Hecke algebras are drawn on upward strands in
every 2-category presented with the generators `KacMoody.Gen` whose relations contain the
common relations (`KacMoody.B.up`). This file compares the classes of the lifted objects, in
the split Grothendieck category of the shifted 1-morphisms, with the classes of the
divided-power 1-morphisms.

* `KacMoody.seqClass`: the class of the divided-power 1-morphism of a signed sequence with
  divided powers, in any such 2-category with homogeneous relations; in `U` it is
  `KacMoody.U.divClass`, in `A` it is equal to `KacMoody.A.gradedDivClass`
  (`KacMoody.A.gradedDivClass_eq_classOfShiftedIdem`), and `KacMoody.seqClass_append` is its
  multiplicativity.
* `KacMoody.B.up_hcomp`: the lift of a tensor product of two arrows of `B` is the horizontal
  composite of the lifts, and `KacMoody.B.classOfShiftedIdem_upHom_comp` is the consequence
  for the classes.
* `KacMoody.B.classOfShiftedIdem_upHom_power`: the class of the lift of the graded divided
  power `E_s^{(n)}` of `B` is the class of the divided power `E_s^{(n)} 1_λ`.
* `KacMoody.B.classOfShiftedIdem_upHom_power_E_power`: the class of the lift of
  `E_s^{(a)} E_t E_s^{(b)}` is the class of `E_s^{(a)} E_t E_s^{(b)} 1_λ`.

The idempotent `b_n` of `B` is a staircase of dots followed by the crossing of all the
strands, along the reduced word `(s_1) (s_2 s_1) ⋯ (s_{n-1} ⋯ s_1)` of the longest
permutation, whereas `KacMoody.divIdem` is the crossing of all the strands, along the reversed
word, followed by the staircase. The two crossings agree in a nilHecke ring
(`KLRAlgebra.IsNilHecke.reverse_prod_nilCycUp`), and the two images are isomorphic by the
staircase and the crossing.
-/

universe u v w w'

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace KLRAlgebra

variable {A : Type*} [Ring A]

/-- `nilCycUp T j = T 0 * T 1 * ⋯ * T (j - 1)` as the reversed product of the `T (j - 1 - a)`
over the range. -/
theorem nilCycUp_eq_reverse_prod (T : ℕ → A) (j : ℕ) :
    nilCycUp T j = ((List.range j).map fun a => T (j - 1 - a)).reverse.prod := by
  induction j with
  | zero => simp [nilCycUp]
  | succ j ih =>
    rw [nilCycUp_succ, ih, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.reverse_cons, List.prod_append, List.prod_singleton]
    congr 3
    refine List.map_congr_left fun a _ => ?_
    change T (j - 1 - a) = T (j + 1 - 1 - (a + 1))
    congr 1
    omega

end KLRAlgebra

namespace KLRAlgebra.IsNilHecke

variable {A : Type*} [Ring A] {X T : ℕ → A} {N : ℕ}

/-- In a nilHecke ring, the product along the reduced word
`(s_1 ⋯ s_{m-1}) ⋯ (s_1 s_2) (s_1)` of the longest permutation is the product `nilLong` along
the reversed word `(s_1) (s_2 s_1) ⋯ (s_{m-1} ⋯ s_1)`. -/
theorem reverse_prod_nilCycUp (h : IsNilHecke X T N) {m : ℕ} (hm : m ≤ N) :
    ((List.range m).map (nilCycUp T)).reverse.prod = nilLong T m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.reverse_append, List.map_singleton,
      List.reverse_singleton, List.singleton_append, List.prod_cons, ih (by omega),
      h.nilLong_succ_eq_nilCycUp_mul hm]

end KLRAlgebra.IsNilHecke

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {Q : I → I → MvPolynomial (Fin 2) k}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}

section Block

/-- The lift of the staircase of dots of `B` is the staircase of dots on upward strands. -/
theorem halfUp_halfStair (lam : X) (s : I) (n : ℕ) :
    halfUp (Ex := Ex) k α lam (halfStair k s n) = stairDots k α lam 1 s n [] [] := by
  unfold halfStair stairDots
  rw [map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  simp [strandDot]

variable {a b : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R}

/-- The lift of the crossing of `B` of two neighbouring strands of a block of `n` strands of
colour `s` is the crossing of these strands. -/
theorem halfUp_halfCross_replicate (s : I) {n p : ℕ} (hp : p + 1 < n) :
    halfUp (Ex := Ex) k α a.as
        (halfCross k (List.replicate p s) s s (List.replicate (n - 1 - (p + 1)) s)) =
      strandCross k α a.as 1 s ([] ++ List.replicate p (1, s))
        (List.replicate (n - 2 - p) (1, s) ++ []) := by
  rw [halfUp_halfCross, strandCross, if_pos rfl, upWord_replicate, upWord_replicate,
    List.nil_append, List.append_nil, show n - 1 - (p + 1) = n - 2 - p by omega]

/-- On a block of `n` upward strands of a colour `s` with `Q_ss = 0`, the lift of the crossing
of all the strands of `B`, which follows the reduced word `(s_1) (s_2 s_1) ⋯ (s_{n-1} ⋯ s_1)`
of the longest permutation, is the crossing of all the strands `KacMoody.longCross`, which
follows the reversed word, in any 2-category whose relations contain the common ones. -/
theorem toEnd_halfUp_halfLong (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (f : a ⟶ b)
    (s : I) (hQ0 : Q s s = 0) (n : ℕ) (hf : f.1 = [] ++ List.replicate n (1, s) ++ []) :
    toEnd f (halfUp k α a.as (halfLong k s n)) = toEnd f (longCross k α a.as 1 s n [] []) := by
  have hmem : ∀ j ∈ List.range n, ∀ x ∈ (List.range j).map
      (halfUp (Ex := Ex) k α a.as ∘ fun r => halfCross k (List.replicate (j - 1 - r) s) s s
        (List.replicate (n - 1 - (j - r)) s)),
      x ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1 := by
    intro j hj x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    have hj' := List.mem_range.1 hj
    have hr' := List.mem_range.1 hr
    simp only [Function.comp]
    rw [show j - r = j - 1 - r + 1 by omega, halfUp_halfCross_replicate s (by omega)]
    exact strandCross_mem_of_eq f 1 s [] [] n hf (by omega)
  have hin : ∀ j ∈ List.range n, toEnd f (halfUp k α a.as (((List.range j).map fun r =>
      halfCross k (List.replicate (j - 1 - r) s) s s
        (List.replicate (n - 1 - (j - r)) s)).prod)) =
      KLRAlgebra.nilCycUp (blockCross f 1 s [] [] n) j := by
    intro j hj
    have hj' := List.mem_range.1 hj
    rw [map_list_prod, List.map_map, toEnd_list_prod f _ (hmem j hj), List.map_map,
      KLRAlgebra.nilCycUp_eq_reverse_prod]
    congr 2
    refine List.map_congr_left fun r hr => ?_
    have hr' := List.mem_range.1 hr
    simp only [Function.comp]
    rw [show j - r = j - 1 - r + 1 by omega, halfUp_halfCross_replicate s (by omega)]
    rfl
  rw [toEnd_longCross f 1 s [] [] n hf,
    ← (isNilHecke_blockUp f s [] [] n Q hR hQ0 hf).reverse_prod_nilCycUp le_rfl]
  unfold halfLong
  rw [map_list_prod, List.map_map, toEnd_list_prod, List.map_map]
  · congr 2
    exact List.map_congr_left fun j hj => hin j hj
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    simp only [Function.comp]
    rw [map_list_prod, List.map_map]
    exact list_prod_mem_cells _ (hmem j hj)

end Block

namespace B

variable (hQ0 : ∀ i, Q i i = 0)
  (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
  (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y)

variable (R) in
/-- The 1-morphism of upward strands of a tensor product of two objects of `B` is the
composite of their 1-morphisms of upward strands. -/
theorem upHom_comp (f g : obj k Q ⟶ obj k Q) (lam mu nu : X)
    (hf : wordAct (act α) (upWord f.1) lam = mu) (hg : wordAct (act α) (upWord g.1) mu = nu)
    (hfg : wordAct (act α) (upWord (f ≫ g).1) lam = nu) :
    upHom (regEx := regEx) (domEx := domEx) (codEx := codEx) R (f ≫ g) lam nu hfg =
      upHom R f lam mu hf ≫ upHom R g mu nu hg :=
  Subtype.ext (upWord_append g.1 f.1)

/-- The lift of a tensor product of two arrows of `B` is the horizontal composite of their
lifts, carried along the equality of the 1-morphisms of upward strands. -/
theorem up_hcomp {f f' g g' : obj k Q ⟶ obj k Q} (η : f ⟶ f') (θ : g ⟶ g') (lam mu nu : X)
    (hf : wordAct (act α) (upWord f.1) lam = mu) (hf' : wordAct (act α) (upWord f'.1) lam = mu)
    (hg : wordAct (act α) (upWord g.1) mu = nu) (hg' : wordAct (act α) (upWord g'.1) mu = nu)
    (hfg : wordAct (act α) (upWord (f ≫ g).1) lam = nu)
    (hfg' : wordAct (act α) (upWord (f' ≫ g').1) lam = nu) :
    up (regEx := regEx) (domEx := domEx) (codEx := codEx) hQ0 hQs hR lam nu hfg hfg'
        (η ▷ g ≫ f' ◁ θ) =
      eqToHom (upHom_comp R f g lam mu nu hf hg hfg) ≫
        (up hQ0 hQs hR lam mu hf hf' η ▷ upHom R g mu nu hg ≫
          upHom R f' lam mu hf' ◁ up hQ0 hQs hR mu nu hg hg' θ) ≫
        eqToHom (upHom_comp R f' g' lam mu nu hf' hg' hfg').symm := by
  obtain ⟨m, hm, rfl⟩ := exists_cell η
  obtain ⟨n, hn, rfl⟩ := exists_cell θ
  subst hf
  refine Eq.trans (b := cell (upHom R (f ≫ g) lam nu hfg) (upHom R (f' ≫ g') lam nu hfg')
    (halfUp k α lam (whisk k g.1 [] m * whisk k [] f'.1 n))
    (halfUp_mem_cells lam (mul_mem_cells
      (Hom₂.whisk_mem_cells_of_eq g.1 [] rfl (List.append_nil _) (List.append_nil _) hm)
      (Hom₂.whisk_mem_cells_of_eq [] f'.1 f'.2 rfl rfl hn)))) rfl ?_
  rw [up_cell, up_cell, eqToHom_eq_cell, eqToHom_eq_cell]
  erw [whiskerLeft_cell, cell_whiskerRight, cell_comp_cell]
  refine cell_congr ?_
  change _ = 1 * (whisk k (upWord g.1) [] (halfUp k α lam m) *
    whisk k [] (upWord f'.1) (halfUp k α (wordAct (act α) (upWord f.1) lam) n) * 1)
  rw [map_mul, halfUp_whisk, halfUp_whisk, one_mul, mul_one, ← hf']
  rfl

end B

section SeqClass

variable (hQ0 : ∀ i, Q i i = 0) (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y)
  (C : QuantumGroup.CartanDatum I) {h : I → X →+ ℤ} (exDeg : Ex → ℤ)
  (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hRh : ∀ a x y ρ, ρ ∈ R a x y →
    ρ ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a x y →
    ∃ n, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg) n)

/-- The class of the divided-power 1-morphism of a signed sequence with divided powers `w`, in
the split Grothendieck category of the shifted 1-morphisms of a 2-category presented with the
generators `KacMoody.Gen` whose relations contain the common ones and are homogeneous, for a
matrix `Q` with zero diagonal: the class of the 1-morphism of the plain sequence with the
grading shift `KacMoody.divShift` and the idempotent `KacMoody.divIdem`. In `U` it is
`KacMoody.U.divClass`, and in `A` it is equal to `KacMoody.A.gradedDivClass`, the class of the
image of Rouquier's idempotent with the opposite shift. -/
noncomputable def seqClass (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    letI := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
    ((SplitGrothendieck.mk (Shifted.mk (PresentedBicategory.mk lam)) :
      SplitGrothendieck (Shifted (PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx)
        (Gen.cod codEx) R))) ⟶ SplitGrothendieck.mk (Shifted.mk (PresentedBicategory.mk mu))) :=
  letI := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
  SplitGrothendieck.classOfShiftedIdem (divHom w lam mu hw) (divShift C w)
    (divIdem w lam mu hw) (divIdem_comp_self Q hR hQ0 w lam mu hw)
    (divIdem_mem_grading_deg C exDeg hα hRh w lam mu hw)

/-- The classes of the divided-power 1-morphisms multiply and the grading shifts add: the class
of a concatenation is the composite of the classes, the sequence on the right acting first. -/
theorem seqClass_append (w w' : List (ℤˣ × I × ℕ)) (lam mu nu : X)
    (hw' : lam + QuantumGroup.Udot.wtDiv α w' = mu) (hw : mu + QuantumGroup.Udot.wtDiv α w = nu)
    (hww' : lam + QuantumGroup.Udot.wtDiv α (w ++ w') = nu) :
    letI := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
    seqClass hQ0 hR C exDeg hα hRh (w ++ w') lam nu hww' =
      seqClass hQ0 hR C exDeg hα hRh w' lam mu hw' ≫ seqClass hQ0 hR C exDeg hα hRh w mu nu hw := by
  let _ := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
  exact SplitGrothendieck.classOfShiftedIdem_eq_comp_of_eqToHom
    (divHom_append w w' lam mu nu hw' hw hww') (by rw [divShift_append, add_comm])
    (divIdem_append w w' lam mu nu hw' hw hww') _ _ _ _ _ _

end SeqClass

namespace B

section Graded

variable (hQ0 : ∀ i, Q i i = 0)
  (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
  (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y)
  (C : QuantumGroup.CartanDatum I)
  {h : I → X →+ ℤ} (exDeg : Ex → ℤ) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hRh : ∀ a x y ρ, ρ ∈ R a x y →
    ρ ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a x y →
    ∃ n, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg) n)

/-- The class of the lift of a tensor product of two objects of `B` with idempotents and grading
shifts is the composite of the classes of the lifts, in the split Grothendieck category of the
shifted 1-morphisms of a 2-category with weights. -/
theorem classOfShiftedIdem_upHom_comp {f g : obj k Q ⟶ obj k Q} (e : f ⟶ f) (e' : g ⟶ g)
    (t t' : ℤ) (lam mu nu : X) (hf : wordAct (act α) (upWord f.1) lam = mu)
    (hg : wordAct (act α) (upWord g.1) mu = nu)
    (hfg : wordAct (act α) (upWord (f ≫ g).1) lam = nu) :
    letI := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
    ∀ (he : up (regEx := regEx) (domEx := domEx) (codEx := codEx) hQ0 hQs hR lam mu hf hf e ≫
          up hQ0 hQs hR lam mu hf hf e = up hQ0 hQs hR lam mu hf hf e)
      (hdeg : up (regEx := regEx) (domEx := domEx) (codEx := codEx) hQ0 hQs hR lam mu hf hf e ∈
        Grading.deg _ _ 0)
      (he' : up (regEx := regEx) (domEx := domEx) (codEx := codEx) hQ0 hQs hR mu nu hg hg e' ≫
          up hQ0 hQs hR mu nu hg hg e' = up hQ0 hQs hR mu nu hg hg e')
      (hdeg' : up (regEx := regEx) (domEx := domEx) (codEx := codEx) hQ0 hQs hR mu nu hg hg e' ∈
        Grading.deg _ _ 0)
      (hee : up (regEx := regEx) (domEx := domEx) (codEx := codEx) hQ0 hQs hR lam nu hfg hfg
            (e ▷ g ≫ f ◁ e') ≫ up hQ0 hQs hR lam nu hfg hfg (e ▷ g ≫ f ◁ e') =
        up hQ0 hQs hR lam nu hfg hfg (e ▷ g ≫ f ◁ e'))
      (hdeg₂ : up (regEx := regEx) (domEx := domEx) (codEx := codEx) hQ0 hQs hR lam nu hfg hfg
        (e ▷ g ≫ f ◁ e') ∈ Grading.deg _ _ 0),
      SplitGrothendieck.classOfShiftedIdem (upHom R (f ≫ g) lam nu hfg) (t + t')
          (up hQ0 hQs hR lam nu hfg hfg (e ▷ g ≫ f ◁ e')) hee hdeg₂ =
        SplitGrothendieck.classOfShiftedIdem (upHom R f lam mu hf) t
            (up hQ0 hQs hR lam mu hf hf e) he hdeg ≫
          SplitGrothendieck.classOfShiftedIdem (upHom R g mu nu hg) t'
            (up hQ0 hQs hR mu nu hg hg e') he' hdeg' := by
  let _ := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
  intro he hdeg he' hdeg' hee hdeg₂
  exact SplitGrothendieck.classOfShiftedIdem_eq_comp_of_eqToHom
    (upHom_comp R f g lam mu nu hf hg hfg) rfl
    (up_hcomp hQ0 hQs hR e e' lam mu nu hf hf hg hg hfg hfg) he hdeg he' hdeg' hee hdeg₂

include hα in
/-- The class of the lift of the graded divided power `E_s^{(n)}` of `B` is the class of the
divided power `E_s^{(n)} 1_λ` of a 2-category with weights: the image of `b_n`, a staircase of
dots followed by the crossing of all the strands, with the grading shift `d_s n (n - 1) / 2`,
is isomorphic to the image of the crossing followed by the staircase, with the opposite
shift. -/
theorem classOfShiftedIdem_upHom_power (s : I) (n : ℕ) (lam mu : X)
    (hf : wordAct (act α) (upWord (power k Q s n).1) lam = mu)
    (hw : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), s, n)] = mu) :
    letI := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
    ∀ (he : up (regEx := regEx) (domEx := domEx) (codEx := codEx) hQ0 hQs hR lam mu hf hf
          (divIdem k Q s n) ≫ up hQ0 hQs hR lam mu hf hf (divIdem k Q s n) =
        up hQ0 hQs hR lam mu hf hf (divIdem k Q s n))
      (hdeg : up (regEx := regEx) (domEx := domEx) (codEx := codEx) hQ0 hQs hR lam mu hf hf
        (divIdem k Q s n) ∈ Grading.deg _ _ 0),
      SplitGrothendieck.classOfShiftedIdem (upHom R (power k Q s n) lam mu hf) (divShift C s n)
          (up hQ0 hQs hR lam mu hf hf (divIdem k Q s n)) he hdeg =
        seqClass hQ0 hR C exDeg hα hRh [(1, s, n)] lam mu hw := by
  let _ := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
  intro he hdeg
  set F : (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg regEx)
      (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu :=
    upHom R (power k Q s n) lam mu hf with hF
  set G : (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg regEx)
      (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu :=
    divHom [(1, s, n)] lam mu hw with hG
  have hfW : F.1 = [] ++ List.replicate n (1, s) ++ [] := by
    change upWord (List.replicate n s) = _
    simp
  have hgW : G.1 = [] ++ List.replicate n (1, s) ++ [] := by
    change plainWord [(1, s, n)] = _
    simp [plainWord]
  have hS := stairDots_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam 1 s n [] []
  have hL := longCross_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam 1 s n [] []
  have hSdeg : stairDots k α lam 1 s n [] [] ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg)
      ((n.choose 2 : ℤ) * (2 * (C.d s : ℤ))) := by
    rw [← sum_range_stair]
    exact list_prod_mem_homogeneousPart _ _ _ fun r _ =>
      pow_mem_homogeneousPart (strandDot_mem_homogeneousPart C exDeg hα lam 1 s _ _) _
  have hLdeg : longCross k α lam 1 s n [] [] ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg)
      ((n.choose 2 : ℤ) * (-(2 * (C.d s : ℤ)))) := by
    rw [← sum_range_long]
    exact list_prod_mem_homogeneousPart _ _ _ fun j _ =>
      list_prod_mem_homogeneousPart _ _ _ fun r _ =>
        strandCross_mem_homogeneousPart C exDeg hα lam 1 s _ _
  have hSfg : stairDots k α lam 1 s n [] [] ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx)
      (Gen.cod codEx) lam F.1 G.1 := by
    rw [hfW, hgW]; exact hS
  have hLgf : longCross k α lam 1 s n [] [] ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx)
      (Gen.cod codEx) lam G.1 F.1 := by
    rw [hfW, hgW]; exact hL
  have hSff : stairDots k α lam 1 s n [] [] ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx)
      (Gen.cod codEx) lam F.1 F.1 := by
    rw [hfW]; exact hS
  have hLff : longCross k α lam 1 s n [] [] ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx)
      (Gen.cod codEx) lam F.1 F.1 := by
    rw [hfW]; exact hL
  have ht : (n.choose 2 : ℤ) * (2 * (C.d s : ℤ)) =
      divShift C s n - KacMoody.divShift C [((1 : ℤˣ), s, n)] := by
    simp [divShift, KacMoody.divShift]
    ring
  have hη := Grading.mem_of_eq ht
    (mk_mem_grading_deg (f := F) (g := G) (Gen.deg C h exDeg) hRh hSfg hSdeg)
  have hθ := Grading.mem_of_eq (show (n.choose 2 : ℤ) * (-(2 * (C.d s : ℤ))) =
      KacMoody.divShift C [((1 : ℤˣ), s, n)] - divShift C s n by rw [← neg_sub, ← ht]; ring)
    (mk_mem_grading_deg (f := G) (g := F) (Gen.deg C h exDeg) hRh hLgf hLdeg)
  refine classOfShiftedIdem_eq_of_comp_eq (divShift C s n) (KacMoody.divShift C [(1, s, n)])
    he hdeg (divIdem_comp_self Q hR hQ0 [(1, s, n)] lam mu hw)
    (divIdem_mem_grading_deg C exDeg hα hRh [(1, s, n)] lam mu hw) _ _ hη hθ ?_ ?_
  · have hst := halfUp_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
      (codEx := codEx) lam (halfStair_mem_cells (k := k) s n)
    have hlg := halfUp_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
      (codEx := codEx) lam (halfLong_mem_cells (k := k) s n)
    have h1 : cell F G _ hSfg ≫ cell G F _ hLgf =
        toEnd F (stairDots k α lam 1 s n [] [] * longCross k α lam 1 s n [] []) := by
      rw [toEnd_of_mem F (mul_mem_cells hSff hLff)]
      rfl
    have h2 : up hQ0 hQs hR lam mu hf hf (divIdem k Q s n) =
        toEnd F (halfUp k α lam (halfStair k s n * halfLong k s n)) := by
      rw [toEnd_of_mem F (halfUp_mem_cells lam
        (mul_mem_cells (halfStair_mem_cells s n) (halfLong_mem_cells s n)))]
      rfl
    refine (h1.trans ?_).trans h2.symm
    rw [map_mul, toEnd_mul F hSff hLff, toEnd_mul F hst hlg, halfUp_halfStair,
      toEnd_halfUp_halfLong hR F s (hQ0 s) n hfW]
  · refine cell_congr ?_
    simp [seqIdem, blockIdem, plainWord]

include hα in
/-- The class of the lift of the generating object `E_t` of `B` is the class of the 1-morphism
`E_t 1_λ` of a 2-category with weights. -/
theorem classOfShiftedIdem_upHom_E (t : I) (lam mu : X)
    (hf : wordAct (act α) (upWord (E k Q t).1) lam = mu)
    (hw : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), t, 1)] = mu) :
    letI := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
    ∀ (he : up (regEx := regEx) (domEx := domEx) (codEx := codEx) hQ0 hQs hR lam mu hf hf
          (𝟙 (E k Q t)) ≫ up hQ0 hQs hR lam mu hf hf (𝟙 (E k Q t)) =
        up hQ0 hQs hR lam mu hf hf (𝟙 (E k Q t)))
      (hdeg : up (regEx := regEx) (domEx := domEx) (codEx := codEx) hQ0 hQs hR lam mu hf hf
        (𝟙 (E k Q t)) ∈ Grading.deg _ _ 0),
      SplitGrothendieck.classOfShiftedIdem (upHom R (E k Q t) lam mu hf) 0
          (up hQ0 hQs hR lam mu hf hf (𝟙 (E k Q t))) he hdeg =
        seqClass hQ0 hR C exDeg hα hRh [(1, t, 1)] lam mu hw := by
  let _ := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
  intro he hdeg
  exact SplitGrothendieck.classOfShiftedIdem_congr (divHom [(1, t, 1)] lam mu hw)
    (divShift_eq_zero_of_le_one C [(1, t, 1)] (by simp)).symm
    ((up_id hQ0 hQs hR (E k Q t) lam mu hf).trans
      (divIdem_eq_id_of_le_one [(1, t, 1)] (by simp) lam mu hw).symm) he hdeg _ _

variable (k Q) in
omit [AddCommGroup X] in
/-- The word of upward strands of `E_s^n` is the plain sequence of the letter `(1, s, n)`. -/
theorem upWord_power (s : I) (n : ℕ) :
    upWord (power k Q s n).1 = plainWord [((1 : ℤˣ), s, n)] := by
  change upWord (List.replicate n s) = _
  simp [plainWord]

variable (k Q) in
omit [AddCommGroup X] in
/-- The word of upward strands of `E_s^a E_t E_s^b` is the plain sequence of the letters
`(1, s, a)`, `(1, t, 1)`, `(1, s, b)`. -/
theorem upWord_power_E_power (s t : I) (a b : ℕ) :
    upWord (power k Q s b ≫ E k Q t ≫ power k Q s a).1 =
      plainWord [((1 : ℤˣ), s, a), (1, t, 1), (1, s, b)] := by
  change upWord (List.replicate a s ++ [t] ++ List.replicate b s) = _
  simp [plainWord]

include hα in
/-- The class of the lift of the object `E_s^a E_t E_s^b` of `B`, with the idempotents `b_a`
and `b_b` on the two blocks of strands of colour `s` and their grading shifts, is the class of
the divided-power 1-morphism `E_s^{(a)} E_t E_s^{(b)} 1_λ` of a 2-category with weights. -/
theorem classOfShiftedIdem_upHom_power_E_power
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    (s t : I) (a b : ℕ) (lam mu : X)
    (hf : wordAct (act α) (upWord (power k Q s b ≫ E k Q t ≫ power k Q s a).1) lam = mu)
    (hw : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), s, a), (1, t, 1), (1, s, b)] = mu) :
    letI := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
    ∀ (he : up (regEx := regEx) (domEx := domEx) (codEx := codEx) hQ0 hQs hR lam mu hf hf
          (divIdem k Q s b ▷ (E k Q t ≫ power k Q s a) ≫
            power k Q s b ◁ E k Q t ◁ divIdem k Q s a) ≫
          up hQ0 hQs hR lam mu hf hf (divIdem k Q s b ▷ (E k Q t ≫ power k Q s a) ≫
            power k Q s b ◁ E k Q t ◁ divIdem k Q s a) =
        up hQ0 hQs hR lam mu hf hf (divIdem k Q s b ▷ (E k Q t ≫ power k Q s a) ≫
          power k Q s b ◁ E k Q t ◁ divIdem k Q s a))
      (hdeg : up (regEx := regEx) (domEx := domEx) (codEx := codEx) hQ0 hQs hR lam mu hf hf
        (divIdem k Q s b ▷ (E k Q t ≫ power k Q s a) ≫
          power k Q s b ◁ E k Q t ◁ divIdem k Q s a) ∈ Grading.deg _ _ 0),
      SplitGrothendieck.classOfShiftedIdem
          (upHom R (power k Q s b ≫ E k Q t ≫ power k Q s a) lam mu hf)
          (divShift C s a + divShift C s b)
          (up hQ0 hQs hR lam mu hf hf (divIdem k Q s b ▷ (E k Q t ≫ power k Q s a) ≫
            power k Q s b ◁ E k Q t ◁ divIdem k Q s a)) he hdeg =
        seqClass hQ0 hR C exDeg hα hRh [(1, s, a), (1, t, 1), (1, s, b)] lam mu hw := by
  let _ := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
  intro he hdeg
  obtain ⟨mu₁, hw₁⟩ : ∃ mu₁, lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), s, b)] = mu₁ := ⟨_, rfl⟩
  obtain ⟨mu₂, hw₂⟩ : ∃ mu₂, mu₁ + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), t, 1)] = mu₂ := ⟨_, rfl⟩
  have hw₁₂ : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), t, 1), (1, s, b)] = mu₂ := by
    rw [← hw₂, ← hw₁]
    simp only [QuantumGroup.Udot.wtDiv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    abel
  have hw₃ : mu₂ + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), s, a)] = mu := by
    rw [← hw, ← hw₁₂]
    simp only [QuantumGroup.Udot.wtDiv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    abel
  have h₁ : wordAct (act α) (upWord (power k Q s b).1) lam = mu₁ := by
    rw [upWord_power, wordAct_plainWord, hw₁]
  have h₂ : wordAct (act α) (upWord (E k Q t).1) mu₁ = mu₂ :=
    (wordAct_plainWord α [((1 : ℤˣ), t, 1)] mu₁).trans hw₂
  have h₃ : wordAct (act α) (upWord (power k Q s a).1) mu₂ = mu := by
    rw [upWord_power, wordAct_plainWord, hw₃]
  have h₂₃ : wordAct (act α) (upWord (E k Q t ≫ power k Q s a).1) mu₁ = mu := by
    change wordAct (act α) (upWord ((power k Q s a).1 ++ (E k Q t).1)) mu₁ = mu
    rw [upWord_append, wordAct_append, h₂, h₃]
  have hb := up_comp_self (regEx := regEx) (domEx := domEx) (codEx := codEx) hQ0 hQs hR
    (divIdem_comp_divIdem k Q s b) lam mu₁ h₁
  have hbdeg := up_mem_deg hQ0 hQs hR C hQ h exDeg hRh lam mu₁ h₁ h₁
    (divIdem_mem_grading k Q C hQ s b)
  have ha := up_comp_self (regEx := regEx) (domEx := domEx) (codEx := codEx) hQ0 hQs hR
    (divIdem_comp_divIdem k Q s a) mu₂ mu h₃
  have hadeg := up_mem_deg hQ0 hQs hR C hQ h exDeg hRh mu₂ mu h₃ h₃
    (divIdem_mem_grading k Q C hQ s a)
  have ht := up_comp_self (regEx := regEx) (domEx := domEx) (codEx := codEx) hQ0 hQs hR
    (Category.id_comp (𝟙 (E k Q t))) mu₁ mu₂ h₂
  have htdeg := up_mem_deg hQ0 hQs hR C hQ h exDeg hRh mu₁ mu₂ h₂ h₂
    ((grading k Q C hQ).id_mem (E k Q t))
  have hta : E k Q t ◁ divIdem k Q s a =
      𝟙 (E k Q t) ▷ power k Q s a ≫ E k Q t ◁ divIdem k Q s a := by
    rw [id_whiskerRight, Category.id_comp]
  have hta₁ : E k Q t ◁ divIdem k Q s a ≫ E k Q t ◁ divIdem k Q s a =
      E k Q t ◁ divIdem k Q s a := by
    rw [← whiskerLeft_comp, divIdem_comp_divIdem]
  have hta₂ := up_comp_self (regEx := regEx) (domEx := domEx) (codEx := codEx) hQ0 hQs hR
    hta₁ mu₁ mu h₂₃
  have htadeg := up_mem_deg hQ0 hQs hR C hQ h exDeg hRh mu₁ mu h₂₃ h₂₃
    ((grading k Q C hQ).whiskerLeft_mem (E k Q t) (divIdem_mem_grading k Q C hQ s a))
  have e1 := classOfShiftedIdem_upHom_comp hQ0 hQs hR C exDeg hRh (divIdem k Q s b)
    (E k Q t ◁ divIdem k Q s a) (divShift C s b) (divShift C s a) lam mu₁ mu h₁ h₂₃ hf
    hb hbdeg hta₂ htadeg he hdeg
  have e2 := classOfShiftedIdem_upHom_comp hQ0 hQs hR C exDeg hRh (𝟙 (E k Q t))
    (divIdem k Q s a) 0 (divShift C s a) mu₁ mu₂ mu h₂ h₃ h₂₃ ht htdeg ha hadeg
    (hta ▸ hta₂) (hta ▸ htadeg)
  have e3 := SplitGrothendieck.classOfShiftedIdem_congr
    (upHom R (E k Q t ≫ power k Q s a) mu₁ mu h₂₃) (zero_add (divShift C s a)).symm
    (congrArg (up hQ0 hQs hR mu₁ mu h₂₃ h₂₃) hta) hta₂ htadeg (hta ▸ hta₂) (hta ▸ htadeg)
  have k1 := classOfShiftedIdem_upHom_power hQ0 hQs hR C exDeg hα hRh s b lam mu₁ h₁ hw₁
    hb hbdeg
  have k2 := classOfShiftedIdem_upHom_E hQ0 hQs hR C exDeg hα hRh t mu₁ mu₂ h₂ hw₂ ht htdeg
  have k3 := classOfShiftedIdem_upHom_power hQ0 hQs hR C exDeg hα hRh s a mu₂ mu h₃ hw₃
    ha hadeg
  have e4 : seqClass hQ0 hR C exDeg hα hRh [(1, s, a), (1, t, 1), (1, s, b)] lam mu hw =
      seqClass hQ0 hR C exDeg hα hRh [(1, t, 1), (1, s, b)] lam mu₂ hw₁₂ ≫
        seqClass hQ0 hR C exDeg hα hRh [(1, s, a)] mu₂ mu hw₃ :=
    seqClass_append hQ0 hR C exDeg hα hRh [(1, s, a)] [(1, t, 1), (1, s, b)] lam mu₂ mu hw₁₂
      hw₃ hw
  have e5 : seqClass hQ0 hR C exDeg hα hRh [(1, t, 1), (1, s, b)] lam mu₂ hw₁₂ =
      seqClass hQ0 hR C exDeg hα hRh [(1, s, b)] lam mu₁ hw₁ ≫
        seqClass hQ0 hR C exDeg hα hRh [(1, t, 1)] mu₁ mu₂ hw₂ :=
    seqClass_append hQ0 hR C exDeg hα hRh [(1, t, 1)] [(1, s, b)] lam mu₁ mu₂ hw₁ hw₂ hw₁₂
  rw [SplitGrothendieck.classOfShiftedIdem_congr _ (add_comm (divShift C s a) (divShift C s b))
    rfl he hdeg he hdeg, e1, e3, e2, k1, k2, k3, e4, e5, Category.assoc]

end Graded

end B

end KacMoody
