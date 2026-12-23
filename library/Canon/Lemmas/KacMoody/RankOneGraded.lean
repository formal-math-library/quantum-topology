/-
The graded trace of the two-dimensional representation of `sl₂` on Rouquier's 2-category.
-/
import Canon.Lemmas.KacMoody.RankOne
import Canon.KacMoody.Grading
import Canon.Bicategory.GradedDecategorification
import Canon.Lemmas.Bicategory.Decategorification

/-!
# The graded trace of the rank-one model of Rouquier's 2-category

The two-dimensional representation of `sl₂` gives the linear forms `KacMoody.RankOne.characterA`
on the 2-morphisms of Rouquier's 2-category `KacMoody.A` of `sl₂`. When the dot is sent to zero,
these forms see only the 2-morphisms of degree zero for the grading `KacMoody.A.grading`: a
supported layer of a diagram with a nonzero scalar is a unit at the weight `-1`, a counit at the
weight `1`, or one of the generators `φ_{1,0}`, `χ_{-1,0}`, and all of these have degree zero.

* `KacMoody.RankOne.characterA_eq_zero_of_mem_deg`: `characterA` with dots zero vanishes on the
  2-morphisms of nonzero degree.
* `KacMoody.RankOne.exists_shiftTrace_A`: for every integer `s` there is an additive map on the
  morphisms of the graded split Grothendieck category that sends the class `[f{t}, e]` to the
  value of `e` in the representation if `t = s`, and to zero otherwise.
* `KacMoody.RankOne.classOfShiftedIdem_E_injective`: the classes of the shifts of `E 1_{-1}` are
  pairwise different.
-/

namespace KacMoody.RankOne

open CategoryTheory Bicategory PresentedBicategory

variable {k : Type*} [CommRing k]

/-- In the rank-one model of Rouquier's 2-category of `sl₂` with dots zero, a layer of a diagram
whose scalar is not zero has degree zero: it is a unit at the weight `-1`, a counit at the
weight `1`, or one of the generators `φ_{1,0}` and `χ_{-1,0}`. -/
theorem deg_eq_zero_of_layerVal_ne_zero (C : QuantumGroup.CartanDatum Unit) {a : ℤ}
    {l : Layer (Letter Unit) (Gen Unit ℤ (InvGen coroot))}
    (hreg : Gen.reg (invReg coroot) l.2.1 = wordAct (act root) l.2.2 a)
    (hl : layerVal (act root) (Gen.dom (invDom coroot)) (Gen.cod (invCod coroot)) support
      (val (0 : k) valInv) a l ≠ 0) :
    Gen.deg C coroot (invDeg C coroot) l.2.1 = 0 := by
  obtain ⟨u, g, v⟩ := l
  simp only at hreg hl ⊢
  rw [layerVal] at hl
  split_ifs at hl with hs
  swap
  · exact absurd rfl hl
  obtain ⟨hs1, hs2⟩ := hs
  have h1 := hs1.of_context
  have h2 := hs2.of_context
  simp only at h1 h2
  rw [← hreg] at h1 h2
  have hc : ∀ z : ℤ, coroot () z = z := fun _ => rfl
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨⟨i, lam⟩, n⟩ |
    ⟨⟨i, lam⟩, n⟩
  · exact absurd rfl hl
  · exact absurd rfl hl
  · simp [Gen.reg, Gen.cod, Gen.dom, act, root, support] at h1 h2
    obtain rfl : lam = -1 := by omega
    simp [Gen.deg, hc]
  · simp [Gen.reg, Gen.cod, Gen.dom, act, root, support] at h1 h2
    obtain rfl : lam = 1 := by omega
    simp [Gen.deg, hc]
  · exact absurd rfl hl
  · simp [Gen.reg, Gen.cod, Gen.dom, invReg, invDom, invCod, act, root, support] at h1 h2
    obtain rfl : lam = 1 := by omega
    have hn : (n : ℕ) = 0 := by
      have := n.2
      simp only [hc] at this
      omega
    simp [Gen.deg, invDeg, hc, hn]
  · simp [Gen.reg, Gen.cod, Gen.dom, invReg, invDom, invCod, act, root, support] at h1 h2
    obtain rfl : lam = -1 := by omega
    have hn : (n : ℕ) = 0 := by
      have := n.2
      simp only [hc] at this
      omega
    simp [Gen.deg, invDeg, hc, hn]

/-- In the rank-one model of Rouquier's 2-category of `sl₂` with dots zero, a diagram whose
value is not zero has degree zero. -/
theorem layersDeg_eq_zero_of_charHom_ne_zero (C : QuantumGroup.CartanDatum Unit) {a : ℤ}
    {x y : List (Letter Unit)} {d : List (Layer (Letter Unit) (Gen Unit ℤ (InvGen coroot)))}
    (hd : IsDiag (act root) (Gen.reg (invReg coroot)) (Gen.dom (invDom coroot))
      (Gen.cod (invCod coroot)) a x y d)
    (h : charHom (act root) (Gen.dom (invDom coroot)) (Gen.cod (invCod coroot)) support
      (val (0 : k) valInv) a (d.map (FreeAlgebra.ι k)).prod ≠ 0) :
    layersDeg (Gen.deg C coroot (invDeg C coroot)) d = 0 := by
  induction d generalizing x with
  | nil => rfl
  | cons l d ih =>
    obtain ⟨h1, -, -, h4⟩ := isDiag_cons_iff.1 hd
    rw [List.map_cons, List.prod_cons, map_mul, charHom_ι] at h
    rw [layersDeg_cons, deg_eq_zero_of_layerVal_ne_zero C h1 (left_ne_zero_of_mul h),
      ih h4 (right_ne_zero_of_mul h), add_zero]

/-- The rank-one model of Rouquier's 2-category of `sl₂` with dots zero vanishes on the
homogeneous spans of diagrams of nonzero degree. -/
theorem charHom_eq_zero_of_mem_homogeneousPart (C : QuantumGroup.CartanDatum Unit) {a : ℤ}
    {x y : List (Letter Unit)} {m : PreCell k (Letter Unit) (Gen Unit ℤ (InvGen coroot))}
    (hm : m ∈ cells k (act root) (Gen.reg (invReg coroot)) (Gen.dom (invDom coroot))
      (Gen.cod (invCod coroot)) a x y) {n : ℤ} (hn : n ≠ 0)
    (hmn : m ∈ PreCell.homogeneousPart k (Gen.deg C coroot (invDeg C coroot)) n) :
    charHom (act root) (Gen.dom (invDom coroot)) (Gen.cod (invCod coroot)) support
      (val (0 : k) valInv) a m = 0 := by
  have key : ∀ m ∈ cells k (act root) (Gen.reg (invReg coroot)) (Gen.dom (invDom coroot))
      (Gen.cod (invCod coroot)) a x y,
      charHom (act root) (Gen.dom (invDom coroot)) (Gen.cod (invCod coroot)) support
        (val (0 : k) valInv) a (proj k (Gen.deg C coroot (invDeg C coroot)) n m) = 0 := by
    intro m hm
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨d, hd, rfl⟩ := hm
      rw [proj_of_mem (prod_mem_homogeneousPart d)]
      split_ifs with h
      · by_contra h0
        exact hn (h.trans (layersDeg_eq_zero_of_charHom_ne_zero C hd h0))
      · exact map_zero _
    | zero => rw [map_zero, map_zero]
    | add m m' _ _ ih ih' => rw [map_add, map_add, ih, ih', add_zero]
    | smul c m _ ih => rw [map_smul, map_smul, ih, smul_zero]
  have h := key m hm
  rwa [proj_of_mem hmn, if_pos rfl] at h

/-- The forms `characterA` of the two-dimensional representation of `sl₂` with dots zero vanish
on the 2-morphisms of Rouquier's 2-category that are homogeneous of nonzero degree. -/
theorem characterA_eq_zero_of_mem_deg (C : QuantumGroup.CartanDatum Unit)
    (hα : ∀ i j, coroot i (root j) = C.cartan i j)
    (hQ : ∀ i j : Unit, i ≠ j → MvPolynomial.IsWeightedHomogeneous
      ![C.pairing i i, C.pairing j j] (0 : MvPolynomial (Fin 2) k) (-(2 * C.pairing i j))) :
    letI := A.grading k root coroot (fun _ _ => 0) C hα (fun _ => rfl) hQ
    ∀ {a b : A k root coroot (fun _ _ => 0)} {f g : a ⟶ b} {n : ℤ} (_ : n ≠ 0) {η : f ⟶ g}
      (_ : η ∈ Grading.deg f g n), characterA (fun _ _ => 0) (0 : k) f g η = 0 := by
  intro a b f g n hn η hη
  obtain ⟨m, hm, hmn, rfl⟩ := (mem_grading_deg_iff _ _).1 hη
  by_cases hs : Supported (act root) support a.as f.1 ∧ Supported (act root) support a.as g.1
  · exact (character_cell (charHom_A _ 0) hs.1 hs.2 hm).trans
      (charHom_eq_zero_of_mem_homogeneousPart C hm hn hmn)
  · exact character_eq_zero (charHom_A _ 0) hs _

/-- The graded trace of the two-dimensional representation of `sl₂` on Rouquier's 2-category of
`sl₂` over a field (one index, weights `ℤ`, simple root `2`, simple coroot the identity, `Q = 0`,
any symmetrizer): for every integer `s` there is an additive map from the morphisms from `a` to
`b` of the split Grothendieck category of the shifted 1-morphisms to `k` that sends the class
`[f{t}, e]` to the value of the idempotent `e` in the representation with dots zero when `t = s`,
and to zero when `t ≠ s`. -/
theorem exists_shiftTrace_A (k : Type*) [Field k] (C : QuantumGroup.CartanDatum Unit)
    (hα : ∀ i j, coroot i (root j) = C.cartan i j)
    (hQ : ∀ i j : Unit, i ≠ j → MvPolynomial.IsWeightedHomogeneous
      ![C.pairing i i, C.pairing j j] (0 : MvPolynomial (Fin 2) k) (-(2 * C.pairing i j)))
    (a b s : ℤ) :
    letI := A.grading k root coroot (fun _ _ => 0) C hα (fun _ => rfl) hQ
    ∃ χ : ((SplitGrothendieck.mk (Shifted.mk (A.obj k root coroot (fun _ _ => 0) a)) :
          SplitGrothendieck (Shifted (A k root coroot (fun _ _ => 0)))) ⟶
        SplitGrothendieck.mk (Shifted.mk (A.obj k root coroot (fun _ _ => 0) b))) →+ k,
      ∀ (f : A.obj k root coroot (fun _ _ => 0) a ⟶ A.obj k root coroot (fun _ _ => 0) b)
        (t : ℤ) (e : f ⟶ f) (he : e ≫ e = e) (hdeg : e ∈ Grading.deg f f 0),
        χ (SplitGrothendieck.classOfShiftedIdem f t e he hdeg) =
          if t = s then characterA (fun _ _ => 0) (0 : k) f f e else 0 := by
  let _ := A.grading k root coroot (fun _ _ => 0) C hα (fun _ => rfl) hQ
  obtain ⟨χ, hχ⟩ := SplitGrothendieck.exists_trace
    (B := Shifted (A k root coroot fun _ _ => 0))
    (a := Shifted.mk (A.obj k root coroot (fun _ _ => 0) a))
    (b := Shifted.mk (A.obj k root coroot (fun _ _ => 0) b))
    (fun F : Shifted.Hom (Shifted.mk (A.obj k root coroot (fun _ _ => 0) a))
        (Shifted.mk (A.obj k root coroot (fun _ _ => 0) b)) =>
      if F.shift = s then
        ((characterA (fun _ _ => 0) (0 : k) F.hom F.hom).toAddMonoidHom).comp
          (AddSubgroup.subtype _)
      else 0)
    (fun {X Y} η θ => by
      by_cases hXY : X.shift = Y.shift
      · by_cases hX : X.shift = s
        · have hY : Y.shift = s := hXY ▸ hX
          simp only [if_pos hX, if_pos hY]
          show characterA _ _ _ _ (η.1 ≫ θ.1) = characterA _ _ _ _ (θ.1 ≫ η.1)
          rw [characterA_comp, characterA_comp, mul_comm]
        · have hY : ¬ Y.shift = s := hXY ▸ hX
          simp only [if_neg hX, if_neg hY]
          rfl
      · have h0 : characterA (fun _ _ => 0) (0 : k) _ _ η.1 = 0 :=
          characterA_eq_zero_of_mem_deg C hα hQ (sub_ne_zero.2 hXY) η.2
        have e1 : characterA (fun _ _ => 0) (0 : k) _ _ (η.1 ≫ θ.1) = 0 := by
          rw [characterA_comp, h0, zero_mul]
        have e2 : characterA (fun _ _ => 0) (0 : k) _ _ (θ.1 ≫ η.1) = 0 := by
          rw [characterA_comp, h0, mul_zero]
        by_cases hX : X.shift = s
        · by_cases hY : Y.shift = s
          · exact absurd (hX.trans hY.symm) hXY
          · simp only [if_pos hX, if_neg hY]
            exact e1
        · by_cases hY : Y.shift = s
          · simp only [if_neg hX, if_pos hY]
            exact e2.symm
          · simp only [if_neg hX, if_neg hY]
            rfl)
  refine ⟨χ, fun f t e he hdeg => (hχ _ _ _).trans ?_⟩
  by_cases ht : t = s
  · simp only [if_pos ht]
    rfl
  · simp only [if_neg ht]
    rfl

/-- In Rouquier's 2-category of `sl₂` over a field the shifts of `E 1_{-1}` have pairwise
different classes in the graded split Grothendieck category: `[E 1_{-1}{t}] = [E 1_{-1}{t'}]`
only if `t = t'`. -/
theorem classOfShiftedIdem_E_injective (k : Type*) [Field k] (C : QuantumGroup.CartanDatum Unit)
    (hα : ∀ i j, coroot i (root j) = C.cartan i j)
    (hQ : ∀ i j : Unit, i ≠ j → MvPolynomial.IsWeightedHomogeneous
      ![C.pairing i i, C.pairing j j] (0 : MvPolynomial (Fin 2) k) (-(2 * C.pairing i j)))
    (t t' : ℤ) :
    letI := A.grading k root coroot (fun _ _ => 0) C hα (fun _ => rfl) hQ
    SplitGrothendieck.classOfShiftedIdem
        (A.E k root coroot (fun _ _ => 0) () (-1) (-1 + root ()) rfl) t (𝟙 _)
        (Category.id_comp _) (Grading.id_mem _) =
      SplitGrothendieck.classOfShiftedIdem
        (A.E k root coroot (fun _ _ => 0) () (-1) (-1 + root ()) rfl) t' (𝟙 _)
        (Category.id_comp _) (Grading.id_mem _) → t = t' := by
  intro h
  obtain ⟨χ, hχ⟩ := exists_shiftTrace_A k C hα hQ (-1) (-1 + root ()) t
  have h1 := congrArg χ h
  rw [hχ, hχ, if_pos rfl, characterA_id_E] at h1
  by_contra hne
  rw [if_neg (Ne.symm hne)] at h1
  exact one_ne_zero h1

end KacMoody.RankOne
