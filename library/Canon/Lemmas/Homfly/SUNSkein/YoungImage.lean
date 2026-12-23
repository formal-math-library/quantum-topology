/-
The images of the Young idempotents of the skein category with coupons in the Verlinde category.
-/
import Canon.Lemmas.Homfly.SUNSkein.TangleInclusion
import Canon.Lemmas.Homfly.SUNSkein.YoungLink
import Canon.Lemmas.VerlindeSL.ModularVer
import Canon.Lemmas.VerlindeSL.SkeinFunctor
import Canon.Lemmas.VerlindeSL.YoungObjectRev

/-!
# The images of the Young idempotents in the Verlinde category

Let `s ^ 2` have order `l > N` and let `G` be a braided linear functor from the skein category
with coupons to `Ver s N` that sends the upward point to the vector object.  For a diagram `μ`
with fewer than `N` rows and at most `l - N` columns the Young morphism is idempotent, and `G`
sends it to an idempotent that splits through the simple object of `μ`.

## Main results

* `Homfly.CouponSkeinCategory.crossing_point`: the crossing relation at the upward point.
* `Homfly.CouponSkeinCategory.youngMorphism_comp_self`: idempotence in the skein category.
* `Homfly.map_youngMorphism`: linear braided functors respect the Young morphisms.
* `Homfly.CouponSkeinCategory.exists_retract_map_youngMorphism`: the splitting.
-/

open CategoryTheory MonoidalCategory BraidRep YoungDiagram HeckeAlgebraB
  HeckeAlgebraB.ContentRep QuantumGroup KazhdanWenzl

noncomputable section

universe w v v' u u'

namespace YoungDiagram

/-- The hook lengths of a diagram with fewer than `n` rows and at most `l - n` columns are
positive and below `l`. -/
theorem hookLength_lt_of_reduced (μ : YoungDiagram) {n l : ℕ} (h₁ : μ.colLen 0 < n)
    (h₂ : μ.rowLen 0 ≤ l - n) {c : ℕ × ℕ} (hc : c ∈ μ.cells) :
    0 < μ.hookLength c ∧ μ.hookLength c < l := by
  obtain ⟨i, j⟩ := c
  have hi := mem_iff_lt_colLen.1 ((mem_cells (i, j)).1 hc)
  have hj := mem_iff_lt_rowLen.1 ((mem_cells (i, j)).1 hc)
  have h₃ := μ.rowLen_anti 0 i (Nat.zero_le i)
  have h₄ := μ.colLen_anti 0 j (Nat.zero_le j)
  simp only [hookLength]
  omega

end YoungDiagram

namespace Homfly

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] {D : Type u'} [Category.{v'} D] [Preadditive D]
  [Linear k D] [MonoidalCategory D] [BraidedCategory D]

/-- A linear braided functor carries a Young morphism to the Young morphism. -/
theorem map_youngMorphism (G : C ⥤ D) [G.Additive] [G.Linear k] [G.Braided] {W : C} {X : D}
    (e : G.obj W ≅ X) (x s : kˣ) (μ : YoungDiagram) :
    G.map (youngMorphism x s W μ) ≫ (powImageIso G e μ.cells.card).hom =
      (powImageIso G e μ.cells.card).hom ≫ youngMorphism x s X μ := by
  rw [youngMorphism_eq_braidSum, youngMorphism_eq_braidSum]
  exact ((congrArg (· ≫ _) (G.map_smul _ _)).trans ((Linear.smul_comp _ _ _ _ _ _).trans
    ((congrArg (_ • ·) (map_braidSumEnd G e _ _)).trans (Linear.comp_smul _ _ _ _ _ _).symm)))

/-- The Young morphism of a diagram without cells is the identity. -/
theorem youngMorphism_of_card_eq_zero [MonoidalPreadditive C] [MonoidalLinear k C] (x s : kˣ)
    {Y : C}
    (hY : (↑x⁻¹ : k) • (β_ Y Y).hom - (x : k) • (β_ Y Y).inv =
      ((s : k) - ((s⁻¹ : kˣ) : k)) • 𝟙 (Y ⊗ Y))
    {μ : YoungDiagram} (h : μ.cells.card = 0) :
    youngMorphism x s Y μ = 𝟙 (tensorPow Y μ.cells.card) := by
  have hμ : μ.cells = ∅ := Finset.card_eq_zero.1 h
  have key : ∀ {n : ℕ} (hn : μ.cells.card = n), n = 0 →
      braidSumEnd k Y n (aistonMortonAt x s μ hn) = 1 := by
    rintro _ hn rfl
    rw [← skeinEnd_braidSkeinClass x _ Y hY 0, aistonMortonAt,
      braidSkeinClass_aistonMortonAt_zero x s μ hn, map_one]
  rw [youngMorphism_eq_inv_smul, ← aistonMortonAt_self, key rfl h, hookProduct]
  simp only [hμ, Finset.prod_empty, Finset.sum_empty, zpow_zero, Units.val_one, one_mul, inv_one,
    one_smul]
  rfl

/-- The Young morphism under an action of the Hecke algebra that is the braiding on the
generators, for any name `t` of `s ^ 2`. -/
theorem exists_youngElt_youngMorphism_conj [MonoidalPreadditive C] [MonoidalLinear k C]
    (x s : kˣ) {Y : C}
    (hY : (↑x⁻¹ : k) • (β_ Y Y).hom - (x : k) • (β_ Y Y).inv =
      ((s : k) - ((s⁻¹ : kˣ) : k)) • 𝟙 (Y ⊗ Y))
    (t : kˣ) (ht : t = s * s) (μ : YoungDiagram) {m : ℕ} (h : μ.cells.card = m + 1) {V : C}
    (E : V ≅ tensorPow Y (m + 1))
    (Φ : HeckeAlgebraB k ((t : k) - 1) (t : k) (m + 1) →ₐ[k] End V)
    (hΦ : ∀ i : Fin m, E.inv ≫ Φ (genT t i) ≫ E.hom =
      ((x⁻¹ * s : kˣ) : k) • (gen Y m i).hom) :
    ∃ (P Q : Std (m + 1)) (β : Equiv.Perm (Fin (m + 1)))
      (W : HeckeAlgebraB k ((t : k) - 1) (t : k) (m + 1)) (c : k),
      P.shape = μ ∧ P.shape = Q.shape ∧
      (∀ i j : Fin (m + 1), i < j →
        (P.box i).1 < (P.box j).1 ∨ ((P.box i).1 = (P.box j).1 ∧ (P.box i).2 < (P.box j).2)) ∧
      (∀ i j : Fin (m + 1), i < j →
        (Q.box i).2 < (Q.box j).2 ∨ ((Q.box i).2 = (Q.box j).2 ∧ (Q.box i).1 < (Q.box j).1)) ∧
      (∀ a, P.box (β a) = Q.box a) ∧ permT t β * W = 1 ∧
      (∀ c', youngElt t P Q β W * youngElt t P Q β W = c' • youngElt t P Q β W → c' = c) ∧
      E.hom ≫ (eqToHom (congrArg (tensorPow Y) h).symm ≫ youngMorphism x s Y μ ≫
          eqToHom (congrArg (tensorPow Y) h)) ≫ E.inv =
        c⁻¹ • Φ (rev _ _ (youngElt t P Q β W)) := by
  subst ht
  obtain ⟨P, Q, β, W, c, hP, hPQ, hPr, hQr, hβ, hW, -, hee, he⟩ :=
    exists_youngElt_youngMorphism x s _ Y hY rfl μ h
  refine ⟨P, Q, β, W, c, hP, hPQ, hPr, hQr, hβ, hW, fun c' hc' => ?_, ?_⟩
  · have h1 := congrArg (Induced.trGen (0 : k) m) (hc'.symm.trans hee)
    rwa [map_smul, map_smul, trGen_zero_youngElt hPr hQr hβ hW, smul_eq_mul, smul_eq_mul,
      mul_one, mul_one] at h1
  · have hΦ' : heckeSquareEnd x s _ Y hY rfl (m + 1) =
        (endConjAlgEquiv k E).toAlgHom.comp Φ := by
      refine HeckeAlgebraB.algHom_ext _ _ fun i => ?_
      rw [heckeSquareEnd_T, rep_σ Y m i, AlgHom.comp_apply]
      exact (hΦ i).symm.trans (endConjAlgEquiv_apply k _ _).symm
    rw [he, hΦ', AlgHom.comp_apply]
    refine (congrArg (fun g => E.hom ≫ (c⁻¹ • g) ≫ E.inv) (endConjAlgEquiv_apply k E _)).trans ?_
    erw [Linear.smul_comp, Linear.comp_smul]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
    exact congrArg (c⁻¹ • ·) (Category.comp_id _)

namespace CouponSkeinCategory

variable (x s : kˣ) {N : ℕ}

/-- The crossing relation for the braiding of the upward point with itself. -/
theorem crossing_point :
    (↑x⁻¹ : k) • (β_ (obj (k := k) (N := N) x s [false]) (obj x s [false])).hom -
        (x : k) • (β_ (obj (k := k) (N := N) x s [false]) (obj x s [false])).inv =
      ((s : k) - ((s⁻¹ : kˣ) : k)) •
        𝟙 (obj (k := k) (N := N) x s [false] ⊗ obj x s [false]) :=
  map_crossing x s

/-- **The Young morphisms of the small diagrams are idempotents** of the skein category with
coupons. -/
theorem youngMorphism_comp_self {l : ℕ} (hl : orderOf (s ^ 2) = l) {μ : YoungDiagram}
    (h₁ : μ.colLen 0 < N) (h₂ : μ.rowLen 0 ≤ l - N) :
    youngMorphism x s (obj (k := k) (N := N) x s [false]) μ ≫
        youngMorphism x s (obj (k := k) (N := N) x s [false]) μ =
      youngMorphism x s (obj (k := k) (N := N) x s [false]) μ :=
  Homfly.youngMorphism_comp_self x s _ _ (crossing_point x s) rfl μ
    (hookProduct_ne_zero s μ fun c hc h => by
      obtain ⟨h0, h1⟩ := μ.hookLength_lt_of_reduced h₁ h₂ hc
      have := orderOf_le_of_pow_eq_one h0 (x := s ^ 2) (Units.ext (by push_cast; exact h))
      omega)

end CouponSkeinCategory

end Homfly

namespace VerlindeSL

open Homfly

variable {q x : ℂˣ} {n l : ℕ} (hc : (x : ℂ) ^ n * (q : ℂ) = 1)

/-- In the Verlinde category the Young morphism of a small diagram splits through its simple
object. -/
theorem Ver.exists_retract_youngMorphism (hn : 2 ≤ n) (hl : orderOf (q ^ 2) = l) (hnl : n < l)
    (P : PieriSystem ℂ (Ver.vectorObj q n) (Alc n l) (Alc.edge n l))
    (hidem : ∀ m μ (s : PieriPath (Alc.edge n l) m μ),
      P.proj m μ s ≫ P.incl m μ s = Ver.wordEnd q n m (alcoveIdem q n l m μ s))
    (μ : Reduced n l) :
    let _ := Ver.braided hc
    ∃ (i : Ver.reducedObj P μ ⟶ tensorPow (Ver.vectorObj q n) μ.1.cells.card)
      (r : tensorPow (Ver.vectorObj q n) μ.1.cells.card ⟶ Ver.reducedObj P μ),
      i ≫ r = 𝟙 _ ∧ r ≫ i = youngMorphism x q (Ver.vectorObj q n) μ.1 := by
  intro _
  let X := Ver.vectorObj q n
  have h1 : 1 + (q : ℂ) ^ 2 ≠ 0 := one_add_sq_ne_zero hn (by omega)
  have hY := sub_eq_zero.1 (Ver.crossing_vectorObj hc)
  obtain ⟨μ, h₁, h₂⟩ := μ
  suffices key : ∀ (j : ℕ) (hj : μ.cells.card = j) (κ : Alc n l j), κ.1.1 = μ →
      ∃ (i : P.T j κ ⟶ tensorPow X j) (r : tensorPow X j ⟶ P.T j κ), i ≫ r = 𝟙 _ ∧
        r ≫ i = eqToHom (congrArg (tensorPow X) hj).symm ≫ youngMorphism x q X μ ≫
          eqToHom (congrArg (tensorPow X) hj) by
    obtain ⟨i, r, hir, hri⟩ := key _ rfl (Alc.ofReduced μ h₁ h₂) rfl
    exact ⟨i, r, hir, hri.trans (by simp [X])⟩
  intro j hj κ hκ
  cases j with
  | zero =>
    let f : P.T 0 κ ≅ tensorPow X 0 := eqToIso (congrArg (P.T 0) (P.root_unique κ)) ≪≫ P.unitIso
    refine ⟨f.hom, f.inv, f.hom_inv_id, f.inv_hom_id.trans ?_⟩
    rw [youngMorphism_of_card_eq_zero x q hY hj, Category.id_comp, eqToHom_trans, eqToHom_refl]
  | succ m =>
    let Φ : HeckeAlgebraB ℂ (((q ^ 2 : ℂˣ) : ℂ) - 1) ((q ^ 2 : ℂˣ) : ℂ) (m + 1) →ₐ[ℂ]
        End (lpow X (m + 1)) :=
      (Ver.wordEnd q n (m + 1)).comp (OqSL.heckeEnd q n (m + 1))
    have hΦ : ∀ i : Fin m, (rightPowIso X (m + 1)).inv ≫ Φ (genT (q ^ 2) i) ≫
        (rightPowIso X (m + 1)).hom = ((x⁻¹ * q : ℂˣ) : ℂ) • (gen X m i).hom := by
      intro i
      have h := congrArg (fun g => ((x⁻¹ * q : ℂˣ) : ℂ) • g)
        (ePlace_braiding_comp_rightPowIso X m i)
      rw [Ver.ePlace_braiding hc h1 (show (i : ℕ) + 2 ≤ m + 1 by omega)] at h
      erw [Linear.smul_comp, smul_smul] at h
      rw [show ((x⁻¹ * q : ℂˣ) : ℂ) * ((x : ℂ) * (↑q⁻¹ : ℂ)) = 1 by
        rw [← Units.val_mul, ← Units.val_mul, show x⁻¹ * q * (x * q⁻¹) = 1 by
          rw [mul_comm x⁻¹ q, mul_assoc, inv_mul_cancel_left, mul_inv_cancel],
          Units.val_one], one_smul] at h
      refine (congrArg ((rightPowIso X (m + 1)).inv ≫ ·) h).trans ?_
      rw [Linear.comp_smul, Iso.inv_hom_id_assoc]
    obtain ⟨R, Q, β, W, c, hR, hRQ, hRr, hQr, hβ, hW, huniq, he⟩ :=
      exists_youngElt_youngMorphism_conj x q hY (q ^ 2) (pow_two q) μ hj (rightPowIso X (m + 1)) Φ
        hΦ
    obtain ⟨c', -, hee, i, r, hir, hri⟩ := Ver.exists_retract_rev_youngElt q n hl hnl P hidem κ
      (by rw [hκ]; exact h₁) (by rw [hκ]; exact h₂) (hR.trans hκ.symm) hRr hQr hRQ hβ hW rfl
    obtain rfl := huniq c' hee
    refine ⟨i ≫ (rightPowIso X (m + 1)).hom, (rightPowIso X (m + 1)).inv ≫ r, ?_, ?_⟩
    · rw [Category.assoc, Iso.hom_inv_id_assoc, hir]
    · rw [Category.assoc, ← Category.assoc r, hri]
      refine (congrArg (fun g => (rightPowIso X (m + 1)).inv ≫ g ≫
        (rightPowIso X (m + 1)).hom) he.symm).trans ?_
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [Iso.inv_hom_id, Category.comp_id]

end VerlindeSL

namespace Homfly.CouponSkeinCategory

open VerlindeSL

variable {x s : ℂˣ} {N l : ℕ}

/-- **The images of the Young idempotents in the Verlinde category.** -/
theorem exists_retract_map_youngMorphism (hc : (x : ℂ) ^ N * (s : ℂ) = 1) (hN : 2 ≤ N)
    (hl : orderOf (s ^ 2) = l) (hNl : N < l)
    (P : PieriSystem ℂ (Ver.vectorObj s N) (Alc N l) (Alc.edge N l))
    (hidem : ∀ m μ (p : PieriPath (Alc.edge N l) m μ),
      P.proj m μ p ≫ P.incl m μ p = Ver.wordEnd s N m (alcoveIdem s N l m μ p)) :
    let _ := Ver.braided hc
    ∀ (G : CouponSkeinCategory ℂ N x s ⥤ (Ver s N).1) [G.Braided] [G.Additive] [G.Linear ℂ]
      (_ : G.obj (obj x s [false]) ≅ Ver.vectorObj s N) (μ : Reduced N l),
      youngMorphism x s (obj (k := ℂ) (N := N) x s [false]) μ.1 ≫
          youngMorphism x s (obj (k := ℂ) (N := N) x s [false]) μ.1 =
        youngMorphism x s (obj (k := ℂ) (N := N) x s [false]) μ.1 ∧
      ∃ (i : Ver.reducedObj P μ ⟶ G.obj (tensorPow (obj x s [false]) μ.1.cells.card))
        (r : G.obj (tensorPow (obj x s [false]) μ.1.cells.card) ⟶ Ver.reducedObj P μ),
        i ≫ r = 𝟙 _ ∧ r ≫ i = G.map (youngMorphism x s (obj x s [false]) μ.1) := by
  intro _ G _ _ _ e μ
  refine ⟨youngMorphism_comp_self x s hl μ.2.1 μ.2.2, ?_⟩
  obtain ⟨i, r, hir, hri⟩ := Ver.exists_retract_youngMorphism hc hN hl hNl P hidem μ
  let F := powImageIso G e μ.1.cells.card
  refine ⟨i ≫ F.inv, F.hom ≫ r, ?_, ?_⟩
  · rw [Category.assoc, Iso.inv_hom_id_assoc, hir]
  · rw [Category.assoc, ← Category.assoc r, hri, ← Category.assoc,
      ← map_youngMorphism G e x s μ.1, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Homfly.CouponSkeinCategory

end
