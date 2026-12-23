/-
The Rickard complex with its upward block on the left.
-/
import Canon.FoamCategories.RickardComplex
import Canon.Lemmas.FoamCategories.Invariance.NatComplexMaps
import Canon.Lemmas.FoamCategories.Invariance.SlideContraction
import Canon.Lemmas.FoamCategories.Invariance.SwapCells

/-!
# The Rickard complex with the upward block on the left

For exponents with `⟨h_i, λ⟩ = b - a` the products `E_i^(a+q) F_i^(b+q) 1_λ`, each moved by `q`
units of the grading, form a complex with the cups as differentials (`FoamCat.eString`).  When
`a` or `b` is zero it is isomorphic to the Rickard complex: it is the Rickard complex itself for
`⟨h_i, λ⟩ < 0`, and otherwise the full sideways crossings, with signs, give the isomorphism
(`FoamCat.nonempty_rickardComplex_iso_eString`).

## Main definitions

* `FoamCat.eString`.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)]
  {C : QuantumGroup.CartanDatum I} (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  (i : I) {lam mu : X} {a b : ℕ}

/-- The exponents of the terms lead to the target. -/
theorem add_wtDiv_eString (hmu : lam + ((a : ℤ) - b) • α i = mu) (q : ℕ) :
    lam + QuantumGroup.Udot.wtDiv α (twoBlock 1 i (a + q) (b + q)) = mu :=
  (add_wtDiv_twoBlock_add a b q).trans hmu

omit [Fact (IsBubbleCompatible α h Q c)] in
/-- The coroot of a string whose exponents differ by the coroot. -/
theorem coroot_eString (hab : h i lam = (b : ℤ) - a) (q : ℕ) :
    ((1 : ℤˣ) : ℤ) * h i lam = ((b + q : ℕ) : ℤ) - (a + q : ℕ) := by
  rw [Units.val_one, one_mul, hab]
  push_cast
  ring

/-- The empty sum of 1-morphisms between two weights. -/
def stringZero (lam mu : X) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    Idempotents.Karoubi (Mat_ ((Shifted.mk (U.obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶
      Shifted.mk (U.obj k α h Q c mu))) :=
  letI := U.grading k α h Q c C hα hQ0 hQ
  (Idempotents.toKaroubi _).obj { ι := PEmpty.{1}, X := fun x => x.elim }

/-- The empty sum is a zero object. -/
theorem isZero_stringZero (lam mu : X) :
    IsZero (stringZero (c := c) hα hQ0 hQ lam mu) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  refine (IsZero.iff_id_eq_zero _).2 (Idempotents.Karoubi.hom_ext _ _ ?_)
  funext x
  exact x.elim

variable (hab : h i lam = (b : ℤ) - a) (hmu : lam + ((a : ℤ) - b) • α i = mu)

/-- A term `E_i^(a+q) F_i^(b+q) 1_λ` moved by `q` units of the grading. -/
abbrev eStringObj (q : ℕ) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    Idempotents.Karoubi (Mat_ ((Shifted.mk (U.obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶
      Shifted.mk (U.obj k α h Q c mu))) :=
  U.divPowObj k α h Q c C hα hQ0 hQ (twoBlock 1 i (a + q) (b + q)) lam mu
    (add_wtDiv_eString i hmu q) (-((C.d i : ℤ) * q))

include hab in
/-- The scaled cup between two terms is a morphism. -/
theorem exists_eStringHom (q : ℕ) :
    ∃ φ : eStringObj (c := c) hα hQ0 hQ i hmu q ⟶ eStringObj hα hQ0 hQ i hmu (q + 1),
      divOp φ = opOf (uIdem k α h Q c _ lam mu (add_wtDiv_eString i hmu q) ≫
        ((((c lam i)⁻¹ : kˣ) : k) •
          cell (divHom (twoBlock 1 i (a + q) (b + q)) lam mu (add_wtDiv_eString i hmu q))
            (divHom (twoBlock 1 i (a + (q + 1)) (b + (q + 1))) lam mu
              (add_wtDiv_eString i hmu (q + 1)))
            (cupDiagram k α lam 1 i (a + q) (b + q))
            (cupDiagram_mem_cells_twoBlock (k := k) (α := α) lam (j := i) 1 (a + q) (b + q))) ≫
          uIdem k α h Q c _ lam mu (add_wtDiv_eString i hmu (q + 1))) :=
  exists_cutDivMap (c := c) hα hQ0 hQ _ _ _
    (cupDiagram_mem_homogeneousPart C hα lam 1 i (a + q) (b + q) (coroot_eString i hab q)) (by
      rw [divShift_twoBlock, divShift_twoBlock, ← Nat.add_assoc, ← Nat.add_assoc,
        Nat.choose_succ_succ' (a + q), Nat.choose_succ_succ' (b + q), Nat.choose_one_right,
        Nat.choose_one_right]
      push_cast
      ring) _

/-- The scaled cup between two terms. -/
def eStringHom (q : ℕ) :
    eStringObj (c := c) hα hQ0 hQ i hmu q ⟶ eStringObj hα hQ0 hQ i hmu (q + 1) :=
  (exists_eStringHom hα hQ0 hQ i hab hmu q).choose

/-- The operator of a differential. -/
theorem op_eStringHom (q : ℕ) :
    divOp (eStringHom (c := c) hα hQ0 hQ i hab hmu q) =
      opOf (uIdem k α h Q c _ lam mu (add_wtDiv_eString i hmu q) ≫
        ((((c lam i)⁻¹ : kˣ) : k) •
          cell (divHom (twoBlock 1 i (a + q) (b + q)) lam mu (add_wtDiv_eString i hmu q))
            (divHom (twoBlock 1 i (a + (q + 1)) (b + (q + 1))) lam mu
              (add_wtDiv_eString i hmu (q + 1)))
            (cupDiagram k α lam 1 i (a + q) (b + q))
            (cupDiagram_mem_cells_twoBlock (k := k) (α := α) lam (j := i) 1 (a + q) (b + q))) ≫
          uIdem k α h Q c _ lam mu (add_wtDiv_eString i hmu (q + 1))) :=
  (exists_eStringHom hα hQ0 hQ i hab hmu q).choose_spec

/-- Two differentials compose to zero. -/
theorem eStringHom_comp (q : ℕ) :
    eStringHom (c := c) hα hQ0 hQ i hab hmu q ≫ eStringHom hα hQ0 hQ i hab hmu (q + 1) = 0 := by
  refine divOp_injective ((divOp_comp _ _).trans (Eq.trans ?_ divOp_zero.symm))
  rw [op_eStringHom, op_eStringHom, ← opOf_comp]
  refine (congrArg opOf ?_).trans opOf_zero
  exact sandwich_comp_sandwich (uIdem_comp_self hQ0 _ _ _ _)
    (smul_comp_eq_zero _ _
      (cupCell_divIdem_cupCell (h := h) (c := c) (ε := (1 : ℤˣ)) (lam := lam) (a := a + q)
        (b := b + q)
        (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) (hQ0 i)
        (add_wtDiv_eString i hmu q) (add_wtDiv_eString i hmu (q + 1))
        (add_wtDiv_eString i hmu (q + 1 + 1))))

/-- The complex of the terms `E_i^(a+q) F_i^(b+q) 1_λ`. -/
def eString :
    letI := U.grading k α h Q c C hα hQ0 hQ
    CochainComplex (Idempotents.Karoubi (Mat_ ((Shifted.mk (U.obj k α h Q c lam) :
      Shifted (U k α h Q c)) ⟶ Shifted.mk (U.obj k α h Q c mu)))) ℤ :=
  letI := U.grading k α h Q c C hα hQ0 hQ
  natComplex (stringZero (c := c) hα hQ0 hQ lam mu) (eStringHom hα hQ0 hQ i hab hmu)
    (eStringHom_comp hα hQ0 hQ i hab hmu)

section Reflect

variable {i}

/-- A cup between blocks does not depend on how its exponents are written. -/
theorem cupHom_congr {ε ε' : ℤˣ} {A B A' B' : ℕ} {lam : X}
    (hab : (ε : ℤ) * h i lam = (B : ℤ) - A) (hab' : (ε' : ℤ) * h i lam = (B' : ℤ) - A')
    (hε : ε = ε') (hA : A = A') (hB : B = B') {t s : ℤ} (ht : t - s = (C.d i : ℤ)) :
    cupHom k α h Q c C hα hQ0 hQ hab t s ht ≫ eqToHom (by subst hε hA hB; rfl) =
      eqToHom (by subst hε hA hB; rfl) ≫ cupHom k α h Q c C hα hQ0 hQ hab' t s ht := by
  subst hε hA hB
  simp

variable {A B : ℕ} (hu : h i lam + B = A)
  (hw : lam + QuantumGroup.Udot.wtDiv α (twoBlock 1 i B A) = mu)
  (hw' : lam + QuantumGroup.Udot.wtDiv α (twoBlock (-1) i A B) = mu)

include hu in
/-- The two forms of a term, by the full sideways crossing scaled by a unit. -/
theorem exists_swapDivIso (t : ℤ) (x : kˣ) :
    ∃ e : U.divPowObj k α h Q c C hα hQ0 hQ (twoBlock 1 i B A) lam mu hw t ≅
        U.divPowObj k α h Q c C hα hQ0 hQ (twoBlock (-1) i A B) lam mu hw' t,
      divOp e.hom = opOf (uIdem k α h Q c _ lam mu hw ≫
        ((x : k) • swapCell i hw hw') ≫ uIdem k α h Q c _ lam mu hw') := by
  have h2 : h i (α i) = 2 := by rw [hα, C.cartan_diag]
  have hs : divShift C (twoBlock 1 i B A) = divShift C (twoBlock (-1) i A B) := by
    rw [divShift_twoBlock, divShift_twoBlock, add_comm]
  obtain ⟨φ, hφ⟩ := exists_cutDivMap (c := c) hα hQ0 hQ hw hw'
    (swapDiag_mem_cells i B A lam) (swapDiag_mem_homogeneousPart i C hα B A lam)
    (t := t) (t' := t) (by omega) (x : k)
  obtain ⟨ψ, hψ⟩ := exists_cutDivMap (c := c) hα hQ0 hQ hw' hw
    (swapDiagBack_mem_cells i B A lam) (swapDiagBack_mem_homogeneousPart i C hα B A lam)
    (t := t) (t' := t) (by omega) ((-1) ^ (B * A) * ((x⁻¹ : kˣ) : k))
  refine ⟨⟨φ, ψ, divOp_injective ((divOp_comp _ _).trans (Eq.trans ?_ divOp_id.symm)),
    divOp_injective ((divOp_comp _ _).trans (Eq.trans ?_ divOp_id.symm))⟩, hφ⟩
  · rw [hφ, hψ, ← opOf_comp]
    refine congrArg opOf ?_
    simp only [Category.assoc, Linear.smul_comp, Linear.comp_smul, smul_smul]
    rw [← Category.assoc (uIdem k α h Q c _ _ _ hw'), uIdem_comp_self hQ0]
    have e0 := swapCell_swapCellBack (R := fun lam x y => coreRel (Ex := LeftGen I X) k α Q lam x y
        ∪ extendedRel k α h c lam x y) (k := k) (h := h) (c := c) i (hQ0 i) h2 (q := B) (s := A)
      hu.le hw hw'
    refine Eq.trans (congrArg _ e0) ?_
    rw [smul_smul]
    have e1 : (-1 : k) ^ (B * A) * ((x⁻¹ : kˣ) : k) * (x : k) * (-1) ^ (B * A) = 1 := by
      rw [mul_assoc _ _ (x : k), Units.inv_mul, mul_one, ← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [e1, one_smul]
    rfl
  · rw [hφ, hψ, ← opOf_comp]
    refine congrArg opOf ?_
    simp only [Category.assoc, Linear.smul_comp, Linear.comp_smul, smul_smul]
    rw [← Category.assoc (uIdem k α h Q c _ _ _ hw), uIdem_comp_self hQ0]
    have e0 := swapCellBack_swapCell (R := fun lam x y => coreRel (Ex := LeftGen I X) k α Q lam x y
        ∪ extendedRel k α h c lam x y) (k := k) (h := h) (c := c) i (hQ0 i) h2 (q := B) (s := A)
      hu.ge hw hw'
    refine Eq.trans (congrArg _ e0) ?_
    rw [smul_smul]
    have e1 : (x : k) * ((-1 : k) ^ (B * A) * ((x⁻¹ : kˣ) : k)) * (-1) ^ (B * A) = 1 := by
      rw [mul_left_comm (x : k), Units.mul_inv, mul_one, ← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [e1, one_smul]
    rfl

include hu in
/-- The full sideways crossings carry one scaled cup to the other, up to a sign. -/
theorem swapDiv_comp {hw₁ : lam + QuantumGroup.Udot.wtDiv α (twoBlock 1 i (B + 1) (A + 1)) = mu}
    {hw₁' : lam + QuantumGroup.Udot.wtDiv α (twoBlock (-1) i (A + 1) (B + 1)) = mu} {t t₁ : ℤ}
    {x x' : k} (hx : x' * (-1) ^ (B + A + 1) = x)
    {d : U.divPowObj k α h Q c C hα hQ0 hQ _ lam mu hw t ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ _ lam mu hw₁ t₁}
    {d' : U.divPowObj k α h Q c C hα hQ0 hQ _ lam mu hw' t ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ _ lam mu hw₁' t₁}
    {φ : U.divPowObj k α h Q c C hα hQ0 hQ _ lam mu hw t ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ _ lam mu hw' t}
    {φ' : U.divPowObj k α h Q c C hα hQ0 hQ _ lam mu hw₁ t₁ ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ _ lam mu hw₁' t₁}
    (hd : divOp d = opOf (uIdem k α h Q c _ lam mu hw ≫
      ((((c lam i)⁻¹ : kˣ) : k) • cupCell hw hw₁) ≫ uIdem k α h Q c _ lam mu hw₁))
    (hd' : divOp d' = opOf (uIdem k α h Q c _ lam mu hw' ≫ cupCell hw' hw₁' ≫
      uIdem k α h Q c _ lam mu hw₁'))
    (hφ : divOp φ = opOf (uIdem k α h Q c _ lam mu hw ≫
      (x • swapCell i hw hw') ≫ uIdem k α h Q c _ lam mu hw'))
    (hφ' : divOp φ' = opOf (uIdem k α h Q c _ lam mu hw₁ ≫
      (x' • swapCell i hw₁ hw₁') ≫ uIdem k α h Q c _ lam mu hw₁')) :
    d ≫ φ' = φ ≫ d' := by
  have h2 : h i (α i) = 2 := by rw [hα, C.cartan_diag]
  have hc := (Fact.out : IsBubbleCompatible α h Q c).1
  refine divOp_injective ((divOp_comp _ _).trans (Eq.trans ?_ (divOp_comp _ _).symm))
  rw [hd, hd', hφ, hφ', ← opOf_comp, ← opOf_comp]
  refine congrArg opOf ?_
  simp only [Category.assoc, Linear.smul_comp, Linear.comp_smul, smul_smul]
  rw [← Category.assoc (uIdem k α h Q c _ _ _ hw₁), uIdem_comp_self hQ0,
    ← Category.assoc (uIdem k α h Q c _ _ _ hw'), uIdem_comp_self hQ0]
  have e0 := cupCell_swapCell (R := fun lam x y => coreRel (Ex := LeftGen I X) k α Q lam x y ∪
      extendedRel k α h c lam x y) (k := k) (h := h) (c := c) i (hQ0 i) h2 (fun μ => hc μ i)
    (q := B) (s := A) hu hw hw' hw₁ hw₁'
  refine Eq.trans (congrArg _ e0) ?_
  rw [smul_smul]
  congr 1
  rw [mul_assoc x' (((c lam i)⁻¹ : kˣ) : k), mul_left_comm (((c lam i)⁻¹ : kˣ) : k),
    Units.inv_mul, mul_one, hx]

end Reflect

include hQ in
/-- **The Rickard complex in the form with `E_i` on the left.** -/
theorem nonempty_rickardComplex_iso_eString {lam : X} {a b : ℕ}
    (hab : h i lam = (b : ℤ) - a) (h0 : a = 0 ∨ b = 0)
    (hmu : lam + ((a : ℤ) - b) • α i = lam - h i lam • α i) :
    Nonempty (rickardComplex k α h Q c C hα hQ0 hQ i lam ≅
      eString (c := c) hα hQ0 hQ i hab hmu) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  have hc := (Fact.out : IsBubbleCompatible α h Q c).1
  have hneg : ∀ n : ℕ,
      IsZero ((rickardComplex k α h Q c C hα hQ0 hQ i lam).X (Int.negSucc n)) := fun n =>
    isZero_reflectZero k α h Q c C hα hQ0 hQ i lam
  have hd : ∀ q : ℕ, (rickardComplex k α h Q c C hα hQ0 hQ i lam).d (q : ℤ) ((q + 1 : ℕ) : ℤ) =
      rickardDiff k α h Q c C hα hQ0 hQ i lam (q : ℤ) := fun q => CochainComplex.of_d _ _ _
  -- the differential of the complex is the cup of the blocks
  have hcup : ∀ q : ℕ, eStringHom (c := c) hα hQ0 hQ i hab hmu q =
      cupHom k α h Q c C hα hQ0 hQ (coroot_eString i hab q) (-((C.d i : ℤ) * q))
        (-((C.d i : ℤ) * (q + 1 : ℕ))) (by push_cast; ring) := fun q => by
    refine divOp_injective ((op_eStringHom hα hQ0 hQ i hab hmu q).trans ?_)
    refine congrArg opOf (Eq.trans ?_ (show blocksCup k α h Q c 1 i lam (a + q) (b + q)
      (coroot_eString i hab q) = _ from rfl))
    simp only [blocksCup, cupScale, if_true, scalar_replicate_down _ i (fun μ => hc μ i)]
    rfl
  rcases lt_or_ge (h i lam) 0 with hn | hn
  · obtain rfl : b = 0 := by omega
    obtain rfl : a = (h i lam).natAbs := by omega
    have hs : rickardSign (h i lam) = 1 := if_neg (not_le.2 hn)
    have ho : ∀ q : ℕ, rickardTerm k α h Q c C hα hQ0 hQ i lam q =
        eStringObj (c := c) hα hQ0 hQ i hmu q := fun q => by
      simp only [rickardTerm, eStringObj, blocksObj, hs, Nat.zero_add]
    refine ⟨natComplexIso (isZero_stringZero (c := c) hα hQ0 hQ lam _) _ _ _ hneg
      (fun q => eqToIso (ho q)) fun q => ?_⟩
    rw [hcup]
    rw [hd]
    exact (cupHom_congr (c := c) hα hQ0 hQ _ _ hs rfl (Nat.zero_add q).symm _).symm
  · obtain rfl : a = 0 := by omega
    have hb : (b : ℤ) = h i lam := by omega
    have hs : rickardSign (h i lam) = -1 := if_pos hn
    have hw' : ∀ q : ℕ, lam + QuantumGroup.Udot.wtDiv α (twoBlock (-1) i (b + q) (0 + q)) =
        lam - h i lam • α i := fun q =>
      add_wtDiv_twoBlock α h (by push_cast; omega)
    choose e he using fun q : ℕ => exists_swapDivIso (c := c) hα hQ0 hQ
      (A := b + q) (B := 0 + q) (by push_cast; omega) (add_wtDiv_eString i hmu q) (hw' q)
      (-((C.d i : ℤ) * q)) (((-1 : kˣ) ^ (b + 1)) ^ q)
    have hab' : ∀ q : ℕ, ((-1 : ℤˣ) : ℤ) * h i lam = ((0 + q : ℕ) : ℤ) - (b + q : ℕ) := fun q => by
      push_cast
      omega
    have hsq : ∀ q : ℕ,
        eStringHom (c := c) hα hQ0 hQ i hab hmu q ≫ (e (q + 1)).hom = (e q).hom ≫
          cupHom k α h Q c C hα hQ0 hQ (hab' q) (-((C.d i : ℤ) * q))
            (-((C.d i : ℤ) * (q + 1 : ℕ))) (by push_cast; ring) := fun q => by
      refine swapDiv_comp (c := c) hα hQ0 hQ (by push_cast; omega) _ _
        (x := ((((-1 : kˣ) ^ (b + 1)) ^ q : kˣ) : k))
        (x' := ((((-1 : kˣ) ^ (b + 1)) ^ (q + 1) : kˣ) : k)) ?_
        (op_eStringHom hα hQ0 hQ i hab hmu q) ?_ (he q) (he (q + 1))
      · simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, pow_succ (((-1 : k)) ^
          (b + 1)) q, mul_assoc, ← pow_add]
        rw [show b + 1 + (0 + q + (b + q) + 1) = 2 * (b + q + 1) by omega, pow_mul]
        simp
      · refine congrArg opOf (Eq.trans (show _ = blocksCup k α h Q c (-1) i lam (b + q) (0 + q)
          (hab' q) from rfl) ?_)
        simp only [blocksCup, cupScale, (by decide : ((-1 : ℤˣ) = 1) = False), if_false,
          Units.val_one]
        refine congrArg (uIdem k α h Q c _ lam _ (hw' q) ≫ ·)
          (congrArg (· ≫ uIdem k α h Q c _ lam _ (hw' (q + 1))) ?_)
        exact cell_congr (one_smul k _)
    have ho : ∀ q : ℕ, rickardTerm k α h Q c C hα hQ0 hQ i lam q =
        blocksObj k α h Q c C hα hQ0 hQ (-1) i lam (b + q) (0 + q) (hab' q)
          (-((C.d i : ℤ) * q)) := fun q => by
      simp only [rickardTerm, blocksObj, hs, Nat.zero_add, show (h i lam).natAbs = b by omega]
    refine ⟨natComplexIso (isZero_stringZero (c := c) hα hQ0 hQ lam _) _ _ _ hneg
      (fun q => eqToIso (ho q) ≪≫ (e q).symm) fun q => ?_⟩
    have h1 : eqToHom (ho q) ≫ cupHom k α h Q c C hα hQ0 hQ (hab' q) (-((C.d i : ℤ) * q))
          (-((C.d i : ℤ) * (q + 1 : ℕ))) (by push_cast; ring) =
        rickardDiff k α h Q c C hα hQ0 hQ i lam (q : ℤ) ≫ eqToHom (ho (q + 1)) := by
      exact (cupHom_congr (c := c) hα hQ0 hQ _ _ hs (by omega) (Nat.zero_add q).symm _).symm
    change (eqToHom (ho q) ≫ (e q).inv) ≫ _ = _ ≫ eqToHom (ho (q + 1)) ≫ (e (q + 1)).inv
    have key : (e q).inv ≫ eStringHom (c := c) hα hQ0 hQ i hab hmu q =
        cupHom k α h Q c C hα hQ0 hQ (hab' q) (-((C.d i : ℤ) * q))
          (-((C.d i : ℤ) * (q + 1 : ℕ))) (by push_cast; ring) ≫ (e (q + 1)).inv :=
      (Iso.inv_comp_eq (e q)).2
        (((Iso.eq_comp_inv (e (q + 1))).2 (hsq q)).trans (Category.assoc _ _ _))
    refine Eq.trans ?_ (congrArg (· ≫ _) (hd q)).symm
    exact (Category.assoc _ _ _).trans ((congrArg (eqToHom (ho q) ≫ ·) key).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (e (q + 1)).inv) h1).trans
        (Category.assoc _ _ _))))

end FoamCat

end
