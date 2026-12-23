/-
From the dotted Temperley–Lieb category to Temperley–Lieb diagrams.
-/
import Canon.Lemmas.FoamCategories.Kirby.DottedTLLift
import Canon.Lemmas.TemperleyLieb.FusionStep
import Canon.Lemmas.TemperleyLieb.Monoidal

/-!
# From dotted strands to Temperley–Lieb diagrams

The dotted Temperley–Lieb category has a linear functor to the Temperley–Lieb category with loop
value `2` that sends a cup and a cap to their diagrams and every dot to zero.

## Main definitions

* `FurtherTheorems.KirbyColour.diagramValues`: the values of the functor on generators.

## Main results

* `FurtherTheorems.KirbyColour.exists_algHom_diagram`: on the endomorphisms of `n + 1` strands it gives
  an algebra map that sends the turnbacks to the generators of the Temperley–Lieb algebra.
-/

noncomputable section

open CategoryTheory FoamCat TemperleyLiebB

namespace FurtherTheorems.KirbyColour

variable {k : Type} [CommRing k] {l m n l' m' n' : ℕ}

/-! ### Diagrams among parallel strands -/

/-- The diagram of `n` parallel strands. -/
abbrev strands (k : Type) [CommRing k] (n : ℕ) : Diagram n n →₀ k :=
  Finsupp.single (Diagram.id n) 1

/-- Strands side by side. -/
theorem strands_add (a b : ℕ) : strands k (a + b) = tensorLin (strands k a) (strands k b) :=
  (tensorLin_id_id a b).symm

/-- A combination of diagrams with `a` strands on its left and `b` on its right. -/
def pad (a b : ℕ) (x : Diagram m n →₀ k) : Diagram (a + m + b) (a + n + b) →₀ k :=
  tensorLin (tensorLin (strands k a) x) (strands k b)

/-- Strands between strands. -/
theorem pad_strands (a b m : ℕ) : pad a b (strands k m) = strands k (a + m + b) := by
  rw [pad, ← strands_add, ← strands_add]

/-- Composites among parallel strands. -/
theorem compose_pad (δ : k) (a b : ℕ) (x : Diagram l m →₀ k) (y : Diagram m n →₀ k) :
    compose δ (pad a b x) (pad a b y) = pad a b (compose δ x y) := by
  rw [pad, pad, compose_tensorLin, compose_tensorLin, compose_id_left, compose_id_left, pad]

/-- Juxtaposition respects equality up to identifications of the numbers of strands. -/
theorem tensorLin_heq {x : Diagram m n →₀ k} {x' : Diagram m' n' →₀ k} (hm : m = m') (hn : n = n')
    (h : x ≍ x') {p q p' q' : ℕ} {y : Diagram p q →₀ k} {y' : Diagram p' q' →₀ k} (hp : p = p')
    (hq : q = q') (h' : y ≍ y') : tensorLin x y ≍ tensorLin x' y' := by
  subst hm hn hp hq h h'
  rfl

/-- Composition respects equality up to identifications of the numbers of strands. -/
theorem compose_heq (δ : k) {x : Diagram l m →₀ k} {x' : Diagram l' m' →₀ k}
    {y : Diagram m n →₀ k} {y' : Diagram m' n' →₀ k} (hl : l = l') (hm : m = m') (hn : n = n')
    (h : x ≍ x') (h' : y ≍ y') : compose δ x y ≍ compose δ x' y' := by
  subst hl hm hn h h'
  rfl

/-- The strands on the left are added in two steps. -/
theorem pad_add_heq_tensorLin (a c b : ℕ) (x : Diagram m n →₀ k) :
    pad (a + c) b x ≍ tensorLin (strands k a) (pad c b x) := by
  rw [pad, strands_add]
  exact (tensorLin_heq (by omega) (by omega) (tensorLin_assoc_heq _ _ _) rfl rfl .rfl).trans
    (tensorLin_assoc_heq _ _ _)

/-- Some strands on the left are counted with the diagram. -/
theorem pad_add_left_heq (a c b : ℕ) (x : Diagram m n →₀ k) :
    pad (a + c) b x ≍ pad a b (tensorLin (strands k c) x) := by
  rw [pad, strands_add]
  exact tensorLin_heq (by omega) (by omega) (tensorLin_assoc_heq _ _ _) rfl rfl .rfl

/-- Some strands on the right are counted with the diagram. -/
theorem pad_add_right_heq (a c b : ℕ) (x : Diagram m n →₀ k) :
    pad a (c + b) x ≍ pad a b (tensorLin x (strands k c)) := by
  rw [pad, strands_add]
  exact (tensorLin_assoc_heq _ _ _).symm.trans
    (tensorLin_heq (by omega) (by omega) (tensorLin_assoc_heq _ _ _) rfl rfl .rfl)

section Interchange

variable (δ : k) {p q r N M L : ℕ} {x : Diagram m n →₀ k} {y : Diagram m' n' →₀ k}
  {X : Diagram N M →₀ k} {Y : Diagram M L →₀ k} (hN : N = p + m + (q + m' + r))
  (hL : L = p + n + (q + n' + r))
include hN hL

/-- First the left one of two diagrams side by side, then the right one. -/
theorem compose_left_right (hM : M = p + n + (q + m' + r)) (hX : X ≍ pad p (q + m' + r) x)
    (hY : Y ≍ pad (p + n + q) r y) :
    compose δ X Y ≍ tensorLin (tensorLin (strands k p) x) (pad q r y) := by
  refine (compose_heq δ hN hM hL hX (hY.trans (pad_add_heq_tensorLin _ _ _ _))).trans
    (heq_of_eq ?_)
  exact (compose_tensorLin _ _ _ _ _).trans (by rw [compose_id_left, compose_id_right])

/-- First the right one of two diagrams side by side, then the left one. -/
theorem compose_right_left (hM : M = p + m + (q + n' + r)) (hX : X ≍ pad (p + m + q) r y)
    (hY : Y ≍ pad p (q + n' + r) x) :
    compose δ X Y ≍ tensorLin (tensorLin (strands k p) x) (pad q r y) := by
  refine (compose_heq δ hN hM hL (hX.trans (pad_add_heq_tensorLin _ _ _ _)) hY).trans
    (heq_of_eq ?_)
  exact (compose_tensorLin _ _ _ _ _).trans (by rw [compose_id_left, compose_id_right])

end Interchange

/-! ### The cup and the cap -/

/-- The composite of two diagrams from their composite as pairings. -/
theorem compose_eq_smul {D : Diagram l m} {E : Diagram m n} {F : Diagram l n} {i : ℕ}
    (h : (D.comp E).1 = F.1) (h' : D.loops E = i) (δ : k) :
    compose δ (Finsupp.single D 1) (Finsupp.single E 1) = δ ^ i • Finsupp.single F 1 := by
  rw [compose_single_single, Subtype.ext h, h', Finsupp.smul_single]
  simp

/-- The first zigzag. -/
theorem compose_cup_cap (δ : k) :
    compose δ (tensorLin (Finsupp.single Diagram.cup 1) (strands k 1))
      (tensorLin (strands k 1) (Finsupp.single Diagram.cap 1)) = (1 : k) • strands k 1 := by
  have h := compose_eq_smul (D := Diagram.cup.tensor (.id 1)) (E := (Diagram.id 1).tensor .cap)
    (F := .id 1) (i := 0) (by decide) (by decide) δ
  rw [pow_zero] at h
  rwa [tensorLin_single_single, tensorLin_single_single, one_mul]

/-- The second zigzag. -/
theorem compose_cup_cap' (δ : k) :
    compose δ (tensorLin (strands k 1) (Finsupp.single Diagram.cup 1))
      (tensorLin (Finsupp.single Diagram.cap 1) (strands k 1)) = (1 : k) • strands k 1 := by
  have h := compose_eq_smul (D := (Diagram.id 1).tensor .cup) (E := Diagram.cap.tensor (.id 1))
    (F := .id 1) (i := 0) (by decide) (by decide) δ
  rw [pow_zero] at h
  rwa [tensorLin_single_single, tensorLin_single_single, one_mul]

/-- A circle. -/
theorem compose_cup_cap_self (δ : k) :
    compose δ (Finsupp.single Diagram.cup 1) (Finsupp.single Diagram.cap 1) = δ • strands k 0 := by
  have h := compose_eq_smul (D := Diagram.cup) (E := Diagram.cap) (F := .id 0) (i := 1)
    (by decide) (by decide) δ
  rwa [pow_one] at h

/-! ### The functor -/

/-- The diagrams of the cup and the cap, and zero for the dot. -/
def genDiagram (k : Type) [CommRing k] : (g : DottedTLGen) → (Diagram g.dom g.cod →₀ k)
  | .dot => 0
  | .cup => Finsupp.single Diagram.cup 1
  | .cap => Finsupp.single Diagram.cap 1

/-- The value of a generator among parallel strands. -/
def layerDiagram (k : Type) [CommRing k] (g : DottedTLGen) (a b : ℕ) {n m : ℕ}
    (hn : a + g.dom + b = n) (hm : a + g.cod + b = m) : TLCat.obj k 2 n ⟶ TLCat.obj k 2 m :=
  (cast (by rw [hn, hm]) (pad a b (genDiagram k g)) : Diagram n m →₀ k)

section Layer

variable {g g' : DottedTLGen} {a b a' b' : ℕ}

theorem layerDiagram_heq (hn : a + g.dom + b = n) (hm : a + g.cod + b = m) :
    layerDiagram k g a b hn hm ≍ pad a b (genDiagram k g) :=
  cast_heq _ _

theorem layerDiagram_dot (hn : a + DottedTLGen.dot.dom + b = n)
    (hm : a + DottedTLGen.dot.cod + b = m) : layerDiagram k .dot a b hn hm = 0 := by
  subst hn hm
  refine (eq_of_heq (layerDiagram_heq _ _)).trans ?_
  simp only [pad, genDiagram, map_zero, LinearMap.zero_apply]
  rfl

/-- Two layers whose composite is a multiple of the identity. -/
theorem layerDiagram_comp (p q : ℕ) {x : Diagram l m' →₀ k} {y : Diagram m' l →₀ k}
    (hn : a + g.dom + b = n) (hm : a + g.cod + b = m) (hm' : a' + g'.dom + b' = m)
    (hn' : a' + g'.cod + b' = n) (h : p + l + q = n) (h' : p + m' + q = m)
    (hx : pad a b (genDiagram k g) ≍ pad p q x) (hy : pad a' b' (genDiagram k g') ≍ pad p q y)
    {c : k} (hxy : compose 2 x y = c • strands k l) :
    layerDiagram k g a b hn hm ≫ layerDiagram k g' a' b' hm' hn' = c • 𝟙 (TLCat.obj k 2 n) := by
  refine eq_of_heq ((compose_heq 2 h.symm h'.symm h.symm ((layerDiagram_heq _ _).trans hx)
    ((layerDiagram_heq _ _).trans hy)).trans ?_)
  subst h
  rw [compose_pad, hxy, pad, map_smul, LinearMap.map_smul₂]
  exact heq_of_eq (congrArg (c • ·) (pad_strands _ _ _))

/-- A cap followed by a cup is a generator of the Temperley–Lieb algebra. -/
theorem layerDiagram_cap_comp_cup (h : a + 1 < n) (hn : a + DottedTLGen.cap.dom + b = n)
    (hm : a + DottedTLGen.cap.cod + b = m) :
    layerDiagram k .cap a b hn hm ≫ layerDiagram k .cup a b hm hn = TL.gen k 2 a h := by
  refine eq_of_heq ((compose_heq 2 hn.symm hm.symm hn.symm (layerDiagram_heq _ _)
    (layerDiagram_heq _ _)).trans ?_)
  subst hn
  have hD : ((Diagram.id a).tensor (Diagram.cap.comp .cup)).tensor (.id b) =
      Diagram.cupCap a h :=
    Subtype.ext (IsCupCapAt.eq (Diagram.isPairing _) (isPairing_cupCapPartner a h)
      (((show (Diagram.cap.comp .cup).1 = capCup by decide) ▸
        isCupCapAt_capCup.idPartner_tensorPartner a).tensorPartner_idPartner b)
      (isCupCapAt_cupCapPartner a h))
  have h2 := compose_eq_smul (D := Diagram.cap) (E := Diagram.cup) (i := 0) rfl (by decide) (2 : k)
  refine heq_of_eq ((compose_pad 2 a b _ _).trans ((congrArg (pad a b) h2).trans ?_))
  rw [pow_zero, one_smul, pad, tensorLin_single_single, tensorLin_single_single, one_mul, one_mul,
    hD]
  rfl

end Layer

/-- The values of the functor on generators: diagrams for cups and caps, zero for dots. -/
def diagramValues (k : Type) [CommRing k] : DottedTLValues k (TLCat k 2) where
  obj _ n := TLCat.obj k 2 n
  gen g _ _ a b _ _ hn hm _ := layerDiagram k g a b hn hm
  interchange _ _ _ _ _ _ _ _ _ _ _ _ _ hn hm _ _ _ _ hm₃ hl _ _ _ _ :=
    eq_of_heq ((compose_left_right 2 hn.symm hl.symm hm.symm (layerDiagram_heq _ _)
      (layerDiagram_heq _ _)).trans (compose_right_left 2 hn.symm hl.symm hm₃.symm
        (layerDiagram_heq _ _) (layerDiagram_heq _ _)).symm)
  zigzag _ a b _ _ h₁ h₂ h₃ h₄ := (layerDiagram_comp (l := 1) (m' := 3) a b h₁ h₂ h₃ h₄ h₄ h₃
    (pad_add_right_heq _ _ _ _) (pad_add_left_heq _ _ _ _) (compose_cup_cap 2)).trans (one_smul _ _)
  zigzag' _ a b _ _ h₁ h₂ h₃ h₄ := (layerDiagram_comp (l := 1) (m' := 3) a b h₁ h₂ h₃ h₄ h₁ h₂
    (pad_add_left_heq _ _ _ _) (pad_add_right_heq _ _ _ _) (compose_cup_cap' 2)).trans
      (one_smul _ _)
  dotCap _ _ _ _ _ _ _ _ _ _ _ _ _ := by rw [layerDiagram_dot, layerDiagram_dot]
  dotCup _ _ _ _ _ _ _ _ _ _ _ _ _ := by rw [layerDiagram_dot, layerDiagram_dot]
  circle _ a b _ _ h₁ h₂ h₃ h₄ :=
    layerDiagram_comp a b h₁ h₂ h₃ h₄ h₁ h₂ .rfl .rfl (compose_cup_cap_self 2)
  dotSq _ _ _ _ _ _ _ _ _ _ := by rw [layerDiagram_dot, Limits.zero_comp]
  neck _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := by
    simp only [layerDiagram_dot, Limits.zero_comp, Limits.comp_zero]

/-- The endomorphisms of `n + 1` strands in the dotted Temperley–Lieb category have an algebra map
to the Temperley–Lieb algebra with loop value `2` that sends the turnbacks to the generators. -/
theorem exists_algHom_diagram (k : Type) [CommRing k] (t : ℤ) (n : ℕ) :
    ∃ F : End (ShiftedDottedTL.obj k t (n + 1)) →ₐ[k] TL k 2 (n + 1),
      ∀ i : Fin n, F (ShiftedDottedTL.turnback t i) = TL.gen k 2 i (by omega) := by
  have e := (diagramValues k).lift_obj t (n + 1)
  let F : End (ShiftedDottedTL.obj k t (n + 1)) →ₐ[k] End ((diagramValues k).obj t (n + 1)) :=
    AlgHom.ofLinearMap
      { toFun := fun f => eqToHom e.symm ≫ (diagramValues k).lift.map f ≫ eqToHom e
        map_add' := fun f g => by
          rw [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]
        map_smul' := fun c f => by
          rw [Functor.map_smul, Linear.smul_comp, Linear.comp_smul, RingHom.id_apply] }
      (by simp [End.one_def]) fun f g => by simp [End.mul_def]
  refine ⟨F, fun i => ?_⟩
  have h₁ : i + DottedTLGen.cap.dom + (n - 1 - i) = n + 1 := by simp [DottedTLGen.dom]; omega
  have h₂ : i + DottedTLGen.cap.cod + (n - 1 - i) = n - 1 := by simp [DottedTLGen.cod]; omega
  have h := ((diagramValues k).lift.map_comp
    (ShiftedDottedTL.gen .cap i (n - 1 - i) h₁ h₂ (sub_self t).symm)
    (ShiftedDottedTL.gen .cup i (n - 1 - i) h₂ h₁ (sub_self t).symm)).trans
      (congrArg₂ (· ≫ ·) (DottedTLValues.lift_map_gen _ _ _ _ _ _ _)
        (DottedTLValues.lift_map_gen _ _ _ _ _ _ _))
  refine (congrArg (fun f => eqToHom e.symm ≫ f ≫ eqToHom e) h).trans ?_
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Category.comp_id]
  exact layerDiagram_cap_comp_cup _ h₁ h₂

end FurtherTheorems.KirbyColour
