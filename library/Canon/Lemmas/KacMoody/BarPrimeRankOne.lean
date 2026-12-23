/-
The two-dimensional representation of `sl₂` as a model of Rouquier's 2-category `Ā′`.
-/
import Canon.Lemmas.KacMoody.BarPrime
import Canon.Lemmas.KacMoody.RankOne

/-!
# The rank-one model of `Ā′`

For `sl₂` the two-dimensional representation gives scalars to the generators of Rouquier's
2-category `Ā′`: those of `KacMoody.RankOne.val` on the generators of `KacMoody.A`, and one on the
unit and the counit of the second adjunction. The double mate of a span of diagrams has the value of
the span, as the units and counits of all supported words have the value one.
-/

universe u v w

open PresentedBicategory

namespace KacMoody

section Supported

variable {I : Type u} {X : Type v} [AddCommGroup X] (α : I → X) {S : Set X}

/-- The right adjoint of a supported word is supported at the target of the word. -/
theorem supported_dualWord {b : X} {x : List (Letter I)} (hx : Supported (act α) S b x) :
    Supported (act α) S (wordAct (act α) x b) (dualWord x) := by
  induction x with
  | nil => exact hx
  | cons l w ih =>
    obtain ⟨h1, h2⟩ := hx
    rw [dualWord_cons, supported_append, wordAct_cons]
    simp only [supported_cons, supported_nil, wordAct_cons, wordAct_nil, act_dualLetter_act]
    exact ⟨⟨h2.wordAct_mem, h1⟩, ih h2⟩

/-- The word `b^∨ b` of a supported word `b` is supported. -/
theorem supported_dualWord_append {b : X} {x : List (Letter I)}
    (hx : Supported (act α) S b x) : Supported (act α) S b (dualWord x ++ x) :=
  supported_append.2 ⟨hx, supported_dualWord α hx⟩

/-- The word `b b^∨` of a supported word `b` is supported at the target of `b`. -/
theorem supported_append_dualWord {b : X} {x : List (Letter I)}
    (hx : Supported (act α) S b x) :
    Supported (act α) S (wordAct (act α) x b) (x ++ dualWord x) := by
  rw [supported_append, wordAct_dualWord]
  exact ⟨supported_dualWord α hx, hx⟩

end Supported

namespace RankOne

variable {k : Type w} [CommRing k] (Q : Unit → Unit → MvPolynomial (Fin 2) k) (ξ : k)

/-- The scalars of the generators of `Ā′` in the rank-one model: those of the model of
Rouquier's 2-category, and one on the unit and the counit of the second adjunction. -/
def valBar : Gen Unit ℤ (BarGen coroot) → k :=
  val ξ (Sum.elim valInv (valLeft 1))

/-- The algebra map of the rank-one model of `Ā′`. -/
noncomputable abbrev charBar (b : ℤ) :
    PreCell k (Letter Unit) (Gen Unit ℤ (BarGen coroot)) →ₐ[k] k :=
  charHom (act root) (Gen.dom (barDom coroot)) (Gen.cod (barCod coroot)) support (valBar ξ) b

/-- The model of `Ā′` extends that of Rouquier's 2-category. -/
theorem charBar_mapEx_inl (b : ℤ) (m : PreCell k (Letter Unit) (Gen Unit ℤ (InvGen coroot))) :
    charBar ξ b (mapEx k Sum.inl m) =
      charHom (act root) (Gen.dom (invDom coroot)) (Gen.cod (invCod coroot)) support
        (val ξ valInv) b m := by
  have e : (charBar ξ b).comp (mapEx k (Sum.inl : InvGen coroot → BarGen coroot)) =
      charHom (act root) (Gen.dom (invDom coroot)) (Gen.cod (invCod coroot)) support
        (val ξ valInv) b := by
    apply FreeAlgebra.hom_ext
    funext l
    obtain ⟨u, g, v⟩ := l
    rcases g with g | g | g | g | g <;>
      simp [layerVal, Gen.mapEx, Gen.dom, Gen.cod, barDom, barCod, valBar, val] <;> rfl
  exact DFunLike.congr_fun e m

/-- The unit of a letter has the value one. -/
theorem valBar_unitOf (l : Letter Unit) (lam : ℤ) :
    valBar ξ (Gen.unitOf coroot l lam) = 1 := by
  obtain ⟨e, i⟩ := l
  rcases Int.units_eq_one_or e with rfl | rfl <;>
    simp [Gen.unitOf, Gen.unitL, Gen.lunit, Gen.mapEx, Gen.extra, Gen.unit, valBar, val, valLeft]

/-- The counit of a letter has the value one. -/
theorem valBar_counitOf (l : Letter Unit) (mu : ℤ) :
    valBar ξ (Gen.counitOf coroot l mu) = 1 := by
  obtain ⟨e, i⟩ := l
  rcases Int.units_eq_one_or e with rfl | rfl <;>
    simp [Gen.counitOf, Gen.counitL, Gen.lcounit, Gen.mapEx, Gen.extra, Gen.counit, valBar, val,
      valLeft]

/-- The unit of a supported word has the value one. -/
theorem charBar_unitCell {b : ℤ} {x : List (Letter Unit)}
    (hx : Supported (act root) support b x) : charBar ξ b (unitCell coroot k root b x) = 1 := by
  induction x with
  | nil => simp [unitCell]
  | cons l w ih =>
    have hl : IsDiag (act root) (Gen.reg (barReg coroot)) (Gen.dom (barDom coroot))
        (Gen.cod (barCod coroot)) b (dualWord w ++ w) (dualWord (l :: w) ++ (l :: w))
        [(dualWord w, Gen.unitOf coroot l (wordAct (act root) w b), w)] := by
      obtain ⟨e, i⟩ := l
      rcases Int.units_eq_one_or e with rfl | rfl <;>
        refine ⟨rfl, ?_, ?_, ?_⟩ <;>
        simp [Gen.unitOf, Gen.unitL, Gen.lunit, Gen.mapEx, Gen.extra, Gen.unit, Gen.dom, Gen.cod,
          Gen.reg, barDom, barCod, barReg, leftDom, leftCod, leftReg, dualWord_cons, dualLetter,
          isDiag_nil_iff, wordAct, act]
    rw [unitCell, map_mul, ih hx.2, one_mul, gen, charHom_ι, layerVal, if_pos, valBar_unitOf]
    obtain ⟨-, -, h1, h2⟩ := hl
    exact ⟨h1 ▸ supported_dualWord_append root hx.2,
      (isDiag_nil_iff.1 h2) ▸ supported_dualWord_append root hx⟩

/-- The counit of a supported word has the value one. -/
theorem charBar_counitCell {b mu : ℤ} {x : List (Letter Unit)}
    (hx : Supported (act root) support b x) (hmu : wordAct (act root) x b = mu) :
    charBar ξ mu (counitCell coroot k root mu x) = 1 := by
  induction x generalizing mu with
  | nil => simp [counitCell]
  | cons l w ih =>
    subst hmu
    have hw : act root (dualLetter l) (wordAct (act root) (l :: w) b) =
        wordAct (act root) w b := by
      rw [wordAct_cons, act_dualLetter_act]
    have hs : Supported (act root) support (wordAct (act root) (l :: w) b)
        ([l] ++ (w ++ dualWord w) ++ [dualLetter l]) := by
      have h1 := supported_append_dualWord root hx
      simpa [dualWord_cons] using h1
    have h2 := charHom_whisk (val := valBar ξ) [l] [dualLetter l]
      (x := w ++ dualWord w) (y := []) (a := wordAct (act root) (l :: w) b)
      (counitCell_mem_cells (k := k) (α := root) coroot
        (act root (dualLetter l) (wordAct (act root) (l :: w) b)) w) hs
    have h3 : Supported (act root) support (wordAct (act root) (l :: w) b) [l, dualLetter l] := by
      refine ⟨?_, ?_, hx.1⟩
      · simpa using hx.1
      · simpa using hx.2.wordAct_mem
    have e₀ : wordAct (act root) [dualLetter l] (wordAct (act root) (l :: w) b) =
        act root (dualLetter l) (wordAct (act root) (l :: w) b) := rfl
    rw [e₀] at h2
    rw [counitCell, map_mul, h2]
    change charBar ξ _ _ * _ = 1
    rw [ih hx.2 hw.symm, one_mul, gen, charHom_ι, layerVal, if_pos,
      valBar_counitOf]
    obtain ⟨e, i⟩ := l
    rcases Int.units_eq_one_or e with rfl | rfl <;> refine ⟨?_, hx.1⟩ <;>
      simpa [Gen.counitOf, Gen.counitL, Gen.lcounit, Gen.mapEx, Gen.extra, Gen.counit, Gen.dom,
        barDom, leftDom, dualLetter] using h3

/-- The mate of a span of diagrams between supported words has the value of the span. -/
theorem charBar_dualCell {b mu : ℤ} {x y : List (Letter Unit)}
    {f : PreCell k (Letter Unit) (Gen Unit ℤ (BarGen coroot))}
    (hx : Supported (act root) support b x) (hy : Supported (act root) support b y)
    (hxm : wordAct (act root) x b = mu) (hym : wordAct (act root) y b = mu)
    (hf : f ∈ cells k (act root) (Gen.reg (barReg coroot)) (Gen.dom (barDom coroot))
      (Gen.cod (barCod coroot)) b x y) :
    charBar ξ mu (dualCell coroot k root b mu x y f) = charBar ξ b f := by
  have hy' : Supported (act root) support mu (dualWord y) := hym ▸ supported_dualWord root hy
  have hb : wordAct (act root) (dualWord y) mu = b := by rw [← hym, wordAct_dualWord]
  have hu : unitCell coroot k root b x ∈
      cells k (act root) (Gen.reg (barReg coroot)) (Gen.dom (barDom coroot))
        (Gen.cod (barCod coroot)) (wordAct (act root) (dualWord y) mu) [] (dualWord x ++ x) := by
    rw [hb]
    exact unitCell_mem_cells coroot b x
  have hf' : f ∈ cells k (act root) (Gen.reg (barReg coroot)) (Gen.dom (barDom coroot))
      (Gen.cod (barCod coroot)) (wordAct (act root) (dualWord y) mu) x y := by
    rwa [hb]
  have hxy : Supported (act root) support mu (dualWord x ++ x ++ dualWord y) := by
    rw [supported_append, hb]
    exact ⟨hy', supported_dualWord_append root hx⟩
  have hyy : Supported (act root) support mu (dualWord x ++ (y ++ dualWord y) ++ []) := by
    rw [List.append_nil, supported_append, ← hym, wordAct_append, wordAct_dualWord]
    refine ⟨supported_append_dualWord root hy, ?_⟩
    rw [hym, ← hxm]
    exact supported_dualWord root hx
  rw [dualCell, map_mul, map_mul,
    charHom_whisk [] (dualWord y) hu (by simpa using hy'),
    charHom_whisk (dualWord x) (dualWord y) hf' hxy,
    charHom_whisk (dualWord x) [] (counitCell_mem_cells (k := k) (α := root) coroot mu y) hyy,
    hb]
  rw [wordAct_nil]
  change charBar ξ b _ * charBar ξ b f * charBar ξ mu _ = charBar ξ b f
  rw [charBar_unitCell ξ hx, charBar_counitCell ξ hy hym, one_mul, mul_one]

/-- The double mate of a span of diagrams between supported words has the value of the span. -/
theorem charBar_doubleDual {b : ℤ} {x y : List (Letter Unit)}
    {f : PreCell k (Letter Unit) (Gen Unit ℤ (BarGen coroot))}
    (hx : Supported (act root) support b x) (hy : Supported (act root) support b y)
    (hf : f ∈ cells k (act root) (Gen.reg (barReg coroot)) (Gen.dom (barDom coroot))
      (Gen.cod (barCod coroot)) b x y) :
    charBar ξ b (doubleDual coroot k root b x y f) = charBar ξ b f := by
  by_cases hxy : wordAct (act root) x b = wordAct (act root) y b
  · have hd := dualCell_mem_cells coroot hxy.symm hf
    have hy' : Supported (act root) support (wordAct (act root) x b) (dualWord y) :=
      hxy ▸ supported_dualWord root hy
    rw [doubleDual, charBar_dualCell ξ hy' (supported_dualWord root hx)
      (by rw [hxy, wordAct_dualWord]) (wordAct_dualWord root x b) hd,
      charBar_dualCell ξ hx hy rfl hxy.symm hf]
  · rw [eq_zero_of_mem_cells_of_ne hf hxy]
    simp [doubleDual, dualCell]

end RankOne

end KacMoody
