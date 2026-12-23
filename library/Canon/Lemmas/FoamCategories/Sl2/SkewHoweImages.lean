/-
Images in foams of the generators of Rouquier's 2-category for sl_m.
-/
import Canon.FoamCategories.Sl2.FoamTwoCategory
import Canon.FoamCategories.Sl2.QuantumSl
import Canon.Lemmas.FoamCategories.Sl2.UpwardFoams
import Canon.Lemmas.KacMoody.Brundan.Assembly

/-!
# The images of the generators of categorified `sl_m` in foams

A letter `E_i` or `F_i` is the thin rung along the same step.  A dot goes to minus the dot on the
rung, a crossing to the move of two rungs past each other, a unit and a counit to a creation and
an annihilation.  The inverses of the sideways crossings go to exchanges and sideways moves, the
further entries of the inverses of `ρ_{i,λ}` to creations and annihilations with the sign of
their digon.

* `FoamCat.Sl2.foamImage`: the image of a combination of diagrams, seen from labels `x`.
* `FoamCat.Sl2.IsOver`: labels with the differences of a weight.
* `FoamCat.Sl2.foamImage_mem_foamIdeal_of`: if the image keeps the relations it keeps what
  follows from them.
-/

open PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ}

/-- The step of `E_i`. -/
abbrev upStep (i : Fin (m - 1)) : Step m := (1, i)

/-- The step of `F_i`. -/
abbrev downStep (i : Fin (m - 1)) : Step m := (-1, i)

/-- The generators of Rouquier's 2-category of `sl_m`. -/
abbrev AGen (m : ℕ) : Type :=
  KacMoody.Gen (Fin (m - 1)) (Fin (m - 1) → ℤ) (KacMoody.InvGen (slCoroot m))

/-- The combinations of diagrams of these generators. -/
abbrev ACell (m : ℕ) : Type := PreCell ℤ (Step m) (AGen m)

/-- The entry `n` of the inverse of `ρ` that ends at the digon along `a`: a creation with the
sign of the digon, and for a digon on a sheet labelled `2` a dotted creation and minus a
creation. -/
def digonCreate (y : Option (Labels m)) (a : Step m) (n : ℕ) : Cell m :=
  y.elim 0 fun ℓ =>
    if (ℓ a.target : ℕ) = ℓ a.source + 2 then
      if n = 0 then digonSign a ℓ •
        (foamCell y [] (.create a) [] * foamCell y [.single a] (.rungDot a.reverse) [])
      else -(digonSign a ℓ • foamCell y [] (.create a) [])
    else digonSign a ℓ • foamCell y [] (.create a) []

/-- The entry `n` of the inverse of `ρ` that starts at the digon along `a`: an annihilation with
the sign of the digon, and for a digon on a sheet labelled `2` a dotted annihilation and minus an
annihilation. -/
def digonAnnihilate (y : Option (Labels m)) (a : Step m) (n : ℕ) : Cell m :=
  y.elim 0 fun ℓ =>
    if (ℓ a.target : ℕ) = ℓ a.source + 2 then
      if n = 0 then digonSign a ℓ •
        (foamCell y [] (.rungDot a) [.single a.reverse] * foamCell y [] (.annihilate a) [])
      else -(digonSign a ℓ • foamCell y [] (.annihilate a) [])
    else digonSign a ℓ • foamCell y [] (.annihilate a) []

/-- The image of a further generator over the labels `y`. -/
def invImage (y : Option (Labels m)) : KacMoody.InvGen (slCoroot m) → Cell m
  | Sum.inl (i, j, _) =>
    if i = j then sideways y (downStep i) else foamCell y [] (.exchange (downStep j) (upStep i)) []
  | Sum.inr (Sum.inl ⟨(i, _), n⟩) => digonCreate y (upStep i) n
  | Sum.inr (Sum.inr ⟨(i, _), n⟩) => digonAnnihilate y (downStep i) n

/-- The image of a generator over the labels `y`. -/
def genImage (y : Option (Labels m)) : AGen m → Cell m
  | Sum.inl (i, _) => -foamCell y [] (.rungDot (upStep i)) []
  | Sum.inr (Sum.inl (i, j, _)) => pass y [] (upStep i) (upStep j) []
  | Sum.inr (Sum.inr (Sum.inl (i, _))) => foamCell y [] (.create (downStep i)) []
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, _)))) => foamCell y [] (.annihilate (upStep i)) []
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr e))) => invImage y e

/-- The image of a layer over the labels `x`. -/
def layerImage (x : Option (Labels m)) (l : Layer (Step m) (AGen m)) : Cell m :=
  whisk ℤ (singles l.1) (singles l.2.2) (genImage (wordAct Rung.act (singles l.2.2) x) l.2.1)

/-- The image of a combination of diagrams over the labels `x`. -/
def foamImage (x : Option (Labels m)) : ACell m →ₐ[ℤ] Cell m :=
  FreeAlgebra.lift ℤ (layerImage x)

variable {x y : Option (Labels m)} {u v : List (Step m)}

/-- The image of one layer. -/
theorem foamImage_ι (l : Layer (Step m) (AGen m)) :
    foamImage x (FreeAlgebra.ι ℤ l) = layerImage x l :=
  FreeAlgebra.lift_ι_apply _ _

/-- Thin rungs of a concatenation. -/
theorem singles_append (u v : List (Step m)) : singles (u ++ v) = singles u ++ singles v :=
  List.map_append ..

section Gens

open KacMoody

variable (lam : Fin (m - 1) → ℤ) (i j : Fin (m - 1))

/-- The image of a dot. -/
theorem foamImage_dot :
    foamImage x (gen ℤ (slRoot m) lam u (Gen.dot i) v) =
      -foamCell x (singles u) (.rungDot (upStep i)) (singles v) := by
  rw [gen, foamImage_ι, layerImage]
  simp only [Gen.dot, genImage, map_neg, whisk_foamCell, List.append_nil, List.nil_append]

/-- The image of a crossing. -/
theorem foamImage_cross :
    foamImage x (gen ℤ (slRoot m) lam u (Gen.cross i j) v) =
      pass x (singles u) (upStep i) (upStep j) (singles v) := by
  rw [gen, foamImage_ι, layerImage]
  simp only [Gen.cross, genImage, whisk_pass, List.append_nil, List.nil_append]

/-- The image of a unit. -/
theorem foamImage_unit :
    foamImage x (gen ℤ (slRoot m) lam u (Gen.unit i) v) =
      foamCell x (singles u) (.create (downStep i)) (singles v) := by
  rw [gen, foamImage_ι, layerImage]
  simp only [Gen.unit, genImage, whisk_foamCell, List.append_nil, List.nil_append]

/-- The image of a counit. -/
theorem foamImage_counit :
    foamImage x (gen ℤ (slRoot m) lam u (Gen.counit i) v) =
      foamCell x (singles u) (.annihilate (upStep i)) (singles v) := by
  rw [gen, foamImage_ι, layerImage]
  simp only [Gen.counit, genImage, whisk_foamCell, List.append_nil, List.nil_append]

/-- The image of a further generator. -/
theorem foamImage_extra (e : InvGen (slCoroot m)) :
    foamImage x (FreeAlgebra.ι ℤ (([] : List (Step m)), (Gen.extra e : AGen m), ([] : List (Step m)))) =
      invImage x e := by
  rw [foamImage_ι, layerImage]
  simp only [Gen.extra, genImage, List.map_nil, wordAct_nil, whisk_nil]

/-- The image of the inverse of a sideways crossing. -/
theorem foamImage_psi :
    foamImage x (psi ℤ (slCoroot m) lam i j) =
      if i = j then sideways x (downStep i)
      else foamCell x [] (.exchange (downStep j) (upStep i)) [] := by
  rw [psi, foamImage_extra, invImage]

/-- The image of an entry ending at a digon. -/
theorem foamImage_phi (n : Fin (slCoroot m i lam).toNat) :
    foamImage x (phi ℤ (slCoroot m) lam i n) = digonCreate x (upStep i) n := by
  rw [phi, foamImage_extra, invImage]

/-- The image of an entry starting at a digon. -/
theorem foamImage_chi (n : Fin (-slCoroot m i lam).toNat) :
    foamImage x (chi ℤ (slCoroot m) lam i n) = digonAnnihilate x (downStep i) n := by
  rw [chi, foamImage_extra, invImage]

end Gens

/-- The two ends of the image of a generator. -/
theorem genImage_mem_cells (g : AGen m) :
    genImage y g ∈ foamCells y (singles (KacMoody.Gen.dom (KacMoody.invDom (slCoroot m)) g))
      (singles (KacMoody.Gen.cod (KacMoody.invCod (slCoroot m)) g)) := by
  have create_mem : ∀ a : Step m,
      foamCell y [] (.create a) [] ∈ foamCells y [] [.single a, .single a.reverse] :=
    fun a => foamCell_mem_of_eq rfl rfl
  have ann_mem : ∀ a : Step m,
      foamCell y [] (.annihilate a) [] ∈ foamCells y [.single a, .single a.reverse] [] :=
    fun a => foamCell_mem_of_eq rfl rfl
  rcases g with ⟨i, _⟩ | ⟨i, j, _⟩ | ⟨i, _⟩ | ⟨i, _⟩ | e
  · exact neg_mem (foamCell_mem_of_eq rfl rfl)
  · show pass y [] (upStep i) (upStep j) [] ∈ _
    unfold pass
    split_ifs with h
    · obtain rfl : i = j := congrArg Prod.snd h
      exact mergeSplit_mem_cells [] (upStep i) []
    · exact foamCell_mem_of_eq rfl rfl
  · exact create_mem (downStep i)
  · exact ann_mem (upStep i)
  rcases e with ⟨i, j, _⟩ | ⟨⟨i, _⟩, n⟩ | ⟨⟨i, _⟩, n⟩
  · show (if i = j then _ else _) ∈ _
    split_ifs with h
    · subst h
      exact sideways_mem_cells (downStep i)
    · exact foamCell_mem_of_eq rfl rfl
  · show digonCreate y (upStep i) n ∈ foamCells y [] [.single (upStep i), .single (downStep i)]
    rcases y with _ | ℓ
    · exact zero_mem _
    show (if _ then _ else _) ∈ _
    split_ifs
    · exact Submodule.smul_mem _ _ (mul_mem_cells (create_mem (upStep i))
        (foamCell_mem_of_eq (p := .rungDot (upStep i).reverse) rfl rfl))
    · exact neg_mem (Submodule.smul_mem _ _ (create_mem (upStep i)))
    · exact Submodule.smul_mem _ _ (create_mem (upStep i))
  · show digonAnnihilate y (downStep i) n ∈
      foamCells y [.single (downStep i), .single (upStep i)] []
    rcases y with _ | ℓ
    · exact zero_mem _
    show (if _ then _ else _) ∈ _
    split_ifs
    · exact Submodule.smul_mem _ _ (mul_mem_cells
        (foamCell_mem_of_eq (p := .rungDot (downStep i)) rfl rfl) (ann_mem (downStep i)))
    · exact neg_mem (Submodule.smul_mem _ _ (ann_mem (downStep i)))
    · exact Submodule.smul_mem _ _ (ann_mem (downStep i))

/-- The combinations of diagrams of Rouquier's generators over a weight. -/
abbrev aCells (lam : Fin (m - 1) → ℤ) (u v : List (Step m)) : Submodule ℤ (ACell m) :=
  cells ℤ (KacMoody.act (slRoot m)) (KacMoody.Gen.reg (KacMoody.invReg (slCoroot m)))
    (KacMoody.Gen.dom (KacMoody.invDom (slCoroot m)))
    (KacMoody.Gen.cod (KacMoody.invCod (slCoroot m))) lam u v

/-- The two ends of the image of a layer. -/
theorem layerImage_mem_cells (l : Layer (Step m) (AGen m)) :
    layerImage x l ∈ foamCells x
      (singles (l.1 ++ KacMoody.Gen.dom (KacMoody.invDom (slCoroot m)) l.2.1 ++ l.2.2))
      (singles (l.1 ++ KacMoody.Gen.cod (KacMoody.invCod (slCoroot m)) l.2.1 ++ l.2.2)) := by
  rw [singles_append, singles_append, singles_append, singles_append]
  exact whisk_mem_cells _ _ (genImage_mem_cells _)

/-- The image of a combination of diagrams goes between the ladders of its words. -/
theorem foamImage_mem_cells {lam : Fin (m - 1) → ℤ} {c : ACell m} (h : c ∈ aCells lam u v) :
    foamImage x c ∈ foamCells x (singles u) (singles v) := by
  induction h using Submodule.span_induction with
  | zero => simp
  | add c c' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul r c _ h => rw [map_smul]; exact Submodule.smul_mem _ r h
  | mem c hc =>
    obtain ⟨d, hd, rfl⟩ := hc
    induction d generalizing u with
    | nil =>
      rw [isDiag_nil_iff] at hd
      subst hd
      rw [List.map_nil, List.prod_nil, map_one]
      exact one_mem_cells _ _
    | cons l d ih =>
      obtain ⟨-, -, rfl, hd'⟩ := isDiag_cons_iff.1 hd
      rw [List.map_cons, List.prod_cons, map_mul, foamImage_ι]
      exact mul_mem_cells (layerImage_mem_cells l) (ih hd')

/-- Writing letters around a combination of diagrams writes thin rungs around its image. -/
theorem foamImage_whisk (u v : List (Step m)) (c : ACell m) :
    foamImage x (whisk ℤ u v c) =
      whisk ℤ (singles u) (singles v) (foamImage (wordAct Rung.act (singles v) x) c) := by
  have h : (foamImage x).comp (whisk ℤ u v) =
      (whisk ℤ (singles u) (singles v)).comp (foamImage (wordAct Rung.act (singles v) x)) := by
    refine FreeAlgebra.hom_ext (funext fun l => ?_)
    simp only [Function.comp_apply, AlgHom.comp_apply]
    rw [whisk_ι, foamImage_ι, foamImage_ι, layerImage, layerImage, whisk_whisk]
    simp only [singles_append, wordAct_append]
  exact AlgHom.congr_fun h c

/-- The labels have the differences of the weight, if they are not the zero object. -/
def IsOver (x : Option (Labels m)) (lam : Fin (m - 1) → ℤ) : Prop :=
  ∀ ℓ, x = some ℓ → ∀ i, (upStep i).gap ℓ = lam i

/-- Thin rungs change the differences of the labels as the letters change the weight. -/
theorem IsOver.wordAct {lam : Fin (m - 1) → ℤ} (h : IsOver x lam) (v : List (Step m)) :
    IsOver (wordAct Rung.act (singles v) x)
      (PresentedBicategory.wordAct (KacMoody.act (slRoot m)) v lam) := by
  induction v with
  | nil => exact h
  | cons a v ih =>
    intro ℓ' hℓ' i
    change (Rung.single a).act (PresentedBicategory.wordAct Rung.act (singles v) x) = some ℓ' at hℓ'
    rcases hv : PresentedBicategory.wordAct Rung.act (singles v) x with _ | μ
    · rw [hv] at hℓ'
      simp at hℓ'
    · rw [hv] at hℓ'
      rw [Step.gap_act hℓ', ih μ hv i, Step.gapChange_single, wordAct_cons, KacMoody.act]
      simp [slRoot, QuantumGroup.glCartan, QuantumGroup.CartanDatum.typeA,
        QuantumGroup.CartanDatum.ofSymm, CartanMatrix.A, Fin.ext_iff]
      split_ifs <;> omega

variable [FoamRelations m]

omit [FoamRelations m] in
/-- Foams go between ladders that reach the same labels. -/
theorem eq_zero_of_wordAct_ne {s t : List (Rung m)} {c : Cell m} (hc : c ∈ foamCells x s t)
    (h : wordAct Rung.act s x ≠ wordAct Rung.act t x) : c = 0 := by
  induction hc using Submodule.span_induction with
  | zero => rfl
  | add _ _ _ _ h h' => rw [h, h', add_zero]
  | smul r _ _ h => rw [h]; exact smul_zero r
  | mem c hc =>
    obtain ⟨d, hd, -⟩ := hc
    exact absurd hd.wordAct_eq h

/-- The interchange law is kept. -/
theorem foamImage_exch_mem {lam : Fin (m - 1) → ℤ} {c : ACell m}
    (h : c ∈ exch ℤ (KacMoody.act (slRoot m)) (KacMoody.Gen.reg (KacMoody.invReg (slCoroot m)))
      (KacMoody.Gen.dom (KacMoody.invDom (slCoroot m)))
      (KacMoody.Gen.cod (KacMoody.invCod (slCoroot m))) lam u v) :
    foamImage x c ∈ foamIdeal x (singles u) (singles v) := by
  obtain ⟨p, g, q, g', r, hd, -, rfl⟩ := h
  obtain ⟨-, -, rfl, hd'⟩ := isDiag_cons_iff.1 hd
  obtain ⟨-, -, -, hv⟩ := isDiag_cons_iff.1 hd'
  rw [isDiag_nil_iff] at hv
  subst hv
  set D := KacMoody.Gen.dom (KacMoody.invDom (slCoroot m)) g'
  set C := KacMoody.Gen.cod (KacMoody.invCod (slCoroot m)) g'
  set P := KacMoody.Gen.dom (KacMoody.invDom (slCoroot m)) g
  set Q := KacMoody.Gen.cod (KacMoody.invCod (slCoroot m)) g
  have hM : layerImage x ([], g', r) ∈ foamCells x (singles (D ++ r)) (singles (C ++ r)) :=
    layerImage_mem_cells (x := x) ([], g', r)
  have hL : ∀ w : List (Step m), layerImage x (w, g', r) =
      whisk ℤ (singles w) [] (layerImage x ([], g', r)) := fun w => by
    simp only [layerImage, whisk_whisk, List.map_nil, List.append_nil]
  simp only [map_sub, map_mul, foamImage_ι]
  by_cases hw : wordAct Rung.act (singles (D ++ r)) x = wordAct Rung.act (singles (C ++ r)) x
  swap
  · rw [hL (p ++ _ ++ q), hL (p ++ P ++ q), eq_zero_of_wordAct_ne hM hw]
    simp
  have hR : ∀ w, wordAct Rung.act (singles w) x = wordAct Rung.act (singles (D ++ r)) x →
      layerImage x (p, g, q ++ w) = whisk ℤ [] (singles w)
        (layerImage (wordAct Rung.act (singles (D ++ r)) x) (p, g, q)) := fun w hw' => by
    rw [← hw']
    simp only [layerImage, whisk_whisk, List.nil_append, singles_append, wordAct_append]
  have hN : layerImage (wordAct Rung.act (singles (D ++ r)) x) (p, g, q) ∈
      foamCells (wordAct Rung.act (singles (D ++ r)) x) (singles (p ++ P ++ q))
        (singles (p ++ Q ++ q)) := layerImage_mem_cells (p, g, q)
  have := exchange_mem_ideal (R := FoamRelations.rel) hM hN
  rw [List.append_assoc q, List.append_assoc q, hR _ rfl, hR _ hw.symm, hL (p ++ Q ++ q),
    hL (p ++ P ++ q)]
  simp only [List.map_append, List.append_assoc] at this ⊢
  exact this

/-- **If the image keeps the relations, it keeps what follows from them.** -/
theorem foamImage_mem_foamIdeal_of
    (hR : ∀ (y : Option (Labels m)) (mu : Fin (m - 1) → ℤ), IsOver y mu → ∀ s t ρ,
      ρ ∈ KacMoody.coreRel ℤ (slRoot m) (slQ ℤ m) mu s t ∪
        KacMoody.invRel ℤ (slRoot m) (slCoroot m) mu s t →
      ρ ∈ aCells mu s t → foamImage y ρ ∈ foamIdeal y (singles s) (singles t))
    {lam : Fin (m - 1) → ℤ} (hx : IsOver x lam) {c : ACell m}
    (hc : c ∈ KacMoody.A.rel (slRoot m) (slCoroot m) ℤ (slQ ℤ m) lam u v) :
    foamImage x c ∈ foamIdeal x (singles u) (singles v) := by
  induction hc using Submodule.span_induction with
  | zero => simp
  | add c c' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul r c _ h => rw [map_smul]; exact Submodule.smul_mem _ r h
  | mem c hc =>
    obtain ⟨p, q, s, t, ρ, α, β, hρ, hρc, hα, hβ, rfl⟩ := hc
    have hρ' : foamImage (PresentedBicategory.wordAct Rung.act (singles q) x) ρ ∈
        foamIdeal (PresentedBicategory.wordAct Rung.act (singles q) x) (singles s) (singles t) :=
      hρ.elim (fun h => hR _ _ (hx.wordAct q) s t ρ h hρc) foamImage_exch_mem
    rw [map_mul, map_mul, foamImage_whisk]
    refine mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' (foamImage_mem_cells hα) ?_)
      (foamImage_mem_cells hβ)
    rw [singles_append, singles_append, singles_append, singles_append]
    exact whisk_mem_ideal _ _ hρ'

end FoamCat.Sl2
