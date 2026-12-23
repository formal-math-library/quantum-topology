/-
Complexes made of blocks of one colour.
-/
import Canon.FoamCategories.RickardComplex
import Canon.Lemmas.FoamCategories.Invariance.FarExchange
import Canon.Lemmas.FoamCategories.Invariance.KilledWeights
import Mathlib.Algebra.Homology.HomotopyCategory.Shift

/-!
# Complexes of blocks of one colour

The non-zero terms of a Rickard complex are images of idempotents on two blocks of one colour, and
its differentials are given, whatever the weights outside, by families of spans that pass strands
of distant colours.  Such a pattern is a `FoamCat.BlockShape`, a complex of that pattern between
two weights has a `FoamCat.BlockModel`, and both survive the shifts of both gradings.

## Main results

* `FoamCat.rickardShape`, `FoamCat.rickardInvShape`: the patterns of the Rickard complexes.
* `FoamCat.rickardComplexModel`, `FoamCat.rickardComplexInvModel`: the complexes have them.
* `FoamCat.BlockModel.shift`: shifted complexes have the shifted patterns.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)

/-- A pattern of sequences of divided powers of one colour in the degrees of a complex, with
families of spans from each degree to the next that pass strands of distant colours. -/
structure BlockShape (i : I) where
  /-- The sequence in a degree. -/
  word : ℤ → List (ℤˣ × I × ℕ)
  /-- The grading shift in a degree. -/
  qShift : ℤ → ℤ
  /-- The degrees of the non-zero terms. -/
  live : ℤ → Prop
  /-- The spans out of a degree, at every weight. -/
  span : ℤ → X → PreCell k (Letter I) (Gen I X (LeftGen I X))
  /-- The sequences have the colour `i`. -/
  colour : ∀ p, ∀ t ∈ word p, t.2.1 = i
  /-- The spans lead from one sequence to the next. -/
  mem : ∀ p q, p + 1 = q → live p → live q → ∀ μ, span p μ ∈ cells k (act α) (Gen.reg leftReg)
    (Gen.dom leftDom) (Gen.cod leftCod) μ (plainWord (word p)) (plainWord (word q))
  /-- The spans pass strands of distant colours. -/
  passes : ∀ p q, p + 1 = q → live p → live q → ∀ (a : X) (l : Letter I), IsFarPair Q i l.2 →
    CellPasses α (relU α h Q c) a (span p) (plainWord (word p)) (plainWord (word q)) l

variable [Fact (IsBubbleCompatible α h Q c)] (C : QuantumGroup.CartanDatum I)
  (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

/-- The completed category of 1-morphisms between two weights. -/
abbrev UdotHom (x y : X) : Type _ :=
  letI := U.grading k α h Q c C hα hQ0 hQ
  Idempotents.Karoubi (Mat_ ((Shifted.mk (U.obj k α h Q c x) : Shifted (U k α h Q c)) ⟶
    Shifted.mk (U.obj k α h Q c y)))

variable {k α h Q c C hα hQ0 hQ}

/-- A complex from `x` to `y` has the pattern `S`: its terms are the products of the pattern, or
zero, and its differentials have the spans of the pattern at `x` as entries. -/
structure BlockModel {i : I} (S : BlockShape k α h Q c i) (x y : X)
    (K : CochainComplex (UdotHom k α h Q c C hα hQ0 hQ x y) ℤ) where
  /-- The sequences lead from `x` to `y`. -/
  weight : ∀ p, S.live p → x + QuantumGroup.Udot.wtDiv α (S.word p) = y
  /-- The non-zero terms. -/
  iso : ∀ p (hp : S.live p), K.X p ≅
    U.divPowObj k α h Q c C hα hQ0 hQ (S.word p) x y (weight p hp) (S.qShift p)
  /-- The other terms are zero. -/
  isZero : ∀ p, ¬ S.live p → Limits.IsZero (K.X p)
  /-- The entries of the differentials. -/
  entry : ∀ p q (hpq : p + 1 = q) (hp : S.live p) (hq : S.live q),
    divEntry ((iso p hp).inv ≫ K.d p q ≫ (iso q hq).hom) =
      cell (seqHom (relU α h Q c) (S.word p) x y (weight p hp))
        (seqHom (relU α h Q c) (S.word q) x y (weight q hq)) (S.span p x)
        (S.mem p q hpq hp hq x)

variable (α h Q c)

omit [Fact (IsBubbleCompatible α h Q c)] in
/-- A sandwich of spans is a span. -/
theorem sandwichFamily_mem {W W₁ : List (ℤˣ × I × ℕ)}
    {D : X → PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hD : ∀ μ, D μ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) μ
      (plainWord W) (plainWord W₁)) (μ : X) :
    sandwichFamily (α := α) W W₁ D μ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) μ (plainWord W) (plainWord W₁) :=
  mul_mem_cells (mul_mem_cells (seqIdem_mem_cells μ W []) (hD μ)) (seqIdem_mem_cells μ W₁ [])

/-- The pattern of `T_i 1_λ` for `⟨h_i, λ⟩ = m`, its cups scaled by `r`. -/
def rickardShape (C : QuantumGroup.CartanDatum I) (i : I) (m : ℤ) (r : ℕ → k) :
    BlockShape k α h Q c i where
  word p := twoBlock (rickardSign m) i (m.natAbs + p.toNat) p.toNat
  qShift p := -((C.d i : ℤ) * p.toNat)
  live p := 0 ≤ p
  span p := sandwichFamily (α := α) (twoBlock (rickardSign m) i (m.natAbs + p.toNat) p.toNat)
    (twoBlock (rickardSign m) i (m.natAbs + p.toNat + 1) (p.toNat + 1))
    fun μ => r p.toNat • cupDiagram k α μ (rickardSign m) i (m.natAbs + p.toNat) p.toNat
  colour p := by simp [twoBlock]
  mem p q hpq hp _ μ := by
    obtain rfl := hpq
    rw [Int.toNat_add hp zero_le_one, Int.toNat_one, ← add_assoc]
    exact sandwichFamily_mem α (fun ν => Submodule.smul_mem _ _ (by
      simpa only [plainWord_twoBlock] using cupDiagram_mem_cells ν _ i _ _)) μ
  passes p q hpq hp _ a l hl := by
    obtain rfl := hpq
    rw [Int.toNat_add hp zero_le_one, Int.toNat_one, ← add_assoc]
    exact cellPasses_sandwichFamily (h := h) (c := c) (by simp [twoBlock, hl])
      (by simp [twoBlock, hl])
      (((cellPasses_cupDiagram (h := h) (c := c) hl _ _ _).smul _).congr
        (plainWord_twoBlock ..).symm (plainWord_twoBlock ..).symm)

/-- The pattern of `T_i^{-1} 1_λ` for `⟨h_i, λ⟩ = m`, its caps scaled by `r`. -/
def rickardInvShape (C : QuantumGroup.CartanDatum I) (i : I) (m : ℤ) (r : ℕ → k) :
    BlockShape k α h Q c i where
  word p := twoBlock (rickardInvSign m) i (-p).toNat (m.natAbs + (-p).toNat)
  qShift p := (C.d i : ℤ) * (-p).toNat
  live p := p ≤ 0
  span p := sandwichFamily (α := α)
    (twoBlock (rickardInvSign m) i ((-(p + 1)).toNat + 1) (m.natAbs + (-(p + 1)).toNat + 1))
    (twoBlock (rickardInvSign m) i (-(p + 1)).toNat (m.natAbs + (-(p + 1)).toNat))
    fun μ => r (m.natAbs + (-(p + 1)).toNat) • capDiagram k α μ (rickardInvSign m) i
      (-(p + 1)).toNat (m.natAbs + (-(p + 1)).toNat)
  colour p := by simp [twoBlock]
  mem p q hpq _ hq μ := by
    obtain rfl := hpq
    rw [show (-p).toNat = (-(p + 1)).toNat + 1 by omega, ← add_assoc]
    exact sandwichFamily_mem α (fun ν => Submodule.smul_mem _ _ (by
      simpa only [plainWord_twoBlock] using capDiagram_mem_cells ν _ i _ _)) μ
  passes p q hpq _ hq a l hl := by
    obtain rfl := hpq
    rw [show (-p).toNat = (-(p + 1)).toNat + 1 by omega, ← add_assoc]
    exact cellPasses_sandwichFamily (h := h) (c := c) (by simp [twoBlock, hl])
      (by simp [twoBlock, hl])
      (((cellPasses_capDiagram (h := h) (c := c) hl _ _ _).smul _).congr
        (plainWord_twoBlock ..).symm (plainWord_twoBlock ..).symm)

/-- The scalars of the cups of `T_i 1_λ`. -/
def cupScalars (i : I) (lam : X) (b : ℕ) : k :=
  cupScale c (rickardSign (h i lam)) i
    (wordAct (act α) (List.replicate b (-rickardSign (h i lam), i)) lam)

/-- The scalars of the caps of `T_i^{-1} 1_λ`. -/
def capScalars (i : I) (lam : X) (b : ℕ) : k :=
  capScale c (rickardInvSign (h i lam)) i
    (wordAct (act α) (List.replicate b (-rickardInvSign (h i lam), i)) lam)

variable {α h Q c}

variable (C hα hQ0 hQ) in
/-- The Rickard complex has its pattern. -/
def rickardComplexModel (i : I) (lam : X) :
    BlockModel (rickardShape (Q := Q) (c := c) α h C i (h i lam) (cupScalars α h c i lam)) lam
      (lam - h i lam • α i) (rickardComplex k α h Q c C hα hQ0 hQ i lam) where
  weight _ _ := add_wtDiv_twoBlock α h (rickardSign_mul _ _)
  iso
    | .ofNat _, _ => Iso.refl _
    | .negSucc _, hp => absurd hp (Int.negSucc_not_nonneg _).1
  isZero
    | .ofNat _, hp => absurd (Int.natCast_nonneg _) hp
    | .negSucc _, _ => isZero_reflectZero k α h Q c C hα hQ0 hQ i lam
  entry := by
    rintro (s | s) q rfl hp _
    · have hd := CochainComplex.of_d (rickardTerm k α h Q c C hα hQ0 hQ i lam)
        (rickardDiff k α h Q c C hα hQ0 hQ i lam) (Int.ofNat s)
      rw [show (rickardComplex k α h Q c C hα hQ0 hQ i lam).d (Int.ofNat s) (Int.ofNat s + 1) =
        rickardDiff k α h Q c C hα hQ0 hQ i lam (Int.ofNat s) from hd]
      change divEntry (𝟙 _ ≫ rickardDiff k α h Q c C hα hQ0 hQ i lam (Int.ofNat s) ≫ 𝟙 _) = _
      erw [Category.id_comp, Category.comp_id]
      change blocksCup k α h Q c (rickardSign (h i lam)) i lam ((h i lam).natAbs + s) s
        (rickardSign_mul _ s) = _
      exact divIdem_comp_cell_comp_divIdem (R := relU α h Q c) (α := α) (lam := lam)
        (W := twoBlock (rickardSign (h i lam)) i ((h i lam).natAbs + s) s)
        (W₁ := twoBlock (rickardSign (h i lam)) i ((h i lam).natAbs + s + 1) (s + 1))
        (D := fun μ => cupScalars α h c i lam s •
          cupDiagram k α μ (rickardSign (h i lam)) i ((h i lam).natAbs + s) s) _ _ _ _
    · exact absurd hp (Int.negSucc_not_nonneg _).1

variable (C hα hQ0 hQ) in
/-- The inverse Rickard complex has its pattern. -/
def rickardComplexInvModel (i : I) (lam : X) :
    BlockModel (rickardInvShape (Q := Q) (c := c) α h C i (h i lam) (capScalars α h c i lam)) lam
      (lam - h i lam • α i) (rickardComplexInv k α h Q c C hα hQ0 hQ i lam) where
  weight _ _ := add_wtDiv_twoBlock α h (rickardInvSign_mul _ _)
  iso
    | .ofNat 0, _ => Iso.refl _
    | .ofNat (n + 1), hp => absurd hp (show ¬ (Int.ofNat (n + 1) ≤ 0) by simp)
    | .negSucc _, _ => Iso.refl _
  isZero
    | .ofNat 0, hp => absurd (le_refl (0 : ℤ)) hp
    | .ofNat (_ + 1), _ => isZero_reflectZero k α h Q c C hα hQ0 hQ i lam
    | .negSucc _, hp => absurd (Int.negSucc_lt_zero _).le hp
  entry := by
    rintro (s | s) q rfl hp hq
    · exact absurd hq (show ¬ (Int.ofNat s + 1 ≤ 0) by simp)
    · let _ := U.grading k α h Q c C hα hQ0 hQ
      have hd := CochainComplex.of_d (rickardInvTerm k α h Q c C hα hQ0 hQ i lam)
        (rickardInvDiff k α h Q c C hα hQ0 hQ i lam) (Int.negSucc s)
      rw [show (rickardComplexInv k α h Q c C hα hQ0 hQ i lam).d (Int.negSucc s)
          (Int.negSucc s + 1) = rickardInvDiff k α h Q c C hα hQ0 hQ i lam (Int.negSucc s) from hd]
      rcases s with - | s
      · change divEntry (𝟙 _ ≫ rickardInvDiff k α h Q c C hα hQ0 hQ i lam (Int.negSucc 0) ≫ 𝟙 _) = _
        erw [Category.id_comp, Category.comp_id]
        change blocksCap k α h Q c (rickardInvSign (h i lam)) i lam 0 (h i lam).natAbs
          (rickardInvSign_mul _ 0) = _
        exact divIdem_comp_cell_comp_divIdem (R := relU α h Q c) (α := α) (lam := lam)
          (W := twoBlock (rickardInvSign (h i lam)) i (0 + 1) ((h i lam).natAbs + 0 + 1))
          (W₁ := twoBlock (rickardInvSign (h i lam)) i 0 ((h i lam).natAbs + 0))
          (D := fun μ => capScalars α h c i lam ((h i lam).natAbs + 0) •
            capDiagram k α μ (rickardInvSign (h i lam)) i 0 ((h i lam).natAbs + 0)) _ _ _ _
      · change divEntry (𝟙 _ ≫
          rickardInvDiff k α h Q c C hα hQ0 hQ i lam (Int.negSucc (s + 1)) ≫ 𝟙 _) = _
        erw [Category.id_comp, Category.comp_id]
        change blocksCap k α h Q c (rickardInvSign (h i lam)) i lam (s + 1)
          ((h i lam).natAbs + (s + 1)) (rickardInvSign_mul _ (s + 1)) = _
        exact divIdem_comp_cell_comp_divIdem (R := relU α h Q c) (α := α) (lam := lam)
          (W := twoBlock (rickardInvSign (h i lam)) i (s + 1 + 1) ((h i lam).natAbs + (s + 1) + 1))
          (W₁ := twoBlock (rickardInvSign (h i lam)) i (s + 1) ((h i lam).natAbs + (s + 1)))
          (D := fun μ => capScalars α h c i lam ((h i lam).natAbs + (s + 1)) •
            capDiagram k α μ (rickardInvSign (h i lam)) i (s + 1) ((h i lam).natAbs + (s + 1)))
          _ _ _ _

section Distant

variable {i : I} {lam mu : X} {V : List (ℤˣ × I × ℕ)}
  (hd : ∀ t ∈ V, IsDistant Q C i t.2.1) (hV : lam + QuantumGroup.Udot.wtDiv α V = mu)

omit [Fact (IsBubbleCompatible α h Q c)] in
include hα hd hV in
/-- The pairing with a coroot does not change along distant colours. -/
theorem apply_eq_of_isDistant : h i mu = h i lam := by
  subst hV
  rw [map_add, add_eq_left, QuantumGroup.Udot.wtDiv, map_list_sum]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
  rw [map_zsmul, hα, (hd t ht).cartan_eq, smul_zero]

include hα hd hV in
/-- The pattern of `T_i` does not change along distant colours. -/
theorem rickardShape_eq_of_isDistant :
    (rickardShape α h Q c C i (h i mu) (cupScalars α h c i mu) : BlockShape k α h Q c i) =
      rickardShape α h Q c C i (h i lam) (cupScalars α h c i lam) := by
  have hr : cupScalars α h c i mu = (cupScalars α h c i lam : ℕ → k) := funext fun b => by
    unfold cupScalars
    rw [apply_eq_of_isDistant (hα := hα) hd hV]
    exact congrArg Units.val
      (cupScale_add_wtDiv hα (Fact.out : IsBubbleCompatible α h Q c) _ b hV hd)
  rw [hr, apply_eq_of_isDistant (hα := hα) hd hV]

include hα hd hV in
/-- The pattern of `T_i^{-1}` does not change along distant colours. -/
theorem rickardInvShape_eq_of_isDistant :
    (rickardInvShape α h Q c C i (h i mu) (capScalars α h c i mu) : BlockShape k α h Q c i) =
      rickardInvShape α h Q c C i (h i lam) (capScalars α h c i lam) := by
  have hr : capScalars α h c i mu = (capScalars α h c i lam : ℕ → k) := funext fun b => by
    unfold capScalars
    rw [apply_eq_of_isDistant (hα := hα) hd hV]
    exact congrArg Units.val
      (capScale_add_wtDiv hα (Fact.out : IsBubbleCompatible α h Q c) _ b hV hd)
  rw [hr, apply_eq_of_isDistant (hα := hα) hd hV]

end Distant

section Shift

variable {i : I} {x y : X} {S : BlockShape k α h Q c i}
  {K : CochainComplex (UdotHom k α h Q c C hα hQ0 hQ x y) ℤ}

omit [Fact (IsBubbleCompatible α h Q c)] in
/-- The pattern of a complex shifted by `[l]` and `{t}`. -/
def BlockShape.shift (S : BlockShape k α h Q c i) (l t : ℤ) : BlockShape k α h Q c i where
  word p := S.word (p + l)
  qShift p := S.qShift (p + l) + t
  live p := S.live (p + l)
  span p μ := (((l.negOnePow : ℤˣ) : ℤ) : k) • S.span (p + l) μ
  colour p := S.colour (p + l)
  mem p q hpq hp hq μ := Submodule.smul_mem _ _ (S.mem (p + l) (q + l) (by omega) hp hq μ)
  passes p q hpq hp hq a l' hl' :=
    (S.passes (p + l) (q + l) (by omega) hp hq a l' hl').smul _

section Congr

variable {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B] {a b : B}
  {f g : a ⟶ b} {e : f ⟶ f} {e' : g ⟶ g} {he : e ≫ e = e} {hd : e ∈ Grading.deg f f 0}
  {he' : e' ≫ e' = e'} {hd' : e' ∈ Grading.deg g g 0} {r r' r₁ r₁' : ℤ}

/-- Images of one idempotent with equal shifts are isomorphic. -/
def idemObjShiftIso (hr : r = r') :
    Shifted.idemObj f r e he hd ≅ Shifted.idemObj f r' e he hd :=
  eqToIso (by rw [hr])

omit [Fact (IsBubbleCompatible α h Q c)] in
/-- Changing shifts along equalities keeps the entries of multiples. -/
theorem singleEntry_idemObjShiftIso (hr : r = r') (hr₁ : r₁ = r₁') (z : ℤ)
    (ψ : Shifted.idemObj f r e he hd ⟶ Shifted.idemObj g r₁ e' he' hd') :
    singleEntry ((idemObjShiftIso hr).inv ≫ (z • ψ) ≫ (idemObjShiftIso hr₁).hom) =
      z • singleEntry ψ := by
  subst hr hr₁
  simp only [idemObjShiftIso, eqToIso_refl, Iso.refl_inv, Iso.refl_hom, Category.id_comp,
    Category.comp_id]
  exact map_zsmul (AddMonoidHom.mk' (fun φ : Shifted.idemObj f r e he hd ⟶
    Shifted.idemObj g r₁ e' he' hd' => singleEntry φ) singleEntry_add) z ψ

omit [Fact (IsBubbleCompatible α h Q c)] in
/-- The entry of a translated multiple of a morphism is the multiple of its entry, in any graded
bicategory. -/
theorem singleEntry_translate (t : ℤ) (hr : r + t = r') (hr₁ : r₁ + t = r₁') (z : ℤ)
    (φ : Shifted.idemObj f r e he hd ⟶ Shifted.idemObj g r₁ e' he' hd') :
    letI T : ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b) ⥤
        ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b) :=
      { obj := fun f => Shifted.Hom.mk f.hom (f.shift + t)
        map := fun η => ⟨η.1, Grading.mem_of_eq (by ring) η.2⟩ }
    haveI : T.Additive := additive_translate t
    singleEntry (he := he) (hd := hd) (he' := he') (hd' := hd') ((idemObjShiftIso hr).inv ≫
        (z • (((Idempotents.functorExtension₂ _ _).obj T.mapMat_).map φ :
          Shifted.idemObj f (r + t) e he hd ⟶ Shifted.idemObj g (r₁ + t) e' he' hd')) ≫
        (idemObjShiftIso hr₁).hom) = z • singleEntry φ :=
  singleEntry_idemObjShiftIso hr hr₁ z _

end Congr

variable (C hα hQ0 hQ) in
/-- Translating a product of divided powers adds to its shift. -/
def translateIso (W : List (ℤˣ × I × ℕ)) (hW : x + QuantumGroup.Udot.wtDiv α W = y) (s t : ℤ) :
    (U.completedShift k α h Q c C hα hQ0 hQ x y t).obj
        (U.divPowObj k α h Q c C hα hQ0 hQ W x y hW s) ≅
      U.divPowObj k α h Q c C hα hQ0 hQ W x y hW (s + t) :=
  letI := U.grading k α h Q c C hα hQ0 hQ
  idemObjShiftIso (f := U.word k α h Q c W x y hW) (e := U.divIdem k α h Q c W x y hW)
    (he := U.divIdem_comp_self k α h Q c hQ0 W x y hW)
    (hd := U.divIdem_mem_deg k α h Q c C hα hQ0 hQ W x y hW) (add_assoc (divShift C W) s t)

variable {W W₁ : List (ℤˣ × I × ℕ)} {hW : x + QuantumGroup.Udot.wtDiv α W = y}
  {hW₁ : x + QuantumGroup.Udot.wtDiv α W₁ = y} {s s₁ t : ℤ}

/-- The entry of a translated multiple of a morphism is the multiple of its entry. -/
theorem divEntry_translate (z : ℤ) (φ : U.divPowObj k α h Q c C hα hQ0 hQ W x y hW s ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ W₁ x y hW₁ s₁) :
    divEntry ((translateIso C hα hQ0 hQ W hW s t).inv ≫
        (z • (U.completedShift k α h Q c C hα hQ0 hQ x y t).map φ) ≫
        (translateIso C hα hQ0 hQ W₁ hW₁ s₁ t).hom) =
      z • divEntry φ :=
  letI := U.grading k α h Q c C hα hQ0 hQ
  singleEntry_translate (f := U.word k α h Q c W x y hW) (g := U.word k α h Q c W₁ x y hW₁) t
    (add_assoc (divShift C W) s t) (add_assoc (divShift C W₁) s₁ t) z φ

omit [Fact (IsBubbleCompatible α h Q c)] in
/-- A differential of a shifted image of a complex, between given forms of its terms. -/
theorem shift_conj_d {A B : Type*} [Category A] [Category B] [Preadditive A] [Preadditive B]
    (F : A ⥤ B) [F.Additive] (L : CochainComplex A ℤ) (l p q : ℤ) {a₁ a₂ : A}
    (e : L.X (p + l) ≅ a₁) (e' : L.X (q + l) ≅ a₂) {b₁ b₂ : B} (f : F.obj a₁ ≅ b₁)
    (f' : F.obj a₂ ≅ b₂) :
    (F.mapIso e ≪≫ f).inv ≫
        ((shiftFunctor (CochainComplex B ℤ) l).obj
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L)).d p q ≫
        (F.mapIso e' ≪≫ f').hom =
      f.inv ≫ ((l.negOnePow : ℤ) • F.map (e.inv ≫ L.d (p + l) (q + l) ≫ e'.hom)) ≫ f'.hom := by
  simp only [Iso.trans_inv, Iso.trans_hom, Functor.mapIso_inv, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc, Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  rw [show ((shiftFunctor (CochainComplex B ℤ) l).obj
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L)).d p q =
      (l.negOnePow : ℤ) • F.map (L.d (p + l) (q + l)) from rfl]
  erw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Preadditive.comp_zsmul]
  rfl

/-- A shifted complex has the shifted pattern. -/
def BlockModel.shift (M : BlockModel S x y K) (l t : ℤ) :
    BlockModel (S.shift l t) x y
      ((shiftFunctor (CochainComplex (UdotHom k α h Q c C hα hQ0 hQ x y) ℤ) l).obj
        (((U.completedShift k α h Q c C hα hQ0 hQ x y t).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K)) where
  weight p := M.weight (p + l)
  iso p hp := (U.completedShift k α h Q c C hα hQ0 hQ x y t).mapIso (M.iso (p + l) hp) ≪≫
    translateIso C hα hQ0 hQ (S.word (p + l)) (M.weight (p + l) hp) (S.qShift (p + l)) t
  isZero p hp := Functor.map_isZero (U.completedShift k α h Q c C hα hQ0 hQ x y t)
    (M.isZero (p + l) hp)
  entry p q hpq hp hq := by
    let _ := U.grading k α h Q c C hα hQ0 hQ
    refine (congrArg divEntry (shift_conj_d (U.completedShift k α h Q c C hα hQ0 hQ x y t) K l p q
      (M.iso (p + l) hp) (M.iso (q + l) hq)
      (translateIso C hα hQ0 hQ (S.word (p + l)) (M.weight (p + l) hp) (S.qShift (p + l)) t)
      (translateIso C hα hQ0 hQ (S.word (q + l)) (M.weight (q + l) hq) (S.qShift (q + l)) t))).trans
        ((divEntry_translate _ _).trans ?_)
    rw [M.entry (p + l) (q + l) (by omega) hp hq]
    exact (Int.cast_smul_eq_zsmul k _ _).symm.trans (cell_smul _ _).symm

end Shift

end FoamCat

end
