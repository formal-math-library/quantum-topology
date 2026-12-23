import Canon.Lemmas.DerivedGeometry.Cells.PolynomialExtension
import Canon.Lemmas.DerivedGeometry.ClosedSupport.KoszulCells
import Canon.Lemmas.LanglandsSpectral.SL.Dilatation.SplitQuotient

/-!
# The acyclic change in front of a Koszul cell

For a cycle `g` of degree zero of `A` the algebra `A[x, e]`, `d e = x + g`, is `A` up to an
acyclic surjection, and its quotient by the regular cycle `x` is the Koszul algebra `A[e]`,
`d e = g`, both split by linear maps.

## Main definitions and results

* `LanglandsSpectral.Dilatation.disc`: `A[x, e]`, with `discIncl`, `discVar`.
* `LanglandsSpectral.Dilatation.toKoszul`, `isSplitQuotient_toKoszul`: the quotient by `x`.
* `LanglandsSpectral.Dilatation.collapse`, `collapse_exists_primitive`: the acyclic surjection.
-/

universe u

open CategoryTheory DerivedGeometry CommDGAlgCat

noncomputable section

namespace LanglandsSpectral.Dilatation

variable {k : Type u} [CommRing k] [Algebra ℚ k] (A : CommDGAlgCat.{u} k)

attribute [local instance] CellExtension.order

/-- `A[x]`, with `x` a cycle of degree zero. -/
abbrev variableCell : CellExtension A :=
  CellExtension.withVariables A PUnit.{u + 1}

/-- The variable, as a cycle. -/
def variableX : zeroCycles (variableCell A).total :=
  ⟨(variableCell A).gen PUnit.unit, CellExtension.gen_mem_zeroCycles PUnit.unit⟩

variable {A}

omit [Algebra ℚ k] in
theorem mem_deg_zero {S : CommDGAlgCat.{u} k} (c : zeroCycles S) :
    c.1 ∈ S.obj.deg ((0 : ℕ) : ℤ) :=
  c.2.1

/-- The map out of `A[x]` given on `A` and on `x`. -/
def variableLift {S : CommDGAlgCat.{u} k} (φ : A ⟶ S) (c : zeroCycles S) :
    (variableCell A).total ⟶ S :=
  CellExtension.liftCycles (B := A) (fun _ : PUnit.{u + 1} => 0) (fun _ => 0)
    (fun _ => zero_mem _) (fun _ => map_zero _) φ (y := fun _ => c.1)
    (fun _ => mem_deg_zero c) fun _ => by rw [map_zero, c.2.2]

theorem incl_variableLift {S : CommDGAlgCat.{u} k} (φ : A ⟶ S) (c : zeroCycles S) :
    (variableCell A).incl ≫ variableLift φ c = φ :=
  CellExtension.incl_liftCycles (fun _ : PUnit.{u + 1} => 0) (fun _ => 0) _ _ φ _ _

theorem variableLift_X {S : CommDGAlgCat.{u} k} (φ : A ⟶ S) (c : zeroCycles S) :
    (variableLift φ c).hom.toAlgHom (variableX A).1 = c.1 :=
  CellExtension.liftCycles_gen (fun _ : PUnit.{u + 1} => 0) (fun _ => 0) _ _ φ
    (y := fun _ => c.1) _ _ PUnit.unit

theorem variableLift_ext {S : CommDGAlgCat.{u} k} {F F' : (variableCell A).total ⟶ S}
    (h₁ : (variableCell A).incl ≫ F = (variableCell A).incl ≫ F')
    (h₂ : F.hom.toAlgHom (variableX A).1 = F'.hom.toAlgHom (variableX A).1) : F = F' :=
  CellExtension.hom_ext h₁ fun _ => h₂

/-- The translation `x ↦ x + c`. -/
def translate (c : zeroCycles A) : (variableCell A).total ⟶ (variableCell A).total :=
  variableLift (variableCell A).incl (variableX A + zeroCyclesMap (variableCell A).incl c)

theorem translate_X (c : zeroCycles A) :
    (translate c).hom.toAlgHom (variableX A).1 =
      (variableX A).1 + (variableCell A).incl.hom.toAlgHom c.1 :=
  variableLift_X _ _

theorem translate_translate {c c' : zeroCycles A} (h : c + c' = 0) :
    translate c ≫ translate c' = 𝟙 _ := by
  have e : ∀ c : zeroCycles A, (variableCell A).incl ≫ translate c = (variableCell A).incl :=
    fun c => incl_variableLift _ _
  refine variableLift_ext (by rw [← Category.assoc, e, e, Category.comp_id]) ?_
  have hc : (translate c').hom.toAlgHom ((variableCell A).incl.hom.toAlgHom c.1) =
      (variableCell A).incl.hom.toAlgHom c.1 :=
    congrArg (fun F : A ⟶ (variableCell A).total => F.hom.toAlgHom c.1) (e c')
  show (translate c').hom.toAlgHom ((translate c).hom.toAlgHom (variableX A).1) = (variableX A).1
  rw [translate_X, map_add, translate_X, hc, add_assoc, ← map_add,
    show c'.1 + c.1 = 0 from (add_comm _ _).trans (congrArg Subtype.val h), map_zero, add_zero]

variable (A)

/-- `x ↦ x + c` as an isomorphism. -/
def translateIso (c : zeroCycles A) : (variableCell A).total ≅ (variableCell A).total where
  hom := translate c
  inv := translate (-c)
  hom_inv_id := translate_translate (add_neg_cancel c)
  inv_hom_id := translate_translate (neg_add_cancel c)

/-- The value at `x = 0`. -/
def evalZero : (variableCell A).total ⟶ A :=
  variableLift (𝟙 A) 0

/-- Division by the variable: the shift of coefficients. -/
def divideX : (variableCell A).total.obj.carrier →ₗ[k] (variableCell A).total.obj.carrier :=
  Finsupp.lsum k fun e : FreeExtension.Exponent (variableCell A).degree =>
    match e.1 PUnit.unit with
    | 0 => 0
    | r + 1 => FreeExtension.monomial A (variableCell A).degree (Finsupp.single PUnit.unit r)

/-- **`A` is the split quotient of `A[x]` by `x`.** -/
theorem isSplitQuotient_evalZero :
    IsSplitQuotient (evalZero A) (variableX A)
      (variableCell A).incl.hom.toAlgHom.toLinearMap (divideX A) := by
  let _ : LinearOrder PUnit.{u + 1} := (variableCell A).order
  let n := (variableCell A).degree
  let mon : ℕ → A.obj.carrier →ₗ[k] FreeExtension A n := fun r =>
    FreeExtension.monomial A n (Finsupp.single PUnit.unit r)
  let D : FreeExtension A n →ₗ[k] FreeExtension A n := divideX A
  let x : FreeExtension A n := FreeExtension.gen A n PUnit.unit
  let q : FreeExtension A n →ₐ[k] A.obj.carrier := (evalZero A).hom.toAlgHom
  have hall : ∀ e : PUnit.{u + 1} →₀ ℕ, e = Finsupp.single PUnit.unit (e PUnit.unit) :=
    fun e => Finsupp.ext fun ⟨⟩ => by simp
  have hmon : ∀ e a, ∃ r, FreeExtension.monomial A n e a = mon r a := fun e a =>
    ⟨e PUnit.unit, by conv_lhs => rw [hall e]⟩
  have hD₀ : ∀ a, D (mon 0 a) = 0 := fun a => by
    simp only [D, divideX, mon]
    rw [FreeExtension.monomial_coe ⟨_, CellExtension.isAllowed_withVariables _⟩]
    erw [Finsupp.lsum_single]
    simp
    rfl
  have hD : ∀ r a, D (mon (r + 1) a) = mon r a := fun r a => by
    simp only [D, divideX, mon]
    rw [FreeExtension.monomial_coe ⟨_, CellExtension.isAllowed_withVariables _⟩]
    erw [Finsupp.lsum_single]
    simp
    rfl
  have hx : ∀ r a, x * mon r a = mon (r + 1) a := fun r a => by
    simp only [x, mon, FreeExtension.gen]
    rw [FreeExtension.monomial_mul_monomial,
      show FreeExtension.crossing n (Finsupp.single PUnit.unit 1)
        (Finsupp.single PUnit.unit r) = 0 by simp [FreeExtension.crossing, n],
      ← Finsupp.single_add, add_comm 1 r]
    simp [n]
  have hq₀ : ∀ a, q (mon 0 a) = a := fun a => by
    simp only [mon, Finsupp.single_zero]
    exact congrArg (fun F : A ⟶ A => F.hom.toAlgHom a) (incl_variableLift (𝟙 A) 0)
  have hqx : q x = 0 := variableLift_X (𝟙 A) 0
  have hq : ∀ r a, q (mon (r + 1) a) = 0 := fun r a => by
    rw [← hx, map_mul, hqx, zero_mul]
  have hmem : ∀ {N : ℤ} {p : FreeExtension A n}, p ∈ FreeExtension.deg A n N →
      D p ∈ FreeExtension.deg A n N := fun {N p} hp => by
    refine FreeExtension.deg_induction (C := fun p => D p ∈ FreeExtension.deg A n N) hp
      (by rw [map_zero]; exact zero_mem _)
      (fun p p' hp hp' => by rw [map_add]; exact add_mem hp hp') fun e a ha => ?_
    obtain ⟨r, hr⟩ := hmon e a
    rw [hr]
    cases r with
    | zero => rw [hD₀]; exact zero_mem _
    | succ r => rw [hD]; exact FreeExtension.monomial_mem_deg ha (by simp [n, FreeExtension.weight])
  have hDx : ∀ p, D (x * p) = p := fun p => by
    induction p using FreeExtension.induction_homogeneous with
    | zero => simp
    | add p p' hp hp' => rw [mul_add, map_add, hp, hp']
    | mono e i a _ =>
      obtain ⟨r, hr⟩ := hmon e a
      rw [hr, hx, hD]
  have hdec : ∀ p, x * D p + FreeExtension.monomial A n 0 (q p) = p := fun p => by
    induction p using FreeExtension.induction_homogeneous with
    | zero => simp
    | add p p' hp hp' => rw [map_add, map_add, map_add, mul_add, add_add_add_comm, hp, hp']
    | mono e i a _ =>
      obtain ⟨r, hr⟩ := hmon e a
      rw [hr]
      cases r with
      | zero => rw [hD₀, hq₀, mul_zero, zero_add]; simp [mon]
      | succ r => rw [hD, hx, hq, map_zero, add_zero]
  exact ⟨hqx, fun hc => (variableCell A).incl.hom.map_mem hc, hmem,
    fun c => congrArg (fun F : A ⟶ A => F.hom.toAlgHom c) (incl_variableLift (𝟙 A) 0), hDx, hdec⟩

variable {A} (g : zeroCycles A)

/-- `x + g` in `A[x]`. -/
abbrev shifted : zeroCycles (variableCell A).total :=
  variableX A + zeroCyclesMap (variableCell A).incl g

/-- The cell `e` with `d e = x + g`. -/
abbrev discCell : CellExtension (variableCell A).total :=
  oneCell (shifted g).2.1 (shifted g).2.2

/-- `A[x, e]`, with `d e = x + g`. -/
abbrev disc : CommDGAlgCat.{u} k :=
  (discCell g).total

/-- The inclusion of `A`. -/
abbrev discIncl : A ⟶ disc g :=
  (variableCell A).incl ≫ (discCell g).incl

/-- The variable, in `A[x, e]`. -/
def discVar : zeroCycles (disc g) :=
  zeroCyclesMap (discCell g).incl (variableX A)

theorem evalZero_shifted : (evalZero A).hom.toAlgHom (shifted g).1 = g.1 := by
  show (evalZero A).hom.toAlgHom
    ((variableX A).1 + (variableCell A).incl.hom.toAlgHom g.1) = g.1
  rw [map_add, show (evalZero A).hom.toAlgHom (variableX A).1 = 0 from variableLift_X _ _,
    zero_add]
  exact congrArg (fun F : A ⟶ A => F.hom.toAlgHom g.1) (incl_variableLift (𝟙 A) 0)

/-- The quotient `A[x, e] ⟶ A[e]` by `x`. -/
def toKoszul : disc g ⟶ (oneCell g.2.1 g.2.2).total :=
  oneCellMap (evalZero A) (shifted g).2.1 (shifted g).2.2 g.2.1 g.2.2 (evalZero_shifted g)

theorem discIncl_toKoszul : discIncl g ≫ toKoszul g = (oneCell g.2.1 g.2.2).incl := by
  rw [Category.assoc, toKoszul, incl_oneCellMap, ← Category.assoc, evalZero, incl_variableLift,
    Category.id_comp]

/-- The section of `toKoszul`. -/
abbrev discSection : (oneCell g.2.1 g.2.2).total.obj.carrier →ₗ[k] (disc g).obj.carrier :=
  IsSplitQuotient.coeffMap (discCell g).degree (variableCell A).incl.hom.toAlgHom.toLinearMap

/-- Division by `x` in `A[x, e]`. -/
abbrev discDivide : (disc g).obj.carrier →ₗ[k] (disc g).obj.carrier :=
  IsSplitQuotient.coeffMap (discCell g).degree (divideX A)

/-- **`A[e]` is the split quotient of `A[x, e]` by `x`.** -/
theorem isSplitQuotient_toKoszul :
    IsSplitQuotient (toKoszul g) (discVar g) (discSection g) (discDivide g) :=
  IsSplitQuotient.oneCell (shifted g).2.1 (shifted g).2.2 g.2.1 g.2.2 (isSplitQuotient_evalZero A)
    (evalZero_shifted g)

/-- The value at `x = -g`. -/
def evalShifted : (variableCell A).total ⟶ A :=
  variableLift (𝟙 A) (-g)

theorem evalShifted_shifted : (evalShifted g).hom.toAlgHom (shifted g).1 = 0 := by
  show (evalShifted g).hom.toAlgHom
    ((variableX A).1 + (variableCell A).incl.hom.toAlgHom g.1) = 0
  rw [map_add, show (evalShifted g).hom.toAlgHom (variableX A).1 = -g.1 from variableLift_X _ _]
  exact (congrArg (-g.1 + ·)
    (congrArg (fun F : A ⟶ A => F.hom.toAlgHom g.1) (incl_variableLift (𝟙 A) (-g)))).trans
    (neg_add_cancel _)

/-- The acyclic surjection `A[x, e] ⟶ A`, `x ↦ -g`, `e ↦ 0`. -/
def collapse : disc g ⟶ A :=
  CellExtension.liftCycles (B := (variableCell A).total) (fun _ : PUnit.{u + 1} => 1)
    (fun _ => (shifted g).1) (fun _ => by simpa using (shifted g).2.1) (fun _ => (shifted g).2.2)
    (evalShifted g) (y := fun _ => 0) (fun _ => zero_mem _)
    fun _ => (map_zero _).trans (evalShifted_shifted g).symm

theorem discIncl_collapse : discIncl g ≫ collapse g = 𝟙 A := by
  rw [Category.assoc, collapse, CellExtension.incl_liftCycles]
  exact incl_variableLift _ _

/-- The collapse is surjective. -/
theorem surjective_collapse : Function.Surjective (collapse g).hom.toAlgHom := fun a =>
  ⟨(discIncl g).hom.toAlgHom a,
    congrArg (fun F : A ⟶ A => F.hom.toAlgHom a) (discIncl_collapse g)⟩

/-- **The kernel of the collapse is acyclic.** -/
theorem collapse_exists_primitive (c : (disc g).obj.carrier)
    (hc : (collapse g).hom.toAlgHom c = 0) (hdc : (disc g).obj.d c = 0) :
    ∃ z, (collapse g).hom.toAlgHom z = 0 ∧ (disc g).obj.d z = c := by
  have hq : (translateIso A (-g)).hom ≫ evalZero A = evalShifted g := by
    refine variableLift_ext ?_ ?_
    · show (variableCell A).incl ≫ translate (-g) ≫ evalZero A = _
      rw [translate, ← Category.assoc, incl_variableLift, evalZero, incl_variableLift,
        evalShifted, incl_variableLift]
    · show (evalZero A).hom.toAlgHom ((translate (-g)).hom.toAlgHom (variableX A).1) = _
      rw [translate_X, map_add, show (evalZero A).hom.toAlgHom (variableX A).1 = 0 from
        variableLift_X _ _, zero_add, evalShifted, variableLift_X]
      exact congrArg (fun F : A ⟶ A => F.hom.toAlgHom (-g).1) (incl_variableLift (𝟙 A) 0)
  have hh : (translateIso A (-g)).hom.hom.toAlgHom (shifted g).1 = (variableX A).1 := by
    show (translate (-g)).hom.toAlgHom
      ((variableX A).1 + (variableCell A).incl.hom.toAlgHom g.1) = _
    rw [map_add, translate_X, show (translate (-g)).hom.toAlgHom
      ((variableCell A).incl.hom.toAlgHom g.1) = (variableCell A).incl.hom.toAlgHom g.1 from
        congrArg (fun F : A ⟶ (variableCell A).total => F.hom.toAlgHom g.1)
          (incl_variableLift _ _), add_assoc, ← map_add,
      show (-g).1 + g.1 = 0 from neg_add_cancel g.1, map_zero, add_zero]
  have H := (isSplitQuotient_evalZero A).ofIso (translateIso A (-g)) hq (shifted g) hh
  generalize ((translateIso A (-g)).inv.hom.toAlgHom.toLinearMap ∘ₗ divideX A ∘ₗ
    (translateIso A (-g)).hom.hom.toAlgHom.toLinearMap) = D at H
  have hodd := oneCell_isOddCell (shifted g).2.1 (shifted g).2.2
  obtain ⟨⟨p, r⟩, rfl⟩ := hodd.bijective.2 c
  let inc := (discCell g).incl
  let e := oneCellGen (shifted g).2.1 (shifted g).2.2
  have hincl : ∀ a, (collapse g).hom.toAlgHom (inc.hom.toAlgHom a) =
      (evalShifted g).hom.toAlgHom a := fun a =>
    congrArg (fun F : (variableCell A).total ⟶ A => F.hom.toAlgHom a)
      (CellExtension.incl_liftCycles (fun _ : PUnit.{u + 1} => 1) (fun _ => (shifted g).1) _ _
        (evalShifted g) (y := fun _ => (0 : A.obj.carrier)) (fun _ => zero_mem _)
        fun _ => (map_zero _).trans (evalShifted_shifted g).symm)
  have he : (collapse g).hom.toAlgHom e = 0 :=
    CellExtension.liftCycles_gen (fun _ : PUnit.{u + 1} => 1) (fun _ => (shifted g).1) _ _
      (evalShifted g) (y := fun _ => (0 : A.obj.carrier)) (fun _ => zero_mem _)
      (fun _ => (map_zero _).trans (evalShifted_shifted g).symm) PUnit.unit
  have hgen : ∀ a, (collapse g).hom.toAlgHom (e * inc.hom.toAlgHom a) = 0 := fun a => by
    rw [map_mul, he, zero_mul]
  have hp : (evalShifted g).hom.toAlgHom p = 0 := by
    change (collapse g).hom.toAlgHom (inc.hom.toAlgHom p + e * inc.hom.toAlgHom r) = 0 at hc
    rwa [map_add, hincl, hgen, add_zero] at hc
  have hd : ∀ a, (disc g).obj.d (e * inc.hom.toAlgHom a) = inc.hom.toAlgHom ((shifted g).1 * a) -
      e * inc.hom.toAlgHom ((variableCell A).total.obj.d a) := fun a => by
    rw [(disc g).obj.d_mul _ (oneCellGen_mem _ _), d_oneCellGen, Int.negOnePow_one,
      ← inc.hom.map_d, map_mul]
    simp only [Units.val_neg, Units.val_one, neg_smul, one_smul]
    exact (sub_eq_add_neg _ _).symm
  let u := D p
  have hu : (shifted g).1 * u = p := H.mul_divide hp
  have hdp : (variableCell A).total.obj.d p + (shifted g).1 * r = 0 := by
    have h1 := congrArg hodd.fst hdc
    change hodd.fst ((disc g).obj.d (inc.hom.toAlgHom p + e * inc.hom.toAlgHom r)) = _ at h1
    rw [map_add, hd, ← inc.hom.map_d, map_add, map_sub, map_zero, hodd.fst_map, hodd.fst_map,
      hodd.fst_gen_mul, sub_zero] at h1
    exact h1
  have hdu : (variableCell A).total.obj.d u = -r := by
    refine H.mul_left_cancel ?_
    have h2 := (variableCell A).total.obj.d_mul u (shifted g).2.1
    rw [(shifted g).2.2, zero_mul, zero_add, Int.negOnePow_zero, Units.val_one, one_smul, hu]
      at h2
    rw [← h2, mul_neg]
    exact eq_neg_of_add_eq_zero_left hdp
  exact ⟨e * inc.hom.toAlgHom u, hgen u, by
    rw [hd, hu, hdu, map_neg, mul_neg, sub_neg_eq_add]⟩

end LanglandsSpectral.Dilatation
