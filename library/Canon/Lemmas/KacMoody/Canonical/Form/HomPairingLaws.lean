/-
Shifts and adjunctions under the pairing of graded dimensions of Hom spaces modulo bubbles.
-/
import Canon.Lemmas.Bicategory.GradedLowest
import Canon.Lemmas.KacMoody.Canonical.Form.HomDimension
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Shifts and adjunctions under the pairing of Hom spaces modulo bubbles

For the pairing `CategoryTheory.Bicategory.Grading.homPairing` of a graded bicategory linear
over a field, `T ^ n` in the first place multiplies by `q ^ (-n)` and in the second by `q ^ n`,
and a 1-morphism `l` with right adjoint `r`, of unit of degree `d` and counit of degree `-d`,
moves from one place to the other at the cost of `q ^ (-d)`.

* `CategoryTheory.Bicategory.Grading.finiteDimensional_hBar`: finite dimension.
* `CategoryTheory.Bicategory.Grading.homPairing_T_smul_left`,
  `CategoryTheory.Bicategory.Grading.homPairing_T_smul_right`: the shifts.
* `CategoryTheory.Bicategory.Grading.homPairing_adjoint`: the adjunction.
* `CategoryTheory.Bicategory.Grading.coeff_homPairing_classOf`: the value at 1-morphisms.
-/

universe w v u

namespace CategoryTheory.Bicategory.Grading

open KTheory Idempotents

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  {k : Type*} [Field k] [∀ a b : B, Linear k (a ⟶ b)]
  (hdeg : ∀ {a b : B} {f g : a ⟶ b} {n : ℤ} (r : k) {x : f ⟶ g},
    x ∈ deg f g n → r • x ∈ deg f g n)

/-- A finite spanning set modulo bubbles makes the quotient finite dimensional. -/
theorem finiteDimensional_hBar {a b : B} {f g : a ⟶ b} {n : ℤ} (S₀ : Finset (f ⟶ g))
    (hS₀ : ∀ x ∈ deg f g n, ∃ y ∈ Submodule.span k (S₀ : Set (f ⟶ g)),
      x - y ∈ AddSubgroup.closure {z : f ⟶ g | ∃ (m : ℤ) (π : 𝟙 a ⟶ 𝟙 a) (η : f ⟶ g),
        0 < m ∧ π ∈ deg (𝟙 a) (𝟙 a) m ∧ z = (λ_ f).inv ≫ π ▷ f ≫ (λ_ f).hom ≫ η}) :
    FiniteDimensional k (HBar hdeg f g n) := by
  obtain ⟨S, hS⟩ := exists_finset_sub_mem_divisible hdeg S₀ hS₀
  let W : Submodule k (f ⟶ g) := Submodule.span k (S : Set (f ⟶ g)) ⊓ degSubspace hdeg f g n
  have : FiniteDimensional k W :=
    Submodule.finiteDimensional_of_le (inf_le_left : W ≤ Submodule.span k (S : Set (f ⟶ g)))
  let φ : W →ₗ[k] HBar hdeg f g n :=
    (divSubspace hdeg f g n).mkQ ∘ₗ Submodule.inclusion inf_le_right
  refine Module.Finite.of_surjective φ fun z => ?_
  induction z using Submodule.Quotient.induction_on with
  | H x =>
    obtain ⟨y, hy, hxy⟩ := hS x.1 x.2
    have hyd : y ∈ degSubspace hdeg f g n := by
      have h := sub_mem (show x.1 ∈ deg f g n from x.2) (divisible_le_deg f g 1 n hxy)
      rw [sub_sub_cancel] at h
      exact h
    refine ⟨⟨y, hy, hyd⟩, ((Submodule.Quotient.eq _).2 ?_).symm⟩
    exact hxy

/-- The trace of the action of 2-morphisms of degree zero depends on the degree only. -/
theorem trace_sandwich_congr {a b : B} {f g : a ⟶ b} {η : f ⟶ f} {θ : g ⟶ g} {p q : ℤ}
    {m m' : ℤ} (h : m = m') (hη : η ∈ deg f f p) (hθ : θ ∈ deg g g q) (hm : p + (m + q) = m)
    (hm' : p + (m' + q) = m') :
    LinearMap.trace k _ (sandwich hdeg η θ m m hη hθ hm) =
      LinearMap.trace k _ (sandwich hdeg η θ m' m' hη hθ hm') := by
  subst h
  rfl

variable (hfin : ∀ {a b : B} (f g : a ⟶ b) (n : ℤ), FiniteDimensional k (HBar hdeg f g n))
  (hbdd : ∀ {a b : B} (f g : a ⟶ b), ∃ N : ℤ, ∀ n < N, deg f g n = ⊥)
  {a b : Shifted B}

/-- A class followed or preceded by a class is the class of the composite, so a trace of it is
a sum over the summands. -/
theorem splitK0Comp_of_classOf {c : Shifted B} (P : Karoubi (Mat_ (a ⟶ b))) (u : b ⟶ c) :
    splitK0Comp a b c (SplitK0.of P) (SplitGrothendieck.classOf u) =
      SplitK0.of (karComp P (karOfIdem u (𝟙 u) (Category.id_comp _))) :=
  splitK0Comp_of_of P _

theorem splitK0Comp_classOf_of {c : Shifted B} (u : a ⟶ b) (P : Karoubi (Mat_ (b ⟶ c))) :
    splitK0Comp a b c (SplitGrothendieck.classOf u) (SplitK0.of P) =
      SplitK0.of (karComp (karOfIdem u (𝟙 u) (Category.id_comp _)) P) :=
  splitK0Comp_of_of _ P

/-- The trace series of a shifted 1-morphism. -/
theorem traceSeries_shift_left (x y : a ⟶ b) (η : x ⟶ x) (ξ : y ⟶ y) (n : ℤ)
    (η' : (Shifted.Hom.mk x.1 (x.2 + n) : a ⟶ b) ⟶ Shifted.Hom.mk x.1 (x.2 + n))
    (hη' : η'.1 = η.1) :
    traceSeries hdeg hbdd (Shifted.Hom.mk x.1 (x.2 + n) : a ⟶ b) y η' ξ =
      HahnSeries.single (-n) 1 * traceSeries hdeg hbdd x y η ξ := by
  refine HahnSeries.ext (funext fun m => ?_)
  have hm : m = (m + n) + -n := by ring
  conv_rhs => rw [hm, HahnSeries.coeff_single_mul_add, one_mul]
  rw [coeff_traceSeries, coeff_traceSeries]
  obtain ⟨η'', hη''⟩ := η'
  obtain rfl : η'' = η.1 := hη'
  refine (trace_sandwich_congr hdeg
    (show m + (x.2 + n) - y.2 = m + n + x.2 - y.2 by ring) hη'' ξ.2 (by ring) (by ring)).trans ?_
  rfl

theorem traceSeries_shift_right (x y : a ⟶ b) (η : x ⟶ x) (ξ : y ⟶ y) (n : ℤ)
    (ξ' : (Shifted.Hom.mk y.1 (y.2 + n) : a ⟶ b) ⟶ Shifted.Hom.mk y.1 (y.2 + n))
    (hξ' : ξ'.1 = ξ.1) :
    traceSeries hdeg hbdd x (Shifted.Hom.mk y.1 (y.2 + n) : a ⟶ b) η ξ' =
      HahnSeries.single n 1 * traceSeries hdeg hbdd x y η ξ := by
  refine HahnSeries.ext (funext fun m => ?_)
  have hm : m = (m - n) + n := by ring
  conv_rhs => rw [hm, HahnSeries.coeff_single_mul_add, one_mul]
  rw [coeff_traceSeries, coeff_traceSeries]
  obtain ⟨ξ'', hξ''⟩ := ξ'
  obtain rfl : ξ'' = ξ.1 := hξ'
  refine (trace_sandwich_congr hdeg
    (show m + x.2 - (y.2 + n) = m - n + x.2 - y.2 by ring) η.2 hξ'' (by ring) (by ring)).trans ?_
  rfl

/-- The shifted identity composed with a shifted 1-morphism, as that 1-morphism shifted. -/
def idShiftCompIso (x : a ⟶ b) (n : ℤ) :
    Shifted.idShift a n ≫ x ≅ (Shifted.Hom.mk x.1 (x.2 + n) : a ⟶ b) where
  hom := ⟨(λ_ x.1).hom, mem_of_eq (by
    show (0 : ℤ) = (n + x.2) - (x.2 + n)
    ring) (leftUnitor_hom_mem _)⟩
  inv := ⟨(λ_ x.1).inv, mem_of_eq (by
    show (0 : ℤ) = (x.2 + n) - (n + x.2)
    ring) (leftUnitor_inv_mem _)⟩
  hom_inv_id := Subtype.ext (Iso.hom_inv_id _)
  inv_hom_id := Subtype.ext (Iso.inv_hom_id _)

/-- An endomorphism of a shifted 1-morphism at another shift. -/
def shiftEnd (x : a ⟶ b) (η : x ⟶ x) (n : ℤ) :
    (Shifted.Hom.mk x.1 (x.2 + n) : a ⟶ b) ⟶ Shifted.Hom.mk x.1 (x.2 + n) :=
  ⟨η.1, mem_of_eq (by
    show x.2 - x.2 = (x.2 + n) - (x.2 + n)
    ring) η.2⟩

theorem idShiftCompIso_naturality (x : a ⟶ b) (η : x ⟶ x) (n : ℤ) :
    hcomp₂B (𝟙 (Shifted.idShift a n)) η =
      (idShiftCompIso x n).hom ≫ shiftEnd x η n ≫ (idShiftCompIso x n).inv := by
  refine Subtype.ext ?_
  show 𝟙 (𝟙 a.as) ▷ x.1 ≫ 𝟙 a.as ◁ η.1 = (λ_ x.1).hom ≫ η.1 ≫ (λ_ x.1).inv
  simp

include hfin in
theorem traceSeries_idShift_left (x y : a ⟶ b) (η : x ⟶ x) (ξ : y ⟶ y) (n : ℤ) :
    traceSeries hdeg hbdd (Shifted.idShift a n ≫ x) y (hcomp₂B (𝟙 (Shifted.idShift a n)) η) ξ =
      HahnSeries.single (-n) 1 * traceSeries hdeg hbdd x y η ξ := by
  rw [idShiftCompIso_naturality, traceSeries_comm_left hdeg hfin hbdd y (idShiftCompIso x n).hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact traceSeries_shift_left hdeg hbdd x y η ξ n _ rfl

include hfin in
theorem traceSeries_idShift_right (x y : a ⟶ b) (η : x ⟶ x) (ξ : y ⟶ y) (n : ℤ) :
    traceSeries hdeg hbdd x (Shifted.idShift a n ≫ y) η (hcomp₂B (𝟙 (Shifted.idShift a n)) ξ) =
      HahnSeries.single n 1 * traceSeries hdeg hbdd x y η ξ := by
  rw [idShiftCompIso_naturality, traceSeries_comm_right hdeg hfin hbdd x η (idShiftCompIso y n).hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact traceSeries_shift_right hdeg hbdd x y η ξ n _ rfl

theorem T_smul_eq_splitK0Comp (n : ℤ)
    (z : (SplitGrothendieck.mk a : SplitGrothendieck (Shifted B)) ⟶ SplitGrothendieck.mk b) :
    (LaurentPolynomial.T n : LaurentPolynomial ℤ) • z =
      splitK0Comp a a b (SplitGrothendieck.classOf (Shifted.idShift a n)) z := by
  show (SplitGrothendieck.laurentToCenter B (LaurentPolynomial.T n)).app _ ≫ z = _
  rw [SplitGrothendieck.laurentToCenter_T]
  rfl

/-- `T ^ n` in the first place multiplies the pairing by `q ^ (-n)`. -/
theorem homPairing_T_smul_left (n : ℤ)
    (z w : (SplitGrothendieck.mk a : SplitGrothendieck (Shifted B)) ⟶ SplitGrothendieck.mk b) :
    homPairing hdeg hfin hbdd ((LaurentPolynomial.T n : LaurentPolynomial ℤ) • z) w =
      HahnSeries.single (-n) 1 * homPairing hdeg hfin hbdd z w := by
  rw [T_smul_eq_splitK0Comp]
  suffices key : ∀ z w : SplitK0 (Karoubi (Mat_ (a ⟶ b))),
      homPairing hdeg hfin hbdd
        (splitK0Comp a a b (SplitGrothendieck.classOf (Shifted.idShift a n)) z)
        w =
        HahnSeries.single (-n) 1 * homPairing hdeg hfin hbdd z w from key z w
  intro z w
  induction z using SplitK0.induction_on with
  | h0 => simp
  | hneg x hx => simp [hx]
  | hadd x x' hx hx' => simp [hx, hx', mul_add]
  | hof P =>
  induction w using SplitK0.induction_on with
  | h0 => simp
  | hneg x hx => simp [hx]
  | hadd x x' hx hx' => simp [hx, hx', mul_add]
  | hof R =>
  rw [splitK0Comp_classOf_of, homPairing_of_of, homPairing_of_of, Finset.mul_sum]
  show ∑ p : PUnit.{1} × P.X.ι, _ = _
  rw [Fintype.sum_prod_type, Fintype.sum_unique]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ =>
    traceSeries_idShift_left hdeg hfin hbdd (P.X.X i) (R.X.X j) (P.p i i) (R.p j j) n

/-- `T ^ n` in the second place multiplies the pairing by `q ^ n`. -/
theorem homPairing_T_smul_right (n : ℤ)
    (z w : (SplitGrothendieck.mk a : SplitGrothendieck (Shifted B)) ⟶ SplitGrothendieck.mk b) :
    homPairing hdeg hfin hbdd z ((LaurentPolynomial.T n : LaurentPolynomial ℤ) • w) =
      HahnSeries.single n 1 * homPairing hdeg hfin hbdd z w := by
  rw [T_smul_eq_splitK0Comp]
  suffices key : ∀ z w : SplitK0 (Karoubi (Mat_ (a ⟶ b))),
      homPairing hdeg hfin hbdd z
        (splitK0Comp a a b (SplitGrothendieck.classOf (Shifted.idShift a n)) w) =
        HahnSeries.single n 1 * homPairing hdeg hfin hbdd z w from key z w
  intro z w
  induction z using SplitK0.induction_on with
  | h0 => simp
  | hneg x hx => simp [hx]
  | hadd x x' hx hx' => simp [hx, hx', mul_add]
  | hof P =>
  induction w using SplitK0.induction_on with
  | h0 => simp
  | hneg x hx => simp [hx]
  | hadd x x' hx hx' => simp [hx, hx', mul_add]
  | hof R =>
  rw [splitK0Comp_classOf_of, homPairing_of_of, homPairing_of_of, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  show ∑ p : PUnit.{1} × R.X.ι, _ = _
  rw [Fintype.sum_prod_type, Fintype.sum_unique, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ =>
    traceSeries_idShift_right hdeg hfin hbdd (P.X.X i) (R.X.X j) (P.p i i) (R.p j j) n

section Adjunction

variable (hwr : ∀ {a b c : B} {f g : a ⟶ b} (r : k) (x : f ⟶ g) (h : b ⟶ c),
    (r • x) ▷ h = r • (x ▷ h))
  {a b c : B} {l : b ⟶ c} {r : c ⟶ b} (adj : l ⊣ r) {d : ℤ}
  (hu : adj.unit ∈ deg _ _ d) (hc : adj.counit ∈ deg _ _ (-d))

include hu in
theorem homEquiv₂_mem_divisible {f : a ⟶ b} {g : a ⟶ c} {m : ℤ} {z : f ≫ l ⟶ g}
    (hz : z ∈ divisible _ _ 1 m) : adj.homEquiv₂ z ∈ divisible _ _ 1 (m + d) := by
  rw [Adjunction.homEquiv₂_apply]
  exact comp_left_mem_divisible (rightUnitor_inv_mem f)
    (comp_left_mem_divisible (whiskerLeft_mem f hu)
      (comp_left_mem_divisible (associator_inv_mem _ _ _) (whiskerRight_mem_divisible r hz)
        (zero_add _)) rfl) (by ring)

include hc in
theorem homEquiv₂_symm_mem_divisible {f : a ⟶ b} {g : a ⟶ c} {m : ℤ} {z : f ⟶ g ≫ r}
    (hz : z ∈ divisible _ _ 1 m) : adj.homEquiv₂.symm z ∈ divisible _ _ 1 (m - d) := by
  rw [Adjunction.homEquiv₂_symm_apply]
  exact comp_right_mem_divisible (whiskerRight_mem_divisible l hz)
    (comp_mem (associator_hom_mem _ _ _) (comp_mem (whiskerLeft_mem g hc) (rightUnitor_hom_mem g)))
    (by ring)

/-- The bijection of an adjunction on 2-morphisms of a degree, modulo bubbles. -/
noncomputable def adjointHBarEquiv (f : a ⟶ b) (g : a ⟶ c) (m m' : ℤ) (hm : m + d = m') :
    HBar hdeg (f ≫ l) g m ≃ₗ[k] HBar hdeg f (g ≫ r) m' :=
  let F : degSubspace hdeg (f ≫ l) g m ≃ₗ[k] degSubspace hdeg f (g ≫ r) m' :=
    { toFun := fun z => ⟨adj.homEquiv₂ z.1, show _ ∈ deg _ _ m' from
        mem_of_eq hm (homEquiv₂_mem adj hu z.2)⟩
      invFun := fun z => ⟨adj.homEquiv₂.symm z.1, show _ ∈ deg _ _ m from
        mem_of_eq (by omega) (homEquiv₂_symm_mem adj hc z.2)⟩
      left_inv := fun z => Subtype.ext (adj.homEquiv₂.symm_apply_apply z.1)
      right_inv := fun z => Subtype.ext (adj.homEquiv₂.apply_symm_apply z.1)
      map_add' := fun z z' => Subtype.ext (by
        show adj.homEquiv₂ (z.1 + z'.1) = adj.homEquiv₂ z.1 + adj.homEquiv₂ z'.1
        exact homEquiv₂_add adj z.1 z'.1)
      map_smul' := fun t z => Subtype.ext (by
        show adj.homEquiv₂ (t • z.1) = t • adj.homEquiv₂ z.1
        simp only [Adjunction.homEquiv₂_apply, hwr, Linear.comp_smul]) }
  Submodule.Quotient.equiv _ _ F (by
    refine le_antisymm ?_ fun z hz => ?_
    · rintro _ ⟨z, hz, rfl⟩
      show adj.homEquiv₂ z.1 ∈ divisible f (g ≫ r) 1 m'
      exact hm ▸ homEquiv₂_mem_divisible adj hu hz
    · refine ⟨F.symm z, ?_, F.apply_symm_apply z⟩
      show adj.homEquiv₂.symm z.1 ∈ divisible (f ≫ l) g 1 m
      exact (show m' - d = m by omega) ▸ homEquiv₂_symm_mem_divisible adj hc hz)

theorem adjointHBarEquiv_hBarMk (f : a ⟶ b) (g : a ⟶ c) (m m' : ℤ) (hm : m + d = m')
    {z : f ≫ l ⟶ g} (hz : z ∈ deg _ _ m) :
    adjointHBarEquiv hdeg hwr adj hu hc f g m m' hm (hBarMk hdeg z hz) =
      hBarMk hdeg (adj.homEquiv₂ z) (mem_of_eq hm (homEquiv₂_mem adj hu hz)) :=
  rfl

omit [∀ a b : B, Preadditive (a ⟶ b)] [Grading B] [∀ a b : B, Linear k (a ⟶ b)] in
theorem homEquiv₂_natural {f : a ⟶ b} {g : a ⟶ c} (e : f ⟶ f) (ξ : g ⟶ g) (z : f ≫ l ⟶ g) :
    adj.homEquiv₂ (e ▷ l ≫ z ≫ ξ) = e ≫ adj.homEquiv₂ z ≫ ξ ▷ r := by
  simp only [Adjunction.homEquiv₂_apply, comp_whiskerRight, ← Category.assoc]
  congr 2
  simp only [Category.assoc]
  rw [← associator_inv_naturality_left, whisker_exchange_assoc,
    ← rightUnitor_inv_naturality_assoc]

include hfin hwr hu hc in
/-- The traces of the action of homogeneous 2-morphisms are exchanged by an adjunction. -/
theorem trace_sandwich_adjoint (f : a ⟶ b) (g : a ⟶ c) {e : f ⟶ f} {ξ : g ⟶ g} {p q : ℤ}
    (he : e ∈ deg f f p) (hξ : ξ ∈ deg g g q) {e₁ : f ≫ l ⟶ f ≫ l} (hel : e₁ = e ▷ l)
    (he₁ : e₁ ∈ deg _ _ p) {ξ₁ : g ≫ r ⟶ g ≫ r} (hξr : ξ₁ = ξ ▷ r) (hξ₁ : ξ₁ ∈ deg _ _ q)
    (m m' : ℤ) (hm : m + d = m') (h0 : p + (m + q) = m) :
    LinearMap.trace k _ (sandwich hdeg e₁ ξ m m he₁ hξ h0) =
      LinearMap.trace k _ (sandwich hdeg e ξ₁ m' m' he hξ₁ (by omega)) := by
  have := hfin (f ≫ l) g m
  refine (LinearMap.trace_conj' (sandwich hdeg e₁ ξ m m he₁ hξ h0)
    (adjointHBarEquiv hdeg hwr adj hu hc f g m m' hm)).symm.trans
      (congrArg (LinearMap.trace k _) ?_)
  refine hBar_ext hdeg fun w hw => ?_
  obtain ⟨z, rfl⟩ := adj.homEquiv₂.surjective w
  have hz : z ∈ deg _ _ m := by
    have h := homEquiv₂_symm_mem adj hc hw
    rw [Equiv.symm_apply_apply] at h
    exact mem_of_eq (by omega) h
  rw [LinearEquiv.conj_apply_apply,
    ← adjointHBarEquiv_hBarMk hdeg hwr adj hu hc f g m m' hm hz,
    LinearEquiv.symm_apply_apply, adjointHBarEquiv_hBarMk, sandwich_hBarMk, sandwich_hBarMk,
    adjointHBarEquiv_hBarMk]
  refine hBarMk_congr hdeg ?_ _ _
  subst hel hξr
  exact homEquiv₂_natural adj e ξ z

include hfin hwr hu hc in
/-- The trace series are exchanged by an adjunction. -/
theorem traceSeries_adjoint (x : (⟨a⟩ : Shifted B) ⟶ ⟨b⟩) (y : (⟨a⟩ : Shifted B) ⟶ ⟨c⟩)
    (η : x ⟶ x) (ξ : y ⟶ y) :
    traceSeries hdeg hbdd (x ≫ Shifted.shift l 0) y (hcomp₂B η (𝟙 (Shifted.shift l 0))) ξ =
      HahnSeries.single (-d) 1 *
        traceSeries hdeg hbdd x (y ≫ Shifted.shift r 0) η (hcomp₂B ξ (𝟙 (Shifted.shift r 0))) := by
  refine HahnSeries.ext (funext fun n => ?_)
  have hn : n = (n + d) + -d := by ring
  conv_rhs => rw [hn, HahnSeries.coeff_single_mul_add, one_mul]
  rw [coeff_traceSeries, coeff_traceSeries]
  have hη : η.1 ∈ deg x.1 x.1 0 := mem_of_eq (sub_self _) η.2
  have hξ : ξ.1 ∈ deg y.1 y.1 0 := mem_of_eq (sub_self _) ξ.2
  exact trace_sandwich_adjoint hdeg hfin hwr adj hu hc x.1 y.1 (p := 0) (q := 0) hη hξ
    (e₁ := (hcomp₂B η (𝟙 (Shifted.shift l 0))).1)
    (show η.1 ▷ l ≫ x.1 ◁ 𝟙 l = η.1 ▷ l by simp)
    (mem_of_eq (sub_self _) (hcomp₂B η (𝟙 (Shifted.shift l 0))).2)
    (ξ₁ := (hcomp₂B ξ (𝟙 (Shifted.shift r 0))).1)
    (show ξ.1 ▷ r ≫ y.1 ◁ 𝟙 r = ξ.1 ▷ r by simp)
    (mem_of_eq (sub_self _) (hcomp₂B ξ (𝟙 (Shifted.shift r 0))).2)
    (n + (x.2 + 0) - y.2) (n + d + x.2 - (y.2 + 0)) (by ring) (by ring)

include hwr hu hc in
/-- A 1-morphism with a right adjoint moves to the other place of the pairing at the cost of
`q ^ (-d)`. -/
theorem homPairing_adjoint (z : SplitK0 (Karoubi (Mat_ ((⟨a⟩ : Shifted B) ⟶ ⟨b⟩))))
    (w : SplitK0 (Karoubi (Mat_ ((⟨a⟩ : Shifted B) ⟶ ⟨c⟩)))) :
    homPairing hdeg hfin hbdd
        (splitK0Comp _ _ _ z (SplitGrothendieck.classOf (Shifted.shift l 0))) w =
      HahnSeries.single (-d) 1 * homPairing hdeg hfin hbdd z
        (splitK0Comp _ _ _ w (SplitGrothendieck.classOf (Shifted.shift r 0))) := by
  induction z using SplitK0.induction_on with
  | h0 => simp
  | hneg x hx => simp [hx]
  | hadd x x' hx hx' => simp [hx, hx', mul_add]
  | hof P =>
    induction w using SplitK0.induction_on with
    | h0 => simp
    | hneg x hx => simp [hx]
    | hadd x x' hx hx' => simp [hx, hx', mul_add]
    | hof R =>
      rw [splitK0Comp_of_classOf, splitK0Comp_of_classOf, homPairing_of_of, homPairing_of_of,
        Finset.mul_sum]
      show ∑ p : P.X.ι × PUnit.{1}, _ = _
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_unique, Finset.mul_sum]
      show _ = ∑ p : R.X.ι × PUnit.{1}, _
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_unique]
      exact traceSeries_adjoint hdeg hfin hbdd hwr adj hu hc (P.X.X i) (R.X.X j) (P.p i i)
        (R.p j j)

include hwr hu hc in
/-- `homPairing_adjoint` for composites in the split Grothendieck category. -/
theorem homPairing_comp_adjoint
    (z : (SplitGrothendieck.mk (Shifted.mk a) : SplitGrothendieck (Shifted B)) ⟶
      SplitGrothendieck.mk (Shifted.mk b))
    (w : (SplitGrothendieck.mk (Shifted.mk a) : SplitGrothendieck (Shifted B)) ⟶
      SplitGrothendieck.mk (Shifted.mk c)) :
    homPairing hdeg hfin hbdd
        (z ≫ SplitGrothendieck.classOf (Shifted.Hom.mk l 0 :
          (Shifted.mk b : Shifted B) ⟶ Shifted.mk c)) w =
      HahnSeries.single (-d) 1 * homPairing hdeg hfin hbdd z
        (w ≫ SplitGrothendieck.classOf (Shifted.Hom.mk r 0 :
          (Shifted.mk c : Shifted B) ⟶ Shifted.mk b)) :=
  homPairing_adjoint hdeg hfin hbdd hwr adj hu hc z w

end Adjunction

open SplitGrothendieck in
/-- The coefficient at the classes of two 1-morphisms is the dimension of their 2-morphisms of
that degree modulo bubbles. -/
theorem coeff_homPairing_classOf (f g : a.as ⟶ b.as) (n : ℤ) :
    (homPairing hdeg hfin hbdd (classOf (Shifted.Hom.mk f 0 : a ⟶ b))
        (classOf (Shifted.Hom.mk g 0 : a ⟶ b))).coeff n =
      (Module.finrank k (HBar hdeg f g n) : k) := by
  refine (coeff_homPairing_classOfShiftedIdem hdeg hfin hbdd 0 0
    (Category.id_comp (𝟙 f)) (id_mem f) (Category.id_comp (𝟙 g)) (id_mem g) n).trans ?_
  rw [LinearMap.range_eq_top.2 fun z => ⟨z, ?_⟩, finrank_top]
  · exact congrArg (fun m => (Module.finrank k (HBar hdeg f g m) : k)) (show n + 0 - 0 = n by ring)
  induction z using Submodule.Quotient.induction_on with
  | H z =>
    exact (sandwich_hBarMk hdeg _ _ _ _ _ _ _ z.2).trans
      (hBarMk_congr hdeg (by simp) _ _)

variable {p q : B} {f g : p ⟶ q}

/-- An idempotent cuts out nothing in a degree in which the 2-morphisms cut out are divisible by
bubbles. -/
theorem finrank_range_sandwich_eq_zero {e : f ⟶ f} {e' : g ⟶ g} (he : e ∈ deg f f 0)
    (he' : e' ∈ deg g g 0) {m n : ℤ} (hmn : m = n)
    (h : ∀ x ∈ deg f g n, e ≫ x ≫ e' ∈ divisible f g 1 n) :
    Module.finrank k (LinearMap.range (sandwich hdeg e e' m m he he' (by ring))) = 0 := by
  subst hmn
  rw [LinearMap.range_eq_bot.2 (hBar_ext hdeg fun x hx => ?_), finrank_bot]
  rw [sandwich_hBarMk, LinearMap.zero_apply, hBarMk_eq_zero_iff]
  exact h x hx

/-- An idempotent that cuts out only its multiples, modulo bubbles, and is not divisible by
bubbles cuts out a line in degree zero. -/
theorem finrank_range_sandwich_eq_one {e : f ⟶ f} (he : e ∈ deg f f 0) (hi : e ≫ e = e)
    {m : ℤ} (hm : m = 0)
    (h : ∀ x ∈ deg f f 0, ∃ r : k, e ≫ x ≫ e - r • e ∈ divisible f f 1 0)
    (h0 : e ∉ divisible f f 1 0) :
    Module.finrank k (LinearMap.range (sandwich hdeg e e m m he he (by ring))) = 1 := by
  subst hm
  have hR : LinearMap.range (sandwich hdeg e e 0 0 he he (by ring)) =
      Submodule.span k {hBarMk hdeg e he} := by
    refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).2
      ⟨hBarMk hdeg e he, (sandwich_hBarMk hdeg _ _ _ _ _ _ _ _).trans
        (hBarMk_congr hdeg (by rw [hi, hi]) _ _)⟩)
    rintro _ ⟨z, rfl⟩
    induction z using Submodule.Quotient.induction_on with
    | H z =>
      obtain ⟨r, hr⟩ := h z.1 z.2
      refine Submodule.mem_span_singleton.2 ⟨r, ((Submodule.Quotient.eq _).2 ?_).symm⟩
      exact hr
  rw [hR, finrank_span_singleton]
  exact fun hv => h0 ((hBarMk_eq_zero_iff hdeg _ _).1 hv)

end CategoryTheory.Bicategory.Grading
