/-
The graded class value on classes of shifted 1-morphisms given by a character.
-/
import Canon.Bicategory.GradedDecategorification
import Canon.Lemmas.Bicategory.GradedDecategorification
import Canon.Lemmas.Bicategory.Indecomposable
import Canon.Lemmas.FoamCategories.Foamation.OneSum

/-!
# Graded characters on split Grothendieck groups

A character of a category of 1-morphisms of a graded bicategory is an additive and multiplicative
map on its 2-morphisms that sends the identities of non-zero 1-morphisms to `1` and kills the
degrees other than zero. With a unit `u` it gives an invariant of formal sums of shifted 1-morphisms
with idempotents: the sum of the characters of the diagonal, the summand shifted by `t` weighted by
`u ^ t`.

* `FoamCat.GradedCharacter`: the character.
* `FoamCat.GradedCharacter.classValue`: the additive map on the split Grothendieck group.
* `FoamCat.GradedCharacter.classValue_T_smul`: the variable `T` acts by `u`.
* `FoamCat.GradedCharacter.classValue_oneSum`: the value of a shifted 1-morphism.
* `FoamCat.GradedCharacter.tmul_ne_zero`: a class of non-zero value stays non-zero over an algebra
  in which `T` is `u`.
-/

universe w v u

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Idempotents CategoryTheory.Limits
  KTheory

noncomputable section

namespace FoamCat

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

/-- A character of the category of 1-morphisms from `a` to `b`, with values in `R`.  If `R` is not
trivial, it exists only where all non-zero 1-morphisms are indecomposable (`isZero_or_isZero`). -/
structure GradedCharacter (a b : B) (R : Type*) [CommRing R] where
  /-- The value on a 2-morphism. -/
  val {f g : a ⟶ b} : (f ⟶ g) →+ R
  /-- It is multiplicative. -/
  val_comp {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) : val (η ≫ θ) = val η * val θ
  /-- It is unital on 1-morphisms that are not zero. -/
  val_id (f : a ⟶ b) (hf : ¬IsZero f) : val (𝟙 f) = 1
  /-- It kills the degrees other than zero. -/
  val_deg {f g : a ⟶ b} {d : ℤ} {η : f ⟶ g} (h : η ∈ Grading.deg f g d) (hd : d ≠ 0) : val η = 0

namespace GradedCharacter

section Extend

variable {a b : B} {R : Type*} [CommRing R]

open scoped Classical in
/-- A character given on the 1-morphisms that are not zero. -/
def extend (v : ∀ f g : a ⟶ b, ¬IsZero f → ¬IsZero g → (f ⟶ g) →+ R)
    (v_comp : ∀ {f g h : a ⟶ b} (hf : ¬IsZero f) (hg : ¬IsZero g) (hh : ¬IsZero h) (η : f ⟶ g)
      (θ : g ⟶ h), v f h hf hh (η ≫ θ) = v f g hf hg η * v g h hg hh θ)
    (v_id : ∀ (f : a ⟶ b) (hf : ¬IsZero f), v f f hf hf (𝟙 f) = 1)
    (v_deg : ∀ {f g : a ⟶ b} (hf : ¬IsZero f) (hg : ¬IsZero g) {d : ℤ} {η : f ⟶ g},
      η ∈ Grading.deg f g d → d ≠ 0 → v f g hf hg η = 0) : GradedCharacter a b R where
  val {f g} := if h : ¬IsZero f ∧ ¬IsZero g then v f g h.1 h.2 else 0
  val_comp {f g h} η θ := by
    by_cases hf : IsZero f
    · simp [hf]
    by_cases hh : IsZero h
    · simp [hh]
    by_cases hg : IsZero g
    · simp [hf, hg, hh, hg.eq_of_tgt η 0]
    · simp [hf, hg, hh, v_comp hf hg hh]
  val_id f hf := by simp [hf, v_id]
  val_deg {f g d η} h hd := by
    split_ifs with hfg
    · exact v_deg hfg.1 hfg.2 h hd
    · rfl

end Extend

variable {a b : B} {R : Type*} [CommRing R] (χ : GradedCharacter a b R) (u : Rˣ)

theorem val_of_isZero {f g : a ⟶ b} (hf : IsZero f) (η : f ⟶ g) : χ.val η = 0 := by
  rw [hf.eq_of_src η 0, map_zero]

include χ in
/-- Unless `R` is trivial, a direct sum of two non-zero 1-morphisms excludes characters. -/
theorem isZero_or_isZero [Nontrivial R] {f g : a ⟶ b} {s : BinaryBicone f g} (hs : s.IsBilimit) :
    IsZero f ∨ IsZero g := by
  by_contra! h
  have h₁ := χ.val_id _ fun hz => h.1 (hz.of_mono s.inl)
  rw [← IsBilimit.binary_total hs, map_add, χ.val_comp, χ.val_comp, mul_comm,
    mul_comm (χ.val s.snd), ← χ.val_comp, ← χ.val_comp, s.inl_fst, s.inr_snd, χ.val_id f h.1,
    χ.val_id g h.2] at h₁
  exact one_ne_zero (add_eq_left.1 h₁)

/-- Formal sums of shifted 1-morphisms from `a` to `b`, with idempotents. -/
abbrev Completed (a b : B) :=
  Karoubi (Mat_ ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b))

/-- The value on a 2-morphism between shifted 1-morphisms, weighted by the shift of its source. -/
def weighted {F G : (Shifted.mk a : Shifted B) ⟶ Shifted.mk b} (η : F ⟶ G) : R :=
  ((u ^ F.2 : Rˣ) : R) * χ.val η.1

/-- The weighted value is cyclic. -/
theorem weighted_comp_comm {F G : (Shifted.mk a : Shifted B) ⟶ Shifted.mk b} (η : F ⟶ G)
    (θ : G ⟶ F) : χ.weighted u (η ≫ θ) = χ.weighted u (θ ≫ η) := by
  show ((u ^ F.2 : Rˣ) : R) * χ.val (η.1 ≫ θ.1) = ((u ^ G.2 : Rˣ) : R) * χ.val (θ.1 ≫ η.1)
  rw [χ.val_comp, χ.val_comp]
  rcases eq_or_ne F.2 G.2 with h | h
  · have hu : (u ^ F.2 : Rˣ) = u ^ G.2 := congrArg (fun z : ℤ => u ^ z) h
    rw [hu]
    ring
  · rw [χ.val_deg η.2 (sub_ne_zero.2 h)]
    ring

/-- The value of an endomorphism of a formal sum. -/
def diagSum {M : Mat_ ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b)} (η : M ⟶ M) : R :=
  ∑ p : M.ι, χ.weighted u (η p p)

theorem weighted_sum {F G : (Shifted.mk a : Shifted B) ⟶ Shifted.mk b} {ι : Type} (s : Finset ι)
    (η : ι → (F ⟶ G)) : χ.weighted u (∑ i ∈ s, η i) = ∑ i ∈ s, χ.weighted u (η i) :=
  map_sum (AddMonoidHom.mk' (fun x : F ⟶ G => χ.weighted u x) fun x y => by
    show ((u ^ F.2 : Rˣ) : R) * χ.val (x.1 + y.1) = _
    rw [map_add, mul_add]
    rfl) η s

theorem diagSum_comp_comm {M N : Mat_ ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b)} (η : M ⟶ N)
    (θ : N ⟶ M) : χ.diagSum u (η ≫ θ) = χ.diagSum u (θ ≫ η) := by
  simp only [diagSum, Mat_.comp_apply, weighted_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => χ.weighted_comp_comm u _ _

theorem diagSum_add {M : Mat_ ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b)} (η θ : M ⟶ M) :
    χ.diagSum u (η + θ) = χ.diagSum u η + χ.diagSum u θ := by
  simp only [diagSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  show ((u ^ (M.X p).2 : Rˣ) : R) * χ.val ((η p p).1 + (θ p p).1) = _
  rw [map_add, mul_add]
  rfl

/-- The value of a completed formal sum: that of its idempotent. -/
def rank (P : Completed a b) : R :=
  χ.diagSum u P.p

theorem rank_of_iso_biprod {P Q Q' : Completed a b} (e : P ≅ Q ⊞ Q') :
    χ.rank u P = χ.rank u Q + χ.rank u Q' := by
  have h : (e.hom ≫ biprod.fst).f ≫ (biprod.inl ≫ e.inv).f +
      (e.hom ≫ biprod.snd).f ≫ (biprod.inr ≫ e.inv).f = P.p := by
    have h1 : (e.hom ≫ biprod.fst) ≫ (biprod.inl ≫ e.inv) +
        (e.hom ≫ biprod.snd) ≫ (biprod.inr ≫ e.inv) = 𝟙 P := by
      simp only [Category.assoc, ← Preadditive.comp_add]
      simp only [← Category.assoc, ← Preadditive.add_comp]
      simp [biprod.total]
    have h2 := congrArg Karoubi.Hom.f h1
    simpa using h2
  have hl : (biprod.inl ≫ e.inv).f ≫ (e.hom ≫ biprod.fst).f = Q.p := by
    have h1 : (biprod.inl ≫ e.inv) ≫ (e.hom ≫ biprod.fst) = 𝟙 Q := by simp
    exact (Karoubi.comp_f _ _).symm.trans ((congrArg Karoubi.Hom.f h1).trans rfl)
  have hr : (biprod.inr ≫ e.inv).f ≫ (e.hom ≫ biprod.snd).f = Q'.p := by
    have h1 : (biprod.inr ≫ e.inv) ≫ (e.hom ≫ biprod.snd) = 𝟙 Q' := by simp
    exact (Karoubi.comp_f _ _).symm.trans ((congrArg Karoubi.Hom.f h1).trans rfl)
  show χ.diagSum u P.p = χ.diagSum u Q.p + χ.diagSum u Q'.p
  rw [← h, diagSum_add, diagSum_comp_comm, hl, diagSum_comp_comm, hr]

/-- The value on the split Grothendieck group. -/
def classValue : SplitK0 (Completed a b) →+ R :=
  SplitK0.lift (χ.rank u) fun _ _ _ ⟨e⟩ => χ.rank_of_iso_biprod u e

theorem classValue_of (P : Completed a b) : χ.classValue u (SplitK0.of P) = χ.rank u P :=
  SplitK0.lift_of _ _ P

/-- A shift by `s` multiplies the value by `u ^ s`. -/
theorem rank_karIdShift (P : Completed a b) (s : ℤ) :
    χ.rank u (karComp (Shifted.karIdShift (Shifted.mk a) s) P) =
      ((u ^ s : Rˣ) : R) * χ.rank u P := by
  show ∑ p : PUnit × P.X.ι, _ = _ * ∑ p : P.X.ι, _
  rw [Fintype.sum_prod_type, Finset.mul_sum, Fintype.sum_unique]
  refine Finset.sum_congr rfl fun p _ => ?_
  show ((u ^ (s + (P.X.X p).2) : Rˣ) : R) *
      χ.val ((((𝟙 (Shifted.idShift (Shifted.mk a) s) :
        Shifted.idShift (Shifted.mk a) s ⟶ _)).1 ▷ (P.X.X p).1) ≫ 𝟙 a ◁ (P.p p p).1) =
    _ * (_ * χ.val (P.p p p).1)
  by_cases hz : IsZero (P.X.X p).1
  · refine (congrArg (_ * ·) (χ.val_of_isZero (hz.of_iso (λ_ _)) _)).trans ?_
    exact (mul_zero _).trans ((congrArg (_ * ·) ((congrArg (_ * ·)
      (χ.val_of_isZero hz _)).trans (mul_zero _))).trans (mul_zero _)).symm
  have hz' : ¬IsZero (𝟙 a ≫ (P.X.X p).1) := fun h => hz (h.of_iso (λ_ _).symm)
  have e : χ.val (𝟙 a ◁ (P.p p p).1) = χ.val (P.p p p).1 := by
    rw [id_whiskerLeft, χ.val_comp, χ.val_comp]
    have hlam : χ.val (λ_ (P.X.X p).1).hom * χ.val (λ_ (P.X.X p).1).inv = 1 := by
      rw [← χ.val_comp, Iso.hom_inv_id, χ.val_id _ hz']
    calc χ.val (λ_ (P.X.X p).1).hom * (χ.val (P.p p p).1 * χ.val (λ_ (P.X.X p).1).inv)
        = χ.val (P.p p p).1 *
            (χ.val (λ_ (P.X.X p).1).hom * χ.val (λ_ (P.X.X p).1).inv) := by ring
      _ = χ.val (P.p p p).1 := by rw [hlam, mul_one]
  have e1 : χ.val ((𝟙 (𝟙 a) : 𝟙 a ⟶ 𝟙 a) ▷ (P.X.X p).1) = 1 := by
    rw [id_whiskerRight, χ.val_id _ hz']
  refine Eq.trans (congrArg (((u ^ (s + (P.X.X p).2) : Rˣ) : R) * ·)
    ((χ.val_comp _ _).trans (congrArg₂ (· * ·) e1 e))) ?_
  show _ = _ * (_ * _)
  have hu : ((u ^ (s + (P.X.X p).2) : Rˣ) : R) =
      ((u ^ s : Rˣ) : R) * ((u ^ (P.X.X p).2 : Rˣ) : R) :=
    (congrArg Units.val (zpow_add u _ _)).trans (Units.val_mul _ _)
  rw [hu, one_mul, mul_assoc]

/-- The variable `T` acts on values by `u`. -/
theorem classValue_T_smul (s : ℤ)
    (x : (SplitGrothendieck.mk (Shifted.mk a) : SplitGrothendieck (Shifted B)) ⟶
      SplitGrothendieck.mk (Shifted.mk b)) :
    χ.classValue u ((LaurentPolynomial.T s : LaurentPolynomial ℤ) • x) =
      ((u ^ s : Rˣ) : R) * χ.classValue u x := by
  change χ.classValue u
    ((SplitGrothendieck.laurentToCenter B (LaurentPolynomial.T s)).app _ ≫ x) = _
  rw [SplitGrothendieck.laurentToCenter_T]
  induction x using SplitK0.induction_on with
  | h0 => simp [Limits.comp_zero]
  | hneg x hx =>
    change χ.classValue u (splitK0Comp _ _ _ _ x) = _ at hx
    show χ.classValue u (splitK0Comp _ _ _ _ (-x)) = _
    rw [map_neg, map_neg, hx, map_neg, mul_neg]
  | hadd x y hx hy =>
    change χ.classValue u (splitK0Comp _ _ _ _ x) = _ at hx
    change χ.classValue u (splitK0Comp _ _ _ _ y) = _ at hy
    show χ.classValue u (splitK0Comp _ _ _ _ (x + y)) = _
    rw [map_add, map_add, hx, hy, map_add, mul_add]
  | hof P =>
    refine ((congrArg (χ.classValue u) (splitK0Comp_of_of _ P)).trans
      (χ.classValue_of u _)).trans ?_
    rw [χ.classValue_of, ← χ.rank_karIdShift u P s]
    rfl

/-- Over an algebra in which `T` is `u`, a class with a non-zero value is not zero. -/
theorem tmul_ne_zero [Algebra (LaurentPolynomial ℤ) R]
    (hu : ∀ s : ℤ, algebraMap _ R (LaurentPolynomial.T s : LaurentPolynomial ℤ) = (u ^ s : Rˣ))
    {x : (SplitGrothendieck.mk (Shifted.mk a) : SplitGrothendieck (Shifted B)) ⟶
      SplitGrothendieck.mk (Shifted.mk b)} (hx : χ.classValue u x ≠ 0) :
    TensorProduct.tmul (LaurentPolynomial ℤ) (1 : R) x ≠ 0 := by
  let L : ((SplitGrothendieck.mk (Shifted.mk a) : SplitGrothendieck (Shifted B)) ⟶
      SplitGrothendieck.mk (Shifted.mk b)) →ₗ[LaurentPolynomial ℤ] R :=
    { toFun := fun x => χ.classValue u x
      map_add' := fun x y => map_add _ x y
      map_smul' := fun p x => by
        induction p using LaurentPolynomial.induction_on' with
        | add p p' hp hp' =>
          simp only [RingHom.id_apply] at hp hp' ⊢
          exact (congrArg (χ.classValue u) (add_smul p p' x)).trans
            ((map_add (χ.classValue u) _ _).trans
              ((congrArg₂ (· + ·) hp hp').trans (add_smul p p' _).symm))
        | C_mul_T s z =>
          rw [RingHom.id_apply, show LaurentPolynomial.C z = (z : LaurentPolynomial ℤ) from
            eq_intCast _ z, Algebra.smul_def, map_mul, map_intCast, hu, mul_assoc, mul_smul]
          refine (congrArg (fun y : (SplitGrothendieck.mk (Shifted.mk a) :
              SplitGrothendieck (Shifted B)) ⟶ SplitGrothendieck.mk (Shifted.mk b) =>
            χ.classValue u y) (Int.cast_smul_eq_zsmul (LaurentPolynomial ℤ) z
              ((LaurentPolynomial.T s : LaurentPolynomial ℤ) • x))).trans ?_
          rw [map_zsmul, χ.classValue_T_smul u s x, zsmul_eq_mul] }
  intro h
  have h' := congrArg (TensorProduct.lift ((LinearMap.mul (LaurentPolynomial ℤ) R).compl₂ L)) h
  rw [TensorProduct.lift.tmul, map_zero] at h'
  exact hx ((one_mul _).symm.trans h')

/-- A single 1-morphism that is not zero, shifted by `t`, has the value `u ^ t`. -/
theorem classValue_oneSum {a b : FormalSums (Shifted B)} (χ : GradedCharacter a.as.as b.as.as R)
    {f : a.as.as ⟶ b.as.as} (hf : ¬IsZero f) (t : ℤ) :
    χ.classValue u (SplitK0.of
      ((toKaroubi _).obj (Shifted.oneSum (Shifted.Hom.mk f t) : a ⟶ b))) = ((u ^ t : Rˣ) : R) := by
  refine (χ.classValue_of u _).trans ((Fintype.sum_unique (fun p : PUnit => χ.weighted u
    (((toKaroubi _).obj (Shifted.oneSum (Shifted.Hom.mk f t) : a ⟶ b)).p p p))).trans ?_)
  show ((u ^ t : Rˣ) : R) * χ.val _ = _
  exact (congrArg (_ * ·) ((congrArg χ.val (oneSum_id_apply _ _ _)).trans (χ.val_id f hf))).trans
    (mul_one _)

end GradedCharacter

end FoamCat
