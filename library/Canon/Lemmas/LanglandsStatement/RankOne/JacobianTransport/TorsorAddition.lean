import Canon.Lemmas.ClassicalLanglands.Connection.ProductFunctions
import Canon.Lemmas.LanglandsStatement.RankOne.JacobianTransport.TorsorLineClass
import Canon.Lemmas.LanglandsStatement.RankOne.JacobianTransport.TorsorProduct

/-!
# The addition of a torsor over an abelian variety times a base

Let `E` be a torsor of the multiplicative group on `A × V`, `A` an abelian variety, whose line is
multiplicative in `A`.  Then two points of `E` over the same point of `V` can be added, naturally
and equivariantly in each, the sum lying over the sum; as every invertible function on `A × V`
comes from `V`, the addition with a given zero section is commutative and associative.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.Addition`: such an addition.

## Main results

* `AlgebraicGeometry.SchemeTorsor.exists_addition`: existence, for a given zero section.
* `AlgebraicGeometry.SchemeTorsor.Addition.comm`, `Addition.assoc`, `Addition.zero_add`: its laws.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped MonObj

namespace AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {A V : Over (Spec (CommRingCat.of k))} [GrpObj A]

/-- **Points of the multiplicative group on a product with an abelian variety come from the
parameters.** -/
theorem IsAbelianVariety.lift_comp_eq [IsAlgClosed k] [IsAbelianVariety A]
    {T Z : Over (Spec (CommRingCat.of k))}
    (c : A ⊗ T ⟶ multiplicativeGroup k) (a : Z ⟶ A) (t : Z ⟶ T) :
    lift a t ≫ c = lift 1 t ≫ c := by
  obtain ⟨r, hr⟩ := (IsAbelianVariety.bijective_app_snd (A := A) T ⊤).2
    (MultiplicativePoint.coordinate c)
  refine MultiplicativePoint.coordinate_injective ?_
  rw [MultiplicativePoint.coordinate_comp, MultiplicativePoint.coordinate_comp, ← hr]
  refine (ConcreteCategory.congr_hom
    (Scheme.Hom.comp_appTop (lift a t).left (snd A T).left) r).symm.trans
    (Eq.trans ?_ (ConcreteCategory.congr_hom
      (Scheme.Hom.comp_appTop (lift (1 : Z ⟶ A) t).left (snd A T).left) r))
  rw [← Over.comp_left, ← Over.comp_left, lift_snd, lift_snd]

namespace SchemeTorsor

/-- The elements of the multiplicative group commute. -/
theorem act_act_comm {Y Z : Over (Spec (CommRingCat.of k))}
    (E : SchemeTorsor (multiplicativeGroup k) Y) (p : Z ⟶ E.tot)
    (g h : Z ⟶ multiplicativeGroup k) :
    lift (lift p g ≫ E.act) h ≫ E.act = lift (lift p h ≫ E.act) g ≫ E.act := by
  rw [← E.action.act_mul, ← E.action.act_mul]
  congr 2
  refine MultiplicativePoint.coordinate_injective ?_
  rw [MultiplicativePoint.coordinate_mul, MultiplicativePoint.coordinate_mul, mul_comm]

variable (E : SchemeTorsor (multiplicativeGroup k) (A ⊗ V))

/-- An **addition** of the points of `E` over one point of `V`: natural, equivariant in each
summand, and lying over the sum, with the zero section `zero`. -/
structure Addition (zero : V ⟶ E.tot) where
  /-- The sum of two points over one point of the base. -/
  add : ∀ {Z : Over (Spec (CommRingCat.of k))} (p q : Z ⟶ E.tot),
    p ≫ E.proj ≫ snd A V = q ≫ E.proj ≫ snd A V → (Z ⟶ E.tot)
  /-- The sum lies over the sum. -/
  add_proj : ∀ {Z} (p q : Z ⟶ E.tot) (h), add p q h ≫ E.proj =
    lift ((p ≫ E.proj ≫ fst A V) * (q ≫ E.proj ≫ fst A V)) (p ≫ E.proj ≫ snd A V)
  /-- The sum is natural. -/
  comp_add : ∀ {Z Z'} (z : Z' ⟶ Z) (p q : Z ⟶ E.tot) (h),
    z ≫ add p q h = add (z ≫ p) (z ≫ q) (by simp only [Category.assoc, h])
  /-- The sum is equivariant in the first summand. -/
  add_act_left : ∀ {Z} (p q : Z ⟶ E.tot) (g : Z ⟶ multiplicativeGroup k) (h h'),
    add (lift p g ≫ E.act) q h' = lift (add p q h) g ≫ E.act
  /-- The sum is equivariant in the second summand. -/
  add_act_right : ∀ {Z} (p q : Z ⟶ E.tot) (g : Z ⟶ multiplicativeGroup k) (h h'),
    add p (lift q g ≫ E.act) h' = lift (add p q h) g ≫ E.act
  /-- Zero plus zero is zero. -/
  zero_add_zero : add zero zero rfl = zero

variable {E} {e₀ : V ⟶ E.tot}

omit [GrpObj A] in
/-- A translated point lies over the same point. -/
theorem act_proj_snd {Z : Over (Spec (CommRingCat.of k))} (p : Z ⟶ E.tot)
    (g : Z ⟶ multiplicativeGroup k) :
    (lift p g ≫ E.act) ≫ E.proj ≫ snd A V = p ≫ E.proj ≫ snd A V := by
  rw [Category.assoc, reassoc_of% E.act_proj, lift_fst_assoc]

variable (hmul : ∀ (S : Over (Spec (CommRingCat.of k))) (a b : S ⟶ A) (v : S ⟶ V),
  Scheme.LineClass.pullback (lift (a * b) v).left
      (Scheme.LineClass.mk _ E.isInvertible_characterLine) =
    Scheme.LineClass.pullback (lift a v).left
        (Scheme.LineClass.mk _ E.isInvertible_characterLine) *
      Scheme.LineClass.pullback (lift b v).left
        (Scheme.LineClass.mk _ E.isInvertible_characterLine))

include hmul in
/-- An addition before it is normalised at zero. -/
theorem exists_rawAddition :
    ∃ add : ∀ {Z : Over (Spec (CommRingCat.of k))} (p q : Z ⟶ E.tot),
        p ≫ E.proj ≫ snd A V = q ≫ E.proj ≫ snd A V → (Z ⟶ E.tot),
      (∀ {Z} (p q : Z ⟶ E.tot) (h), add p q h ≫ E.proj =
        lift ((p ≫ E.proj ≫ fst A V) * (q ≫ E.proj ≫ fst A V)) (p ≫ E.proj ≫ snd A V)) ∧
      (∀ {Z Z'} (z : Z' ⟶ Z) (p q : Z ⟶ E.tot) (h),
        z ≫ add p q h = add (z ≫ p) (z ≫ q) (by simp only [Category.assoc, h])) ∧
      (∀ {Z} (p q : Z ⟶ E.tot) (g : Z ⟶ multiplicativeGroup k) (h h'),
        add (lift p g ≫ E.act) q h' = lift (add p q h) g ≫ E.act) ∧
      ∀ {Z} (p q : Z ⟶ E.tot) (g : Z ⟶ multiplicativeGroup k) (h h'),
        add p (lift q g ≫ E.act) h' = lift (add p q h) g ≫ E.act := by
  let f₁ : (A ⊗ A) ⊗ V ⟶ A ⊗ V := lift (fst _ _ ≫ fst A A) (snd _ _)
  let f₂ : (A ⊗ A) ⊗ V ⟶ A ⊗ V := lift (fst _ _ ≫ snd A A) (snd _ _)
  let f₃ : (A ⊗ A) ⊗ V ⟶ A ⊗ V :=
    lift ((fst _ _ ≫ fst A A) * (fst _ _ ≫ snd A A)) (snd _ _)
  obtain ⟨χ⟩ : Nonempty (Scheme.Modules.tensorObj (E.pullback f₁).characterLine
      (E.pullback f₂).characterLine ≅ (E.pullback f₃).characterLine) := by
    refine Scheme.LineClass.mk_eq_mk_iff.1
      (show Scheme.LineClass.mk _ ((E.pullback f₁).isInvertible_characterLine.tensorObj
          (E.pullback f₂).isInvertible_characterLine) =
        Scheme.LineClass.mk _ (E.pullback f₃).isInvertible_characterLine from ?_)
    rw [← Scheme.LineClass.mk_mul_mk (E.pullback f₁).isInvertible_characterLine
        (E.pullback f₂).isInvertible_characterLine,
      E.mk_characterLine_pullback, E.mk_characterLine_pullback, E.mk_characterLine_pullback]
    exact (hmul _ _ _ _).symm
  obtain ⟨m, hm, hl, hr⟩ := exists_productMap χ
  let base : ∀ {Z} (p q : Z ⟶ E.tot), Z ⟶ (A ⊗ A) ⊗ V := fun p q =>
    lift (lift (p ≫ E.proj ≫ fst A V) (q ≫ E.proj ≫ fst A V)) (p ≫ E.proj ≫ snd A V)
  have hb₁ : ∀ {Z} (p q : Z ⟶ E.tot), p ≫ E.proj = base p q ≫ f₁ := fun p q => by
    apply CartesianMonoidalCategory.hom_ext <;> simp [base, f₁]
  have hb₂ : ∀ {Z} (p q : Z ⟶ E.tot), p ≫ E.proj ≫ snd A V = q ≫ E.proj ≫ snd A V →
      q ≫ E.proj = base p q ≫ f₂ := fun p q h => by
    apply CartesianMonoidalCategory.hom_ext <;> simp [base, f₂, h]
  let p₁ : ∀ {Z} (p q : Z ⟶ E.tot), Z ⟶ (E.pullback f₁).tot := fun p q =>
    (E.isPullback_pullbackFst f₁).lift p (base p q) (hb₁ p q)
  let p₂ : ∀ {Z} (p q : Z ⟶ E.tot), p ≫ E.proj ≫ snd A V = q ≫ E.proj ≫ snd A V →
      (Z ⟶ (E.pullback f₂).tot) := fun p q h =>
    (E.isPullback_pullbackFst f₂).lift q (base p q) (hb₂ p q h)
  let pair : ∀ {Z} (p q : Z ⟶ E.tot), p ≫ E.proj ≫ snd A V = q ≫ E.proj ≫ snd A V →
      (Z ⟶ Limits.pullback (E.pullback f₁).proj (E.pullback f₂).proj) := fun p q h =>
    Limits.pullback.lift (p₁ p q) (p₂ p q h)
      ((IsPullback.lift_snd _ _ _ _).trans (IsPullback.lift_snd _ _ _ _).symm)
  have hpair₁ : ∀ {Z} (p q : Z ⟶ E.tot) h, pair p q h ≫ Limits.pullback.fst _ _ = p₁ p q :=
    fun p q h => Limits.pullback.lift_fst _ _ _
  have hpair₂ : ∀ {Z} (p q : Z ⟶ E.tot) h, pair p q h ≫ Limits.pullback.snd _ _ = p₂ p q h :=
    fun p q h => Limits.pullback.lift_snd _ _ _
  have hproj : ∀ {Z} (p : Z ⟶ E.tot) (g : Z ⟶ multiplicativeGroup k),
      (lift p g ≫ E.act) ≫ E.proj = p ≫ E.proj := fun p g => by
    rw [Category.assoc, E.act_proj, lift_fst_assoc]
  have hbl : ∀ {Z} (p q : Z ⟶ E.tot) (g : Z ⟶ multiplicativeGroup k),
      base (lift p g ≫ E.act) q = base p q := fun p q g => by
    simp only [base, ← Category.assoc _ E.proj, hproj]
  have hbr : ∀ {Z} (p q : Z ⟶ E.tot) (g : Z ⟶ multiplicativeGroup k),
      base p (lift q g ≫ E.act) = base p q := fun p q g => by
    simp only [base, ← Category.assoc _ E.proj, hproj]
  have hnat : ∀ {Z Z'} (z : Z' ⟶ Z) (p q : Z ⟶ E.tot), z ≫ base p q = base (z ≫ p) (z ≫ q) :=
    fun z p q => by simp [base, comp_lift]
  refine ⟨fun p q h => pair p q h ≫ m ≫ E.pullbackFst f₃, fun {Z} p q h => ?_,
    fun {Z Z'} z p q h => ?_, fun {Z} p q g h h' => ?_, fun {Z} p q g h h' => ?_⟩
  · simp only [Category.assoc]
    rw [(E.isPullback_pullbackFst f₃).w, ← Category.assoc m, hm]
    simp only [Category.assoc]
    rw [← Category.assoc (pair p q h), hpair₁ p q h, ← Category.assoc, IsPullback.lift_snd]
    apply CartesianMonoidalCategory.hom_ext <;> simp [base, f₃, MonObj.comp_mul]
  · rw [← Category.assoc z]
    refine congrArg (· ≫ _) (Limits.pullback.hom_ext ?_ ?_)
    · rw [Category.assoc, hpair₁ p q h, hpair₁ _ _ (by simp only [Category.assoc, h])]
      exact (E.isPullback_pullbackFst f₁).hom_ext
        (by simp [p₁]) (by simp [p₁, hnat])
    · rw [Category.assoc, hpair₂ p q h, hpair₂ _ _ (by simp only [Category.assoc, h])]
      exact (E.isPullback_pullbackFst f₂).hom_ext
        (by simp [p₂]) (by simp [p₂, hnat])
  · have e := hl Z (pair p q h) (pair (lift p g ≫ E.act) q h') g ?_ ?_
    · change pair (lift p g ≫ E.act) q h' ≫ m ≫ E.pullbackFst f₃ =
          lift (pair p q h ≫ m ≫ E.pullbackFst f₃) g ≫ E.act
      rw [← Category.assoc (pair _ q h'), ← e, Category.assoc, act_pullbackFst, comp_lift_assoc,
        lift_fst_assoc, lift_snd, Category.assoc]
    · rw [hpair₁ p q h, hpair₁ _ _ h']
      refine (E.isPullback_pullbackFst f₁).hom_ext ?_ ?_
      · rw [Category.assoc, act_pullbackFst, comp_lift_assoc, lift_fst_assoc, lift_snd]
        simp [p₁]
      · rw [Category.assoc, (E.pullback f₁).act_proj, lift_fst_assoc]
        simp [p₁, hbl]
    · rw [hpair₂ p q h, hpair₂ _ _ h']
      exact (E.isPullback_pullbackFst f₂).hom_ext (by simp [p₂]) (by simp [p₂, hbl])
  · have e := hr Z (pair p q h) (pair p (lift q g ≫ E.act) h') g ?_ ?_
    · change pair p (lift q g ≫ E.act) h' ≫ m ≫ E.pullbackFst f₃ =
          lift (pair p q h ≫ m ≫ E.pullbackFst f₃) g ≫ E.act
      rw [← Category.assoc (pair p _ h'), ← e, Category.assoc, act_pullbackFst, comp_lift_assoc,
        lift_fst_assoc, lift_snd, Category.assoc]
    · rw [hpair₁ p q h, hpair₁ _ _ h']
      exact (E.isPullback_pullbackFst f₁).hom_ext (by simp [p₁]) (by simp [p₁, hbr])
    · rw [hpair₂ p q h, hpair₂ _ _ h']
      refine (E.isPullback_pullbackFst f₂).hom_ext ?_ ?_
      · rw [Category.assoc, act_pullbackFst, comp_lift_assoc, lift_fst_assoc, lift_snd]
        simp [p₂]
      · rw [Category.assoc, (E.pullback f₂).act_proj, lift_fst_assoc]
        simp [p₂, hbr]

include hmul in
/-- **An addition with a given zero section exists.** -/
theorem exists_addition (he₀ : e₀ ≫ E.proj = lift 1 (𝟙 V)) :
    Nonempty (E.Addition e₀) := by
  obtain ⟨add, hproj, hnat, hl, hr⟩ := exists_rawAddition hmul
  have hz : add e₀ e₀ rfl ≫ E.proj = e₀ ≫ E.proj := by
    rw [hproj, ← Category.assoc, he₀, lift_fst, mul_one, ← Category.assoc, he₀, lift_snd]
  let c : V ⟶ multiplicativeGroup k := E.fibreQuotient (add e₀ e₀ rfl) e₀ hz
  refine ⟨{ add := fun p q h => lift (add p q h) (p ≫ E.proj ≫ snd A V ≫ c) ≫ E.act
            add_proj := fun p q h => ?_
            comp_add := fun z p q h => ?_
            add_act_left := fun p q g h h' => ?_
            add_act_right := fun p q g h h' => ?_
            zero_add_zero := ?_ }⟩
  · rw [Category.assoc, E.act_proj, lift_fst_assoc, hproj]
  · rw [comp_lift_assoc, hnat]
    simp only [Category.assoc]
  · have e : (lift p g ≫ E.act) ≫ E.proj ≫ snd A V ≫ c = p ≫ E.proj ≫ snd A V ≫ c := by
      simp [reassoc_of% E.act_proj]
    rw [hl p q g h h', e, act_act_comm]
  · rw [hr p q g h h', act_act_comm]
  · have e : e₀ ≫ E.proj ≫ snd A V ≫ c = c := by simp [reassoc_of% he₀]
    rw [e]
    exact E.act_fibreQuotient _ _ hz

namespace Addition

variable [IsAlgClosed k] [IsAbelianVariety A] (Φ : E.Addition e₀)

/-- The pairs of points of `E` over one point of the base. -/
abbrev pairs (E : SchemeTorsor (multiplicativeGroup k) (A ⊗ V)) :
    Over (Spec (CommRingCat.of k)) :=
  Limits.pullback (E.proj ≫ snd A V) (E.proj ≫ snd A V)

/-- A point of `A` and a point of the base, as a point of the product in which they lie. -/
abbrev pairBase (E : SchemeTorsor (multiplicativeGroup k) (A ⊗ V)) : pairs E ⟶ (A ⊗ A) ⊗ V :=
  lift (lift (Limits.pullback.fst _ _ ≫ E.proj ≫ fst A V)
    (Limits.pullback.snd _ _ ≫ E.proj ≫ fst A V)) (Limits.pullback.fst _ _ ≫ E.proj ≫ snd A V)

omit [IsAlgClosed k] [IsAbelianVariety A] [GrpObj A] in
/-- Pairs have local sections over pairs of points of the product. -/
theorem exists_sectionCover_pairs (E : SchemeTorsor (multiplicativeGroup k) (A ⊗ V)) :
    ∃ (I : Type u) (U : I → ((A ⊗ A) ⊗ V).left.Opens), IsOpenCover U ∧
      ∀ i, ∃ σ : openOver (U i) ⟶ pairs E, σ ≫ pairBase E = openι (U i) := by
  obtain ⟨U, hU, hσ⟩ := E.exists_sectionCover
  let f₁ : (A ⊗ A) ⊗ V ⟶ A ⊗ V := lift (fst _ _ ≫ fst A A) (snd _ _)
  let f₂ : (A ⊗ A) ⊗ V ⟶ A ⊗ V := lift (fst _ _ ≫ snd A A) (snd _ _)
  refine ⟨(A ⊗ V).left × (A ⊗ V).left,
    fun i => f₁.left ⁻¹ᵁ U i.1 ⊓ f₂.left ⁻¹ᵁ U i.2, top_le_iff.1 fun y _ => ?_, fun i => ?_⟩
  · obtain ⟨i, hi⟩ := hU.exists_mem (f₁.left y)
    obtain ⟨j, hj⟩ := hU.exists_mem (f₂.left y)
    exact Opens.mem_iSup.2 ⟨(i, j), hi, hj⟩
  · let O := f₁.left ⁻¹ᵁ U i.1 ⊓ f₂.left ⁻¹ᵁ U i.2
    obtain ⟨q₁, hq₁, -⟩ := openOver_lift (U i.1) (openι O ≫ f₁) (by
      rintro _ ⟨z, rfl⟩
      exact ((Scheme.Opens.ι_preimage_self O).ge (Set.mem_univ z)).1)
    obtain ⟨q₂, hq₂, -⟩ := openOver_lift (U i.2) (openι O ≫ f₂) (by
      rintro _ ⟨z, rfl⟩
      exact ((Scheme.Opens.ι_preimage_self O).ge (Set.mem_univ z)).2)
    obtain ⟨σ₁, hσ₁⟩ := hσ i.1
    obtain ⟨σ₂, hσ₂⟩ := hσ i.2
    have e₁ : (q₁ ≫ σ₁) ≫ E.proj = openι O ≫ f₁ := by rw [Category.assoc, hσ₁, hq₁]
    have e₂ : (q₂ ≫ σ₂) ≫ E.proj = openι O ≫ f₂ := by rw [Category.assoc, hσ₂, hq₂]
    refine ⟨Limits.pullback.lift (q₁ ≫ σ₁) (q₂ ≫ σ₂) ?_, ?_⟩
    · rw [← Category.assoc, e₁, ← Category.assoc, e₂]
      simp [f₁, f₂]
    · simp only [pairBase, comp_lift, Limits.pullback.lift_fst_assoc,
        Limits.pullback.lift_snd_assoc]
      rw [← Category.assoc (q₁ ≫ σ₁), ← Category.assoc (q₂ ≫ σ₂), ← Category.assoc (q₁ ≫ σ₁),
        e₁, e₂]
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;> simp [f₁, f₂]
        · rfl
        · rfl
      · simp [f₁]
        rfl

/-- **A natural biequivariant operation over the sum that agrees at zero is the addition.** -/
theorem eq_add {add' : ∀ {Z : Over (Spec (CommRingCat.of k))} (p q : Z ⟶ E.tot),
      p ≫ E.proj ≫ snd A V = q ≫ E.proj ≫ snd A V → (Z ⟶ E.tot)}
    (hproj : ∀ {Z} (p q : Z ⟶ E.tot) (h), add' p q h ≫ E.proj = Φ.add p q h ≫ E.proj)
    (hnat : ∀ {Z Z'} (z : Z' ⟶ Z) (p q : Z ⟶ E.tot) (h),
      z ≫ add' p q h = add' (z ≫ p) (z ≫ q) (by simp only [Category.assoc, h]))
    (hl : ∀ {Z} (p q : Z ⟶ E.tot) (g : Z ⟶ multiplicativeGroup k) (h h'),
      add' (lift p g ≫ E.act) q h' = lift (add' p q h) g ≫ E.act)
    (hr : ∀ {Z} (p q : Z ⟶ E.tot) (g : Z ⟶ multiplicativeGroup k) (h h'),
      add' p (lift q g ≫ E.act) h' = lift (add' p q h) g ≫ E.act)
    (he₀ : e₀ ≫ E.proj = lift 1 (𝟙 V)) (hzero : add' e₀ e₀ rfl = e₀)
    {Z : Over (Spec (CommRingCat.of k))} (p q : Z ⟶ E.tot)
    (h : p ≫ E.proj ≫ snd A V = q ≫ E.proj ≫ snd A V) : add' p q h = Φ.add p q h := by
  let P₀ : pairs E ⟶ E.tot := Limits.pullback.fst _ _
  let Q₀ : pairs E ⟶ E.tot := Limits.pullback.snd _ _
  have h₀ : P₀ ≫ E.proj ≫ snd A V = Q₀ ≫ E.proj ≫ snd A V := Limits.pullback.condition
  let d : pairs E ⟶ multiplicativeGroup k :=
    E.fibreQuotient (Φ.add P₀ Q₀ h₀) (add' P₀ Q₀ h₀) (hproj _ _ _).symm
  have hd : ∀ {Z} (w : Z ⟶ pairs E) (h'),
      lift (Φ.add (w ≫ P₀) (w ≫ Q₀) h') (w ≫ d) ≫ E.act = add' (w ≫ P₀) (w ≫ Q₀) h' :=
    fun {Z} w h' => by
    rw [← Φ.comp_add w P₀ Q₀ h₀, ← hnat w P₀ Q₀ h₀, ← comp_lift, Category.assoc,
      act_fibreQuotient]
  obtain ⟨I, U, hU, hσ⟩ := exists_sectionCover_pairs E
  obtain ⟨c, hc, -⟩ := existsUnique_descend (pairBase E) hU hσ d fun Z a b hab => by
    have e₁ := congrArg (fun r => r ≫ fst _ _ ≫ fst A A) hab
    have e₂ := congrArg (fun r => r ≫ fst _ _ ≫ snd A A) hab
    have e₃ := congrArg (fun r => r ≫ snd _ V) hab
    simp only [pairBase, Category.assoc, lift_fst_assoc, lift_fst, lift_snd] at e₁ e₂ e₃
    have k₁ : (a ≫ P₀) ≫ E.proj = (b ≫ P₀) ≫ E.proj := by
      apply CartesianMonoidalCategory.hom_ext
      · simpa [P₀] using e₁
      · simpa [P₀] using e₃
    have k₂ : (a ≫ Q₀) ≫ E.proj = (b ≫ Q₀) ≫ E.proj := by
      apply CartesianMonoidalCategory.hom_ext
      · simpa [Q₀] using e₂
      · simp only [Category.assoc, ← h₀]
        simpa [P₀] using e₃
    obtain ⟨g₁, hg₁, -⟩ := E.existsUnique_act _ _ k₁
    obtain ⟨g₂, hg₂, -⟩ := E.existsUnique_act _ _ k₂
    have ha : (a ≫ P₀) ≫ E.proj ≫ snd A V = (a ≫ Q₀) ≫ E.proj ≫ snd A V := by
      simp only [Category.assoc, h₀]
    have hb : (b ≫ P₀) ≫ E.proj ≫ snd A V = (b ≫ Q₀) ≫ E.proj ≫ snd A V := by
      simp only [Category.assoc, h₀]
    have hab' : (a ≫ P₀) ≫ E.proj ≫ snd A V = (b ≫ Q₀) ≫ E.proj ≫ snd A V := by
      rw [ha, ← Category.assoc (a ≫ Q₀), k₂, Category.assoc]
    have eμ : Φ.add (b ≫ P₀) (b ≫ Q₀) hb =
        lift (lift (Φ.add (a ≫ P₀) (a ≫ Q₀) ha) g₂ ≫ E.act) g₁ ≫ E.act := by
      rw [← Φ.add_act_right _ _ g₂ ha (by rw [act_proj_snd]; exact ha),
        ← Φ.add_act_left _ _ g₁ _ (by rw [act_proj_snd, act_proj_snd]; exact ha)]
      congr 1 <;> [exact hg₁.symm; exact hg₂.symm]
    have e' : add' (b ≫ P₀) (b ≫ Q₀) hb =
        lift (lift (add' (a ≫ P₀) (a ≫ Q₀) ha) g₂ ≫ E.act) g₁ ≫ E.act := by
      rw [← hr _ _ g₂ ha (by rw [act_proj_snd]; exact ha),
        ← hl _ _ g₁ _ (by rw [act_proj_snd, act_proj_snd]; exact ha)]
      congr 1 <;> [exact hg₁.symm; exact hg₂.symm]
    refine (E.eq_fibreQuotient (hproj _ _ hb).symm (g := a ≫ d) ?_).trans
      (E.eq_fibreQuotient (hproj _ _ hb).symm (hd b hb)).symm
    rw [eμ, act_act_comm _ _ g₁, act_act_comm _ _ g₂, hd a ha, e']
  have hone : ∀ {Z} (a b : Z ⟶ A) (v : Z ⟶ V), lift (lift a b) v ≫ c = 1 := by
    intro Z a b v
    let φ₁ : A ⊗ (A ⊗ V) ⟶ (A ⊗ A) ⊗ V :=
      lift (lift (fst _ _) (snd _ _ ≫ fst A V)) (snd _ _ ≫ snd A V)
    let φ₂ : A ⊗ (A ⊗ V) ⟶ (A ⊗ A) ⊗ V :=
      lift (lift (snd _ _ ≫ fst A V) (fst _ _)) (snd _ _ ≫ snd A V)
    have s₁ := IsAbelianVariety.lift_comp_eq (φ₁ ≫ c) a (lift b v)
    have s₂ := IsAbelianVariety.lift_comp_eq (φ₂ ≫ c) b (lift (1 : Z ⟶ A) v)
    simp only [φ₁, φ₂, comp_lift_assoc, comp_lift, lift_fst, lift_snd, lift_snd_assoc] at s₁ s₂
    rw [s₁, s₂]
    let z₀ : V ⟶ pairs E := Limits.pullback.lift e₀ e₀ rfl
    have hz : z₀ ≫ pairBase E = lift (lift 1 1) (𝟙 V) := by
      simp [z₀, pairBase, comp_lift, reassoc_of% he₀]
    have hd₀ : z₀ ≫ d = 1 := by
      have hp₀ : z₀ ≫ P₀ = e₀ := Limits.pullback.lift_fst _ _ _
      have hq₀ : z₀ ≫ Q₀ = e₀ := Limits.pullback.lift_snd _ _ _
      have e := hd z₀ (by rw [hp₀, hq₀])
      simp only [hp₀, hq₀, Φ.zero_add_zero, hzero] at e
      exact (E.eq_fibreQuotient rfl e).trans
        (E.eq_fibreQuotient rfl (E.action.act_one_point e₀)).symm
    have e := congrArg (v ≫ ·) ((congrArg (· ≫ c) hz.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (z₀ ≫ ·) hc).trans hd₀)))
    simpa [comp_lift_assoc, comp_lift, MonObj.comp_one] using e
  let w : Z ⟶ pairs E := Limits.pullback.lift p q h
  have hp : w ≫ P₀ = p := Limits.pullback.lift_fst _ _ _
  have hq : w ≫ Q₀ = q := Limits.pullback.lift_snd _ _ _
  have hdw : w ≫ d = 1 := by
    rw [← hc, pairBase, ← Category.assoc, comp_lift, comp_lift, hone]
  have e := hd w (by rw [hp, hq]; exact h)
  simp only [hp, hq, hdw] at e
  exact e.symm.trans (E.action.act_one_point _)

/-- **The addition is commutative.** -/
theorem comm [IsCommMonObj A] (he₀ : e₀ ≫ E.proj = lift 1 (𝟙 V))
    {Z : Over (Spec (CommRingCat.of k))} (p q : Z ⟶ E.tot) (h) :
    Φ.add q p h = Φ.add p q h.symm :=
  Φ.eq_add (add' := fun p q h => Φ.add q p h.symm)
    (fun p q h => by rw [Φ.add_proj, Φ.add_proj, mul_comm, h])
    (fun z p q h => Φ.comp_add z q p h.symm)
    (fun p q g h h' => Φ.add_act_right q p g h.symm h'.symm)
    (fun p q g h h' => Φ.add_act_left q p g h.symm h'.symm) he₀ Φ.zero_add_zero p q h.symm

/-- **Zero is neutral.** -/
theorem zero_add (he₀ : e₀ ≫ E.proj = lift 1 (𝟙 V))
    {Z : Over (Spec (CommRingCat.of k))} (p : Z ⟶ E.tot) (h) :
    Φ.add ((p ≫ E.proj ≫ snd A V) ≫ e₀) p h = p := by
  have hzp : ∀ {Z'} (q : Z' ⟶ E.tot),
      ((q ≫ E.proj ≫ snd A V) ≫ e₀) ≫ E.proj ≫ snd A V = q ≫ E.proj ≫ snd A V := fun q => by
    simp [reassoc_of% he₀]
  have hproj : ∀ {Z'} (q : Z' ⟶ E.tot) h', Φ.add ((q ≫ E.proj ≫ snd A V) ≫ e₀) q h' ≫ E.proj =
      q ≫ E.proj := fun q h' => by
    rw [Φ.add_proj]
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [reassoc_of% he₀, MonObj.comp_one]
  -- the sum with zero is translation by a function that comes from the base
  have hz₁ : (E.proj ≫ snd A V ≫ e₀) ≫ E.proj ≫ snd A V = 𝟙 E.tot ≫ E.proj ≫ snd A V := by
    simpa using hzp (𝟙 E.tot)
  have hproj₁ : Φ.add (E.proj ≫ snd A V ≫ e₀) (𝟙 E.tot) hz₁ ≫ E.proj = 𝟙 E.tot ≫ E.proj := by
    simpa using hproj (𝟙 E.tot) (hzp _)
  let d : E.tot ⟶ multiplicativeGroup k :=
    E.fibreQuotient (Φ.add (E.proj ≫ snd A V ≫ e₀) (𝟙 E.tot) hz₁) (𝟙 E.tot) hproj₁
  have hd : ∀ {Z'} (q : Z' ⟶ E.tot) h',
      lift (Φ.add ((q ≫ E.proj ≫ snd A V) ≫ e₀) q h') (q ≫ d) ≫ E.act = q := fun q h' => by
    have e := congrArg (q ≫ ·)
      (E.act_fibreQuotient _ _ hproj₁)
    simp only [comp_lift_assoc, Φ.comp_add, Category.comp_id] at e
    exact (by simpa only [Category.assoc, Category.id_comp] using e)
  obtain ⟨U, hU, hσ⟩ := E.exists_sectionCover
  obtain ⟨c, hc, -⟩ := existsUnique_descend E.proj hU hσ d fun Z' a b hab => by
    obtain ⟨g, hg, -⟩ := E.existsUnique_act a b hab
    have e : Φ.add ((b ≫ E.proj ≫ snd A V) ≫ e₀) b (hzp b) =
        lift (Φ.add ((a ≫ E.proj ≫ snd A V) ≫ e₀) a (hzp a)) g ≫ E.act := by
      rw [← Φ.add_act_right _ _ g (hzp a) (by rw [act_proj_snd]; exact hzp a)]
      congr 1
      · rw [← hg, act_proj_snd]
      · exact hg.symm
    refine (E.eq_fibreQuotient (hproj b (hzp b)) (g := a ≫ d) ?_).trans
      (E.eq_fibreQuotient (hproj b (hzp b)) (hd b _)).symm
    rw [e, act_act_comm, hd a, hg]
  have hone : p ≫ d = 1 := by
    rw [← hc, ← Category.assoc, ← lift_comp_fst_snd (p ≫ E.proj),
      IsAbelianVariety.lift_comp_eq c]
    have e := hd e₀ (by simp [reassoc_of% he₀])
    have hz : (e₀ ≫ E.proj ≫ snd A V) ≫ e₀ = e₀ := by simp [reassoc_of% he₀]
    simp only [hz, Φ.zero_add_zero] at e
    have e' : e₀ ≫ E.proj ≫ c = 1 := by
      rw [hc]
      exact (E.eq_fibreQuotient rfl e).trans
        (E.eq_fibreQuotient rfl (E.action.act_one_point e₀)).symm
    have e'' := congrArg ((p ≫ E.proj ≫ snd A V) ≫ ·) e'
    simpa [reassoc_of% he₀, comp_lift_assoc, MonObj.comp_one] using e''
  have e := hd p h
  rw [hone, E.action.act_one_point] at e
  exact e

end Addition

end SchemeTorsor

end AlgebraicGeometry

end
