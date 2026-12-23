/-
The endomorphisms of the empty word in the skein category with coupons.
-/
import Canon.Lemmas.CategoryTheory.CupPower
import Canon.Lemmas.Homfly.SkeinCategory.Spanning
import Canon.Lemmas.Homfly.SUNSkein.CouponInduction
import Canon.Lemmas.Homfly.SUNSkein.Ribbon
import Canon.Lemmas.Homfly.SUNSkein.TangleInclusion
import Canon.Lemmas.QuiverSeries.Bridge.PairClosure
import Canon.Lemmas.Tangle.Ribbon.SignedCount
import Canon.Lemmas.TensorCat.Equivalence.Ribbon

/-!
# The empty word has only scalar endomorphisms

Coupons move to the bottom and to the top of a tangle with coupons.  In a closed one there are as
many coupons of either kind, and the trace closes each pair to an antisymmetriser, so a closed
tangle with coupons is a closed tangle, and that is a multiple of the empty tangle.

* `Homfly.CouponSkeinCategory.exists_smul_id_unit`: the statement.
-/

open CategoryTheory MonoidalCategory BraidRep TangleB
open TensorCat (WithCoupons)

universe w

noncomputable section

namespace Homfly.CouponSkeinCategory

variable {k : Type w} [Field k] {N : ℕ}

/-- The morphisms without coupons. -/
def plainTangles : MorphismProperty (CouponTangle k N) :=
  fun X Y f => ∃ t : WithCoupons.ends X ⟶ WithCoupons.ends Y, f = WithCoupons.of t

/-- The morphisms without coupons form an open class. -/
theorem isOpenClass_plainTangles : IsOpenClass (plainTangles (k := k) (N := N)) where
  comp := by
    rintro X Y Z f g ⟨t, rfl⟩ ⟨u, rfl⟩
    exact ⟨t ≫ u, WithCoupons.of_comp t u⟩
  whiskerLeft X := by
    rintro Y Z f ⟨t, rfl⟩
    exact ⟨WithCoupons.ends X ◁ t, WithCoupons.whiskerLeft_of X t⟩
  whiskerRight := by
    rintro X Y f ⟨t, rfl⟩ Z
    exact ⟨t ▷ WithCoupons.ends Z, WithCoupons.of_whiskerRight t Z⟩
  id X := ⟨𝟙 _, rfl⟩
  associator X Y Z := ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  leftUnitor X := ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  rightUnitor X := ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  braiding X Y := ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- The word of the ends of a coupon, as an object with coupons. -/
abbrev endsObj : CouponTangle k N := WithCoupons.inclusion.obj (couponPoints k N)

/-- The cup: the coupon with outgoing strands. -/
abbrev cupCoupon : 𝟙_ (CouponTangle k N) ⟶ endsObj :=
  WithCoupons.coupon (dom := couponSource k N) (cod := couponTarget k N) false

/-- The cap: the coupon with incoming strands. -/
abbrev capCoupon : endsObj ⟶ 𝟙_ (CouponTangle k N) :=
  WithCoupons.coupon (dom := couponSource k N) (cod := couponTarget k N) true

/-- Being the cup. -/
inductive IsOutCoupon : ∀ {Q : CouponTangle k N}, (𝟙_ (CouponTangle k N) ⟶ Q) → Prop
  | intro : IsOutCoupon cupCoupon

/-- Being the cap. -/
inductive IsInCoupon : ∀ {Q : CouponTangle k N}, (Q ⟶ 𝟙_ (CouponTangle k N)) → Prop
  | intro : IsInCoupon capCoupon

/-- **Every tangle with coupons has them at its bottom and top.** -/
theorem hasBoundaryForm {X Y : CouponTangle k N} (f : X ⟶ Y) :
    HasBoundaryForm plainTangles IsOutCoupon IsInCoupon f := by
  have hW := isOpenClass_plainTangles (k := k) (N := N)
  induction f using WithCoupons.hom_induction with
  | of t => exact HasBoundaryForm.of_mem hW ⟨t, rfl⟩
  | coupon i =>
    cases i with
    | true => exact HasBoundaryForm.of_cap hW IsInCoupon.intro
    | false => exact HasBoundaryForm.of_cup hW IsOutCoupon.intro
  | comp _ _ hf hg => exact hf.comp hW hg
  | tensor _ _ hf hg => exact hf.tensor hW hg

/-- A closed tangle with coupons: powers of the coupons around a tangle. -/
theorem exists_eq_cupPow_comp_capPow
    (f : 𝟙_ (CouponTangle k N) ⟶ 𝟙_ (CouponTangle k N)) :
    ∃ (a b : ℕ) (t : WithCoupons.ends (tensorPow (endsObj (k := k) (N := N)) a) ⟶
        WithCoupons.ends (tensorPow (endsObj (k := k) (N := N)) b)),
      f = cupPow cupCoupon a ≫ WithCoupons.of t ≫ capPow capCoupon b := by
  have hW := isOpenClass_plainTangles (k := k) (N := N)
  obtain ⟨Q, R, o, i, t, ho, hi, ht, rfl⟩ := hasBoundaryForm f
  obtain ⟨a, e, he, rfl⟩ := ho.exists_eq_cupPow hW cupCoupon (fun h => by
    cases h; exact ⟨𝟙 _, hW.id _, (Category.comp_id _).symm⟩)
  obtain ⟨b, e', he', rfl⟩ := hi.exists_eq_capPow hW capCoupon (fun h => by
    cases h; exact ⟨𝟙 _, hW.id _, (Category.id_comp _).symm⟩)
  obtain ⟨u, hu⟩ := hW.comp he (hW.comp (hW.leftUnitor Q).2
    (hW.comp ht (hW.comp (hW.leftUnitor R).1 he')))
  refine ⟨a, b, u, ?_⟩
  rw [← hu]
  monoidal

/-- The signed number of points of a juxtaposition. -/
theorem signedCount_tensor (u v : FT) :
    signedCount (u ⊗ v : FT) = signedCount u + signedCount v :=
  signedCount_append u v

/-- The number of upward points of some points. -/
theorem signedCount_wordObj_tensorPow (m : ℕ) :
    signedCount (tensorPow (wordObj k [false]) m).obj = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    refine (signedCount_tensor (FT.of [false]) _).trans ?_
    rw [ih, show signedCount (FT.of [false]) = 1 from rfl]
    push_cast; ring

/-- The number of upward points of the ends of some coupons. -/
theorem signedCount_tensorPow (a : ℕ) :
    signedCount (WithCoupons.ends (tensorPow (endsObj (k := k) (N := N)) a)) = (a * N : ℕ) := by
  induction a with
  | zero => rw [Nat.zero_mul]; rfl
  | succ a ih =>
    refine (signedCount_tensor (couponPoints k N) _).trans ?_
    rw [ih, show signedCount (couponPoints k N) = N from signedCount_wordObj_tensorPow N]
    push_cast; ring

/-- A cup followed by a cap is the trace of the cap followed by the cup. -/
theorem comp_eq_ribbonTrace {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {X : C} (u : 𝟙_ C ⟶ X)
    (h : X ⟶ 𝟙_ C) : u ≫ h = TensorCat.ribbonTrace θ (h ≫ u) := by
  rw [← TensorCat.ribbonTrace_comm θ u h, QuiverSeries.ribbonTrace_unit hθ]

variable (x s : kˣ)

/-- The class of a tangle with coupons. -/
def couponClass : CouponTangle k N ⥤ CouponSkeinCategory k N x s where
  obj X := (couponSkeinIdeal k N x s).quotientFunctor.obj ⟨X⟩
  map {X Y} f := (couponSkeinIdeal k N x s).quotientFunctor.map
    (FreeLinear.single (X := ⟨X⟩) (Y := ⟨Y⟩) f)
  map_id X := (couponSkeinIdeal k N x s).quotientFunctor.map_id ⟨X⟩
  map_comp {X Y Z} f g := (congrArg (couponSkeinIdeal k N x s).quotientFunctor.map
      (FreeLinear.single_comp_single (X := ⟨X⟩) (Y := ⟨Y⟩) (Z := ⟨Z⟩) f g).symm).trans
    ((couponSkeinIdeal k N x s).quotientFunctor.map_comp _ _)

/-- The class of a juxtaposition. -/
theorem couponClass_tensorHom {X Y X' Y' : CouponTangle k N} (f : X ⟶ Y) (g : X' ⟶ Y') :
    (couponClass x s).map (f ⊗ₘ g) = (couponClass x s).map f ⊗ₘ (couponClass x s).map g :=
  (congrArg (couponSkeinIdeal k N x s).quotientFunctor.map
    (FreeLinear.tensorHom_single (W := ⟨X⟩) (X := ⟨Y⟩) (Y := ⟨X'⟩) (Z := ⟨Y'⟩) f g).symm).trans
    (TensorIdeal.quotientFunctor_map_tensorHom _ _ _)

/-- The inclusion of the tangles carries juxtapositions to tensor products. -/
theorem inclusion_tensorHom {a b a' b' : FT} (f : a ⟶ b) (g : a' ⟶ b') :
    (inclusion (k := k) (N := N) x s).map (f ⊗ₘ g) =
      (inclusion x s).map f ⊗ₘ (inclusion x s).map g :=
  ((Category.comp_id _).symm.trans
    ((Functor.LaxMonoidal.μ_natural (inclusion (k := k) (N := N) x s) f g).trans
      (Category.id_comp _))).symm

/-- The combinations of classes of tangles between two words. -/
abbrev tangleSpan (a b : FT) :
    Submodule k ((inclusion (k := k) (N := N) x s).obj a ⟶ (inclusion x s).obj b) :=
  Submodule.span k (Set.range fun t : a ⟶ b => (inclusion x s).map t)

/-- A combination of tangles has its value in the span of the tangles. -/
theorem combValue_mem {X Y : FreeLinear k FT} (f : X ⟶ Y) :
    combValue x s X Y f ∈ tangleSpan (N := N) x s X.obj Y.obj := by
  induction f using FreeLinear.hom_induction with
  | zero => simp
  | add f g hf hg => rw [map_add]; exact add_mem hf hg
  | smul r f hf => rw [map_smul]; exact Submodule.smul_mem _ r hf
  | hsingle t => rw [combValue_single]; exact Submodule.subset_span ⟨t, rfl⟩

/-- Juxtaposed combinations of tangles. -/
theorem tensorHom_mem {a b a' b' : FT}
    {f : (inclusion (k := k) (N := N) x s).obj a ⟶ (inclusion x s).obj b}
    (hf : f ∈ tangleSpan x s a b)
    {g : (inclusion (k := k) (N := N) x s).obj a' ⟶ (inclusion x s).obj b'}
    (hg : g ∈ tangleSpan x s a' b') :
    f ⊗ₘ g ∈ tangleSpan x s (a ⊗ a') (b ⊗ b') := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨t, rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨u, rfl⟩ := hg
      exact Submodule.subset_span ⟨t ⊗ₘ u, inclusion_tensorHom x s t u⟩
    | zero => erw [MonoidalPreadditive.tensor_zero]; exact zero_mem _
    | add _ _ _ _ h h' => erw [MonoidalPreadditive.tensor_add]; exact add_mem h h'
    | smul r _ _ h =>
      erw [MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
        ← MonoidalCategory.tensorHom_def]
      exact Submodule.smul_mem _ r h
  | zero => erw [MonoidalPreadditive.zero_tensor]; exact zero_mem _
  | add _ _ _ _ h h' => erw [MonoidalPreadditive.add_tensor]; exact add_mem h h'
  | smul r _ _ h =>
    erw [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      ← MonoidalCategory.tensorHom_def]
    exact Submodule.smul_mem _ r h

/-- Caps followed by as many cups are a combination of tangles. -/
theorem capPow_comp_cupPow_mem : ∀ a : ℕ,
    (couponClass x s).map (capPow capCoupon a ≫ cupPow cupCoupon a) ∈
      tangleSpan x s (WithCoupons.ends (tensorPow (endsObj (k := k) (N := N)) a))
        (WithCoupons.ends (tensorPow (endsObj (k := k) (N := N)) a))
  | 0 => by
    refine Submodule.subset_span ⟨𝟙 _, ?_⟩
    exact ((inclusion (k := k) (N := N) x s).map_id _).trans
      ((congrArg (couponClass (k := k) (N := N) x s).map (Category.id_comp _)).trans
        ((couponClass (k := k) (N := N) x s).map_id _)).symm
  | a + 1 => by
    have e : capPow capCoupon (a + 1) ≫ cupPow cupCoupon (a + 1) =
        (capCoupon ≫ cupCoupon) ⊗ₘ
          (capPow (capCoupon (k := k) (N := N)) a ≫ cupPow cupCoupon a) := by
      change ((_ ⊗ₘ _) ≫ _) ≫ _ ≫ (_ ⊗ₘ _) = _
      rw [Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom]
    rw [e]
    erw [couponClass_tensorHom]
    refine tensorHom_mem x s ?_ (capPow_comp_cupPow_mem a)
    rw [Functor.map_comp]
    change couponIn x s ≫ couponOut x s ∈ _
    rw [couponIn_comp_couponOut]
    exact combValue_mem x s _

/-- The inclusion of the tangles preserves the twists. -/
theorem preservesTwist_inclusion :
    TensorCat.PreservesTwist (inclusion (k := k) (N := N) x s) FT.twist (twist x s) :=
  fun _ => rfl

/-- A closed tangle is a multiple of the empty one. -/
theorem map_closed_mem (t : FT.of [] ⟶ FT.of []) :
    (inclusion (k := k) (N := N) x s).map t ∈
      Submodule.span k {𝟙 ((inclusion (k := k) (N := N) x s).obj (FT.of []))} := by
  refine (Submodule.span_le.2 ?_) (Homfly.map_mem_span_braid (inclusion (k := k) (N := N) x s)
    (v := (s ^ N)⁻¹) (map_crossing x s) (map_kink x s) (map_circle x s) 0 t)
  rintro _ ⟨b, rfl⟩
  refine Submodule.subset_span ?_
  refine Set.mem_singleton_iff.2 ?_
  change (inclusion (k := k) (N := N) x s).map (rep (FT.of [false]) 0 b).hom = _
  rw [rep_eq_one_of_le_one _ (Nat.zero_le 1)]
  exact (inclusion (k := k) (N := N) x s).map_id _

/-- **The empty word has only scalar endomorphisms.** -/
theorem exists_smul_id_unit (hN : 0 < N)
    (f : 𝟙_ (CouponSkeinCategory k N x s) ⟶ 𝟙_ (CouponSkeinCategory k N x s)) :
    ∃ c : k, f = c • 𝟙 _ := by
  suffices h : f ∈ Submodule.span k {𝟙 (𝟙_ (CouponSkeinCategory k N x s))} by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
    exact ⟨c, hc.symm⟩
  obtain ⟨g, rfl⟩ := (couponSkeinIdeal k N x s).quotientFunctor_map_surjective
    (withCouponObj ⟨FT.of []⟩ : FreeLinear k (CouponTangle k N)) (withCouponObj ⟨FT.of []⟩) f
  induction g using FreeLinear.hom_induction with
  | zero => rw [Functor.map_zero]; exact zero_mem _
  | add f g hf hg => rw [Functor.map_add]; exact add_mem hf hg
  | smul r f hf => rw [Functor.map_smul]; exact Submodule.smul_mem _ r hf
  | hsingle g =>
    change (couponClass x s).map g ∈ _
    obtain ⟨a, b, t, rfl⟩ := exists_eq_cupPow_comp_capPow g
    obtain rfl : a = b := by
      have h := FramedHom.signedCount_eq t
      rw [signedCount_tensorPow, signedCount_tensorPow] at h
      exact Nat.eq_of_mul_eq_mul_right hN (Nat.cast_injective h)
    have hr := isRibbon_twist (k := k) (N := N) x s
    rw [Functor.map_comp]
    erw [comp_eq_ribbonTrace hr]
    have assocEq : (couponClass x s).map (WithCoupons.of t ≫ capPow capCoupon a) ≫
        (couponClass x s).map (cupPow cupCoupon a) =
        (couponClass x s).map (WithCoupons.of t) ≫
          (couponClass x s).map (capPow capCoupon a ≫ cupPow cupCoupon a) := by
      simp only [Functor.map_comp, Category.assoc]
    erw [assocEq]
    generalize hM : (couponClass x s).map (capPow capCoupon a ≫ cupPow cupCoupon a) = M
    have hmem := capPow_comp_cupPow_mem (k := k) (N := N) x s a
    rw [hM] at hmem
    clear hM
    induction hmem using Submodule.span_induction with
    | mem M hM =>
      obtain ⟨u, rfl⟩ := hM
      change TensorCat.ribbonTrace _
        ((inclusion x s).map t ≫ (inclusion x s).map u) ∈ _
      rw [← Functor.map_comp]
      erw [TensorCat.ribbonTrace_map (inclusion x s) (preservesTwist_inclusion x s)]
      erw [Category.id_comp, Category.comp_id]
      exact map_closed_mem x s _
    | zero => erw [Limits.comp_zero, TensorCat.ribbonTrace_zero]; exact zero_mem _
    | add _ _ _ _ h h' =>
      erw [Preadditive.comp_add, TensorCat.ribbonTrace_add]; exact add_mem h h'
    | smul r _ _ h =>
      erw [Linear.comp_smul, TensorCat.ribbonTrace_smul]; exact Submodule.smul_mem _ r h

end Homfly.CouponSkeinCategory

end
