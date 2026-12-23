/-
Cancellation of a shifted summand among finite filtered complexes, by counting maps.
-/
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.OrderOfElement

/-!
# Cancellation for finite filtered complexes

A `FiniteLevelled R` is a finite module with an endomorphism, a family of graded pieces that
spans and lives in bounded degrees, and a family of levels.  Only finitely many maps preserving
all this go from one such object to another, and their number determines the object: this is
the counting argument of Lovász.  Hence a nonempty finite family of shifted copies of an object
determines it, when the degree shift determines the level shift.

## Main results

* `GridConcordance.FiniteLevelled.isIso_of_card_hom_eq`: equal numbers of maps from every
  object give an isomorphism.
* `GridConcordance.FiniteLevelled.isIso_of_prod_card_hom_shift`: cancellation of shifted copies.
-/

namespace GridConcordance

variable (R : Type*) [CommRing R]

/-- A finite module with an endomorphism, a spanning family of graded pieces which vanish outside
a bounded range of degrees, and a family of levels. -/
structure FiniteLevelled where
  /-- The underlying module. -/
  carrier : Type
  /-- Addition on the underlying module. -/
  [addCommGroup : AddCommGroup carrier]
  /-- The scalar action on the underlying module. -/
  [module : Module R carrier]
  /-- The underlying module is finite. -/
  [finite : Finite carrier]
  /-- The graded pieces. -/
  grade : ℤ → Submodule R carrier
  /-- The levels. -/
  level : ℤ → Submodule R carrier
  /-- The endomorphism. -/
  d : carrier →ₗ[R] carrier
  /-- The graded pieces span. -/
  iSup_grade : ⨆ m, grade m = ⊤
  /-- The graded pieces vanish outside a bounded range of degrees. -/
  exists_bound : ∃ N : ℕ, ∀ m : ℤ, (N : ℤ) < |m| → grade m = ⊥

namespace FiniteLevelled

variable {R}

instance (X : FiniteLevelled R) : AddCommGroup X.carrier :=
  X.addCommGroup

instance (X : FiniteLevelled R) : Module R X.carrier :=
  X.module

instance (X : FiniteLevelled R) : Finite X.carrier :=
  X.finite

/-- Maps of finite levelled modules: linear maps commuting with the endomorphisms and preserving
the graded pieces and the levels. -/
def Hom (Z X : FiniteLevelled R) : Type :=
  {f : Z.carrier →ₗ[R] X.carrier // f ∘ₗ Z.d = X.d ∘ₗ f ∧
    (∀ m, (Z.grade m).map f ≤ X.grade m) ∧ ∀ m, (Z.level m).map f ≤ X.level m}

instance (Z : FiniteLevelled R) : Finite (Submodule R Z.carrier) :=
  Finite.of_injective (fun K => (K : Set Z.carrier)) SetLike.coe_injective

instance (Z X : FiniteLevelled R) : Finite (Hom Z X) :=
  Finite.of_injective (fun f => (f.1 : Z.carrier → X.carrier))
    fun _ _ h => Subtype.ext (DFunLike.coe_injective h)

/-- The zero map. -/
instance (Z X : FiniteLevelled R) : Zero (Hom Z X) :=
  ⟨⟨0, by simp, fun m => by simp, fun m => by simp⟩⟩

/-- Composition of maps. -/
def Hom.comp {Z X Y : FiniteLevelled R} (g : Hom X Y) (f : Hom Z X) : Hom Z Y :=
  ⟨g.1 ∘ₗ f.1, by rw [LinearMap.comp_assoc, f.2.1, ← LinearMap.comp_assoc, g.2.1,
      LinearMap.comp_assoc],
    fun m => by
      rw [Submodule.map_comp]
      exact (Submodule.map_mono (f.2.2.1 m)).trans (g.2.2.1 m),
    fun m => by
      rw [Submodule.map_comp]
      exact (Submodule.map_mono (f.2.2.2 m)).trans (g.2.2.2 m)⟩

/-- The identity map. -/
def Hom.id (X : FiniteLevelled R) : Hom X X :=
  ⟨LinearMap.id, by simp, fun m => by simp, fun m => by simp⟩

/-- The quotient by a submodule stable under the endomorphism, with the images of the pieces and
of the levels. -/
def quot (Z : FiniteLevelled R) (K : Submodule R Z.carrier) (hK : K ≤ K.comap Z.d) :
    FiniteLevelled R where
  carrier := Z.carrier ⧸ K
  finite := Finite.of_surjective K.mkQ K.mkQ_surjective
  grade m := (Z.grade m).map K.mkQ
  level m := (Z.level m).map K.mkQ
  d := K.mapQ K Z.d hK
  iSup_grade := by
    rw [← Submodule.map_iSup, Z.iSup_grade, Submodule.map_top, Submodule.range_mkQ]
  exists_bound := Z.exists_bound.imp fun N hN m hm => by rw [hN m hm, Submodule.map_bot]

/-- The number of injective maps. -/
noncomputable def injCard (Z X : FiniteLevelled R) : ℕ :=
  Nat.card {f : Hom Z X // Function.Injective f.1}

/-- The kernel of a map is stable. -/
theorem ker_le_comap {Z X : FiniteLevelled R} (f : Hom Z X) :
    LinearMap.ker f.1 ≤ (LinearMap.ker f.1).comap Z.d := fun z hz => by
  have h := LinearMap.congr_fun f.2.1 z
  simp only [LinearMap.comp_apply, LinearMap.mem_ker.1 hz, map_zero] at h
  simpa [Submodule.mem_comap] using h

/-- A map with kernel `K` is the same as an injective map from the quotient by `K`. -/
noncomputable def kerFibreEquiv (Z X : FiniteLevelled R) (K : Submodule R Z.carrier)
    (hK : K ≤ K.comap Z.d) :
    {f : Hom Z X // LinearMap.ker f.1 = K} ≃
      {g : Hom (Z.quot K hK) X // Function.Injective g.1} where
  toFun f := ⟨⟨K.liftQ f.1.1 f.2.ge, Submodule.linearMap_qext K (LinearMap.ext fun z =>
      LinearMap.congr_fun f.1.2.1 z),
    fun m => le_of_eq_of_le ((Submodule.map_comp _ _ _).symm.trans
      (congrArg (Submodule.map · (Z.grade m)) (K.liftQ_mkQ _ f.2.ge))) (f.1.2.2.1 m),
    fun m => le_of_eq_of_le ((Submodule.map_comp _ _ _).symm.trans
      (congrArg (Submodule.map · (Z.level m)) (K.liftQ_mkQ _ f.2.ge))) (f.1.2.2.2 m)⟩,
    LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ f.2.ge f.2.le)⟩
  invFun g := ⟨⟨g.1.1 ∘ₗ K.mkQ, LinearMap.ext fun z => LinearMap.congr_fun g.1.2.1 (K.mkQ z),
      fun m => le_of_eq_of_le (Submodule.map_comp _ _ _) (g.1.2.2.1 m),
      fun m => le_of_eq_of_le (Submodule.map_comp _ _ _) (g.1.2.2.2 m)⟩,
    (LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.2 g.2)).trans K.ker_mkQ⟩
  left_inv _ := Subtype.ext (Subtype.ext (K.liftQ_mkQ _ _))
  right_inv _ := Subtype.ext (Subtype.ext (Submodule.linearMap_qext K (K.liftQ_mkQ _ _)))

/-- The number of maps is the sum over the stable submodules of the numbers of injective maps
from the quotients. -/
theorem card_hom_eq_sum (Z X : FiniteLevelled R)
    [Fintype {K : Submodule R Z.carrier // K ≤ K.comap Z.d}] :
    Nat.card (Hom Z X) =
      ∑ K : {K : Submodule R Z.carrier // K ≤ K.comap Z.d}, (Z.quot K.1 K.2).injCard X := by
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv fun f : Hom Z X =>
      (⟨LinearMap.ker f.1, ker_le_comap f⟩ : {K : Submodule R Z.carrier // K ≤ K.comap Z.d})),
    Nat.card_sigma]
  refine Finset.sum_congr rfl fun K _ => Nat.card_congr ?_
  exact (Equiv.subtypeEquivRight fun f => Subtype.ext_iff).trans (kerFibreEquiv Z X K.1 K.2)

/-- Injective maps from the quotient by the zero submodule are those from the object. -/
theorem injCard_quot_bot (Z X : FiniteLevelled R) (h : ⊥ ≤ (⊥ : Submodule R Z.carrier).comap Z.d) :
    (Z.quot ⊥ h).injCard X = Z.injCard X :=
  (Nat.card_congr ((Equiv.subtypeEquivRight fun _ => LinearMap.ker_eq_bot.symm).trans
    (kerFibreEquiv Z X ⊥ h))).symm

/-- Equal numbers of maps from every object give equal numbers of injective maps. -/
theorem injCard_eq_of_card_hom_eq {X Y : FiniteLevelled R}
    (h : ∀ Z : FiniteLevelled R, Nat.card (Hom Z X) = Nat.card (Hom Z Y))
    (Z : FiniteLevelled R) : Z.injCard X = Z.injCard Y := by
  induction hn : Nat.card Z.carrier using Nat.strong_induction_on generalizing Z with
  | _ n ih =>
    subst hn
    have : Fintype {K : Submodule R Z.carrier // K ≤ K.comap Z.d} := Fintype.ofFinite _
    have hsum := h Z
    rw [card_hom_eq_sum, card_hom_eq_sum] at hsum
    let K₀ : {K : Submodule R Z.carrier // K ≤ K.comap Z.d} := ⟨⊥, bot_le⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ K₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ K₀)] at hsum
    simp only [K₀, injCard_quot_bot] at hsum
    refine Nat.add_right_cancel (hsum.trans (congrArg (_ + ·) (Finset.sum_congr rfl ?_).symm))
    intro K hK
    refine ih _ ?_ _ rfl
    obtain ⟨z, hzK, hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      fun e : K.1 = ⊥ => (Finset.mem_erase.1 hK).1 (Subtype.ext e)
    have : Fintype Z.carrier := Fintype.ofFinite _
    have : Fintype (Z.carrier ⧸ K.1) := Fintype.ofFinite _
    refine lt_of_eq_of_lt (Nat.card_eq_fintype_card (α := Z.carrier ⧸ K.1)) ?_
    rw [Nat.card_eq_fintype_card]
    refine Fintype.card_lt_of_surjective_not_injective K.1.mkQ K.1.mkQ_surjective fun hi => hz ?_
    exact hi (by simpa using hzK)

/-- An isomorphism: maps both ways composing to the identities. -/
def IsIso (X Y : FiniteLevelled R) : Prop :=
  ∃ (f : Hom X Y) (g : Hom Y X), g.1 ∘ₗ f.1 = LinearMap.id ∧ f.1 ∘ₗ g.1 = LinearMap.id

/-- An injective endomorphism of a finite object has a left inverse which is a map. -/
theorem exists_leftInverse_of_injective {X : FiniteLevelled R} (e : Hom X X)
    (he : Function.Injective e.1) : ∃ e' : Hom X X, e'.1 ∘ₗ e.1 = LinearMap.id := by
  have hpow : ∀ j : ℕ, ∃ p : Hom X X, p.1 = e.1 ^ j := fun j => by
    induction j with
    | zero => exact ⟨Hom.id X, rfl⟩
    | succ j ih =>
      obtain ⟨p, hp⟩ := ih
      exact ⟨p.comp e, by rw [pow_succ, ← hp]; rfl⟩
  have hinj : ∀ j : ℕ, Function.Injective (e.1 ^ j) := fun j => by
    induction j with
    | zero => exact fun _ _ h => h
    | succ j ih => rw [pow_succ, Module.End.mul_eq_comp, LinearMap.coe_comp]; exact ih.comp he
  obtain ⟨a, b, heq, hab⟩ := Function.not_injective_iff.1 (not_injective_infinite_finite
    fun j : ℕ => ((e.1 ^ j : Module.End R X.carrier) : X.carrier → X.carrier))
  wlog hlt : a < b generalizing a b with H
  · exact H b a heq.symm hab.symm (lt_of_le_of_ne (not_lt.1 hlt) hab.symm)
  obtain ⟨p, hp⟩ := hpow (b - a - 1)
  refine ⟨p, LinearMap.ext fun x => hinj a ?_⟩
  have hb : e.1 ^ b = e.1 ^ a * (p.1 * e.1) := by
    rw [hp, ← pow_succ, ← pow_add]
    congr 1
    omega
  calc (e.1 ^ a) (p.1 (e.1 x)) = (e.1 ^ b) x := by rw [hb]; rfl
    _ = (e.1 ^ a) x := (congrFun heq x).symm

/-- **Equal numbers of maps from every object give an isomorphism.** -/
theorem isIso_of_card_hom_eq {X Y : FiniteLevelled R}
    (h : ∀ Z : FiniteLevelled R, Nat.card (Hom Z X) = Nat.card (Hom Z Y)) : IsIso X Y := by
  have hX : Nonempty {f : Hom X Y // Function.Injective f.1} := by
    have h1 : 0 < X.injCard X := Nat.card_pos_iff.2
      ⟨⟨⟨Hom.id X, Function.injective_id⟩⟩, inferInstance⟩
    rw [injCard_eq_of_card_hom_eq h X] at h1
    exact (Nat.card_pos_iff.1 h1).1
  have hY : Nonempty {f : Hom Y X // Function.Injective f.1} := by
    have h1 : 0 < Y.injCard Y := Nat.card_pos_iff.2
      ⟨⟨⟨Hom.id Y, Function.injective_id⟩⟩, inferInstance⟩
    rw [← injCard_eq_of_card_hom_eq h Y] at h1
    exact (Nat.card_pos_iff.1 h1).1
  obtain ⟨⟨f, hf⟩⟩ := hX
  obtain ⟨⟨g, hg⟩⟩ := hY
  obtain ⟨e, he⟩ := exists_leftInverse_of_injective (g.comp f) (hg.comp hf)
  obtain ⟨e', he'⟩ := exists_leftInverse_of_injective (f.comp g) (hf.comp hg)
  have hl : (e.comp g).1 ∘ₗ f.1 = LinearMap.id := he
  have hr : (e'.comp f).1 ∘ₗ g.1 = LinearMap.id := he'
  refine ⟨f, e.comp g, hl, LinearMap.ext fun y => ?_⟩
  have hbij : Function.Bijective (f.1 ∘ g.1) :=
    Finite.injective_iff_bijective.1 (hf.comp hg)
  obtain ⟨x, rfl⟩ := hbij.2 y
  exact congrArg f.1 (LinearMap.congr_fun hl (g.1 x))

/-- The shift by `s` of the degrees and by `t` of the levels. -/
def shift (X : FiniteLevelled R) (s t : ℤ) : FiniteLevelled R where
  carrier := X.carrier
  grade m := X.grade (m - s)
  level m := X.level (m - t)
  d := X.d
  iSup_grade := by
    rw [← X.iSup_grade]
    exact (Equiv.subRight s).iSup_comp
  exists_bound := by
    obtain ⟨N, hN⟩ := X.exists_bound
    refine ⟨N + s.natAbs, fun m hm => hN _ ?_⟩
    have := abs_sub_abs_le_abs_sub m s
    push_cast at hm
    omega

/-- An isomorphism gives equal numbers of maps into the two objects. -/
theorem IsIso.card_hom_eq {X Y : FiniteLevelled R} (h : IsIso X Y) (Z : FiniteLevelled R) :
    Nat.card (Hom Z X) = Nat.card (Hom Z Y) := by
  obtain ⟨f, g, hgf, hfg⟩ := h
  exact Nat.card_congr
    { toFun := f.comp
      invFun := g.comp
      left_inv := fun u => Subtype.ext (show g.1 ∘ₗ f.1 ∘ₗ u.1 = u.1 by
        rw [← LinearMap.comp_assoc, hgf, LinearMap.id_comp])
      right_inv := fun u => Subtype.ext (show f.1 ∘ₗ g.1 ∘ₗ u.1 = u.1 by
        rw [← LinearMap.comp_assoc, hfg, LinearMap.id_comp]) }

/-- There is only the zero map between objects living in disjoint degrees. -/
theorem card_hom_eq_one {Z X : FiniteLevelled R}
    (h : ∀ m, Z.grade m = ⊥ ∨ X.grade m = ⊥) : Nat.card (Hom Z X) = 1 := by
  refine Nat.card_eq_one_iff_exists.2 ⟨0, fun f => Subtype.ext ?_⟩
  refine LinearMap.ker_eq_top.1 (eq_top_iff.2 ?_)
  rw [← Z.iSup_grade]
  refine iSup_le fun m z hz => ?_
  rcases h m with h | h
  · rw [h, Submodule.mem_bot] at hz
    simp [hz]
  · have := f.2.2.1 m ⟨z, hz, rfl⟩
    rwa [h, Submodule.mem_bot] at this

/-- Two shifts in a row are one shift by the sums. -/
theorem card_hom_shift_shift (Z X : FiniteLevelled R) (a b c e : ℤ) :
    Nat.card (Hom ((Z.shift a b).shift c e) X) = Nat.card (Hom (Z.shift (a + c) (b + e)) X) := by
  refine Nat.card_congr
    { toFun := fun f => ⟨f.1, f.2.1, fun m => le_of_eq_of_le ?_ (f.2.2.1 m),
        fun m => le_of_eq_of_le ?_ (f.2.2.2 m)⟩
      invFun := fun f => ⟨f.1, f.2.1, fun m => le_of_eq_of_le ?_ (f.2.2.1 m),
        fun m => le_of_eq_of_le ?_ (f.2.2.2 m)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  all_goals
    refine congrArg (Submodule.map f.1) ?_
    first
      | exact congrArg Z.grade (by ring)
      | exact congrArg Z.level (by ring)

/-- A shift by zero changes no number of maps. -/
theorem card_hom_shift_zero (Z X : FiniteLevelled R) :
    Nat.card (Hom (Z.shift 0 0) X) = Nat.card (Hom Z X) := by
  refine Nat.card_congr
    { toFun := fun f => ⟨f.1, f.2.1, fun m => le_of_eq_of_le ?_ (f.2.2.1 m),
        fun m => le_of_eq_of_le ?_ (f.2.2.2 m)⟩
      invFun := fun f => ⟨f.1, f.2.1, fun m => le_of_eq_of_le ?_ (f.2.2.1 m),
        fun m => le_of_eq_of_le ?_ (f.2.2.2 m)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  all_goals
    refine congrArg (Submodule.map f.1) ?_
    first
      | exact congrArg Z.grade (by ring)
      | exact congrArg Z.level (by ring)

/-- **Cancellation of shifted copies.**  Let a nonempty finite family of shifts be given in which
the degree determines the level.  If the products of the numbers of maps from the shifted objects
into `X` and into `Y` agree for every object, then `X` and `Y` are isomorphic. -/
theorem isIso_of_prod_card_hom_shift {X Y : FiniteLevelled R} {ι : Type*} [Fintype ι] [Nonempty ι]
    (s t : ι → ℤ) (hst : ∀ i j, s i = s j → t i = t j)
    (h : ∀ Z : FiniteLevelled R, ∏ i, Nat.card (Hom (Z.shift (-s i) (-t i)) X) =
      ∏ i, Nat.card (Hom (Z.shift (-s i) (-t i)) Y)) : IsIso X Y := by
  classical
  refine isIso_of_card_hom_eq fun Z => ?_
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ s Finset.univ_nonempty
  have main : ∀ (k : ℕ) (Z : FiniteLevelled R),
      (∀ j : ℤ, (k : ℤ) ≤ j → ∀ m, Z.grade (m - j) = ⊥ ∨ (X.grade m = ⊥ ∧ Y.grade m = ⊥)) →
      Nat.card (Hom Z X) = Nat.card (Hom Z Y) := fun k => by
    induction k with
    | zero =>
      intro Z hZ
      have h0 : ∀ m, Z.grade m = ⊥ ∨ (X.grade m = ⊥ ∧ Y.grade m = ⊥) := fun m => by
        simpa using hZ 0 le_rfl m
      rw [card_hom_eq_one fun m => (h0 m).imp_right And.left,
        card_hom_eq_one fun m => (h0 m).imp_right And.right]
    | succ k ih =>
      intro Z hZ
      have key := h (Z.shift (s i₀) (t i₀))
      simp only [card_hom_shift_shift] at key
      rw [← Finset.prod_filter_mul_prod_filter_not _ (fun i => s i = s i₀),
        ← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset ι) (fun i => s i = s i₀)
          (f := fun i => Nat.card (Hom (Z.shift (s i₀ + -s i) (t i₀ + -t i)) Y))] at key
      have hconst : ∀ W : FiniteLevelled R,
          (∏ i ∈ Finset.univ.filter (fun i => s i = s i₀),
            Nat.card (Hom (Z.shift (s i₀ + -s i) (t i₀ + -t i)) W)) =
          Nat.card (Hom Z W) ^ (Finset.univ.filter fun i => s i = s i₀).card := fun W => by
        refine Finset.prod_eq_pow_card fun i hi => ?_
        have hi' := (Finset.mem_filter.1 hi).2
        rw [hi', hst i i₀ hi', add_neg_cancel, add_neg_cancel, card_hom_shift_zero]
      rw [hconst, hconst, Finset.prod_congr rfl (g := fun i =>
          Nat.card (Hom (Z.shift (s i₀ + -s i) (t i₀ + -t i)) Y)) fun i hi => ?_] at key
      · have hne : (Finset.univ.filter fun i => s i = s i₀).card ≠ 0 :=
          Finset.card_ne_zero.2 ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
        refine Nat.pow_left_injective hne ?_
        refine Nat.eq_of_mul_eq_mul_right (Finset.prod_pos fun i _ => ?_) key
        exact Nat.card_pos_iff.2 ⟨⟨0⟩, inferInstance⟩
      · refine ih _ fun j hj m => ?_
        have hlt : s i < s i₀ :=
          lt_of_le_of_ne (hi₀ i (Finset.mem_univ _)) (Finset.mem_filter.1 hi).2
        have := hZ (j + (s i₀ - s i)) (by push_cast; omega) m
        rw [show m - (j + (s i₀ - s i)) = m - j - (s i₀ + -s i) by ring] at this
        exact this
  obtain ⟨NZ, hNZ⟩ := Z.exists_bound
  obtain ⟨NX, hNX⟩ := X.exists_bound
  obtain ⟨NY, hNY⟩ := Y.exists_bound
  refine main (NZ + NX + NY + 1) Z fun j hj m => ?_
  by_cases hm : (NZ : ℤ) < |m - j|
  · exact .inl (hNZ _ hm)
  · have h1 := abs_sub_abs_le_abs_sub j m
    rw [abs_sub_comm] at h1
    have h2 := le_abs_self j
    push_cast at hj
    exact .inr ⟨hNX _ (by omega), hNY _ (by omega)⟩

end FiniteLevelled

end GridConcordance
