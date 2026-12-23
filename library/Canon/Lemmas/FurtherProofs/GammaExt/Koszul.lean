import Canon.Lemmas.FurtherProofs.GammaExt.GroupRing
import Canon.Lemmas.FurtherProofs.GammaExt.TensorsThree

/-!
# The Koszul complex of the group rings of the groups `ℤᵐ`

The elements `xᵢ - 1` of the group ring of `ℤᵐ` give an exact sequence of functors on finite pointed
sets from alternating tensors with three and two indices to tuples, to the group ring and to the
group ring of `ℤ⁰`.  It shows that the functor of group rings has no extensions of degree five by an
additive functor with injective value at `⟨1⟩`.

## Main definitions and results

* `HigherCat.GammaExt.koszulOne`, `HigherCat.GammaExt.koszulTwo`, `HigherCat.GammaExt.koszulThree`:
  the maps of the Koszul complex.
* `HigherCat.GammaExt.subsingleton_ext_groupRing`: the extensions of the functor of group rings.
-/

universe w

open CategoryTheory Limits Abelian

namespace HigherCat.GammaExt

theorem eq_zero_of_nsmul_eq_zero {m : ℕ} {n : ℕ} (hn : n ≠ 0) {x : GroupRing m} (h : n • x = 0) :
    x = 0 := by
  ext a
  have h' := congrArg (fun t => t.coeff a) h
  rw [AddMonoidAlgebra.coeff_smul_apply] at h'
  exact (smul_eq_zero.1 h').resolve_left hn

theorem eq_zero_of_add_self {m : ℕ} (x : GroupRing m) (h : x + x = 0) : x = 0 :=
  eq_zero_of_nsmul_eq_zero two_ne_zero ((two_nsmul x).trans h)

/-- The combination `∑ aᵢ (xᵢ - 1)` of a tuple of elements of the group ring of `ℤᵐ`. -/
noncomputable def koszulOne : tuples.obj groupRing ⟶ groupRing where
  app := fun m : ℕ => AddCommGrpCat.ofHom
    { toFun := fun a : Fin m → GroupRing m => ∑ i, a i * coordinate i
      map_zero' := Finset.sum_eq_zero fun _ _ => zero_mul _
      map_add' := fun a b => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => add_mul _ _ _ }
  naturality := fun (m k : ℕ) f => AddCommGrpCat.hom_ext <| AddMonoidHom.ext
    fun a : Fin m → GroupRing m => by
    change ∑ j : Fin k, (∑ i : Fin m, if f.hom.toFun i.succ = j.succ then ringMap f (a i) else 0) *
      coordinate j = ringMap f (∑ i : Fin m, a i * coordinate i)
    rw [map_sum]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, ringMap_pointElement, ← sum_ite_succ pointElement rfl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rfl
    · rw [zero_mul, mul_zero]

/-- Opposite coefficients give opposite combinations of the elements `xᵢ - 1`. -/
theorem sum_add_sum_eq_zero {m : ℕ} {a b : Fin m → GroupRing m} (h : ∀ i, a i + b i = 0) :
    ∑ i, a i * coordinate i + ∑ i, b i * coordinate i = 0 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← add_mul, h, zero_mul]

/-- The map `b ↦ (∑ⱼ bᵢⱼ (xⱼ - 1))ᵢ` from alternating tensors to tuples. -/
noncomputable def koszulTwo : kerFunctor (symSum groupRing) ⟶ tuples.obj groupRing :=
  kerFunctor.ι _ ≫ tuples.map koszulOne

/-- The map `c ↦ (∑ₖ cᵢⱼₖ (xₖ - 1))ᵢⱼ` from alternating tensors with three indices to alternating
tensors. -/
noncomputable def koszulThree : alternatingThree groupRing ⟶ kerFunctor (symSum groupRing) :=
  subFunctor.lift (hK := map_mem_ker _)
    (kerFunctor.ι _ ≫ kerFunctor.ι _ ≫ tuples.map (tuples.map koszulOne)) fun _ c =>
      funext fun i => funext fun j => sum_add_sum_eq_zero (alternatingThree_add c i j)

/-- The map from the group ring of `ℤᵐ` to that of `ℤ⁰`. -/
noncomputable def augmentation :
    groupRing ⟶ (Functor.const SegalGamma).obj (groupRing.obj (0 : ℕ)) where
  app := fun m : ℕ => groupRing.map (SegalGamma.toZero m)
  naturality := fun (m k : ℕ) f => by
    refine (groupRing.map_comp _ _).symm.trans ((congrArg _ ?_).trans (Category.comp_id _).symm)
    exact SegalGamma.comp_toZero f

/-- The combination of the elements `xᵢ - 1` with an alternating family of coefficients is zero. -/
theorem sum_alternating_eq_zero {m : ℕ} (b : Fin m → Fin m → GroupRing m)
    (hb : ∀ i j, b i j + b j i = 0) : ∑ i, (∑ j, b i j * coordinate j) * coordinate i = 0 := by
  refine eq_zero_of_add_self _ ?_
  simp only [Finset.sum_mul]
  nth_rw 2 [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  linear_combination coordinate i * coordinate j * hb i j

theorem isExactAt_koszulOne : IsExactAt (J := SegalGamma) koszulOne augmentation :=
  fun m : ℕ => fun x : GroupRing m => by
  constructor
  · exact fun hx => exists_sum_coordinate x hx
  · rintro ⟨(a : Fin m → GroupRing m), rfl⟩
    change ringMap (SegalGamma.toZero m) (∑ i : Fin m, a i * coordinate i) = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_mul, ringMap_pointElement]
    exact mul_zero _

theorem isExactAt_koszulTwo : IsExactAt (J := SegalGamma) koszulTwo koszulOne :=
  fun m : ℕ => fun a : Fin m → GroupRing m => by
  constructor
  · intro ha
    obtain ⟨b, hb₁, -, hb₂⟩ := exists_alternating_of_sum_eq_zero (isRegularFamily_coordinate m)
      Finset.univ a (fun i hi => absurd (Finset.mem_univ i) hi) ha
    exact ⟨⟨b, funext fun i => funext fun j => hb₁ i j⟩, funext hb₂⟩
  · rintro ⟨b, rfl⟩
    exact sum_alternating_eq_zero b.1 fun i j => congrFun (congrFun b.2 i) j

theorem isExactAt_koszulThree : IsExactAt (J := SegalGamma) koszulThree koszulTwo :=
  fun m : ℕ => fun b => by
  constructor
  · intro hb
    obtain ⟨c, hc₁, hc₂, hc₃⟩ := exists_alternating_of_sum_eq_zero_two
      (isRegularFamily_coordinate m) eq_zero_of_add_self Finset.univ b.1
      (fun i j => congrFun (congrFun b.2 i) j) (fun i hi => absurd (Finset.mem_univ i) hi)
      fun i => congrFun hb i
    exact ⟨⟨⟨c, entry_ext hc₁⟩, entry_ext hc₂⟩, Subtype.ext (funext fun i => funext fun j =>
      hc₃ i j)⟩
  · rintro ⟨c, rfl⟩
    exact funext fun i => sum_alternating_eq_zero (entry groupRing c.1.1 i)
      fun j k => alternatingLast_add c.1 i j k

/-- On a set with at most three points, an alternating tensor with three indices has only one entry
up to sign, so that it is zero if its image is. -/
theorem eq_zero_of_alternating {m : ℕ} (hm : m ≤ 3) (c : Fin m → Fin m → Fin m → GroupRing m)
    (h₁ : ∀ i j k, c i j k + c i k j = 0) (h₂ : ∀ i j k, c i j k + c j i k = 0)
    (hc : ∀ i j, ∑ k, c i j k * coordinate k = 0) (i j k : Fin m) : c i j k = 0 := by
  have e₁ : ∀ i j, c i j j = 0 := fun i j => eq_zero_of_add_self _ (h₁ i j j)
  have e₂ : ∀ i j, c i i j = 0 := fun i j => eq_zero_of_add_self _ (h₂ i i j)
  have e₃ : ∀ i j, c i j i = 0 := fun i j => by
    have h := h₁ i j i
    rwa [e₂, add_zero] at h
  by_cases hij : i = j
  · rw [hij, e₂]
  by_cases hik : i = k
  · rw [hik, e₃]
  by_cases hjk : j = k
  · rw [hjk, e₁]
  have h := hc i j
  rw [Finset.sum_eq_single k (fun l _ hl => ?_) fun h => absurd (Finset.mem_univ k) h] at h
  · exact (mul_eq_zero.1 h).resolve_right (coordinate_ne_zero k)
  · have hl' : l = i ∨ l = j := by omega
    rcases hl' with rfl | rfl
    · rw [e₃, zero_mul]
    · rw [e₁, zero_mul]

variable [HasExt.{w} (SegalGamma ⥤ AddCommGrpCat.{0})] {A : SegalGamma ⥤ AddCommGrpCat.{0}}

/-- The functor of the group rings of the groups `ℤᵐ` has no extensions of degree five by an
additive functor `A` with `A⟨1⟩` injective. -/
theorem subsingleton_ext_groupRing (hA : IsSeparated A) (hD : Injective (A.obj (1 : ℕ))) :
    Subsingleton (Ext.{w} groupRing A 5) := by
  have h₃ : Subsingleton (Ext.{w} (kerFunctor koszulThree) A 2) :=
    subsingleton_ext_of_small hA hD 2 _ fun m hm c => Subtype.ext (Subtype.ext (Subtype.ext
      (entry_ext (eq_zero_of_alternating hm (entry groupRing c.1.1.1) (alternatingLast_add c.1.1)
        (alternatingThree_add c.1) fun i j => congrFun (congrFun (congrArg Subtype.val c.2) i) j))))
  have h₂ : Subsingleton (Ext.{w} (kerFunctor koszulTwo) A 3) :=
    subsingleton_kerFunctor (J := SegalGamma) (fun _ => Subtype.val_injective)
      (isExactAt_ι koszulThree) isExactAt_koszulThree A 2 h₃
      (subsingleton_ext_alternatingThree hA hD (fun _ => eq_zero_of_add_self) fun _ x h =>
        eq_zero_of_nsmul_eq_zero three_ne_zero (((succ_nsmul x 2).trans
          (congrArg (· + x) (two_nsmul x))).trans h))
  have h₁ : Subsingleton (Ext.{w} (kerFunctor koszulOne) A 4) :=
    subsingleton_kerFunctor (J := SegalGamma) (fun _ => Subtype.val_injective)
      (isExactAt_ι koszulTwo) isExactAt_koszulTwo A 3 h₂
      (subsingleton_ext_alternatingTwo hA hD fun _ => eq_zero_of_add_self)
  have h₀ : Subsingleton (Ext.{w} (kerFunctor augmentation) A 5) :=
    subsingleton_kerFunctor (J := SegalGamma) (fun _ => Subtype.val_injective)
      (isExactAt_ι koszulOne) isExactAt_koszulOne A 4 h₁ (subsingleton_ext_tuples hA hD _ 4)
  refine subsingleton_of_ker (J := SegalGamma) (ψ := augmentation) (fun m x => ?_) A 5 h₀
    (subsingleton_ext_const hA _ 4)
  refine ⟨(groupRing.map (SegalGamma.zeroTo m)).hom x,
    (map_comp_apply groupRing _ _ x).symm.trans ?_⟩
  exact congrArg (fun t => t.hom x) ((congrArg groupRing.map ((SegalGamma.zeroTo_comp _).trans
    SegalGamma.zeroTo_zero)).trans (groupRing.map_id _))

end HigherCat.GammaExt
