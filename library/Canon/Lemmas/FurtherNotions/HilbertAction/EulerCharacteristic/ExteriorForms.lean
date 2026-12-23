/-
The products with the exterior powers of the duals of the tautological bundles.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.LineForms

/-!
# Exterior powers of the duals of the tautological bundles

The fibre of the tautological bundle `V` at an ideal `I` of colength `n` is `ℂ[x, y] / I`.  So the
sections of the product of a sheaf `G` with the exterior power `Λ^i V^∨` are the alternating forms
with values in `G` in `i` arguments from `ℂ[x, y]` that vanish on the ideal.

## Main definitions and results

* `Supplements.HilbertKTheory.exteriorForms n i G`: the product of `G` with `Λ^i V^∨`.
* `Supplements.HilbertKTheory.IsCoherent.exteriorForms`: it is coherent if `G` is.
* `Supplements.HilbertKTheory.IsAdditive.eq_exteriorForms`: its value at a fixed point is the one
  of `G` times an elementary symmetric function of the characters of the cells.
-/

noncomputable section

open CategoryTheory
open Function (update update_self update_of_ne update_idem apply_update)

namespace Supplements.HilbertKTheory

open Functions Site

variable {s : Finset ℕ} {n i : ℕ} {G : Site s ⥤ ModuleCat.{0} ℂ} {A A' : Site s}

/-- The degree of a product of monomials. -/
abbrev sumDegree (m : Fin i → ℕ × ℕ) : ℤ × ℤ := ∑ k, degree (m k)

theorem sumDegree_comp (m : Fin i → ℕ × ℕ) (σ : Equiv.Perm (Fin i)) :
    sumDegree (m ∘ σ) = sumDegree m :=
  Equiv.sum_comp σ fun k => degree (m k)

theorem sumDegree_update (m : Fin i → ℕ × ℕ) (k : Fin i) (b : ℕ × ℕ) :
    sumDegree m - sumDegree (update m k b) = degree (m k) - degree b := by
  have h : (fun l => degree (update m k b l)) = update (fun l => degree (m l)) k (degree b) :=
    funext fun l => apply_update (fun _ => degree) m k b l
  rw [sumDegree, sumDegree, h, Finset.sum_update_of_mem (Finset.mem_univ k),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k), Finset.sdiff_singleton_eq_erase]
  abel

/-- The change of an argument, with the coefficient of `b` in the monomial at the place `k`. -/
def argumentHom (A : Site s) (B : A.chart) (m : Fin i → ℕ × ℕ) (k : Fin i) (b : B.1) :
    A.up (sumDegree (update m k b)) ⟶ A.up (sumDegree m) :=
  homOf (subset_refl A.chart) (coeff_mem_piece B (m k) b) (by
    rw [add_sub_add_left_eq_sub, sumDegree_update])

/-- The same section for another order of the arguments. -/
def orderHom (A : Site s) (m : Fin i → ℕ × ℕ) (σ : Equiv.Perm (Fin i)) :
    A.up (sumDegree (m ∘ σ)) ⟶ A.up (sumDegree m) :=
  restrict (subset_refl A.chart) (by rw [sumDegree_comp])

/-- The **alternating forms** in `i` arguments from `ℂ[x, y]` with values in `G` that vanish on the
ideal of colength `n`. -/
def exteriorSubmodule (n i : ℕ) (G : Site s ⥤ ModuleCat.{0} ℂ) (A : Site s) :
    Submodule ℂ (∀ m : Fin i → ℕ × ℕ, G.obj (A.up (sumDegree m))) where
  carrier := {ω | (∀ m (σ : Equiv.Perm (Fin i)),
      G.map (orderHom A m σ) (ω (m ∘ σ)) = (Equiv.Perm.sign σ : ℤ) • ω m) ∧
    ∀ (A' : Site s) (g : A ⟶ A') (B : A'.chart), B.1.card = n → ∀ m k,
      G.map (Hom.up g (sumDegree m)) (ω m) = ∑ b : B.1, G.map (argumentHom A' B m k b)
        (G.map (Hom.up g (sumDegree (update m k b))) (ω (update m k b)))}
  add_mem' hω hη := ⟨fun m σ => by
      simp only [Pi.add_apply, map_add, hω.1 m σ, hη.1 m σ, smul_add],
    fun A' g B hB m k => by
      simp only [Pi.add_apply, map_add, hω.2 A' g B hB m k, hη.2 A' g B hB m k,
        Finset.sum_add_distrib]⟩
  zero_mem' := ⟨fun m σ => by simp, fun A' g B hB m k => by simp⟩
  smul_mem' c ω hω := ⟨fun m σ => by
      simp only [Pi.smul_apply, map_smul, hω.1 m σ, smul_comm c],
    fun A' g B hB m k => by
      simp only [Pi.smul_apply, map_smul, hω.2 A' g B hB m k, Finset.smul_sum]⟩

/-- The map of families of sections for a morphism. -/
def exteriorMap (i : ℕ) (G : Site s ⥤ ModuleCat.{0} ℂ) (f : A ⟶ A') :
    (∀ m : Fin i → ℕ × ℕ, G.obj (A.up (sumDegree m))) →ₗ[ℂ]
      ∀ m : Fin i → ℕ × ℕ, G.obj (A'.up (sumDegree m)) :=
  LinearMap.pi fun m => (G.map (Hom.up f (sumDegree m))).hom ∘ₗ LinearMap.proj m

theorem exteriorMap_mem (f : A ⟶ A') {ω : ∀ m : Fin i → ℕ × ℕ, G.obj (A.up (sumDegree m))}
    (hω : ω ∈ exteriorSubmodule n i G A) : exteriorMap i G f ω ∈ exteriorSubmodule n i G A' := by
  refine ⟨fun m σ => ?_, fun A'' g B hB m k => ?_⟩
  · show G.map (orderHom A' m σ) (G.map (Hom.up f _) (ω (m ∘ σ))) =
      (Equiv.Perm.sign σ : ℤ) • G.map (Hom.up f _) (ω m)
    rw [← map_zsmul, ← hω.1 m σ, map_map, map_map]
    refine map_congr ?_ _
    simp [orderHom, restrict, res_self]
  · have h := hω.2 A'' (f ≫ g) B hB m k
    simp only [up_comp, G.map_comp, ModuleCat.comp_apply] at h
    exact h

variable (n i G) in
/-- The **tensor product** of `G` with the exterior power `Λ^i V^∨` of the dual of the tautological
bundle of the ideals of colength `n`. -/
def exteriorForms : Site s ⥤ ModuleCat.{0} ℂ where
  obj A := ModuleCat.of ℂ (exteriorSubmodule n i G A)
  map f := ModuleCat.ofHom ((exteriorMap i G f).restrict fun _ => exteriorMap_mem f)
  map_id A := ModuleCat.hom_ext <| LinearMap.ext fun ω => Subtype.ext <| funext fun m => by
    show G.map (Hom.up (𝟙 A) (sumDegree m)) (ω.1 m) = ω.1 m
    rw [up_id, G.map_id]
    rfl
  map_comp f g := ModuleCat.hom_ext <| LinearMap.ext fun ω => Subtype.ext <| funext fun m => by
    show G.map (Hom.up (f ≫ g) (sumDegree m)) (ω.1 m) = _
    rw [up_comp, G.map_comp]
    rfl

/-! ### The forms over a chart -/

/-- A morphism for equal arguments. -/
def castHom {m m' : Fin i → ℕ × ℕ} (h : m = m') (f : A.up (sumDegree m) ⟶ A') :
    A.up (sumDegree m') ⟶ A' :=
  homOf (A := A.up (sumDegree m')) (Hom.le (A := A.up (sumDegree m)) f)
    (Hom.mem (A := A.up (sumDegree m)) f) (by rw [h])

/-- The values at equal arguments. -/
theorem map_castHom (ω : ∀ m : Fin i → ℕ × ℕ, G.obj (A.up (sumDegree m))) {m m' : Fin i → ℕ × ℕ}
    (h : m = m') (f : A.up (sumDegree m) ⟶ A') : G.map (castHom h f) (ω m') = G.map f (ω m) := by
  subst h
  rfl

/-- One basis suffices to test whether a family of sections is a form. -/
theorem mem_exteriorSubmodule_iff (hG : IsLinear G) (B : A.chart) (hB : B.1.card = n)
    {ω : ∀ m : Fin i → ℕ × ℕ, G.obj (A.up (sumDegree m))} : ω ∈ exteriorSubmodule n i G A ↔
      (∀ m (σ : Equiv.Perm (Fin i)),
        G.map (orderHom A m σ) (ω (m ∘ σ)) = (Equiv.Perm.sign σ : ℤ) • ω m) ∧
      ∀ m k, ω m = ∑ b : B.1, G.map (argumentHom A B m k b) (ω (update m k b)) := by
  refine and_congr_right fun _ => ⟨fun h m k => ?_, fun h A' g B' hB' m k => ?_⟩
  · have h1 := h A (𝟙 A) B hB m k
    simpa only [up_id, G.map_id, ModuleCat.id_apply] using h1
  · have h1 (m) : G.map (Hom.up g (sumDegree m)) (ω m) =
        ∑ b : B.1, G.map (argumentHom A B m k b ≫ Hom.up g (sumDegree m)) (ω (update m k b)) := by
      conv_lhs => rw [h m k]
      rw [map_sum]
      exact Finset.sum_congr rfl fun b _ => map_map _ _ _
    have h2 (b' : B'.1) (b : B.1) : update (update m k b') k (b : ℕ × ℕ) = update m k b :=
      update_idem _ _ _
    simp only [h1, map_sum, map_map, ← map_castHom ω (h2 _ _)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => hG.map_sum ?_ _
    have h3 := coeff_eq_sum B' ⟨B, Hom.le g B.2⟩ (hB.trans hB'.symm).le (m k) b
    simp only [castHom, homOf_fn, comp_fn, up_fn, argumentHom, update_self]
    show res (Hom.le g) (coeff B (m k) b) * Hom.fn g = ∑ b' : B'.1,
      res (subset_refl A'.chart) (res (Hom.le g) (coeff B b' b) * Hom.fn g) * coeff B' (m k) b'
    simp only [res_coeff, res_self]
    rw [h3, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b' _ => by ring

/-- The members of a set in some order. -/
def tuple {B : Finset (ℕ × ℕ)} (S : B.powersetCard i) (k : Fin i) : ℕ × ℕ :=
  (S.1.equivFinOfCardEq (Finset.mem_powersetCard.1 S.2).2).symm k

/-- A form that vanishes on the subsets of a basis is zero. -/
theorem eq_zero_of_mem_exteriorSubmodule (hG : IsLinear G) (B : A.chart) (hB : B.1.card = n)
    {ω : ∀ m : Fin i → ℕ × ℕ, G.obj (A.up (sumDegree m))} (hω : ω ∈ exteriorSubmodule n i G A)
    (h : ∀ S : B.1.powersetCard i, ω (tuple S) = 0) : ω = 0 := by
  obtain ⟨h1, h2⟩ := (mem_exteriorSubmodule_iff hG B hB).1 hω
  have h3 (c : Fin i → ℕ × ℕ) (hc : ∀ k, c k ∈ B.1) : ω c = 0 := by
    by_cases hinj : Function.Injective c
    · let S : B.1.powersetCard i := ⟨Finset.univ.image c, Finset.mem_powersetCard.2
        ⟨Finset.image_subset_iff.2 fun k _ => hc k, by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]⟩⟩
      let e : Fin i ≃ S.1 := .ofBijective
        (fun k => ⟨c k, Finset.mem_image_of_mem c (Finset.mem_univ k)⟩)
        ⟨fun k l hkl => hinj (congrArg Subtype.val hkl), fun ⟨x, hx⟩ => by
          obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
          exact ⟨k, rfl⟩⟩
      let σ : Equiv.Perm (Fin i) :=
        (S.1.equivFinOfCardEq (Finset.mem_powersetCard.1 S.2).2).symm.trans e.symm
      have hσ : tuple S = c ∘ σ := funext fun k => congrArg Subtype.val (e.apply_symm_apply _).symm
      have h5 : ω (c ∘ σ) = 0 := hσ ▸ h S
      have h6 := h1 c σ
      rw [h5, map_zero] at h6
      obtain h7 | h7 := Int.units_eq_one_or (Equiv.Perm.sign σ) <;> simpa [h7] using h6.symm
    · obtain ⟨k, l, hkl, hne⟩ := Function.not_injective_iff.1 hinj
      have hσ : c ∘ Equiv.swap k l = c := funext fun j => by
        rw [Function.comp_apply, Equiv.swap_apply_def]
        split_ifs <;> simp_all
      have h5 := h1 c (Equiv.swap k l)
      rw [← map_castHom ω hσ, map_congr (g := 𝟙 _) (by simp [castHom, orderHom, restrict]),
        G.map_id, Equiv.Perm.sign_swap hne] at h5
      have h6 : (2 : ℂ) • ω c = 0 := by
        rw [two_smul]
        exact add_eq_zero_iff_eq_neg.2 (h5.trans (by simp))
      exact (smul_eq_zero.1 h6).resolve_left two_ne_zero
  have h4 (T : Finset (Fin i)) : ∀ m : Fin i → ℕ × ℕ, (∀ k ∉ T, m k ∈ B.1) → ω m = 0 := by
    induction T using Finset.induction_on with
    | empty => exact fun m hm => h3 m fun k => hm k (Finset.notMem_empty k)
    | insert k T hk ih =>
      refine fun m hm => (h2 m k).trans (Finset.sum_eq_zero fun b _ => ?_)
      rw [ih (update m k b), map_zero]
      intro l hl
      obtain rfl | hlk := eq_or_ne l k
      · rw [update_self]
        exact b.2
      · rw [update_of_ne hlk]
        exact hm l (by simp [hlk, hl])
  exact funext fun m => h4 Finset.univ m fun k hk => (hk (Finset.mem_univ k)).elim

theorem tuple_mem {B : Finset (ℕ × ℕ)} (S : B.powersetCard i) (k : Fin i) : tuple S k ∈ B :=
  (Finset.mem_powersetCard.1 S.2).1 (Subtype.coe_prop _)

theorem tuple_injective {B : Finset (ℕ × ℕ)} (S : B.powersetCard i) :
    Function.Injective (tuple S) :=
  Subtype.val_injective.comp (Equiv.injective _)

/-- The minor of the coefficients of some monomials for a subset of a basis. -/
def tupleMinor (B : A.chart) (m : Fin i → ℕ × ℕ) (S : B.1.powersetCard i) : Functions A.chart :=
  (Matrix.of fun k l => coeff B (m k) ⟨tuple S l, tuple_mem S l⟩).det

theorem tupleMinor_comp (B : A.chart) (m : Fin i → ℕ × ℕ) (σ : Equiv.Perm (Fin i))
    (S : B.1.powersetCard i) : tupleMinor B (m ∘ σ) S = Equiv.Perm.sign σ * tupleMinor B m S :=
  Matrix.det_permute σ (.of fun k l => coeff B (m k) ⟨tuple S l, tuple_mem S l⟩)

/-- The minors are linear in each argument. -/
theorem tupleMinor_eq_sum (B : A.chart) (m : Fin i → ℕ × ℕ) (k : Fin i) (S : B.1.powersetCard i) :
    tupleMinor B m S = ∑ b : B.1, coeff B (m k) b * tupleMinor B (update m k b) S := by
  let N (k l : Fin i) : Functions A.chart := coeff B (m k) ⟨tuple S l, tuple_mem S l⟩
  let r (b : B.1) (l : Fin i) : Functions A.chart := coeff B b ⟨tuple S l, tuple_mem S l⟩
  have h1 : N k = ∑ b : B.1, coeff B (m k) b • r b := funext fun l => by
    rw [Finset.sum_apply]
    exact coeff_eq_sum B B le_rfl _ _
  have h2 (b : B.1) : tupleMinor B (update m k b) S = Matrix.det (update N k (r b)) := by
    refine congrArg Matrix.det (Matrix.ext fun l j => ?_)
    obtain rfl | h := eq_or_ne l k
    · simp [r]
    · simp [N, update_of_ne h]
  have h3 := (Matrix.detRowAlternating :
    (Fin i → Functions A.chart) [⋀^Fin i]→ₗ[_] _).map_update_sum Finset.univ k
      (fun b : B.1 => coeff B (m k) b • r b) N
  rw [← h1, Function.update_eq_self] at h3
  refine h3.trans (Finset.sum_congr rfl fun b _ => ?_)
  rw [h2]
  exact Matrix.det_updateRow_smul N k _ _

theorem tupleMinor_tuple (B : A.chart) (S S' : B.1.powersetCard i) :
    tupleMinor B (tuple S) S' = if S = S' then 1 else 0 := by
  split_ifs with h
  · subst h
    refine (congrArg Matrix.det (Matrix.ext fun k l => ?_)).trans Matrix.det_one
    refine (coeff_basis B ⟨tuple S k, tuple_mem S k⟩ _).trans ?_
    rw [Matrix.one_apply]
    exact if_congr (Subtype.ext_iff.trans (tuple_injective S).eq_iff) rfl rfl
  · obtain ⟨k, hk⟩ : ∃ k, tuple S k ∉ S'.1 := by
      by_contra! h1
      refine h (Subtype.ext (Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_))
      · have h2 := h1 (S.1.equivFinOfCardEq (Finset.mem_powersetCard.1 S.2).2 ⟨x, hx⟩)
        rwa [tuple, Equiv.symm_apply_apply] at h2
      · rw [(Finset.mem_powersetCard.1 S.2).2, (Finset.mem_powersetCard.1 S'.2).2]
    refine Matrix.det_eq_zero_of_row_eq_zero k fun l => ?_
    refine (coeff_basis B ⟨tuple S k, tuple_mem S k⟩ _).trans (if_neg fun h1 => hk ?_)
    have h2 : tuple S k = tuple S' l := congrArg Subtype.val h1
    exact h2 ▸ Subtype.coe_prop _

/-- The minor as a morphism. -/
def minorHom (A : Site s) (B : A.chart) (m : Fin i → ℕ × ℕ) (S : B.1.powersetCard i) :
    A.up (sumDegree (tuple S)) ⟶ A.up (sumDegree m) :=
  homOf (A := A.up (sumDegree (tuple S))) (subset_refl A.chart) (f := tupleMinor B m S)
    (det_mem_piece fun k _ => coeff_mem_piece B (m k) _) (add_sub_add_left_eq_sub _ _ _)

/-- The form with given values on the subsets of a basis. -/
theorem exists_exteriorForm (hG : IsLinear G) (B : A.chart) (hB : B.1.card = n)
    (y : ∀ S : B.1.powersetCard i, G.obj (A.up (sumDegree (tuple S)))) :
    ∃ ω ∈ exteriorSubmodule n i G A, ∀ S : B.1.powersetCard i, ω (tuple S) = y S := by
  let ω : ∀ m : Fin i → ℕ × ℕ, G.obj (A.up (sumDegree m)) := fun m =>
    ∑ S : B.1.powersetCard i, G.map (minorHom A B m S) (y S)
  refine ⟨ω, (mem_exteriorSubmodule_iff hG B hB).2 ⟨fun m σ => ?_, fun m k => ?_⟩, fun S => ?_⟩
  · show G.map _ (∑ S : B.1.powersetCard i, G.map (minorHom A B (m ∘ σ) S) (y S)) =
      (Equiv.Perm.sign σ : ℤ) • ∑ S : B.1.powersetCard i, G.map (minorHom A B m S) (y S)
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun S _ => (map_map _ _ _).trans ?_
    rw [← Int.cast_smul_eq_zsmul ℂ]
    refine hG.map_smul ?_ _
    show res (subset_refl A.chart) (tupleMinor B (m ∘ σ) S) * 1 =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) • tupleMinor B m S
    rw [mul_one, res_self, tupleMinor_comp, Int.cast_smul_eq_zsmul, zsmul_eq_mul]
  · show ∑ S : B.1.powersetCard i, G.map (minorHom A B m S) (y S) =
      ∑ b : B.1, G.map (argumentHom A B m k b)
        (∑ S : B.1.powersetCard i, G.map (minorHom A B (update m k b) S) (y S))
    simp only [map_sum, map_map]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => hG.map_sum ?_ _
    refine (tupleMinor_eq_sum B m k S).trans (Finset.sum_congr rfl fun b _ => ?_)
    rw [mul_comm]
    exact congrArg (· * _) (res_self _ _).symm
  · refine (Finset.sum_eq_single S (fun S' _ hS' => hG.map_zero ?_ _) (by simp)).trans ?_
    · exact (tupleMinor_tuple B S S').trans (if_neg hS'.symm)
    · have h : minorHom A B (tuple S) S = 𝟙 _ :=
        hom_ext ((tupleMinor_tuple B S S).trans (if_pos rfl))
      rw [h, G.map_id]
      rfl

/-- The values of forms on the subsets of a set of monomials. -/
def exteriorValues (B : Finset (ℕ × ℕ)) (n i : ℕ) (G : Site s ⥤ ModuleCat.{0} ℂ) :
    exteriorForms n i G ⟶ piSheaf fun S : B.powersetCard i => shift (sumDegree (tuple S)) ⋙ G where
  app A := ModuleCat.ofHom
    (LinearMap.pi fun S => LinearMap.proj (tuple S) ∘ₗ Submodule.subtype _)

theorem bijective_exteriorValues (hG : IsLinear G) (B : A.chart) (hB : B.1.card = n) :
    Function.Bijective ((exteriorValues B.1 n i G).app A) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun ω hω => Subtype.ext ?_, fun y => ?_⟩
  · exact eq_zero_of_mem_exteriorSubmodule hG B hB ω.2 fun S => congrFun hω S
  · obtain ⟨ω, hω, h⟩ := exists_exteriorForm hG B hB y
    exact ⟨⟨ω, hω⟩, funext h⟩

/-- Over a chart the product with the exterior power is a direct sum of twists. -/
def isoOverExteriorForms {M : Finset (Finset (ℕ × ℕ))} (hG : IsLinear G) (B : M)
    (hB : B.1.card = n) : IsoOver M (exteriorForms n i G)
      (piSheaf fun S : B.1.powersetCard i => shift (sumDegree (tuple S)) ⋙ G) where
  app A hA := LinearEquiv.ofBijective ((exteriorValues B.1 n i G).app A).hom
    (bijective_exteriorValues hG ⟨B, hA B.2⟩ hB)
  naturality f _ _ ω := app_map (f := exteriorValues B.1 n i G) f ω

/-- The product of a coherent sheaf with an exterior power is coherent. -/
protected theorem IsCoherent.exteriorForms (hG : IsCoherent G) (hn : n ∈ s) (i : ℕ) :
    IsCoherent (exteriorForms n i G) :=
  isCoherent_of_isoOver fun A => by
    obtain ⟨B, hB, hn⟩ := Finset.mem_image.1 (A.image_card.symm ▸ hn)
    exact ⟨_, isCoherent_piSheaf fun S : B.powersetCard i => hG.shift (sumDegree (tuple S)),
      ⟨isoOverExteriorForms hG.isLinear ⟨B, hB⟩ hn⟩⟩

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {q t : K}
  {e : (Site s ⥤ ModuleCat.{0} ℂ) → V} {M : Finset (Finset (ℕ × ℕ))}

theorem character_sumDegree (hq : q ≠ 0) (ht : t ≠ 0) (m : Fin i → ℕ × ℕ) :
    q ^ (sumDegree m).1 * t ^ (sumDegree m).2 =
      ∏ k, q ^ (degree (m k)).1 * t ^ (degree (m k)).2 := by
  let χ : Multiplicative (ℤ × ℤ) →* K :=
    { toFun := fun w => q ^ w.toAdd.1 * t ^ w.toAdd.2
      map_one' := by simp
      map_mul' := fun v w => by
        rw [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add₀ hq, zpow_add₀ ht, mul_mul_mul_comm] }
  exact map_prod χ (fun k => Multiplicative.ofAdd (degree (m k))) Finset.univ

/-- The value at the product with an exterior power of an additive function that depends only on the
sheaves over a chart. -/
theorem IsAdditive.eq_exteriorForms (he : IsAdditive q t e) (hq : q ≠ 0) (ht : t ≠ 0)
    (hM : ∀ F G, IsCoherent F → IsCoherent G → IsoOver M F G → e F = e G) (hG : IsCoherent G)
    (hn : n ∈ s) (B : M) (hB : B.1.card = n) (i : ℕ) : e (exteriorForms n i G) =
      (∑ S ∈ B.1.powersetCard i, ∏ b ∈ S, q ^ (degree b).1 * t ^ (degree b).2) • e G := by
  have h (S : B.1.powersetCard i) := hG.shift (sumDegree (tuple S))
  rw [hM _ _ (hG.exteriorForms hn i) (isCoherent_piSheaf h) (isoOverExteriorForms hG.isLinear B hB),
    (he.isCoherent_piSheaf_and h).2, Finset.sum_smul]
  refine Eq.trans (Finset.sum_congr rfl fun S _ => ?_) (Finset.sum_coe_sort (B.1.powersetCard i)
    fun S => (∏ b ∈ S, q ^ (degree b).1 * t ^ (degree b).2) • e G)
  rw [he.eq_shift hG, character_sumDegree hq ht]
  refine congrArg (· • e G) ?_
  refine (Equiv.prod_comp (S.1.equivFinOfCardEq (Finset.mem_powersetCard.1 S.2).2).symm fun b =>
    q ^ (degree b.1).1 * t ^ (degree b.1).2).trans ?_
  exact Finset.prod_coe_sort S.1 fun b => q ^ (degree b).1 * t ^ (degree b).2

end Supplements.HilbertKTheory

end
