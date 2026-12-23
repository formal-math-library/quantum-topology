import Canon.LanglandsStatement.SupportedExt
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.OpenPiece
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.Stratification
import Canon.Lemmas.LanglandsStatement.YonedaDuality

/-!
# Degeneration of the dual extensions with supports of a stratification

If the dual extensions with supports in each stratum live in one degree, and degrees of comparable
strata are neither equal nor adjacent, extension by zero to the closure of a stratum is bijective in
its degree and the dual extensions with supports in a closed union split over the strata.

## Main results

* `LanglandsStatement.SupportDual.bijective_functional`: the maps commuting with the endomorphisms
  of `O` are the functionals, for a perfect pairing.
* `LanglandsStatement.Strata.bijective_toClosure`: a stratum and its closure.
* `LanglandsStatement.Strata.bijective_toClosures`: the decomposition in one degree.
-/

universe s t w u

open CategoryTheory Abelian Limits TopologicalSpace

noncomputable section

namespace LanglandsStatement

variable {k : Type t} [Field k] {X : TopCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  [Linear k (SheafOfModules.{u} R)] [HasExt.{w} (SheafOfModules.{u} R)]

section

variable {C : Type*} [Category C] [Abelian C] [Linear k C] [HasExt C]

/-- Extensions in an integer degree that is a natural number. -/
def intExtEquiv (A B : C) {i : ℤ} {m : ℕ} (h : (m : ℤ) = i) : IntExt A B i ≃ₗ[k] Ext A B m where
  toFun φ := φ ⟨m, h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x m' := (show m = m'.1 by have := m'.2; omega) ▸ x
  left_inv φ := funext fun m' => by
    obtain ⟨m', hm'⟩ := m'
    obtain rfl : m = m' := by omega
    rfl
  right_inv _ := rfl

/-- There are no extensions in negative degrees. -/
theorem subsingleton_intExt {A B : C} {i : ℤ} (h : i < 0) : Subsingleton (IntExt A B i) :=
  have : IsEmpty {m : ℕ // (m : ℤ) = i} := ⟨fun m => by have := m.2; omega⟩
  inferInstance

end

variable {O M : SheafOfModules.{u} R} {n : ℕ}

/-- The dual extensions with supports vanish with the extensions. -/
theorem subsingleton_equivariant {Z : Set X} (hZ : IsLocallyClosed Z) (j : ℤ)
    (h : ∀ m : ℕ, (m : ℤ) = n - j → Subsingleton (Ext ((extendByZero hZ).obj M) O m)) :
    Subsingleton (SupportDual.equivariant (k := k) O M hZ n j) := by
  refine ⟨fun φ ψ => Subtype.ext (LinearMap.ext fun x => ?_)⟩
  have : x = 0 := funext fun m => (h m.1 m.2).elim _ _
  rw [this, map_zero, map_zero]

variable (τ : Ext O O (2 * n) →ₗ[k] k)
  (hτ : Function.Bijective ((yonedaMap k O (2 * n) O (2 * n) 0 (add_zero _)).compr₂ τ))

/-- The functional on the extensions with supports of a map to the top extensions. -/
def SupportDual.functional {Z : Set X} (hZ : IsLocallyClosed Z) (j : ℤ) :
    SupportDual.equivariant (k := k) O M hZ n j →ₗ[k]
      Module.Dual k (IntExt ((extendByZero hZ).obj M) O ((n : ℤ) - j)) :=
  (LinearMap.llcomp k _ _ _ τ).comp (Submodule.subtype _)

include hτ in
/-- If endomorphisms of `O` pair perfectly with its top extensions through `τ`, the maps commuting
with them are the functionals. -/
theorem SupportDual.bijective_functional {Z : Set X} (hZ : IsLocallyClosed Z) (j : ℤ) :
    Function.Bijective (SupportDual.functional (M := M) τ hZ j) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun φ hφ => Subtype.ext (LinearMap.ext fun b => ?_),
    fun ξ => ?_⟩
  · refine hτ.1 (LinearMap.ext fun y => ?_)
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective O O).2 y
    have := LinearMap.congr_fun hφ (IntExt.postcomp (k := k) _ f _ b)
    simpa [SupportDual.functional, φ.2 f b, yonedaMap_apply] using this
  let T := LinearEquiv.ofBijective _ hτ
  let act : IntExt ((extendByZero hZ).obj M) O ((n : ℤ) - j) →ₗ[k]
      Ext O O 0 →ₗ[k] IntExt ((extendByZero hZ).obj M) O ((n : ℤ) - j) :=
    LinearMap.mk₂ k (fun b y m => (b m).comp y (add_zero m.1))
      (fun _ _ _ => funext fun _ => Ext.add_comp _ _ _ _)
      (fun c b y => funext fun m => Ext.smul_comp (b m) y _ c)
      (fun _ _ _ => funext fun _ => Ext.comp_add _ _ _ _)
      (fun c b y => funext fun m => Ext.comp_smul (b m) y _ c)
  let φ := T.symm.toLinearMap.comp (act.compr₂ ξ)
  have key : ∀ b y, τ ((φ b).comp y (add_zero _)) = ξ (act b y) := fun b y =>
    LinearMap.congr_fun (T.apply_symm_apply (act.compr₂ ξ b)) y
  refine ⟨⟨φ, fun f b => hτ.1 (LinearMap.ext fun y => ?_)⟩, LinearMap.ext fun b => ?_⟩
  · change τ ((φ _).comp y (add_zero _)) = τ (((φ b).comp _ (add_zero _)).comp y (add_zero _))
    rw [key, Ext.comp_assoc_of_second_deg_zero, key]
    exact congrArg ξ (funext fun m =>
      Ext.comp_assoc_of_second_deg_zero (b m) (Ext.mk₀ f) y (add_zero m.1))
  · change τ (φ b) = ξ b
    have := key b (Ext.mk₀ (𝟙 O))
    rw [Ext.comp_mk₀_id] at this
    exact this.trans (congrArg ξ (funext fun m => Ext.comp_mk₀_id _))

include hτ in
/-- The extensions vanish with the dual extensions with supports. -/
theorem subsingleton_ext_of_equivariant {Z : Set X} (hZ : IsLocallyClosed Z) {j : ℤ} {m : ℕ}
    (hm : (m : ℤ) = n - j) [Subsingleton (SupportDual.equivariant (k := k) O M hZ n j)] :
    Subsingleton (Ext ((extendByZero hZ).obj M) O m) := by
  refine subsingleton_of_forall_eq 0 fun x => by_contra fun hx => ?_
  obtain ⟨f, hf⟩ := LinearMap.exists_extend_of_notMem (K := k)
    (f := (0 : (⊥ : Submodule k (Ext ((extendByZero hZ).obj M) O m)) →ₗ[k] k))
    (by simpa using hx) 1
  obtain ⟨φ, hφ⟩ := (SupportDual.bijective_functional τ hτ hZ j).2
    (f ∘ₗ (intExtEquiv (k := k) _ O hm).toLinearMap)
  have := LinearMap.congr_fun hφ ((intExtEquiv (k := k) _ O hm).symm x)
  rw [Subsingleton.elim φ 0, map_zero] at this
  simp [hf.2] at this

omit hτ in
/-- Composition of extensions in degrees `n + e` and `n - e` pairs them perfectly through `τ` if
it does in all natural degrees and the groups vanish above degree `2 n`. -/
theorem bijective_intExtComp
    (hperfect : ∀ i j (h : i + j = 2 * n),
      Function.Bijective ((yonedaMap k O (2 * n) M i j h).compr₂ τ))
    (hOM : ∀ i, 2 * n < i → Subsingleton (Ext O M i))
    (hMO : ∀ i, 2 * n < i → Subsingleton (Ext M O i)) (e : ℤ) :
    Function.Bijective ((IntExt.comp (k := k) O M ((n : ℤ) + e) ((n : ℤ) - e) (2 * n)
      (by push_cast; ring)).compr₂ τ) := by
  obtain hneg | hp := lt_or_ge ((n : ℤ) + e) 0
  · have := subsingleton_intExt (A := O) (B := M) hneg
    have : Subsingleton (IntExt M O ((n : ℤ) - e)) := ⟨fun φ φ' => funext fun m =>
      (hMO m.1 (by have := m.2; omega)).elim _ _⟩
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun φ => ⟨0, LinearMap.ext fun x => by
      simp [Subsingleton.elim x 0]⟩⟩
  obtain hneg | hq := lt_or_ge ((n : ℤ) - e) 0
  · have := subsingleton_intExt (A := M) (B := O) hneg
    have : Subsingleton (IntExt O M ((n : ℤ) + e)) := ⟨fun φ φ' => funext fun m =>
      (hOM m.1 (by have := m.2; omega)).elim _ _⟩
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun φ => ⟨0, LinearMap.ext fun x => by
      simp [Subsingleton.elim x 0]⟩⟩
  let p := ((n : ℤ) + e).toNat
  let q := ((n : ℤ) - e).toNat
  let e₁ := intExtEquiv (k := k) O M (Int.toNat_of_nonneg hp)
  let e₂ := intExtEquiv (k := k) M O (Int.toNat_of_nonneg hq)
  have hyo := hperfect p q (by omega)
  refine ⟨fun a b hab => e₁.injective (hyo.1 (LinearMap.ext fun y => ?_)), fun φ => ?_⟩
  · have := LinearMap.congr_fun hab (e₂.symm y)
    simp only [IntExt.comp, LinearMap.compr₂_apply, LinearMap.mk₂_apply,
      dif_pos (And.intro hp hq)] at this
    simpa [e₁, e₂, p, q, intExtEquiv, yonedaMap_apply] using this
  · obtain ⟨x, hx⟩ := hyo.2 (φ.comp e₂.symm.toLinearMap)
    refine ⟨e₁.symm x, LinearMap.ext fun y => ?_⟩
    have := LinearMap.congr_fun hx (e₂ y)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.compr₂_apply, yonedaMap_apply] at this
    simp only [IntExt.comp, LinearMap.compr₂_apply, LinearMap.mk₂_apply,
      dif_pos (And.intro hp hq)]
    rw [← this]
    congr 2

include hτ in
/-- Restriction to a closed subset containing the support is bijective if the Yoneda pairing is
perfect and the groups vanish above degree `2 n`. -/
theorem bijective_equivariantOfExt {Y : Set X} (hY : IsClosed Y)
    [IsIso (restrictToClosed M hY)]
    (hperfect : ∀ i j (h : i + j = 2 * n),
      Function.Bijective ((yonedaMap k O (2 * n) M i j h).compr₂ τ))
    (hOM : ∀ i, 2 * n < i → Subsingleton (Ext O M i))
    (hMO : ∀ i, 2 * n < i → Subsingleton (Ext M O i)) (e : ℤ) :
    Function.Bijective ((SupportDual.equivariantOfExt (k := k) O hY n e).app M).hom := by
  let r := IntExt.precomp (k := k) (restrictToClosed M hY) O ((n : ℤ) - e)
  have hr : Function.Bijective r := ⟨fun φ φ' h => by
      have h' := congrArg (IntExt.precomp (k := k) (inv (restrictToClosed M hY)) O _) h
      rwa [← IntExt.precomp_comp, ← IntExt.precomp_comp, IsIso.inv_hom_id, IntExt.precomp_id,
        IntExt.precomp_id] at h',
    fun φ => ⟨IntExt.precomp (k := k) (inv (restrictToClosed M hY)) O _ φ, by
      rw [← IntExt.precomp_comp, IsIso.hom_inv_id, IntExt.precomp_id]⟩⟩
  have h := ((LinearEquiv.ofBijective r hr).dualMap.bijective).comp
    (bijective_intExtComp τ hperfect hOM hMO e)
  refine (Function.Bijective.of_comp_iff' (SupportDual.bijective_functional τ hτ _ e) _).1 ?_
  exact h

variable {Λ : Type s} [PartialOrder Λ] [Finite Λ] (S : Strata X Λ) {d : Λ → ℤ}
  (hconc : ∀ a j, j ≠ d a →
    Subsingleton (SupportDual.equivariant (k := k) O M (S.isLocallyClosed a) n j))
  (hgap : ∀ a b, b < a → d b ≠ d a ∧ d b + 1 ≠ d a)

omit [Finite Λ] in
include hτ hconc in
/-- The extensions with supports in a stratum live in its degree. -/
theorem Strata.subsingleton_ext (b : Λ) (m : ℕ) (h : (m : ℤ) ≠ n - d b) :
    Subsingleton (Ext ((extendByZero (S.isLocallyClosed b)).obj M) O m) :=
  have := hconc b ((n : ℤ) - m) (by omega)
  subsingleton_ext_of_equivariant τ hτ (j := (n : ℤ) - m) _ (by omega)

include hτ hconc hgap in
/-- In the degree of a stratum the dual extensions with supports map bijectively to those with
supports in the closed union of the strata below it. -/
theorem Strata.bijective_toClosure (a : Λ) {Z Z' : Set X} (hZ : IsLocallyClosed Z)
    (hZ' : IsClosed Z') (hopen : IsClosed (Z' \ Z)) (hs : Z = S.stratum a)
    (hcl : Z' = S.closedUnion (LowerSet.Iic a)) :
    Function.Bijective
      ((SupportDual.equivariantMap (k := k) O (extendByZeroOpen hZ hZ' hopen) n (d a)).app M
        ).hom := by
  subst hs hcl
  obtain hneg | hpos := lt_or_ge ((n : ℤ) - d a) 0
  · have h₁ : ∀ (Z : Set X) (hZ : IsLocallyClosed Z),
        Subsingleton (SupportDual.equivariant (k := k) O M hZ n (d a)) :=
      fun Z hZ => subsingleton_equivariant hZ _ fun m hm => by omega
    exact ⟨fun _ _ _ => (h₁ _ _).elim _ _, fun y => ⟨0, (h₁ _ _).elim _ _⟩⟩
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hpos
  have hf : (extendByZeroOpen (R := R) hZ hZ' hopen).app M =
      S.incl M (StratifiedCohomology.maximal_Iic a) :=
    (isCanonical_extendByZeroOpen hZ hZ' hopen).eq (S.isCanonical_incl M _)
  have key := ExtStratification.bijective_inclusion (k := k) (S.toExtStratification M) O (n : ℤ)
    (d := d) (S.subsingleton_ext τ hτ hconc) hgap a m hm.symm
  let e : ∀ {Z : Set X} (hZ : IsLocallyClosed Z),
      SupportDual.equivariant (k := k) O M hZ n (d a) ≃ₗ[k]
        Module.Dual k (Ext ((extendByZero hZ).obj M) O m) := fun hZ =>
    (LinearEquiv.ofBijective _ (SupportDual.bijective_functional τ hτ hZ _)).trans
      (intExtEquiv _ O hm.symm).symm.dualMap
  have hcomm : ∀ φ, e hZ'.isLocallyClosed
      (((SupportDual.equivariantMap (k := k) O (extendByZeroOpen hZ hZ' hopen) n (d a)).app M
        ).hom φ) =
      (extPrecomp (k := k) ((extendByZeroOpen hZ hZ' hopen).app M) O m).dualMap (e hZ φ) :=
    fun φ => LinearMap.ext fun β => by
    refine congrArg τ (congrArg φ.1 (funext fun m' => ?_))
    obtain ⟨m', hm'⟩ := m'
    obtain rfl : m = m' := by omega
    rfl
  rw [hf] at hcomm
  refine ⟨fun φ φ' h => (e hZ).injective (key.1 ((hcomm φ).symm.trans
    ((congrArg (e hZ'.isLocallyClosed) h).trans (hcomm φ')))), fun y => ?_⟩
  obtain ⟨φ, hφ⟩ := key.2 (e hZ'.isLocallyClosed y)
  exact ⟨(e hZ).symm φ, (e hZ'.isLocallyClosed).injective
    ((hcomm _).trans ((congrArg _ ((e hZ).apply_symm_apply φ)).trans hφ))⟩

include hτ hconc hgap in
/-- If the strata contain the support, restriction to the closed unions below the strata of one
degree decomposes the extensions of `O` by the sheaf in that degree. -/
theorem Strata.bijective_toClosures [IsIso (restrictToClosed M (S.isClosed_closedUnion ⊤))]
    (hperfect : ∀ i j (h : i + j = 2 * n),
      Function.Bijective ((yonedaMap k O (2 * n) M i j h).compr₂ τ))
    (hOM : ∀ i, 2 * n < i → Subsingleton (Ext O M i))
    (hMO : ∀ i, 2 * n < i → Subsingleton (Ext M O i)) (e : ℤ)
    {Z : {a : Λ // d a = e} → Set X} (hZ : ∀ a, IsClosed (Z a))
    (hcl : ∀ a, Z a = S.closedUnion (LowerSet.Iic a.1)) :
    Function.Bijective fun (x : IntExt O M ((n : ℤ) + e)) a =>
      ((SupportDual.equivariantOfExt (k := k) O (hZ a) n e).app M).hom x := by
  obtain rfl : Z = fun a => S.closedUnion (LowerSet.Iic a.1) := funext hcl
  obtain hneg | hpos := lt_or_ge ((n : ℤ) - e) 0
  · have h₁ : ∀ (Z : Set X) (hZ : IsLocallyClosed Z),
        Subsingleton (SupportDual.equivariant (k := k) O M hZ n e) :=
      fun Z hZ => subsingleton_equivariant hZ _ fun m hm => by omega
    refine ⟨fun x x' _ => (bijective_equivariantOfExt τ hτ (S.isClosed_closedUnion ⊤)
      hperfect hOM hMO e).1 ((h₁ _ _).elim _ _), fun y => ⟨0, funext fun a => (h₁ _ _).elim _ _⟩⟩
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hpos
  obtain rfl : e = (n : ℤ) - m := by omega
  have key := ExtStratification.bijective_toClosures (k := k) (S.toExtStratification M) O (n : ℤ)
    (d := d) (S.subsingleton_ext τ hτ hconc) hgap ⊤ m
  let E : ∀ {Z : Set X} (hZ : IsLocallyClosed Z),
      SupportDual.equivariant (k := k) O M hZ n ((n : ℤ) - m) ≃ₗ[k]
        Module.Dual k (Ext ((extendByZero hZ).obj M) O m) := fun hZ =>
    (LinearEquiv.ofBijective _ (SupportDual.bijective_functional τ hτ hZ _)).trans
      (intExtEquiv _ O hm.symm).symm.dualMap
  let R₀ := ((SupportDual.equivariantOfExt (k := k) O (S.isClosed_closedUnion ⊤) n
    ((n : ℤ) - m)).app M).hom
  have hcomm : ∀ x (a : {a : Λ // d a = (n : ℤ) - m}),
      E (S.isClosed_closedUnion _).isLocallyClosed
        (((SupportDual.equivariantOfExt (k := k) O (hZ a) n ((n : ℤ) - m)).app M).hom x) =
      (E (S.isClosed_closedUnion ⊤).isLocallyClosed (R₀ x)).comp
        (extPrecomp (S.restr M (le_top : LowerSet.Iic a.1 ≤ ⊤)) O m) := fun x a => by
    refine LinearMap.ext fun β => congrArg τ
      (congrArg (IntExt.comp (k := k) O M _ _ (2 * n) (by push_cast; ring) x) ?_)
    rw [← (S.isCanonical_restr M le_top).restrictToClosed_comp (S.isClosed_closedUnion ⊤) (hZ a)
      (S.closedUnion_mono (le_top : LowerSet.Iic a.1 ≤ ⊤))]
    refine (IntExt.precomp_comp (k := k) _ _ _ _ _).trans
      (congrArg (IntExt.precomp (k := k) (restrictToClosed M _) O _) (funext fun m' => ?_))
    obtain ⟨m', hm'⟩ := m'
    obtain rfl : m = m' := by omega
    rfl
  have hR := bijective_equivariantOfExt τ hτ (S.isClosed_closedUnion ⊤) hperfect hOM hMO
    ((n : ℤ) - m)
  refine ⟨fun x x' h => hR.1 ((E _).injective (key.1 (funext fun a => ?_))), fun y => ?_⟩
  · exact (hcomm x ⟨a.1, a.2.2⟩).symm.trans
      ((congrArg (E _) (congrFun h ⟨a.1, a.2.2⟩)).trans (hcomm x' ⟨a.1, a.2.2⟩))
  · obtain ⟨φ, hφ⟩ := key.2 fun a => E _ (y ⟨a.1, a.2.2⟩)
    obtain ⟨x, hx⟩ := hR.2 ((E _).symm φ)
    exact ⟨x, funext fun a => (E _).injective ((hcomm x a).trans
      ((congrArg (fun φ => LinearMap.comp φ _)
        ((congrArg (E _) hx).trans ((E _).apply_symm_apply φ))).trans
          (congrFun hφ ⟨a.1, LowerSet.mem_top, a.2⟩)))⟩

end LanglandsStatement
