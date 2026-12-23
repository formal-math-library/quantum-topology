import Canon.Lemmas.FurtherTheory.EquivariantResolution.Corrections

/-!
# Equivariant factorizations as total differentials of resolutions

A total differential on the resolution `U(𝔫^ℓ) ⊗ Λ 𝔫^ℓ ⊗ M` of a module is the sum of the
Chevalley–Eilenberg differential, an odd operator `D` of `M`, and corrections that lower the degree
in `Λ 𝔫^ℓ`.  The total differentials with square `F` are those of the equivariant factorizations of
`F`.

## Main definitions

* `FurtherTheory.EquivariantResolution.ResolvedFactorization`: a module with a total differential.
* `FurtherTheory.EquivariantResolution.ofFactorization`: the one of an equivariant factorization.

## Main results

* `FurtherTheory.EquivariantResolution.bijective_ofFactorization`: each comes from exactly one
  factorization.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace TensorProduct

namespace FurtherTheory.EquivariantResolution

open EquivariantSplitting (isHomogeneousIf_iff isHomogeneousFor_diff)

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {graded : Bool}

/-- The module of a factorization: the representation with its parity and no differentials. -/
def moduleOf {F : S.Point → ℂ} (X : MixedFactorization S F graded) :
    MixedFactorization S 0 graded :=
  { X with
    diff := 0
    diff_of_copy_ne := nofun
    homogeneous := match graded, X with
      | true, _ => isHomogeneous_zero 1
      | false, X =>
        ⟨IsHomogeneousIf.isTorusHomogeneous (graded := false) (.zero 1), X.homogeneous.2⟩
    filtered := by
      obtain ⟨N, Φ, h₀, hN, hΦ, hρ, hσ, -⟩ := X.filtered
      exact ⟨N, Φ, h₀, hN, hΦ, hρ, hσ, fun _ _ _ _ _ _ => Submodule.zero_mem _⟩
    total_total := fun m hm => by
      simp only [totalOp, zero_act, add_zero]
      exact (ceOn_ceOn X.rational hm).trans
        (funext fun T => funext fun z => (zero_smul ℂ (m T z)).symm) }

/-- The elements of `Λ^{<p} 𝔫^ℓ ⊗ M` with values in a subspace. -/
def lowerForms (S : BorelSpace G R₀ n ℓ) {W : Type} [AddCommGroup W] [Module ℂ W] (p : ℕ)
    (U : Submodule ℂ W) : Submodule ℂ (Chains n ℓ ⊗[ℂ] regularMaps S.ring W) :=
  Submodule.span ℂ {t | ∃ (T : Finset (Root n ℓ)) (m : regularMaps S.ring W),
    T.card < p ∧ (∀ z, m.1 z ∈ U) ∧ t = monomial T ⊗ₜ m}

/-- A module `M` with a total differential `D_tot = D + d_ce + ∂` on its resolution: `D_tot` is
linear over the regular functions and over `U(𝔫^ℓ)`, odd and equivariant for the torus, its square
is `F`, and `∂` lowers the degree in `Λ 𝔫^ℓ` and raises a filtration of the representation. -/
structure ResolvedFactorization (S : BorelSpace G R₀ n ℓ) (F : S.ring) (graded : Bool) where
  /-- The module, as a factorization without differentials. -/
  base : MixedFactorization S 0 graded
  base_diff : base.diff = 0
  /-- The total differential. -/
  total : Module.End ℂ (Resolved base)
  isResolvedMap : IsResolvedMap base base 1 total
  total_total : ∀ t, total (total t) = resMul base F t
  filtered : ∃ (D : Module.End ℂ (regularMaps S.ring base.carrier)) (N : ℕ)
    (Φ : ℕ → Submodule ℂ base.carrier), Φ 0 = ⊤ ∧ Φ N = ⊥ ∧ Antitone Φ ∧
      (∀ k h, ∀ w ∈ Φ k, base.rep h w ∈ Φ k) ∧ (∀ k, ∀ w ∈ Φ k, base.sign w ∈ Φ k) ∧
        ∀ k T m, (∀ z, m.1 z ∈ Φ k) → total (monomial T ⊗ₜ m) - ceTensor n ℓ _ (monomial T ⊗ₜ m) -
          (-1 : ℂ) ^ T.card • monomial T ⊗ₜ D m ∈ lowerForms S T.card (Φ (k + 1))

theorem resTotal_sub_mem_lowerForms {F : S.Point → ℂ} (X : MixedFactorization S F graded)
    {k : ℕ} {Φ : ℕ → Submodule ℂ X.carrier} (hΦ : ∀ T : Finset (Root n ℓ), T ≠ ∅ → ∀ z,
      ∀ w ∈ Φ k, X.diff T z w ∈ Φ (k + 1)) (T : Finset (Root n ℓ))
    (m : regularMaps S.ring X.carrier) (hm : ∀ z, m.1 z ∈ Φ k) :
    resTotal X (monomial T ⊗ₜ m) - ceTensor n ℓ _ (monomial T ⊗ₜ m) -
      (-1 : ℂ) ^ T.card • monomial T ⊗ₜ diffForm X ∅ () m ∈ lowerForms S T.card (Φ (k + 1)) := by
  rw [resTotal, LinearMap.add_apply, add_sub_cancel_left,
    formMap_monomial _ _ (sectionParity_sectionParity X),
    ← Finset.add_sum_erase _ _ (Finset.mem_powerset_self T), Finset.sdiff_self,
    Forms.shuffle_empty_right, Finset.card_empty, pow_zero, mul_one, mul_one, one_mul,
    add_sub_cancel_left]
  refine Submodule.sum_mem _ fun U hU => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨U, _, ?_, fun z => hΦ (T \ U) ?_ z _ (hm z), rfl⟩)
  · obtain ⟨hne, hU⟩ := Finset.mem_erase.1 hU
    exact Finset.card_lt_card ((Finset.mem_powerset.1 hU).ssubset_of_ne hne)
  · obtain ⟨hne, hU⟩ := Finset.mem_erase.1 hU
    rw [Ne, Finset.sdiff_eq_empty_iff_subset]
    exact fun h => hne ((Finset.mem_powerset.1 hU).antisymm h)

variable {F : S.ring}

/-- The resolution of an equivariant factorization. -/
def ofFactorization (X : MixedFactorization S F.1 graded) :
    ResolvedFactorization S F graded where
  base := moduleOf X
  base_diff := rfl
  total := resTotal X
  isResolvedMap :=
    let h := isResolvedMap_resTotal X
    ⟨h.root, h.mul, h.parity, h.weight⟩
  total_total := resTotal_resTotal (X := X)
  filtered := by
    obtain ⟨N, Φ, h₀, hN, hΦ, hρ, hσ, hd⟩ := X.filtered
    exact ⟨diffForm X ∅ (), N, Φ, h₀, hN, hΦ, hρ, hσ,
      fun k => resTotal_sub_mem_lowerForms X fun T hT z => hd T hT z k⟩

theorem lowerForms_le_constants (p : ℕ) {W : Type} [AddCommGroup W] [Module ℂ W]
    (U : Submodule ℂ W) : lowerForms S p U ≤ constants n ℓ (regularMaps S.ring W) :=
  Submodule.span_le.2 fun _ ⟨T, m, _, _, e⟩ =>
    e ▸ tmul_mem_constants (monomial_mem_scalarChains T) m

open EquivariantSplitting (IsHomogeneousFor weightGroup) in
/-- The operator `D + ∂` of a total differential is the contraction with the form of a homogeneous
field. -/
theorem exists_field_total (Y : ResolvedFactorization S F graded) :
    ∃ (d : S.Field Y.base.carrier Y.base.carrier)
      (hd : IsHomogeneousFor S (weightGroup G n ℓ graded) Y.base.rep Y.base.sign Y.base.rep
        Y.base.sign 1 d),
      Y.total = ceTensor n ℓ _ + resMap 1 (fieldForm d hd.regular) := by
  let Ψ : Module.End ℂ (Resolved Y.base) := Y.total + -ceTensor n ℓ _
  have hΨ : IsResolvedMap Y.base Y.base 1 Ψ :=
    Y.isResolvedMap.add (isResolvedMap_ceTensor Y.base).neg
  have hT : Y.total = ceTensor n ℓ _ + Ψ := by
    simp only [Ψ]
    abel
  obtain ⟨d, hd, e⟩ := hΨ.exists_field 1
  have hc : ∀ t ∈ constants n ℓ _, Ψ t ∈ constants n ℓ _ := by
    obtain ⟨D, N, Φ, h₀, -, -, -, -, h⟩ := Y.filtered
    refine constants_induction (N := (constants n ℓ _).comap Ψ) fun v hv m => ?_
    refine (Submodule.span_le (p := (constants n ℓ _).comap
      (Ψ ∘ₗ (TensorProduct.mk ℂ (Chains n ℓ) _).flip m))).2
      (Set.range_subset_iff.2 fun T => ?_) hv
    have h₁ := lowerForms_le_constants _ _ (h 0 T m fun z => h₀ ▸ Submodule.mem_top)
    have h₂ := add_mem h₁ (Submodule.smul_mem _ ((-1 : ℂ) ^ T.card)
      (tmul_mem_constants (monomial_mem_scalarChains T) (D m)))
    rwa [sub_add_cancel, sub_eq_add_neg] at h₂
  refine ⟨d, hd, ?_⟩
  rw [hT, e]
  refine congrArg (ceTensor n ℓ _ + ·) (eq_resMap_of_commutator 1 hΨ.root hc fun t ht => ?_)
  have h := Y.total_total t
  rw [hT, LinearMap.add_apply, LinearMap.add_apply, map_add, map_add, ceTensor_ceTensor, zero_add,
    ← add_assoc] at h
  rw [pow_one, neg_one_smul ℂ (Ψ _ : Resolved Y.base), sub_neg_eq_add, eq_sub_of_add_eq h]
  exact sub_mem (constants_induction (N := (constants n ℓ _).comap (resMul Y.base F))
    (fun v hv m => tmul_mem_constants hv _) ht) (hc _ (hc t ht))

/-- The square of the form of `D + ∂`, with its Chevalley–Eilenberg differential. -/
theorem square_fieldForm (Y : ResolvedFactorization S F graded) {f : MapForm Y.base Y.base}
    (hf : ∀ t, resParity Y.base (resMap 1 f t) = (-1 : ℂ) ^ 1 • resMap 1 f (resParity Y.base t))
    (h : Y.total = ceTensor n ℓ _ + resMap 1 f) :
    compMap f f + ceForm (homRoot (sectionRoot Y.base) (sectionRoot Y.base)) f =
      Forms.single ∅ fun _ => sectionMul Y.base F := by
  have h₀ : resMap 1 f ∘ₗ resMap 1 f = resMap 2 (compMap f f) := resMap_comp (l := 1) hf f
  have h₂ : resMap 2 (compMap f f + ceForm (homRoot (sectionRoot Y.base) (sectionRoot Y.base)) f) =
      resMul Y.base F := LinearMap.ext fun t => by
    have h₁ := LinearMap.congr_fun (ceTensor_comp_resMap 1 f) t
    rw [LinearMap.sub_apply, LinearMap.smul_apply, pow_one, neg_one_smul, sub_neg_eq_add] at h₁
    rw [resMap_add, LinearMap.add_apply, ← h₀, ← h₁, ← Y.total_total t, h]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, ceTensor_ceTensor]
    abel
  rw [← valueForm_resCounit_resMap 2 (compMap f f + _), h₂]
  funext T u
  refine LinearMap.ext fun m => ?_
  have h₃ : valueForm 2 (resCounit Y.base ∘ₗ resMul Y.base F) T u m =
      (-1 : ℂ) ^ (2 * T.card) • counit n ℓ (monomial T) • sectionMul Y.base F m :=
    congrArg ((-1 : ℂ) ^ (2 * T.card) • ·) (resCounit_tmul (monomial T) (sectionMul Y.base F m))
  rw [h₃]
  by_cases hT : T = ∅
  · subst hT
    simp [counit_monomial_empty, Forms.single_apply_self]
  · have h₄ : counit n ℓ (monomial T) = 0 := by simp [counit, monomial, Ne.symm hT]
    simp [h₄, Forms.single_apply_ne hT]

/-- The total operator of a field, on cochains. -/
theorem totalOp_points {F : S.Point → ℂ} (X : MixedFactorization S F graded)
    {d : S.Field X.carrier X.carrier}
    (hd : ∀ T w, (fun z => d T z w) ∈ regularMaps S.ring X.carrier)
    (m : Finset (Root n ℓ) → Unit → regularMaps S.ring X.carrier) :
    S.totalOp X.rep X.sign d (points m) = points (ceForm (sectionRoot X) m +
      evalForm (sectionParity X) (sectionParity X) (fieldForm d hd) m) := by
  rw [totalOp, ce_points X.rational, act_points d hd]
  rfl

/-- The total operator of the field of `D + ∂` has square `F`. -/
theorem totalOp_totalOp (Y : ResolvedFactorization S F graded)
    {d : S.Field Y.base.carrier Y.base.carrier}
    (hd : S.IsTorusHomogeneous Y.base.rep Y.base.sign Y.base.rep Y.base.sign 1 d)
    (h : compMap (fieldForm d hd.1) (fieldForm d hd.1) +
      ceForm (homRoot (sectionRoot Y.base) (sectionRoot Y.base)) (fieldForm d hd.1) =
        Forms.single ∅ fun _ => sectionMul Y.base F)
    {m : Finset (Root n ℓ) → S.Point → Y.base.carrier} (hm : m ∈ S.cochains Y.base.carrier) :
    S.totalOp Y.base.rep Y.base.sign d (S.totalOp Y.base.rep Y.base.sign d m) =
      S.potentialMul F.1 m := by
  let m' : Finset (Root n ℓ) → Unit → regularMaps S.ring Y.base.carrier := fun T _ => ⟨m T, hm T⟩
  have hs := sectionParity_sectionParity Y.base
  have hx := sectionParity_sectionRoot Y.base
  set f : MapForm Y.base Y.base := fieldForm d hd.1 with hf
  have h₁ := ceForm_evalForm hs hs hx hx f m'
  have h₃ := evalForm_compForm (σ := sectionParity Y.base) (σ'' := sectionParity Y.base) hs f f m'
  have h₄ : evalForm (sectionParity Y.base) (sectionParity Y.base)
      (Forms.single ∅ fun _ => sectionMul Y.base F) m' =
        fun T u => sectionMul Y.base F (m' T u) := by
    have hc : conjParity (sectionParity Y.base) (sectionParity Y.base) (sectionMul Y.base F) =
        sectionMul Y.base F := LinearMap.ext fun m => Subtype.ext (funext fun z =>
      (map_smul Y.base.sign _ _).trans (congrArg (F.1 z • ·) (Y.base.sign_sign (m.1 z))))
    have hp : ∀ k : ℕ, (conjParity (sectionParity Y.base) (sectionParity Y.base) ^ k)
        (sectionMul Y.base F) = sectionMul Y.base F := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, hc]
    rw [evalForm, Forms.single_empty_mul]
    simp only [hp, LinearMap.id_apply]
  show S.totalOp Y.base.rep Y.base.sign d (S.totalOp Y.base.rep Y.base.sign d (points m')) = _
  rw [totalOp_points Y.base hd.1, totalOp_points Y.base hd.1]
  refine congrArg points (?_ : _ = fun T u => sectionMul Y.base F (m' T u))
  rw [← h₄, ← h, ceForm_add, ceForm_ceForm (isRootFamily_lieLinear Y.base.rational), zero_add, h₁,
    totalSign_fieldForm hd]
  simp only [evalForm, Forms.add_mul, Forms.mul_add, Forms.smul_const_mul] at h₃ ⊢
  rw [h₃, zpow_one]
  module

/-- The corrections of a total differential raise the filtration. -/
theorem field_mem (Y : ResolvedFactorization S F graded)
    {d : S.Field Y.base.carrier Y.base.carrier}
    (hd : ∀ T w, (fun z => d T z w) ∈ regularMaps S.ring Y.base.carrier)
    (h : Y.total = ceTensor n ℓ _ + resMap 1 (fieldForm d hd))
    {U U' : Submodule ℂ Y.base.carrier}
    {D : Module.End ℂ (regularMaps S.ring Y.base.carrier)} {T : Finset (Root n ℓ)} (hT : T ≠ ∅)
    (hU : ∀ m : regularMaps S.ring Y.base.carrier, (∀ z, m.1 z ∈ U) →
      Y.total (monomial T ⊗ₜ m) - ceTensor n ℓ _ (monomial T ⊗ₜ m) -
        (-1 : ℂ) ^ T.card • monomial T ⊗ₜ D m ∈ lowerForms S T.card U') (z : S.Point)
    {w : Y.base.carrier} (hw : w ∈ U) : d T z w ∈ U' := by
  have h₁ := hU ⟨fun _ => w, const_mem_regularMaps w⟩ fun _ => hw
  rw [h, LinearMap.add_apply, add_sub_cancel_left] at h₁
  have h₂ : ∀ t ∈ lowerForms S T.card U', ∀ z, (resCounit Y.base t).1 z ∈ U' := fun t ht z => by
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨V, m, -, hm, rfl⟩ := ht
      rw [resCounit_tmul]
      exact U'.smul_mem _ (hm z)
    | zero => simp
    | add t t' _ _ ht ht' => rw [map_add]; exact U'.add_mem ht ht'
    | smul c t _ ht => rw [map_smul]; exact U'.smul_mem c ht
  have h₃ := h₂ _ h₁ z
  have h₄ : counit n ℓ (monomial T) = 0 := by simp [counit, monomial, Ne.symm hT]
  rw [map_sub, map_smul, resCounit_tmul, h₄, zero_smul, smul_zero, sub_zero] at h₃
  have h₅ : (-1 : ℂ) ^ (1 * T.card) • (resCounit Y.base (resMap 1 (fieldForm d hd) (monomial T ⊗ₜ
      ⟨fun _ => w, const_mem_regularMaps w⟩))).1 z = d T z w :=
    congrFun (congrArg Subtype.val (LinearMap.congr_fun (congrFun (congrFun
      (valueForm_resCounit_resMap 1 (fieldForm d hd)) T) ()) _)) z
  exact h₅ ▸ U'.smul_mem _ h₃

theorem moduleOf_eq {B : MixedFactorization S 0 graded} (h : B.diff = 0) :
    moduleOf B = B := by
  obtain ⟨W, ρ, hρ, σ, hσ, hσρ, d, hd, hΦ, hdd⟩ := B
  obtain rfl : d = 0 := h
  rfl

theorem ofFactorization_eq {X : MixedFactorization S F.1 graded}
    {Y : ResolvedFactorization S F graded} (hb : moduleOf X = Y.base)
    (ht : HEq (resTotal X) Y.total) : ofFactorization X = Y := by
  cases Y
  subst hb
  cases ht
  rfl

theorem surjective_ofFactorization :
    Function.Surjective (ofFactorization : MixedFactorization S F.1 graded → _) := by
  intro Y
  obtain ⟨d, hd, h⟩ := exists_field_total Y
  have hd' := isHomogeneousIf_iff.2 hd
  have h₁ := square_fieldForm Y (isResolvedMap_formMap hd).parity h
  let X : MixedFactorization S F.1 graded :=
    { Y.base with
      diff := d
      diff_of_copy_ne := nofun
      homogeneous := match graded, Y, d, hd' with
        | true, _, _, hd' => hd'
        | false, Y, _, hd' => ⟨hd', Y.base.homogeneous.2⟩
      filtered := by
        obtain ⟨D, N, Φ, h₀, hN, hΦ, hρ, hσ, hk⟩ := Y.filtered
        exact ⟨N, Φ, h₀, hN, hΦ, hρ, hσ, fun T hT z k w hw =>
          field_mem Y hd.regular h hT (hk k T) z hw⟩
      total_total := fun m hm =>
        totalOp_totalOp Y (IsHomogeneousIf.isTorusHomogeneous hd') h₁ hm }
  exact ⟨X, ofFactorization_eq (moduleOf_eq Y.base_diff) (heq_of_eq h.symm)⟩

theorem injective_ofFactorization :
    Function.Injective (ofFactorization : MixedFactorization S F.1 graded → _) := by
  intro X X' h
  have hb : moduleOf X = moduleOf X' := congrArg ResolvedFactorization.base h
  have ht : HEq (ofFactorization X).total (ofFactorization X').total := by rw [h]
  obtain ⟨W, ρ, hρ, σ, hσ, hσρ, d, hd, hΦ, hdd, hc⟩ := X
  obtain ⟨W', ρ', hρ', σ', hσ', hσρ', d', hd', hΦ', hdd', hc'⟩ := X'
  simp only [moduleOf, EquivariantFactorization.mk.injEq] at hb
  obtain ⟨rfl, h3, h4, h5, h6, -⟩ := hb
  obtain rfl := eq_of_heq h3
  obtain rfl := eq_of_heq h4
  obtain rfl := eq_of_heq h5
  obtain rfl := eq_of_heq h6
  set X : MixedFactorization S F.1 graded :=
    ⟨W, ρ, hρ, σ, hσ, hσρ, d, hd, hΦ, hdd, hc⟩ with hX
  set X' : MixedFactorization S F.1 graded :=
    ⟨W, ρ, hρ, σ, hσ, hσρ, d', hd', hΦ', hdd', hc'⟩ with hX'
  have h₁ : resMap 1 (diffForm X) = resMap 1 (X := X) (Y := X) (diffForm X') :=
    LinearMap.ext fun t => add_left_cancel (LinearMap.congr_fun (eq_of_heq ht) t)
  have h₂ : diffForm X = diffForm X' := by
    rw [← valueForm_resCounit_resMap 1 (diffForm X), h₁]
    exact valueForm_resCounit_resMap 1 (diffForm X')
  have h₃ : d = d' := funext fun T => funext fun z => LinearMap.ext fun w =>
    congrFun (congrArg Subtype.val (LinearMap.congr_fun (congrFun (congrFun h₂ T) ())
      ⟨fun _ => w, const_mem_regularMaps w⟩)) z
  subst h₃
  rfl

/-- Each total differential comes from exactly one equivariant factorization. -/
theorem bijective_ofFactorization :
    Function.Bijective (ofFactorization : MixedFactorization S F.1 graded → _) :=
  ⟨injective_ofFactorization, surjective_ofFactorization⟩

end FurtherTheory.EquivariantResolution
