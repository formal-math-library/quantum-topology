import Canon.Lemmas.FurtherTheory.EquivariantResolution.Maps

/-!
# The map of resolutions of a field

A field of operators extends to a map of resolutions, compatibly with composites and differentials.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace TensorProduct

namespace FurtherTheory.EquivariantResolution

open EquivariantSplitting (IsHomogeneousFor weightGroup)

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {graded : Bool} {X Y Z : MixedFactorization S F graded}
  {p : ℤ}

variable (X Y) in
/-- The forms with values in the linear maps between the regular maps. -/
abbrev MapForm : Type :=
  Finset (Root n ℓ) → Unit → (regularMaps S.ring X.carrier →ₗ[ℂ] regularMaps S.ring Y.carrier)

/-- The composite of forms with values in linear maps. -/
abbrev compMap (g : MapForm Y Z) (f : MapForm X Y) : MapForm X Z :=
  compForm (sectionParity Y) (sectionParity Z) g f

/-- The map of resolutions of a form. -/
abbrev resMap (k : ℕ) (f : MapForm X Y) : Resolved X →ₗ[ℂ] Resolved Y :=
  formMap (isRootFamily_lieLinear X.rational) (isRootFamily_lieLinear Y.rational) (sectionParity Y)
    k f

variable (X) in
/-- The form of the monomials. -/
abbrev unitForm : Finset (Root n ℓ) → Unit → (regularMaps S.ring X.carrier →ₗ[ℂ] Resolved X) :=
  valueForm 0 LinearMap.id

theorem valueForm_resMap (k : ℕ) (f : MapForm X Y) : valueForm k (resMap k f) =
    compForm (sectionParity Y) (resParity Y) (unitForm Y) f := by
  have h := valueForm_comp_formMap (isRootFamily_lieLinear X.rational)
    (isRootFamily_lieLinear Y.rational) (σ' := sectionParity Y) (τ := resParity Y) (q := 0)
    (g := LinearMap.id) (fun t => by simp) k f
  rwa [zero_add] at h

/-- Maps that commute with the root vectors agree if their forms of values agree. -/
theorem eq_of_valueForm {Q : Type*} [AddCommGroup Q] [Module ℂ Q] {y : Root n ℓ → Module.End ℂ Q}
    {k : ℕ} {Ψ Ψ' : Resolved X →ₗ[ℂ] Q} (hΨ : ∀ a t, Ψ (resRoot X a t) = y a (Ψ t))
    (hΨ' : ∀ a t, Ψ' (resRoot X a t) = y a (Ψ' t)) (h : valueForm k Ψ = valueForm k Ψ') :
    Ψ = Ψ' := by
  refine ext_of_monomial hΨ hΨ' fun T m => ?_
  have e := LinearMap.congr_fun (congrFun (congrFun h T) ()) m
  have h1 : (-1 : ℂ) ^ (k * T.card) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact smul_right_injective _ h1 e

theorem resMap_root (k : ℕ) (f : MapForm X Y) (a : Root n ℓ) (t : Resolved X) :
    resMap k f (resRoot X a t) = resRoot Y a (resMap k f t) :=
  extend_tensorRoot _ _ _ a t

/-- The map of resolutions of a composite. -/
theorem resMap_comp {k l : ℕ} {g : MapForm Y Z}
    (hg : ∀ t, resParity Z (resMap k g t) = (-1 : ℂ) ^ k • resMap k g (resParity Y t))
    (f : MapForm X Y) : resMap k g ∘ₗ resMap l f = resMap (k + l) (compMap g f) := by
  refine eq_of_valueForm (k := k + l)
    (fun a t => by rw [LinearMap.comp_apply, resMap_root, resMap_root, LinearMap.comp_apply])
    (resMap_root _ _) ?_
  rw [valueForm_comp_formMap _ _ hg, valueForm_resMap, valueForm_resMap,
    compForm_assoc (sectionParity_sectionParity Z)]

theorem resParity_resParity (t : Resolved X) : resParity X (resParity X t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul v m =>
    simp only [totalParity, TensorProduct.map_tmul, degreeSign_degreeSign,
      sectionParity_sectionParity]

theorem totalSign_unitForm :
    Forms.totalSign (conjParity (sectionParity X) (resParity X)) (unitForm X) = unitForm X := by
  funext T u
  refine LinearMap.ext fun m => ?_
  simp only [Forms.totalSign, valueForm, LinearMap.smul_apply, conjParity_apply,
    LinearMap.comp_apply, LinearMap.id_apply, TensorProduct.mk_apply, zero_mul, pow_zero, one_smul,
    totalParity_monomial, sectionParity_sectionParity, smul_smul, ← mul_pow]
  simp

theorem resMap_two (f : MapForm X Y) : resMap 2 f = resMap 0 f :=
  congrArg (extend _ _) (funext fun T => by simp)

theorem valueForm_add (k : ℕ) (Ψ Ψ' : Resolved X →ₗ[ℂ] Resolved Y) :
    valueForm k (Ψ + Ψ') = valueForm k Ψ + valueForm k Ψ' := by
  funext T u
  simp [valueForm, LinearMap.add_comp]

theorem valueForm_smul (k : ℕ) (c : ℂ) (Ψ : Resolved X →ₗ[ℂ] Resolved Y) :
    valueForm k (c • Ψ) = c • valueForm k Ψ := by
  funext T u
  simp [valueForm, LinearMap.smul_comp, smul_comm c]

theorem resMap_add (k : ℕ) (f g : MapForm X Y) :
    resMap k (f + g) = resMap k f + resMap k g := by
  refine eq_of_valueForm (k := k) (resMap_root _ _)
    (fun a t => by simp only [LinearMap.add_apply, resMap_root, map_add]) ?_
  rw [valueForm_add, valueForm_resMap, valueForm_resMap, valueForm_resMap]
  exact Forms.mul_add _ _ _ _ _

theorem resMap_smul (k : ℕ) (c : ℂ) (f : MapForm X Y) : resMap k (c • f) = c • resMap k f := by
  refine eq_of_valueForm (k := k) (resMap_root _ _)
    (fun a t => by simp only [LinearMap.smul_apply, resMap_root, map_smul]) ?_
  rw [valueForm_smul, valueForm_resMap, valueForm_resMap]
  exact Forms.mul_smul_const _ _ _ _ _

theorem resMap_sub (k : ℕ) (f g : MapForm X Y) : resMap k (f - g) = resMap k f - resMap k g := by
  refine LinearMap.ext fun t => ?_
  have h := LinearMap.congr_fun (resMap_add k (f - g) g) t
  rw [show f - g + g = f from sub_add_cancel f g, LinearMap.add_apply] at h
  exact eq_sub_of_add_eq h.symm

/-- The commutator of a form with the differentials. -/
def commForm (X Y : MixedFactorization S F graded) (p : ℤ) (f : MapForm X Y) :
    MapForm X Y :=
  compMap (diffForm Y) f + ceForm (homRoot (sectionRoot X) (sectionRoot Y)) f -
    (-1 : ℂ) ^ p • compMap f (diffForm X)

theorem ceTensor_comp_resMap (k : ℕ) (f : MapForm X Y) :
    ceTensor n ℓ _ ∘ₗ resMap k f - (-1 : ℂ) ^ k • resMap k f ∘ₗ ceTensor n ℓ _ =
      resMap (k + 1) (ceForm (homRoot (sectionRoot X) (sectionRoot Y)) f) := by
  have hY := isResolvedMap_ceTensor Y
  have h₁ := valueForm_comp_formMap (isRootFamily_lieLinear X.rational)
    (isRootFamily_lieLinear Y.rational) (σ' := sectionParity Y) (τ := resParity Y) (q := 1)
    (g := ceTensor n ℓ _) hY.parity k f
  have h₂ := valueForm_comp_ceTensor (x := sectionRoot Y) (y := resRoot Y) (g := LinearMap.id)
    (fun _ _ => rfl) 0
  have h₃ := valueForm_comp_ceTensor (x := sectionRoot X) (resMap_root k f) k
  have h₄ := ceForm_compForm (x := sectionRoot X) (x' := sectionRoot Y) (y := resRoot Y)
    (sectionParity_sectionParity Y) resParity_resParity (sectionParity_sectionRoot Y)
    (resParity_resRoot Y) (unitForm Y) f
  rw [totalSign_unitForm] at h₄
  rw [valueForm_resMap, h₄] at h₃
  rw [zero_add, LinearMap.id_comp] at h₂
  rw [h₂, add_comm 1 k] at h₁
  refine eq_of_valueForm (k := k + 1) (fun a t => ?_) (resMap_root _ _) ?_
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, resMap_root,
      hY.root, (isResolvedMap_ceTensor X).root, map_sub, map_smul]
  · rw [valueForm_resMap]
    funext T u
    refine LinearMap.ext fun m => ?_
    have e₁ := LinearMap.congr_fun (congrFun (congrFun h₁ T) u) m
    have e₃ := LinearMap.congr_fun (congrFun (congrFun h₃ T) u) m
    have hs : ∀ (c : ℂ) (Ψ Ψ' : Resolved X →ₗ[ℂ] Resolved Y),
        valueForm (k + 1) (Ψ - c • Ψ') T u m =
          valueForm (k + 1) Ψ T u m - c • valueForm (k + 1) Ψ' T u m := fun c Ψ Ψ' => by
      simp [valueForm, smul_sub, smul_comm c]
    have hk : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by simp [← mul_pow]
    rw [compForm, Forms.smul_const_mul] at e₁
    rw [hs, e₁, e₃]
    simp only [Pi.smul_apply, Pi.add_apply, LinearMap.smul_apply, LinearMap.add_apply, smul_smul,
      mul_neg, hk, compForm]
    module

/-- The commutator of the map of resolutions with the total differentials. -/
theorem resTotal_comp_resMap {k : ℕ} {f : MapForm X Y}
    (hf : ∀ t, resParity Y (resMap k f t) = (-1 : ℂ) ^ k • resMap k f (resParity X t)) :
    resTotal Y ∘ₗ resMap k f - (-1 : ℂ) ^ k • resMap k f ∘ₗ resTotal X =
      resMap (k + 1) (commForm X Y k f) := by
  have ht : ∀ t, resParity Y (resMap 1 (diffForm Y) t) =
      (-1 : ℂ) ^ 1 • resMap 1 (diffForm Y) (resParity Y t) := fun t =>
    (isResolvedMap_formMap (EquivariantSplitting.isHomogeneousFor_diff Y)).parity t
  have h₁ := resMap_comp (l := k) ht f
  have h₂ := resMap_comp (l := 1) hf (diffForm X)
  have h₃ := ceTensor_comp_resMap k f
  rw [commForm, resMap_sub, resMap_add, resMap_smul, ← h₃, ← h₂, add_comm k 1, ← h₁, resTotal,
    resTotal, LinearMap.add_comp, LinearMap.comp_add, zpow_natCast]
  module

/-- The equation of a field with the total differentials, for its form. -/
theorem commForm_fieldForm {f g : S.Field X.carrier Y.carrier}
    (hf : S.IsTorusHomogeneous X.rep X.sign Y.rep Y.sign p f)
    (hg : ∀ T w, (fun z => g T z w) ∈ regularMaps S.ring Y.carrier)
    (h : ∀ m ∈ S.cochains X.carrier, Y.total (S.act X.sign Y.sign f m) -
      (-1 : ℂ) ^ p • S.act X.sign Y.sign f (X.total m) = S.act X.sign Y.sign g m) :
    commForm X Y p (fieldForm f hf.1) = fieldForm g hg :=
  eq_of_evalForm (σ := sectionParity X) (σ' := sectionParity Y) fun _ =>
    points_injective ((points_commutator hf _).trans
      ((h _ (points_mem_cochains _)).trans (act_points g hg _)))

/-- The map of resolutions of a map of factorizations. -/
def mapResolved (f : X ⟶ Y) : Resolved X →ₗ[ℂ] Resolved Y :=
  resMap 0 (fieldForm f.field (IsHomogeneousIf.isTorusHomogeneous f.homogeneous).1)

theorem isResolvedMap_mapResolved (f : X ⟶ Y) : IsResolvedMap X Y 0 (mapResolved f) :=
  isResolvedMap_formMap (EquivariantSplitting.isHomogeneousIf_iff.1 f.homogeneous)

theorem mapResolved_comm (f : X ⟶ Y) (t : Resolved X) :
    mapResolved f (resTotal X t) = resTotal Y (mapResolved f t) := by
  have hf := IsHomogeneousIf.isTorusHomogeneous f.homogeneous
  have h₁ := resTotal_comp_resMap (k := 0) (f := fieldForm f.field hf.1)
    (isResolvedMap_mapResolved f).parity
  have h₂ := commForm_fieldForm (g := 0) hf (fun _ _ => Submodule.zero_mem _) fun m hm => by
    rw [f.comm m hm, zpow_zero, one_smul, sub_self, zero_act]
  have h₃ : resMap 1 (fieldForm (0 : S.Field X.carrier Y.carrier) fun _ _ =>
      Submodule.zero_mem _) = 0 := by
    have h := resMap_smul (X := X) (Y := Y) 1 0 0
    rwa [smul_zero, zero_smul] at h
  rw [Nat.cast_zero, h₂, zero_add, h₃] at h₁
  have h := LinearMap.congr_fun h₁ t
  simp only [pow_zero, one_smul, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.zero_apply] at h
  exact (sub_eq_zero.1 h).symm

theorem mapResolved_id (X : MixedFactorization S F graded) :
    mapResolved (𝟙 X) = LinearMap.id := by
  refine eq_of_valueForm (k := 0) (resMap_root _ _) (fun _ _ => rfl) ?_
  have h : fieldForm (S.idField X.carrier) (IsHomogeneousIf.isTorusHomogeneous
      (EquivariantFactorization.Hom.homogeneous (𝟙 X))).1 =
        Forms.single ∅ fun _ => LinearMap.id := by
    funext T u
    by_cases hT : T = ∅
    · subst hT
      refine LinearMap.ext fun m => Subtype.ext (funext fun z => ?_)
      simp [fieldForm, idField, Forms.single_apply_self]
    · refine LinearMap.ext fun m => Subtype.ext (funext fun z => ?_)
      simp [fieldForm, idField, Forms.single_apply_ne hT]
  refine (valueForm_resMap 0 _).trans ?_
  refine (congrArg _ h).trans ((Forms.mul_single_empty _ _ _ _).trans ?_)
  rfl

theorem mapResolved_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    mapResolved (f ≫ g) = mapResolved g ∘ₗ mapResolved f := by
  refine Eq.symm ((resMap_comp (isResolvedMap_mapResolved g).parity _).trans ?_)
  exact congrArg (resMap 0) (fieldForm_compField _ _ _ _ _).symm

theorem regular_sub (f g : X ⟶ Y) (T : Finset (Root n ℓ)) (w : X.carrier) :
    (fun z => (f.field - g.field) T z w) ∈ regularMaps S.ring Y.carrier :=
  Submodule.sub_mem _ ((IsHomogeneousIf.isTorusHomogeneous f.homogeneous).1 T w)
    ((IsHomogeneousIf.isTorusHomogeneous g.homogeneous).1 T w)

theorem mapResolved_sub (f g : X ⟶ Y) :
    mapResolved f - mapResolved g = resMap 2 (fieldForm (f.field - g.field) (regular_sub f g)) :=
  ((resMap_two _).trans (resMap_sub 0 (fieldForm f.field _) (fieldForm g.field _))).symm

/-- Homotopic maps have homotopic maps of resolutions. -/
theorem mapResolved_homotopic {f g : X ⟶ Y}
    (h : EquivariantFactorization.homotopicOf graded f g) :
    ∃ k, IsResolvedMap X Y (-1) k ∧ ∀ t, mapResolved f t - mapResolved g t =
      resTotal Y (k t) + k (resTotal X t) := by
  obtain ⟨k, hk, hfg⟩ := h
  have hk' := IsHomogeneousIf.isTorusHomogeneous hk
  have hK : IsResolvedMap X Y (-1) (resMap 1 (fieldForm k hk'.1)) :=
    isResolvedMap_formMap (EquivariantSplitting.isHomogeneousIf_iff.1 hk)
  have h1 : (-1 : ℂ) ^ (-1 : ℤ) = -1 := by norm_num
  refine ⟨resMap 1 (fieldForm k hk'.1), hK, fun t => ?_⟩
  have h₁ := resTotal_comp_resMap (k := 1) (f := fieldForm k hk'.1) fun t => by
    rw [hK.parity, h1, pow_one]
  have h₂ := commForm_fieldForm hk' (regular_sub f g) fun m hm => by
    rw [hfg m hm, h1, neg_one_smul, sub_neg_eq_add]
  have h₃ : commForm X Y (1 : ℕ) (fieldForm k hk'.1) = commForm X Y (-1) (fieldForm k hk'.1) := by
    simp [commForm]
  rw [h₃, h₂, ← mapResolved_sub] at h₁
  have h := LinearMap.congr_fun h₁ t
  simp only [pow_one, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at h
  rw [← h, neg_one_smul, sub_neg_eq_add]

end FurtherTheory.EquivariantResolution
