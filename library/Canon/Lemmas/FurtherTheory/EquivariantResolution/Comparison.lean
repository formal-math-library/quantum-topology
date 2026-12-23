import Canon.Lemmas.FurtherTheory.EquivariantResolution.Objects

/-!
# Morphisms of equivariant factorizations as maps of resolutions

The morphisms in the homotopy category of equivariant factorizations are the homotopy classes of the
maps between the resolutions `U(𝔫^ℓ) ⊗ Λ 𝔫^ℓ ⊗ M` that commute with `U(𝔫^ℓ)` and with the total
differentials.  The maps of factorizations are those that are given on `Λ 𝔫^ℓ ⊗ M`.

## Main definitions

* `FurtherTheory.EquivariantResolution.toResolvedHomotopy`: the functor from the homotopy category
  of equivariant factorizations to that of total differentials on resolutions.

## Main results

* `FurtherTheory.EquivariantResolution.exists_mapResolved_eq`: a map that is given on `Λ 𝔫^ℓ ⊗ M`
  comes from a map of factorizations.
* `FurtherTheory.EquivariantResolution.isEquivalence_toResolvedHomotopy`: the functor is an
  equivalence.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace TensorProduct

namespace FurtherTheory.EquivariantResolution

open EquivariantSplitting (strictObject isIso_fromStrict isHomogeneousIf_iff)

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {graded : Bool} {X Y : MixedFactorization S F graded}

/-! ### Maps that are given on `Λ 𝔫^ℓ ⊗ M` -/

theorem mapResolved_injective :
    Function.Injective (mapResolved : (X ⟶ Y) → (Resolved X →ₗ[ℂ] Resolved Y)) := fun f g h => by
  have hf := (IsHomogeneousIf.isTorusHomogeneous f.homogeneous).1
  have hg := (IsHomogeneousIf.isTorusHomogeneous g.homogeneous).1
  have h₁ : fieldForm f.field hf = fieldForm g.field hg := by
    rw [← valueForm_resCounit_resMap 0 (fieldForm f.field hf)]
    exact (congrArg (fun Ψ => valueForm 0 (resCounit Y ∘ₗ Ψ)) h).trans
      (valueForm_resCounit_resMap 0 _)
  exact EquivariantFactorization.Hom.ext (funext fun T => funext fun z => LinearMap.ext fun w =>
    congrFun (congrArg Subtype.val (LinearMap.congr_fun (congrFun (congrFun h₁ T) ())
      ⟨fun _ => w, const_mem_regularMaps w⟩)) z)

/-- A map of resolutions that commutes with the total differentials and is given on `Λ 𝔫^ℓ ⊗ M` comes
from a map of factorizations. -/
theorem exists_mapResolved_eq {Ψ : Resolved X →ₗ[ℂ] Resolved Y} (hΨ : IsResolvedMap X Y 0 Ψ)
    (hcomm : ∀ t, Ψ (resTotal X t) = resTotal Y (Ψ t))
    (hc : ∀ t ∈ constants n ℓ _, Ψ t ∈ constants n ℓ _) : ∃ f : X ⟶ Y, mapResolved f = Ψ := by
  obtain ⟨φ, hφ, hφΨ⟩ := hΨ.exists_field 0
  have hφ' := IsHomogeneousIf.isTorusHomogeneous (isHomogeneousIf_iff.2 hφ)
  have h₁ : Ψ = resMap 0 (fieldForm φ hφ.regular) := by
    rw [hφΨ]
    refine eq_resMap_of_commutator 0 hΨ.root hc fun t ht => ?_
    have h := hcomm t
    rw [resTotal, resTotal, LinearMap.add_apply, LinearMap.add_apply, map_add] at h
    have e : ceTensor n ℓ _ (Ψ t) - Ψ (ceTensor n ℓ _ t) =
        Ψ (resMap 1 (diffForm X) t) - resMap 1 (diffForm Y) (Ψ t) := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm (Ψ _)]
      exact h.symm
    rw [pow_zero, one_smul, e]
    exact sub_mem (hc _ (resMap_mem_constants 1 _ t ht)) (resMap_mem_constants 1 _ _ (hc t ht))
  have h₂ := resTotal_comp_resMap (k := 0) (f := fieldForm φ hφ.regular)
    (isResolvedMap_formMap hφ).parity
  have h₃ : resTotal Y ∘ₗ Ψ - (-1 : ℂ) ^ 0 • Ψ ∘ₗ resTotal X = 0 :=
    LinearMap.ext fun t => by simp [hcomm]
  rw [← h₁, h₃] at h₂
  have h₄ : commForm X Y 0 (fieldForm φ hφ'.1) =
      fieldForm (0 : S.Field X.carrier Y.carrier) fun _ _ => Submodule.zero_mem _ := by
    refine (valueForm_resCounit_resMap 1 _).symm.trans ?_
    refine (congrArg (fun Φ => valueForm 1 (resCounit Y ∘ₗ Φ)) h₂.symm).trans ?_
    funext T u
    exact LinearMap.ext fun m => by simp [valueForm]; rfl
  exact ⟨{
    field := φ
    homogeneous := isHomogeneousIf_iff.2 hφ
    comm := fun m hm => by
      have h := commutator_of_commForm (g := 0) hφ' (fun _ _ => Submodule.zero_mem _) h₄ hm
      rw [zero_act, zpow_zero, one_smul] at h
      exact (sub_eq_zero.1 h).symm }, h₁.symm⟩

/-! ### Maps to a strict factorization -/

/-- A map to the resolution of a strict factorization is homotopic to that of a map of
factorizations. -/
theorem exists_homotopic_mapResolved (hY : ∀ T : Finset (Root n ℓ), T ≠ ∅ → Y.diff T = 0)
    {Ψ : Resolved X →ₗ[ℂ] Resolved Y} (hΨ : IsResolvedMap X Y 0 Ψ)
    (hcomm : ∀ t, Ψ (resTotal X t) = resTotal Y (Ψ t)) :
    ∃ (f : X ⟶ Y) (k : Resolved X →ₗ[ℂ] Resolved Y), IsResolvedMap X Y (-1) k ∧
      ∀ t, mapResolved f t - Ψ t = resTotal Y (k t) + k (resTotal X t) := by
  obtain ⟨φ, hφ, hφΨ⟩ := hΨ.exists_field 0
  have hφ' := IsHomogeneousIf.isTorusHomogeneous (isHomogeneousIf_iff.2 hφ)
  have h₀ : resCounit Y ∘ₗ (resTotal Y ∘ₗ Ψ - (-1 : ℂ) ^ 0 • Ψ ∘ₗ resTotal X) = 0 :=
    LinearMap.ext fun t => by simp [hcomm]
  have h₁ := hΨ.commForm_eq hY (q := 0) (by simp)
  rw [h₀, ← hφΨ] at h₁
  let f : X ⟶ Y :=
    { field := φ
      homogeneous := isHomogeneousIf_iff.2 hφ
      comm := fun m hm => by
        have h₂ := commutator_of_commForm (g := 0) hφ' (fun _ _ => Submodule.zero_mem _)
          (h₁.trans (funext fun T => funext fun _ => by simp [valueForm]; rfl)) hm
        rw [zero_act, zpow_zero, one_smul] at h₂
        exact (sub_eq_zero.1 h₂).symm }
  have h₂ : resCounit Y ∘ₗ mapResolved f = resCounit Y ∘ₗ Ψ :=
    eq_of_valueForm (y := sectionRoot Y) (k := 0)
      (fun a t => (congrArg (resCounit Y) (resMap_root 0 _ a t)).trans (resCounit_resRoot a _))
      (fun a t => (congrArg (resCounit Y) (hΨ.root a t)).trans (resCounit_resRoot a _))
      ((valueForm_resCounit_resMap 0 _).trans hφΨ)
  obtain ⟨k, hk, h⟩ := exists_homotopy hY ((isResolvedMap_mapResolved f).add hΨ.neg)
    (fun t => by
      rw [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.neg_apply,
        mapResolved_comm, hcomm, map_add, map_neg])
    fun t => by
      have h := LinearMap.congr_fun h₂ t
      rw [LinearMap.add_apply, LinearMap.neg_apply, map_add, map_neg]
      exact (sub_eq_add_neg _ _).symm.trans (sub_eq_zero.2 h)
  exact ⟨f, k, hk, fun t => (sub_eq_add_neg _ _).trans (h t)⟩

/-- Maps to a strict factorization are homotopic if their maps of resolutions are. -/
theorem homotopicOf_of_mapResolved (hY : ∀ T : Finset (Root n ℓ), T ≠ ∅ → Y.diff T = 0)
    {f g : X ⟶ Y} {k : Resolved X →ₗ[ℂ] Resolved Y} (hk : IsResolvedMap X Y (-1) k)
    (h : ∀ t, mapResolved f t - mapResolved g t = resTotal Y (k t) + k (resTotal X t)) :
    EquivariantFactorization.homotopicOf graded f g := by
  obtain ⟨κ, hκ, hκk⟩ := hk.exists_field 1
  have hκ' := isHomogeneousIf_iff.2 hκ
  have h1 : (-1 : ℂ) ^ (-1 : ℤ) = -1 := by norm_num
  have h₀ : resTotal Y ∘ₗ k - (-1 : ℂ) ^ 1 • k ∘ₗ resTotal X = mapResolved f - mapResolved g :=
    LinearMap.ext fun t => by
      rw [LinearMap.sub_apply, LinearMap.sub_apply, h, LinearMap.smul_apply, pow_one, neg_one_smul,
        sub_neg_eq_add]
      rfl
  have h₁ := hk.commForm_eq hY (q := 1) (by rw [h1, pow_one])
  rw [h₀, ← hκk, mapResolved_sub, valueForm_resCounit_resMap] at h₁
  have h₃ : commForm X Y (1 : ℕ) (fieldForm κ hκ.regular) =
      commForm X Y (-1) (fieldForm κ hκ.regular) := by
    simp [commForm]
  refine ⟨κ, hκ', fun m hm => ?_⟩
  have h₂ := commutator_of_commForm (IsHomogeneousIf.isTorusHomogeneous hκ') (regular_sub f g)
    (h₃.symm.trans h₁) hm
  rw [← h₂, h1, neg_one_smul, sub_neg_eq_add]

/-! ### The category of maps of resolutions -/

namespace ResolvedFactorization

variable {F : S.ring}

/-- The maps of resolutions that commute with the total differentials. -/
@[ext]
structure Hom (X Y : ResolvedFactorization S F graded) where
  /-- The map of resolutions. -/
  map : Resolved X.base →ₗ[ℂ] Resolved Y.base
  isResolvedMap : IsResolvedMap X.base Y.base 0 map
  comm : ∀ t, map (X.total t) = Y.total (map t)

instance : Category (ResolvedFactorization S F graded) where
  Hom := Hom
  id X := ⟨LinearMap.id, .id, fun _ => rfl⟩
  comp Ψ Φ := ⟨Φ.map ∘ₗ Ψ.map, Φ.isResolvedMap.comp Ψ.isResolvedMap, fun t =>
    (congrArg Φ.map (Ψ.comm t)).trans (Φ.comm _)⟩

/-- Two maps of resolutions are homotopic if their difference is the commutator of the total
differentials with a map of degree `-1`. -/
def homotopic : HomRel (ResolvedFactorization S F graded) := fun X Y Ψ Φ =>
  ∃ k, IsResolvedMap X.base Y.base (-1) k ∧
    ∀ t, Ψ.map t - Φ.map t = Y.total (k t) + k (X.total t)

instance : Congruence (homotopic (S := S) (F := F) (graded := graded)) where
  equivalence :=
    { refl := fun Ψ => ⟨0, .zero, fun t => by simp⟩
      symm := fun {Ψ Φ} ⟨k, hk, h⟩ => ⟨-k, hk.neg, fun t => by
        rw [← neg_sub, h, LinearMap.neg_apply, LinearMap.neg_apply, map_neg, neg_add]⟩
      trans := fun {Ψ Φ Θ} ⟨k, hk, h⟩ ⟨k', hk', h'⟩ => ⟨k + k', hk.add hk', fun t => by
        rw [← sub_add_sub_cancel, h, h', LinearMap.add_apply, LinearMap.add_apply, map_add]
        abel⟩ }
  comp_left Ψ _ _ := fun ⟨k, hk, h⟩ => ⟨k ∘ₗ Ψ.map, hk.comp Ψ.isResolvedMap, fun t =>
    (h (Ψ.map t)).trans (by rw [← Ψ.comm]; rfl)⟩
  comp_right Φ := fun ⟨k, hk, h⟩ => ⟨Φ.map ∘ₗ k, Φ.isResolvedMap.comp hk, fun t => by
    have e := congrArg Φ.map (h t)
    rw [map_sub, map_add, Φ.comm] at e
    exact e⟩

end ResolvedFactorization

theorem isResolvedMap_moduleOf {p : ℤ} {Ψ : Resolved X →ₗ[ℂ] Resolved Y} :
    IsResolvedMap (moduleOf X) (moduleOf Y) p Ψ ↔ IsResolvedMap X Y p Ψ :=
  ⟨fun h => ⟨h.root, h.mul, h.parity, h.weight⟩, fun h => ⟨h.root, h.mul, h.parity, h.weight⟩⟩

variable (S : BorelSpace G R₀ n ℓ) (F : S.ring) (graded : Bool)

/-- The functor from equivariant factorizations to total differentials on resolutions. -/
def toResolved : MixedFactorization S F.1 graded ⥤ ResolvedFactorization S F graded where
  obj X := ofFactorization X
  map {X Y} f := ⟨mapResolved (X := X) (Y := Y) f,
    isResolvedMap_moduleOf.2 (isResolvedMap_mapResolved f), mapResolved_comm f⟩
  map_id X := ResolvedFactorization.Hom.ext (mapResolved_id X)
  map_comp f g := ResolvedFactorization.Hom.ext (mapResolved_comp f g)

/-- The functor from equivariant factorizations to total differentials on resolutions, for homotopy
classes of maps. -/
def toResolvedHomotopy : LargeHomotopyCategory S F.1 graded (split := false) ⥤
    CategoryTheory.Quotient
      (ResolvedFactorization.homotopic (S := S) (F := F) (graded := graded)) :=
  CategoryTheory.Quotient.lift _ (toResolved S F graded ⋙ CategoryTheory.Quotient.functor _)
    fun _ _ _ _ h => CategoryTheory.Quotient.sound _
      (let ⟨k, hk, h⟩ := mapResolved_homotopic h
      ⟨k, isResolvedMap_moduleOf.2 hk, h⟩)

variable {S F graded}

theorem bijective_map_toResolvedHomotopy
    (X Y : LargeHomotopyCategory S F.1 graded (split := false)) :
    Function.Bijective ((toResolvedHomotopy S F graded).map (X := X) (Y := Y)) := by
  have hZ : ∀ T, T ≠ ∅ → (strictObject Y.as).diff T = 0 := fun _ hT => Forms.single_apply_ne hT _
  let e := @asIso _ _ _ _ _ (isIso_fromStrict Y.as)
  have h : Function.Bijective ((toResolvedHomotopy S F graded).map (X := X)
      (Y := (CategoryTheory.Quotient.functor _).obj (strictObject Y.as))) := by
    refine ⟨fun f g hfg => ?_, fun ψ => ?_⟩
    · obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective (X := X.as)
        (Y := strictObject Y.as) f
      obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective (X := X.as)
        (Y := strictObject Y.as) g
      obtain ⟨k, hk, h⟩ := (CategoryTheory.Quotient.functor_map_eq_iff _
        ((toResolved S F graded).map f) ((toResolved S F graded).map g)).1 hfg
      exact CategoryTheory.Quotient.sound _
        (homotopicOf_of_mapResolved hZ (isResolvedMap_moduleOf.1 hk) h)
    · obtain ⟨Ψ, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective
        (X := ofFactorization X.as) (Y := ofFactorization (strictObject Y.as)) ψ
      obtain ⟨f, k, hk, h⟩ := exists_homotopic_mapResolved hZ
        (isResolvedMap_moduleOf.1 Ψ.isResolvedMap) Ψ.comm
      exact ⟨(CategoryTheory.Quotient.functor _).map f, CategoryTheory.Quotient.sound _
        ⟨k, isResolvedMap_moduleOf.2 hk, h⟩⟩
  refine ⟨fun f g hfg => ?_, fun ψ => ?_⟩
  · refine (cancel_mono e.inv).1 (h.1 ?_)
    rw [Functor.map_comp, Functor.map_comp, hfg]
  · obtain ⟨φ, hφ⟩ := h.2 (ψ ≫ (toResolvedHomotopy S F graded).map e.inv)
    refine ⟨φ ≫ e.hom, ?_⟩
    rw [Functor.map_comp, hφ, Category.assoc, ← Functor.map_comp, e.inv_hom_id]
    exact (congrArg (ψ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id ψ)

/-- Each map of resolutions that commutes with the total differentials is homotopic to that of a map
of factorizations. -/
theorem exists_mapResolved_homotopic {X Y : MixedFactorization S F.1 graded}
    {Ψ : Resolved X →ₗ[ℂ] Resolved Y} (hΨ : IsResolvedMap X Y 0 Ψ)
    (hcomm : ∀ t, Ψ (resTotal X t) = resTotal Y (Ψ t)) :
    ∃ (f : X ⟶ Y) (k : Resolved X →ₗ[ℂ] Resolved Y), IsResolvedMap X Y (-1) k ∧
      ∀ t, mapResolved f t - Ψ t = resTotal Y (k t) + k (resTotal X t) := by
  let Φ : ofFactorization X ⟶ ofFactorization Y := ⟨Ψ, isResolvedMap_moduleOf.2 hΨ, hcomm⟩
  obtain ⟨φ, hφ⟩ := (bijective_map_toResolvedHomotopy ((CategoryTheory.Quotient.functor _).obj X)
    ((CategoryTheory.Quotient.functor _).obj Y)).2 ((CategoryTheory.Quotient.functor _).map Φ)
  obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective (X := X) (Y := Y) φ
  obtain ⟨k, hk, h⟩ := (CategoryTheory.Quotient.functor_map_eq_iff _
    ((toResolved S F graded).map f) Φ).1 hφ
  exact ⟨f, k, isResolvedMap_moduleOf.1 hk, h⟩

/-- Maps of factorizations are homotopic exactly if their maps of resolutions are. -/
theorem homotopicOf_iff_mapResolved {X Y : MixedFactorization S F.1 graded} {f g : X ⟶ Y} :
    EquivariantFactorization.homotopicOf graded f g ↔
      ∃ k, IsResolvedMap X Y (-1) k ∧
        ∀ t, mapResolved f t - mapResolved g t = resTotal Y (k t) + k (resTotal X t) := by
  refine ⟨mapResolved_homotopic, fun ⟨k, hk, h⟩ => ?_⟩
  refine (CategoryTheory.Quotient.functor_map_eq_iff _ f g).1
    ((bijective_map_toResolvedHomotopy _ _).1 ?_)
  exact CategoryTheory.Quotient.sound _ ⟨k, isResolvedMap_moduleOf.2 hk, h⟩

variable (S F graded) in
/-- The homotopy category of equivariant factorizations is that of total differentials on
resolutions. -/
theorem isEquivalence_toResolvedHomotopy : (toResolvedHomotopy S F graded).IsEquivalence where
  full.map_surjective {X Y} := (bijective_map_toResolvedHomotopy X Y).2
  faithful.map_injective {X Y} _ _ h := (bijective_map_toResolvedHomotopy X Y).1 h
  essSurj.mem_essImage Y := by
    obtain ⟨X, hX⟩ := surjective_ofFactorization Y.as
    exact ⟨(CategoryTheory.Quotient.functor _).obj X,
      ⟨(CategoryTheory.Quotient.functor _).mapIso (eqToIso hX)⟩⟩

end FurtherTheory.EquivariantResolution
