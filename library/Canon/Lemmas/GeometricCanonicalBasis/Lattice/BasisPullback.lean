import Canon.Lemmas.GeometricCanonicalBasis.Lattice.Frames

/-!
# Inverse images of local bases

Let `f : Y ⟶ X` be a morphism of schemes and `F` a sheaf of `ℚ̄_ℓ`-modules on `X`. The images of a
local basis of `F` in the inverse image `f⁻¹ F` are a local basis, and coordinates do not change.
Hence congruent frames of `F` give congruent frames of the inverse image.

## Main results

* `IsLocalBasis.pullback`: inverse images of local bases.
* `CongruentFrames.pullback`: inverse images of congruent frames.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}} {f : Y ⟶ X} {F : AdicSheaf ℓ X} {I : Type*}
  [Fintype I] {U U' : X.ProEt} {V V' : Y.ProEt}

/-- The image in the inverse image of a linear combination. -/
theorem AdicSheaf.pullbackMap_sum_smul (h : V ⟶ (proEtBaseChange f).obj U)
    (a : I → (coefficientSheaf ℓ X).obj.obj (op U)) (m : I → F.val.obj (op U)) :
    F.pullbackMap f h (∑ i, a i • m i) =
      ∑ i, coefficientPullback f h (a i) • F.pullbackMap f h (m i) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ F.pullbackMap_smul f h (a i) (m i)

variable {e : I → F.val.obj (op U)} (he : IsLocalBasis e)

set_option backward.isDefEq.respectTransparency false in
include he in
/-- The images of a local basis in the inverse image are linearly independent. -/
theorem IsLocalBasis.eq_zero_of_sum_pullbackMap {h : V ⟶ (proEtBaseChange f).obj U}
    {a : I → (coefficientSheaf ℓ Y).obj.obj (op V)}
    (ha : ∑ i, a i • F.pullbackMap f h (e i) = 0) (x : V.left) (i : I) :
    coefficientValue (a i) x = 0 := by
  let j := proEtOver V (V.left.fromSpecStalk x)
  let c (i : I) := coefficientConst U (coefficientValue (a i) x)
  have h₁ (i : I) :
      (coefficientSheaf ℓ Y).obj.map j.op (a i) = coefficientPullback f (j ≫ h) (c i) :=
    coefficientSection_ext fun z ↦ by
      have h₂ := (IsLocalRing.specializes_closedPoint z).map j.left.continuous
      rw [show j.left (IsLocalRing.closedPoint _) = x from Scheme.fromSpecStalk_closedPoint] at h₂
      exact (h₂.map (continuous_coefficientValue (a i))).eq
  have h₂ : F.pullbackMap f (j ≫ h) (∑ i, c i • e i) = 0 := by
    rw [AdicSheaf.pullbackMap_sum_smul, ← map_zero (restrictHom _ j), ← ha, restrictHom_sum_smul]
    simp only [h₁]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg _ (F.restrict_pullbackMap f j h (e i)).symm
  obtain ⟨T, hT, h₃⟩ := AdicSheaf.exists_restrict_eq_zero h₂
  obtain ⟨W, g, hg, w, -⟩ := exists_mem_range_of_mem_topology hT (IsLocalRing.closedPoint _)
  obtain ⟨U', k, h', -, hk⟩ := h₃ g hg
  rw [restrictHom_sum_smul] at hk
  have h₄ := (isLocalBasis_iff.1 he k).1 (hk.trans (by simp) :
    (fun b : I → (coefficientSheaf ℓ X).obj.obj (op U') ↦ ∑ i, b i • restrictHom F k (e i)) _ =
      (fun b : I → (coefficientSheaf ℓ X).obj.obj (op U') ↦ ∑ i, b i • restrictHom F k (e i)) 0)
  exact congrArg (fun b : I → (coefficientSheaf ℓ X).obj.obj (op U') ↦
    coefficientValue (b i) (proEtBaseChangeFst f U' (h'.left w))) h₄

/-- The coordinates of a section of the inverse image that comes from a section of the sheaf. -/
theorem IsLocalBasis.sum_pullbackMap {h : V ⟶ (proEtBaseChange f).obj U} {g : V' ⟶ V} {k : U' ⟶ U}
    {h' : V' ⟶ (proEtBaseChange f).obj U'} (hk : h' ≫ (proEtBaseChange f).map k = g ≫ h)
    (m : F.val.obj (op U')) :
    ∑ i, coefficientPullback f h' (he.coord k m i) • restrictHom _ g (F.pullbackMap f h (e i)) =
      F.pullbackMap f h' m := by
  nth_rw 2 [← he.sum_coord k m]
  rw [AdicSheaf.pullbackMap_sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
  rw [F.restrict_pullbackMap, F.pullbackMap_restrict, hk]

include he in
/-- The inverse image of a local basis. -/
theorem IsLocalBasis.pullback (h : V ⟶ (proEtBaseChange f).obj U) :
    IsLocalBasis fun i ↦ F.pullbackMap f h (e i) := by
  refine isLocalBasis_of_local (M := (AdicSheaf.pullback ℓ f).obj F) (fun W g a b hab ↦ ?_)
    fun W g s ↦ ?_
  · refine funext fun i ↦ coefficientSection_ext fun x ↦ sub_eq_zero.1 ?_
    refine he.eq_zero_of_sum_pullbackMap (h := g ≫ h) (a := a - b) ?_ x i
    have h₂ := sub_eq_zero.2 hab
    rw [← map_sub] at h₂
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) h₂
    exact congrArg _ (F.restrict_pullbackMap f g h (e i)).symm
  · obtain ⟨T, hT, h₂⟩ := AdicSheaf.exists_pullbackMap_eq_family (g ≫ h) fun _ : Unit ↦ s
    refine ⟨T, hT, fun Z k hk ↦ ?_⟩
    obtain ⟨U', k', h', m, hk', hm⟩ := h₂ k hk
    refine ⟨fun i ↦ coefficientPullback f h' (he.coord k' (m ()) i), Eq.trans ?_
      ((he.sum_pullbackMap (g := k ≫ g) (hk'.trans (Category.assoc _ _ _).symm) (m ())).trans
        (hm ()))⟩
    exact Finset.sum_congr rfl fun i _ ↦ congrArg _ (restrictHom_restrictHom _ k g _)

/-- The values of the coordinates of a section of the inverse image that comes from a section of the
sheaf. -/
theorem IsLocalBasis.value_pullbackMap {h : V ⟶ (proEtBaseChange f).obj U} {g : V' ⟶ V}
    {k : U' ⟶ U} {h' : V' ⟶ (proEtBaseChange f).obj U'}
    (hk : h' ≫ (proEtBaseChange f).map k = g ≫ h) (m : F.val.obj (op U')) (x : V'.left) :
    (he.pullback h).value g x (F.pullbackMap f h' m) =
      he.value k (proEtBaseChangeFst f U' (h'.left x)) m :=
  congrArg (fun a : I → (coefficientSheaf ℓ Y).obj.obj (op V') ↦ fun i ↦ coefficientValue (a i) x)
    ((he.pullback h).coord_eq g (he.sum_pullbackMap hk m))

/-- Coordinates with respect to the restriction of a basis. -/
theorem IsLocalBasis.value_restrict_basis {W W' : X.ProEt} {g : W ⟶ U}
    (hg : IsLocalBasis fun i ↦ restrictHom F g (e i)) (k : W' ⟶ W) (x : W'.left)
    (s : F.val.obj (op W')) : hg.value k x s = he.value (k ≫ g) x s :=
  congrArg (fun a : I → (coefficientSheaf ℓ X).obj.obj (op W') ↦ fun i ↦ coefficientValue (a i) x)
    (hg.coord_eq k (by simp [he.sum_coord]))

variable [DecidableEq I] {E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)}

/-- The inverse image of congruent frames. -/
def CongruentFrames.pullback (Φ : CongruentFrames E F I) (f : Y ⟶ X) :
    CongruentFrames E ((AdicSheaf.pullback ℓ f).obj F) I where
  frames V := {n | ∃ (U : X.ProEt) (h : V ⟶ (proEtBaseChange f).obj U), ∃ e ∈ Φ.frames U,
    n = fun i ↦ F.pullbackMap f h (e i)}
  restrict_mem g n := by
    rintro ⟨U, h, e, he, rfl⟩
    exact ⟨U, g ≫ h, e, he, funext fun i ↦ F.restrict_pullbackMap f g h (e i)⟩
  isLocalBasis := by
    rintro V n ⟨U, h, e, he, rfl⟩
    exact (Φ.isLocalBasis he).pullback h
  isCongruent := by
    rintro V _ _ ⟨U₁, h₁, e₁, he₁, rfl⟩ ⟨U₂, h₂, e₂, he₂, rfl⟩ x
    let A₁ : StructuredArrow V (proEtBaseChange f) := .mk h₁
    let A₂ : StructuredArrow V (proEtBaseChange f) := .mk h₂
    let B := IsCofiltered.min A₁ A₂
    let k₁ : B.right ⟶ U₁ := (IsCofiltered.minToLeft A₁ A₂).right
    let k₂ : B.right ⟶ U₂ := (IsCofiltered.minToRight A₁ A₂).right
    have hk₁ : B.hom ≫ (proEtBaseChange f).map k₁ = h₁ :=
      StructuredArrow.w (IsCofiltered.minToLeft A₁ A₂)
    have hk₂ : B.hom ≫ (proEtBaseChange f).map k₂ = 𝟙 V ≫ h₂ :=
      (StructuredArrow.w (IsCofiltered.minToRight A₁ A₂)).trans (Category.id_comp _).symm
    convert Φ.isCongruent (Φ.restrict_mem k₁ he₁) (Φ.restrict_mem k₂ he₂)
      (proEtBaseChangeFst f _ (B.hom.left x)) using 3 with i
    rw [(Φ.isLocalBasis he₂).value_restrict_basis, Category.id_comp,
      ← (Φ.isLocalBasis he₂).value_pullbackMap hk₂, F.pullbackMap_restrict, hk₁]
  exists_mem V := by
    let U (U : {U : X.ProEt // (Φ.frames U).Nonempty}) : X.ProEt := U.1
    have hU : (Scheme.ProEt.topology X).CoversTop U := fun V ↦ by
      obtain ⟨S, hS, h⟩ := Φ.exists_mem V
      refine GrothendieckTopology.superset_covering _ (fun W g hg ↦ ?_) hS
      exact ⟨⟨W, h g hg⟩, ⟨𝟙 W⟩⟩
    refine ⟨_, coversTop_proEtBaseChange f hU V, fun W g ⟨U, ⟨h⟩⟩ ↦ ?_⟩
    obtain ⟨e, he⟩ := U.2
    exact ⟨_, U, h, e, he, rfl⟩

end ComparisonTheorems.GeometricCanonicalBasis
