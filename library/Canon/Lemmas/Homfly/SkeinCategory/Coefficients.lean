/-
Combinations of tangles and elements of Hecke algebras under changes of the coefficients.
-/
import Canon.Lemmas.Homfly.SkeinCategory.HeckeEnd
import Canon.Lemmas.Hecke.GenericSemisimple
import Canon.Lemmas.Hecke.Rank
import Canon.TensorCat.FreeLinear
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Changes of coefficients

* `Homfly.value`: the value in a linear category of a combination of morphisms, through a
  homomorphism of the coefficients.
* `Homfly.coef`: the combination with the coefficients changed.
* `Homfly.heckeMap`: the induced map of Hecke algebras with `T² = z T + 1`.
* `Homfly.heckeMap_eq_zero`: specialisations that separate scalars separate these algebras.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v v' u u'

noncomputable section

namespace Homfly

section Value

variable {R : Type w} [CommRing R] {K : Type w'} [CommRing K] (φ : R →+* K) {C : Type u}
  [Category.{v} C]

section Linear

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear K D] (G : C ⥤ D)

/-- The value of a combination of morphisms. -/
def value {X Y : FreeLinear R C} : (X ⟶ Y) →+ (G.obj X.obj ⟶ G.obj Y.obj) :=
  Finsupp.liftAddHom fun T =>
    { toFun := fun r => φ r • G.map T
      map_zero' := by rw [map_zero, zero_smul]
      map_add' := fun r r' => by rw [map_add, add_smul] }

/-- The value of one morphism. -/
theorem value_single {X Y : FreeLinear R C} (T : X.obj ⟶ Y.obj) :
    value φ G (FreeLinear.single T : X ⟶ Y) = G.map T := by
  refine (Finsupp.liftAddHom_apply_single _ T 1).trans ?_
  show φ 1 • G.map T = _
  rw [map_one, one_smul]

/-- The value is semilinear. -/
theorem value_smul {X Y : FreeLinear R C} (r : R) (f : X ⟶ Y) :
    value φ G (r • f) = φ r • value φ G f := by
  have h : ∀ (t : R) (T : X.obj ⟶ Y.obj),
      value φ G (Finsupp.single T t : X ⟶ Y) = φ t • G.map T := fun t T =>
    Finsupp.liftAddHom_apply_single _ T t
  refine Finsupp.induction_linear
    (motive := fun f : X ⟶ Y => value φ G (r • f) = φ r • value φ G f) f ?_ ?_ ?_
  · rw [smul_zero, map_zero, smul_zero]
  · intro f g hf hg
    rw [smul_add, map_add, map_add, hf, hg, smul_add]
  · intro T t
    rw [show r • (Finsupp.single T t : X ⟶ Y) = (Finsupp.single T (r * t) : X ⟶ Y) from
      Finsupp.smul_single' r T t, h, h, map_mul, smul_smul]

/-- The value of a composite. -/
theorem value_comp {X Y Z : FreeLinear R C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    value φ G (f ≫ g) = value φ G f ≫ value φ G g := by
  induction f using FreeLinear.hom_induction with
  | hsingle T =>
    induction g using FreeLinear.hom_induction with
    | hsingle U =>
      rw [FreeLinear.single_comp_single, value_single, value_single, value_single,
        Functor.map_comp]
    | _ => simp_all [value_smul]
  | _ => simp_all [value_smul]

variable [MonoidalCategory C] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear K D]
  [G.Monoidal]

/-- The value of a combination next to strands on the left. -/
theorem value_whiskerLeft (W : FreeLinear R C) {X Y : FreeLinear R C} (f : X ⟶ Y) :
    value φ G (W ◁ f) =
      δ G W.obj X.obj ≫ G.obj W.obj ◁ value φ G f ≫ μ G W.obj Y.obj := by
  induction f using FreeLinear.hom_induction with
  | hsingle T =>
    rw [FreeLinear.whiskerLeft_single, value_single, value_single]
    exact Functor.Monoidal.map_whiskerLeft G W.obj T
  | smul r f hf =>
    rw [MonoidalLinear.whiskerLeft_smul]
    refine (value_smul φ G r (W ◁ f)).trans ?_
    rw [hf, value_smul, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
  | _ => simp_all

/-- The value of a combination next to strands on the right. -/
theorem value_whiskerRight {X Y : FreeLinear R C} (f : X ⟶ Y) (W : FreeLinear R C) :
    value φ G (f ▷ W) =
      δ G X.obj W.obj ≫ value φ G f ▷ G.obj W.obj ≫ μ G Y.obj W.obj := by
  induction f using FreeLinear.hom_induction with
  | hsingle T =>
    rw [FreeLinear.single_whiskerRight, value_single, value_single]
    exact Functor.Monoidal.map_whiskerRight G T W.obj
  | smul r f hf =>
    rw [MonoidalLinear.smul_whiskerRight]
    refine (value_smul φ G r (f ▷ W)).trans ?_
    rw [hf, value_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
  | _ => simp_all

end Linear

/-- A combination with the coefficients changed. -/
def coef {X Y : FreeLinear R C} :
    (X ⟶ Y) →+ ((⟨X.obj⟩ : FreeLinear K C) ⟶ ⟨Y.obj⟩) :=
  Finsupp.mapRange.addMonoidHom φ.toAddMonoidHom

/-- One morphism stays one morphism. -/
theorem coef_single {X Y : FreeLinear R C} (T : X.obj ⟶ Y.obj) :
    coef φ (FreeLinear.single T : X ⟶ Y) =
      (FreeLinear.single T : (⟨X.obj⟩ : FreeLinear K C) ⟶ ⟨Y.obj⟩) := by
  refine (Finsupp.mapRange_single (hf := map_zero φ)).trans ?_
  exact congrArg (Finsupp.single T) (map_one φ)

/-- The change of coefficients is semilinear. -/
theorem coef_smul {X Y : FreeLinear R C} (r : R) (f : X ⟶ Y) :
    coef φ (r • f) = φ r • coef φ f :=
  Finsupp.ext fun _ => map_mul φ r _

/-- The change of coefficients respects composition. -/
theorem coef_comp {X Y Z : FreeLinear R C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    coef φ (f ≫ g) = coef φ f ≫ coef φ g := by
  induction f using FreeLinear.hom_induction with
  | hsingle T =>
    induction g using FreeLinear.hom_induction with
    | hsingle U =>
      rw [FreeLinear.single_comp_single, coef_single, coef_single, coef_single,
        FreeLinear.single_comp_single]
    | _ => simp_all [coef_smul]
  | _ => simp_all [coef_smul]

/-- A combination with constant coefficients lifts. -/
theorem coef_surjective (hφ : Function.Surjective φ) {X Y : FreeLinear R C} :
    Function.Surjective (coef φ : (X ⟶ Y) → ((⟨X.obj⟩ : FreeLinear K C) ⟶ ⟨Y.obj⟩)) :=
  fun f => Finsupp.mapRange_surjective φ (map_zero φ) hφ f

variable [MonoidalCategory C]

/-- The change of coefficients commutes with strands on the left. -/
theorem coef_whiskerLeft (W : FreeLinear R C) {X Y : FreeLinear R C} (f : X ⟶ Y) :
    coef φ (W ◁ f) = (⟨W.obj⟩ : FreeLinear K C) ◁ coef φ f :=
  (Finsupp.mapDomain_mapRange _ f φ (map_zero φ) (map_add φ)).symm

/-- The change of coefficients commutes with strands on the right. -/
theorem coef_whiskerRight {X Y : FreeLinear R C} (f : X ⟶ Y) (W : FreeLinear R C) :
    coef φ (f ▷ W) = coef φ f ▷ (⟨W.obj⟩ : FreeLinear K C) :=
  (Finsupp.mapDomain_mapRange _ f φ (map_zero φ) (map_add φ)).symm

end Value

section Hecke

variable {R : Type w} [CommRing R] {K : Type w'} [CommRing K] (φ : R →+* K) (z : R) (n : ℕ)

/-- The map of Hecke algebras with `T² = z T + 1` induced by a map of coefficients. -/
def heckeMap : HeckeAlgebraB R z 1 n →+* HeckeAlgebraB K (φ z) 1 n :=
  letI : Algebra R (HeckeAlgebraB K (φ z) 1 n) := Algebra.compHom _ φ
  (HeckeAlgebraB.lift z 1 (fun i => HeckeAlgebraB.T (φ z) 1 i)
    (fun i => by
      rw [HeckeAlgebraB.T_mul_self, map_one, map_one]
      rfl)
    (fun i j h => HeckeAlgebraB.T_braid _ _ i j h)
    (fun i j h => HeckeAlgebraB.T_comm _ _ i j h) :
    HeckeAlgebraB R z 1 n →ₐ[R] HeckeAlgebraB K (φ z) 1 n).toRingHom

/-- The image of a generator. -/
theorem heckeMap_T (i : Fin (n - 1)) :
    heckeMap φ z n (HeckeAlgebraB.T z 1 i) = HeckeAlgebraB.T (φ z) 1 i := by
  let _ : Algebra R (HeckeAlgebraB K (φ z) 1 n) := Algebra.compHom _ φ
  exact HeckeAlgebraB.lift_T ..

/-- The map is semilinear. -/
theorem heckeMap_smul (r : R) (h : HeckeAlgebraB R z 1 n) :
    heckeMap φ z n (r • h) = φ r • heckeMap φ z n h := by
  let _ : Algebra R (HeckeAlgebraB K (φ z) 1 n) := Algebra.compHom _ φ
  exact map_smul (HeckeAlgebraB.lift z 1 (fun i => HeckeAlgebraB.T (φ z) 1 i) _ _ _ :
    HeckeAlgebraB R z 1 n →ₐ[R] HeckeAlgebraB K (φ z) 1 n) r h

/-- The image of a braid. -/
theorem heckeMap_crossingHom (x : Rˣ) (b : Braid.BraidGroup n) :
    heckeMap φ z n (crossingHom x z n b) =
      crossingHom (Units.map φ.toMonoidHom x) (φ z) n b := by
  have h : (((heckeMap φ z n : HeckeAlgebraB R z 1 n →* HeckeAlgebraB K (φ z) 1 n).comp
      (crossingHom x z n)).toHomUnits) =
      (crossingHom (Units.map φ.toMonoidHom x) (φ z) n).toHomUnits := by
    refine Braid.BraidGroup.hom_ext fun i => Units.ext ?_
    show heckeMap φ z n (crossingHom x z n _) = crossingHom _ (φ z) n _
    rw [crossingHom_σ, crossingHom_σ, heckeMap_smul, heckeMap_T]
    rfl
  exact congrArg Units.val (DFunLike.congr_fun h b)

/-- The braids span the Hecke algebra. -/
theorem span_range_crossingHom (x : Rˣ) :
    Submodule.span R (Set.range (crossingHom x z n)) = ⊤ := by
  rw [eq_top_iff]
  rintro h -
  induction h using HeckeAlgebraB.induction_on with
  | scalar r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨1, map_one _⟩)
  | gen i =>
    have h : HeckeAlgebraB.T z 1 i = (↑x⁻¹ : R) • crossingHom x z n (Braid.BraidGroup.σ i) := by
      rw [crossingHom_σ, smul_smul, Units.inv_mul, one_smul]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  | add a b ha hb => exact add_mem ha hb
  | mul a b ha hb =>
    have h := Submodule.mul_mem_mul ha hb
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨c, rfl⟩, _, ⟨d, rfl⟩, rfl⟩
    exact ⟨c * d, map_mul _ c d⟩

end Hecke

/-- The choices of descending words number `n!`. -/
theorem card_descending (n : ℕ) :
    Fintype.card ((i : Fin (n - 1)) → Fin (i.val + 2)) = n.factorial := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  cases n with
  | zero => rfl
  | succ m =>
    induction m with
    | zero => rfl
    | succ m ih =>
      show ∏ i : Fin (m + 1), (i.val + 2) = _
      replace ih : ∏ i : Fin m, (i.val + 2) = (m + 1).factorial := ih
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih, Nat.factorial_succ (m + 1), mul_comm]

/-- **Specialisations that separate scalars separate the Hecke algebras.**  If an element with
`∀ i, φ i r = 0` has `ψ r = 0`, then an element of the Hecke algebra killed by all `φ i` is
killed by `ψ`. -/
theorem heckeMap_eq_zero {R : Type w} [CommRing R] {K : Type w'} [Field K] {ι : Type*}
    (φ : ι → R →+* K) {L : Type*} [CommRing L] (ψ : R →+* L)
    (sep : ∀ r, (∀ i, φ i r = 0) → ψ r = 0) {z : R} {n : ℕ} {h : HeckeAlgebraB R z 1 n}
    (hh : ∀ i, heckeMap (φ i) z n h = 0) : heckeMap ψ z n h = 0 := by
  classical
  obtain ⟨c, rfl⟩ := Submodule.mem_span_range_iff_exists_fun R |>.1
    ((HeckeAlgebraB.span_range_descending_words z 1 n).ge (Submodule.mem_top (x := h)))
  have hc : ∀ j, ψ (c j) = 0 := fun j => sep _ fun i => by
    have hW : ∀ j : (i : Fin (n - 1)) → Fin (i.val + 2), heckeMap (φ i) z n
        ((List.finRange (n - 1)).map fun a => ((List.range (j a).val).map fun b =>
          HeckeAlgebraB.T z 1 (⟨a.val - b, lt_of_le_of_lt (Nat.sub_le _ _) a.2⟩ :
            Fin (n - 1))).prod).prod =
        ((List.finRange (n - 1)).map fun a => ((List.range (j a).val).map fun b =>
          HeckeAlgebraB.T (φ i z) 1 (⟨a.val - b, lt_of_le_of_lt (Nat.sub_le _ _) a.2⟩ :
            Fin (n - 1))).prod).prod := by
      intro j
      simp only [map_list_prod, List.map_map, Function.comp_def, heckeMap_T]
    have hind := linearIndependent_of_top_le_span_of_card_eq_finrank
      (HeckeAlgebraB.span_range_descending_words (φ i z) 1 n).ge
      ((card_descending n).trans (HeckeAlgebraB.finrank_eq_factorial K (φ i z) 1 n).symm)
    have h0 := hh i
    simp only [map_sum, heckeMap_smul, hW] at h0
    exact Fintype.linearIndependent_iff.1 hind (fun j => φ i (c j)) h0 j
  simp [map_sum, heckeMap_smul, hc]

end Homfly

end
