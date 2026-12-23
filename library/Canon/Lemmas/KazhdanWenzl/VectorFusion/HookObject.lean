/-
The decomposition of the square of the vector object when there is a hook object.
-/
import Canon.KazhdanWenzl.HookObject
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Assembly

/-!
# The square of the vector object beside a hook object

* `TubaWenzl.exists_square_of_categorification`: the square of the vector object splits as in any
  other categorification of the fusion ring.
* `TubaWenzl.IsHookObject.nontrivial_of_square`: then a hook object occurs in the products of both
  summands besides the unit object with the vector object.
* `TubaWenzl.isEigenvalueDetermined_of_isHookObject`: the fusion rings with a hook object are
  determined by the eigenvalues of the braiding.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v u v₂ u₂

namespace TubaWenzl

variable {D : Type w} [Category.{v₂} D] [Abelian D] [Linear ℂ D] [MonoidalCategory D]
  [IsSemisimple D] [IsTensor ℂ D] {V W : D}

/-- If the square of the object of `V` in some categorification is the unit object plus two simple
objects, then so is the square of `V`. -/
theorem exists_square_of_categorification
    (𝒞 : BraidedCategorification.{0, w, v, u} ℂ (GrothendieckRing.simpleClasses D)) {X Y Z : 𝒞.C}
    (hX : 𝒞.iso.1 (GrothendieckRing.mk V) = GrothendieckRing.mk X) (sY : Simple Y) (sZ : Simple Z)
    (e : X ⊗ X ≅ 𝟙_ 𝒞.C ⊞ (Y ⊞ Z)) :
    ∃ Y' Z' : D, Simple Y' ∧ Simple Z' ∧ Nonempty (V ⊗ V ≅ 𝟙_ D ⊞ (Y' ⊞ Z')) := by
  obtain ⟨_, ⟨Y', sY', rfl⟩, hY⟩ := 𝒞.iso.2.ge ⟨Y, sY, rfl⟩
  obtain ⟨_, ⟨Z', sZ', rfl⟩, hZ⟩ := 𝒞.iso.2.ge ⟨Z, sZ, rfl⟩
  refine ⟨Y', Z', sY', sZ', GrothendieckRing.nonempty_iso_of_mk_eq ℂ (𝒞.iso.1.injective ?_)⟩
  have hD (S T : D) : (GrothendieckRing.mk (S ⊞ T) : GrothendieckRing D) =
      GrothendieckRing.mk S + GrothendieckRing.mk T :=
    AdditiveOnShortExact.map_biprod _ (fun _ hS => GrothendieckRing.mk_shortExact hS) S T
  have hC (S T : 𝒞.C) : (GrothendieckRing.mk (S ⊞ T) : GrothendieckRing 𝒞.C) =
      GrothendieckRing.mk S + GrothendieckRing.mk T :=
    AdditiveOnShortExact.map_biprod _ (fun _ hS => GrothendieckRing.mk_shortExact hS) S T
  rw [GrothendieckRing.mk_tensor, map_mul, hX, ← GrothendieckRing.mk_tensor,
    GrothendieckRing.mk_eq_of_iso e]
  simp only [hC, hD, map_add, hY, hZ, GrothendieckRing.mk_unit, map_one]

/-- A hook object occurs in the products of the two simple summands besides the unit object. -/
theorem IsHookObject.nontrivial_of_square (h : IsHookObject V W) [Simple V] {Y Z : D} [Simple Y]
    [Simple Z] (e : V ⊗ V ≅ 𝟙_ D ⊞ (Y ⊞ Z)) :
    Nontrivial (W ⟶ Y ⊗ V) ∧ Nontrivial (W ⟶ Z ⊗ V) := by
  obtain ⟨sW, hW, Y₁, Z₁, sY₁, sZ₁, hne, hY, hZ, hWY, hWZ⟩ := h
  have := simple_unit ℂ (C := D)
  have hzero {S T : D} [Simple S] [Simple T] (hST : IsEmpty (S ≅ T)) (f : S ⟶ T) : f = 0 := by
    by_contra hf
    have := isIso_of_hom_simple hf
    exact hST.false (asIso f)
  have key (T : D) [Simple T] (hT : Nontrivial (T ⟶ V ⊗ V)) (hWT : Nontrivial (W ⟶ T ⊗ V)) :
      Nonempty (T ≅ Y) ∨ Nonempty (T ≅ Z) := by
    by_contra! hc
    obtain ⟨f, hf⟩ := exists_ne (0 : T ⟶ V ⊗ V)
    have hu : IsEmpty (T ≅ 𝟙_ D) := ⟨fun i => by
      obtain ⟨g, hg⟩ := exists_ne (0 : W ⟶ T ⊗ V)
      refine hg ?_
      rw [← cancel_mono (whiskerRightIso i V ≪≫ λ_ V).hom, hzero hW (g ≫ _), zero_comp]⟩
    refine hf ?_
    rw [← cancel_mono e.hom, zero_comp]
    ext
    all_goals simp only [Category.assoc, zero_comp]
    exacts [hzero hu _, hzero hc.1 _, hzero hc.2 _]
  have move {T S : D} (i : T ≅ S) (h : Nontrivial (W ⟶ T ⊗ V)) : Nontrivial (W ⟶ S ⊗ V) :=
    ((Iso.refl _).homCongr (whiskerRightIso i V)).symm.nontrivial
  rcases key Y₁ hY hWY with ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩ <;> rcases key Z₁ hZ hWZ with ⟨⟨j⟩⟩ | ⟨⟨j⟩⟩
  exacts [(hne.false (i ≪≫ j.symm)).elim, ⟨move i hWY, move j hWZ⟩, ⟨move j hWZ, move i hWY⟩,
    (hne.false (i ≪≫ j.symm)).elim]

/-- **The fusion rings of the orthogonal and symplectic groups**, when there is a hook object. -/
theorem isEigenvalueDetermined_of_isHookObject [MonoidalPreadditive D] [MonoidalLinear ℂ D]
    [BraidedCategory D] {n : ℕ} {q : ℂ}
    (h : IsAssociatedFusionCategory false n q V ∨ ∃ S, IsVectorFusionCategory S n q V)
    (hV : ∃ W, IsHookObject V W) :
    IsEigenvalueDetermined.{w, v, u} (GrothendieckRing.simpleClasses D)
      (GrothendieckRing.mk V) := by
  intro 𝒞 𝒞' X X' hX hX' sX sX' Y Z Y' Z' a b c hs
  obtain ⟨W, hW⟩ := hV
  obtain ⟨Y₀, Z₀, sY₀, sZ₀, ⟨e⟩⟩ :=
    exists_square_of_categorification 𝒞 hX hs.1 hs.2.1 hs.2.2.2.2.2.some
  have := simple_of_categorification 𝒞 hX sX
  obtain ⟨hY, hZ⟩ := hW.nontrivial_of_square e
  exact isEigenvalueDetermined_of_fusion h ⟨Y₀, Z₀, W, ⟨e⟩, hW.1, hW.2.1, hY, hZ⟩ 𝒞 𝒞' X X' hX hX'
    sX sX' Y Z Y' Z' a b c hs

end TubaWenzl
