/-
Inverse images of line bundles along isomorphic maps of stacks.
-/
import Canon.Lemmas.FurtherProofs.BundleProducts.Basic
import Canon.Lemmas.StatementNotions.InducedBundle.Inverse

/-!
# Inverse images of line bundles along isomorphic maps of stacks

A transformation of maps of stacks over a base is a map from a cylinder. So it is enough to compare
the restrictions of a line bundle to the ends of a cylinder.

## Main results

* `AlgebraicGeometry.StackModule.nonempty_pullbackAlong_iso`
-/

noncomputable section

universe u v v' w w'

open CategoryTheory StatementNotions
open AlgebraicGeometry.Scheme.Modules hiding pullback

namespace AlgebraicGeometry.StackModule

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {p : Y ⥤ Over B} {Z : Type w'}
  [Category.{v'} Z] {q : Z ⥤ Over B}

/-- Open sets contain their inverse images along the map of an identity. -/
theorem le_preimage_map_id (z : Z) (U : (q.obj z).left.Opens) : U ≤ (q.map (𝟙 z)).left ⁻¹ᵁ U := by
  rw [q.map_id]
  exact le_rfl

/-- Modules on a stack are isomorphic if maps over the identities between them commute with the
comparison maps, on sections. -/
theorem nonempty_iso_of_sections {M M' : StackModule q}
    (φ : ∀ z, (Scheme.Modules.pullback (q.map (𝟙 z)).left).obj (M'.obj z) ⟶ M.obj z)
    (hφ : ∀ z, IsIso (φ z)) (h : ∀ {a b : Z} (f : a ⟶ b) (U : (q.obj b).left.Opens)
      (x : Γ(M'.obj b, U)), (M.map f).app _ (pullbackSectionHom (q.map f).left _ le_rfl
        ((φ b).app U (pullbackSectionHom _ _ (le_preimage_map_id b U) x))) =
      (φ a).app _ (pullbackSectionHom _ _ (le_preimage_map_id a _)
        ((M'.map f).app _ (pullbackSectionHom (q.map f).left _ le_rfl x)))) :
    Nonempty (M' ≅ M) := by
  choose e he using fun z ↦
    exists_iso_of_pullback_id (g := (q.map (𝟙 z)).left) (by simp) (φ z) (hφ z)
  have hsec {W W' : Scheme.{u}} (g : W ⟶ W') (N : W'.Modules) (U : W'.Opens) (y : Γ(N, U)) :
      pullbackSec g N U y = pullbackSectionHom g N (le_refl (g ⁻¹ᵁ U)) y := (res_self _).symm
  refine ⟨isoMk e fun {a b} f ↦ pullback_sec_hom_ext fun U x ↦ ?_⟩
  refine (pullback_map_comp_pullbackSec _ _ _ _).trans ?_
  rw [hsec, he b U (le_preimage_map_id b U), h, ← he a, Hom.comp_app, ConcreteCategory.comp_apply,
    hsec]

/-- Line bundles on a cylinder have isomorphic restrictions to its ends. -/
theorem nonempty_pullback_sectR_iso {P : StackModule (CategoryTheory.Prod.snd (Fin 2) Z ⋙ q)}
    (hP : P.IsLineBundle) :
    Nonempty (P.pullbackAlong (CategoryTheory.Prod.sectR 1 Z) (π' := q) rfl ≅
      P.pullbackAlong (CategoryTheory.Prod.sectR 0 Z) (π' := q) rfl) := by
  let t (z : Z) : ((0, z) : Fin 2 × Z) ⟶ (1, z) :=
    CategoryTheory.Prod.mkHom (homOfLE (Fin.zero_le _)) (𝟙 z)
  refine nonempty_iso_of_sections (fun z ↦ P.map (t z)) (fun z ↦ P.isIso_map (t z))
    fun {a b} f U x ↦ ?_
  let f₀ : ((0, a) : Fin 2 × Z) ⟶ (0, b) := CategoryTheory.Prod.mkHom (𝟙 _) f
  let f₁ : ((1, a) : Fin 2 × Z) ⟶ (1, b) := CategoryTheory.Prod.mkHom (𝟙 _) f
  have hn : f₀ ≫ t b = t a ≫ f₁ :=
    Prod.ext rfl ((Category.comp_id f).trans (Category.id_comp f).symm)
  have hW : (q.map f).left ⁻¹ᵁ U ≤
      ((CategoryTheory.Prod.snd (Fin 2) Z ⋙ q).map (f₀ ≫ t b)).left ⁻¹ᵁ U := by
    rw [Functor.map_comp]
    exact (q.map f).left.preimage_mono (le_preimage_map_id b U)
  exact (map_comp_app hP f₀ (t b) rfl (le_preimage_map_id b U) le_rfl hW x).symm.trans
    (map_comp_app hP (t a) f₁ hn le_rfl (le_preimage_map_id a _) hW x)

/-- Inverse images along two maps of stacks over the base. -/
theorem pullbackAlong_pullbackAlong {L : StackModule p} {F : Z ⥤ Y} (h : F ⋙ p = q) {V : Type*}
    [Category* V] {r : V ⥤ Over B} {G : V ⥤ Z} (h' : G ⋙ q = r) (h'' : (G ⋙ F) ⋙ p = r) :
    (L.pullbackAlong F h).pullbackAlong G h' = L.pullbackAlong (G ⋙ F) h'' := by
  subst h h'
  rfl

/-- Inverse images of a line bundle along maps of stacks over the base which are related by maps
over the identities are isomorphic. -/
theorem nonempty_pullbackAlong_iso {L : StackModule p} (hL : L.IsLineBundle) {F F' : Z ⥤ Y}
    (h : F ⋙ p = q) (h' : F' ⋙ p = q) (τ : F ⟶ F')
    (hτ : ∀ z, baseAlong h (τ.app z) = baseAlong h' (𝟙 (F'.obj z))) :
    Nonempty (L.pullbackAlong F' h' ≅ L.pullbackAlong F h) := by
  let T : Fin 2 × Z ⥤ Y := Functor.uncurry.obj (ComposableArrows.mk₁ τ)
  have hT : T ⋙ p = CategoryTheory.Prod.snd _ _ ⋙ q := by
    refine CategoryTheory.Functor.ext ?_ ?_
    · rintro ⟨i, z⟩
      fin_cases i
      exacts [Functor.congr_obj h z, Functor.congr_obj h' z]
    · have hF {F : Z ⥤ Y} (h : F ⋙ p = q) {z z' : Z} (f : z ⟶ z') : p.map (F.map f) =
          eqToHom (Functor.congr_obj h z) ≫ q.map f ≫ eqToHom (Functor.congr_obj h z').symm := by
        subst h
        simp
      rintro ⟨i, z⟩ ⟨j, z'⟩ ⟨g, f⟩
      fin_cases i <;> fin_cases j
      · exact (congrArg p.map (Category.id_comp (F.map f))).trans (hF h f)
      · have h₁ := hτ z
        simp only [baseAlong, p.map_id] at h₁
        have h₂ : p.map (τ.app z) = eqToHom ((Functor.congr_obj h z).trans
            (Functor.congr_obj h' z).symm) := by
          rw [← cancel_epi (eqToHom (Functor.congr_obj h z).symm), eqToHom_trans]
          exact h₁
        refine (p.map_comp (τ.app z) (F'.map f)).trans ?_
        rw [h₂, hF h' f, eqToHom_trans_assoc]
        rfl
      · exact absurd (leOfHom g) (not_le_of_gt Fin.zero_lt_one)
      · exact (congrArg p.map (Category.id_comp (F'.map f))).trans (hF h' f)
  have e (i : Fin 2) {F'' : Z ⥤ Y} (h'' : F'' ⋙ p = q)
      (hF : CategoryTheory.Prod.sectR i Z ⋙ T = F'') :
      (L.pullbackAlong T hT).pullbackAlong (π' := q) (CategoryTheory.Prod.sectR i Z) rfl =
        L.pullbackAlong F'' h'' := by
    subst hF
    exact pullbackAlong_pullbackAlong hT rfl h''
  have key := nonempty_pullback_sectR_iso (hL.pullbackAlong T hT)
  have hF (F : Z ⥤ Y) {z z' : Z} (f : z ⟶ z') : 𝟙 _ ≫ F.map f = 𝟙 _ ≫ F.map f ≫ 𝟙 _ := by simp
  rwa [e 1 h' (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ ↦ hF F'),
    e 0 h (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ ↦ hF F)] at key

/-- The inverse image of a line bundle along a map of stacks over the base that goes through a
point with a trivial fibre. -/
theorem nonempty_pullbackAlong_iso_const {L : StackModule p} (hL : L.IsLineBundle) {M : B.Modules}
    [M.IsQuasicoherent] (hM : IsLocallyFreeOfRank 1 M) {F : Z ⥤ Y} (h : F ⋙ p = q) {y : Y}
    (t : ∀ z, F.obj z ⟶ y)
    (ht : ∀ {a b} (g : a ⟶ b), F.map g ≫ t b = t a) (u : L.obj y ≅ (const p M).obj y) :
    Nonempty (L.pullbackAlong F h ≅ const q M) := by
  have hM' := isLineBundle_const p hM
  refine ((hL.pullbackAlong F h).class_eq_iff (isLineBundle_const q hM)).1 (Eq.trans ?_
    ((hM'.class_pullbackAlong F h).trans (constClass_pullbackAlong hM F h)))
  subst h
  exact ((hL.pullbackAlong F rfl).class_eq_iff (hM'.pullbackAlong F rfl)).2
    ⟨pullbackIsoOfPoint L _ F y t ht u⟩

end AlgebraicGeometry.StackModule
