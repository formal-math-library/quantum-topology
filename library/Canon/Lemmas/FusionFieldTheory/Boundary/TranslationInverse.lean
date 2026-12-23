/-
One-sided inverses of endomorphisms of the regular boundary of graded vector spaces.
-/
import Canon.Lemmas.FusionFieldTheory.Boundary.RegularClasses
import Canon.Lemmas.FusionFieldTheory.Boundary.RegularLabels
import Canon.Lemmas.FusionFieldTheory.LaxCoslice.Triangles
import Canon.Lemmas.TensorCat.Dual.TwoSidedAction
import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.TensorCat.TwistedGroupCategory

/-!
# One-sided inverses at the regular boundary

In `Vec_G^ω` a product of two objects that is the unit consists of two inverse lines, so the
reversed product is the unit too, also in the opposite category. In a reading the endomorphisms
of the regular boundary of a finite tensor category with this property are the objects up to
isomorphism, so one-sided inverses among them are two-sided, also among lax triangles at this
boundary whose 1-morphism is isomorphic to the identity.

## Main results

* `FusionFieldTheory.Boundary.nonempty_tensor_iso_unit_swap`: objects of `Vec_G^ω`.
* `FusionFieldTheory.Boundary.regularBoundary_comp_eq_id_symm`: endomorphisms of the boundary.
* `FusionFieldTheory.Boundary.triangle_comp_eq_id_symm`: endomorphisms under the unit.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TensorCat TensorCat.FinBimodCat TensorCat.VecG

open scoped Bicategory

namespace FusionFieldTheory.Boundary

open TensorCat.FinTensorCat (vect)

universe w₁ v₁ u₁

variable {k : Type} [Field k] {G : Type} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

section Objects

open MonoidalCategory

omit [Finite G] in
/-- A tensor factorisation of the unit consists of two lines. -/
theorem exists_iso_single_of_tensor_iso_unit {X Y : VecG k ω} (e : X ⊗ Y ≅ 𝟙_ (VecG k ω)) :
    ∃ a b : G, Nonempty (X ≅ single k ω a) ∧ Nonempty (Y ≅ single k ω b) ∧ a * b = 1 := by
  classical
  have hi : ∀ (i : X.ι) (j : Y.ι), 𝟙 (single k ω (X.deg i) ⊗ single k ω (Y.deg j)) ≠ 0 :=
    fun i j h => by
      obtain ⟨l⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) (X.deg i) (Y.deg j)
      refine id_single_ne_zero (k := k) (ω := ω) (X.deg i * Y.deg j) ?_
      rw [← l.inv_hom_id, ← Category.id_comp l.hom, h, zero_comp, comp_zero]
  have hone : ∀ (i : X.ι) (j : Y.ι),
      IsIso ((incl X i ⊗ₘ incl Y j) ≫ e.hom) ∧ (proj X i ⊗ₘ proj Y j) ≫ (incl X i ⊗ₘ incl Y j) =
        𝟙 (X ⊗ Y) := fun i j => by
    have hs : (incl X i ⊗ₘ incl Y j) ≫ (proj X i ⊗ₘ proj Y j) = 𝟙 _ := by
      rw [tensorHom_comp_tensorHom, incl_proj, incl_proj, id_tensorHom_id]
    let f := (incl X i ⊗ₘ incl Y j) ≫ e.hom
    have : IsSplitMono f := IsSplitMono.mk' ⟨e.inv ≫ (proj X i ⊗ₘ proj Y j), by simp [f, hs]⟩
    have hf : f ≠ 0 := fun h => hi i j (by
      rw [← hs, ← Category.comp_id (incl X i ⊗ₘ incl Y j), ← e.hom_inv_id, ← Category.assoc _ e.hom,
        show (incl X i ⊗ₘ incl Y j) ≫ e.hom = 0 from h]
      simp)
    have : Simple (𝟙_ (VecG k ω)) := inferInstanceAs (Simple (single k ω (1 : G)))
    have hiso : IsIso f := isIso_of_mono_of_nonzero hf
    refine ⟨hiso, ?_⟩
    have : IsIso (incl X i ⊗ₘ incl Y j) :=
      IsIso.of_isIso_comp_right (incl X i ⊗ₘ incl Y j) e.hom
    rw [← cancel_epi (incl X i ⊗ₘ incl Y j), ← Category.assoc, hs, Category.id_comp,
      Category.comp_id]
  have hne : Nonempty X.ι ∧ Nonempty Y.ι := by
    have h1 : 𝟙 (𝟙_ (VecG k ω)) ≠ 0 := id_single_ne_zero (k := k) (ω := ω) 1
    constructor <;> by_contra hn <;> have := not_nonempty_iff.1 hn <;> refine h1 ?_
    · have h0 : 𝟙 X = 0 := by rw [← proj_incl_total X]; simp
      rw [← e.inv_hom_id, ← Category.id_comp e.hom, ← id_tensorHom_id, h0]
      simp
    · have h0 : 𝟙 Y = 0 := by rw [← proj_incl_total Y]; simp
      rw [← e.inv_hom_id, ← Category.id_comp e.hom, ← id_tensorHom_id, h0]
      simp
  obtain ⟨⟨i⟩, ⟨j⟩⟩ := hne
  have hsub : ∀ i', i' = i := fun i' => by_contra fun h => hi i' j (by
    have h1 : (incl X i' ⊗ₘ incl Y j) ≫ (proj X i ⊗ₘ proj Y j) = 0 := by
      rw [tensorHom_comp_tensorHom, incl_proj_of_ne X h]
      simp
    rw [← id_tensorHom_id, ← incl_proj X i', ← incl_proj Y j, ← tensorHom_comp_tensorHom,
      ← Category.comp_id (incl X i' ⊗ₘ incl Y j), ← (hone i j).2, reassoc_of% h1]
    simp)
  have hsub' : ∀ j', j' = j := fun j' => by_contra fun h => hi i j' (by
    have h1 : (incl X i ⊗ₘ incl Y j') ≫ (proj X i ⊗ₘ proj Y j) = 0 := by
      rw [tensorHom_comp_tensorHom, incl_proj_of_ne Y h]
      simp
    rw [← id_tensorHom_id, ← incl_proj X i, ← incl_proj Y j', ← tensorHom_comp_tensorHom,
      ← Category.comp_id (incl X i ⊗ₘ incl Y j'), ← (hone i j).2, reassoc_of% h1]
    simp)
  have hX : proj X i ≫ incl X i = 𝟙 X := by
    rw [← proj_incl_total X]
    exact (Finset.sum_eq_single (f := fun i => proj X i ≫ incl X i) i
      (fun i' _ h => absurd (hsub i') h)
      fun h => absurd (Finset.mem_univ _) h).symm
  have hY : proj Y j ≫ incl Y j = 𝟙 Y := by
    rw [← proj_incl_total Y]
    exact (Finset.sum_eq_single (f := fun j => proj Y j ≫ incl Y j) j
      (fun j' _ h => absurd (hsub' j') h)
      fun h => absurd (Finset.mem_univ _) h).symm
  refine ⟨X.deg i, Y.deg j, ⟨⟨proj X i, incl X i, hX, incl_proj X i⟩⟩,
    ⟨⟨proj Y j, incl Y j, hY, incl_proj Y j⟩⟩, by_contra fun h => ?_⟩
  obtain ⟨l⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) (X.deg i) (Y.deg j)
  have := (hone i j).1
  refine hi i j ?_
  have h0 : l.inv ≫ (incl X i ⊗ₘ incl Y j) ≫ e.hom = 0 := single_hom_eq_zero h _
  rw [← cancel_mono ((incl X i ⊗ₘ incl Y j) ≫ e.hom), Category.id_comp, zero_comp]
  exact (cancel_epi l.inv).1 (h0.trans comp_zero.symm)

omit [Finite G] in
/-- The reversed product of two objects with product the unit is the unit. -/
theorem nonempty_tensor_iso_unit_swap {X Y : VecG k ω} (e : X ⊗ Y ≅ 𝟙_ (VecG k ω)) :
    Nonempty (Y ⊗ X ≅ 𝟙_ (VecG k ω)) := by
  obtain ⟨a, b, ⟨eX⟩, ⟨eY⟩, hab⟩ := exists_iso_single_of_tensor_iso_unit e
  obtain ⟨l⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) b a
  exact ⟨(eY ⊗ᵢ eX) ≪≫ l ≪≫ eqToIso (by rw [mul_eq_one_comm.1 hab]; rfl)⟩

/-- The same in the opposite category. -/
theorem nonempty_tensor_iso_unit_swap_mop {X Y : (VecG.finTensorCat k ω).mop.carrier}
    (e : X ⊗ Y ≅ 𝟙_ (VecG.finTensorCat k ω).mop.carrier) :
    Nonempty (Y ⊗ X ≅ 𝟙_ (VecG.finTensorCat k ω).mop.carrier) := by
  let F := (MonoidalOpposite.unmopEquiv (VecG k ω)).functor
  obtain ⟨f⟩ := nonempty_tensor_iso_unit_swap (show MonoidalOpposite.unmop Y ⊗
    MonoidalOpposite.unmop X ≅ 𝟙_ (VecG k ω) from F.mapIso e)
  exact ⟨f.mop⟩

end Objects

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] (R : Dualizable.TCReading k B)
  {C : FinTensorCat.{0, 0, 1} k}
  (hC : ∀ {X Y : C.carrier}, (MonoidalCategoryStruct.tensorObj X Y ≅
      MonoidalCategoryStruct.tensorUnit C.carrier) →
    Nonempty (MonoidalCategoryStruct.tensorObj Y X ≅ MonoidalCategoryStruct.tensorUnit C.carrier))

include hC in
/-- **One-sided inverses are two-sided** among the endomorphisms of the regular boundary. -/
theorem regularBoundary_comp_eq_id_symm
    {φ ψ : R.one (vectRegular C) ⟶
      R.one (vectRegular C)} (h : φ ≫ ψ = 𝟙 _) : ψ ≫ φ = 𝟙 _ := by
  obtain ⟨Φ, hΦ, hsurj, hone, hmul, -⟩ := exists_translationClasses R C
  obtain ⟨a, rfl⟩ := hsurj φ
  obtain ⟨b, rfl⟩ := hsurj ψ
  rw [hmul, ← hone] at h ⊢
  obtain ⟨e⟩ := (hΦ _ _).1 h
  exact (hΦ _ _).2 (hC e)

include hC in
/-- **One-sided inverses of triangles are two-sided** at the regular boundary, when the
1-morphism of one is isomorphic to the identity. -/
theorem triangle_comp_eq_id_symm {v : R.pt (vect k) ⟶ R.pt C}
    (iv : v ≅ R.one (vectRegular C))
    {s r : (⟨R.pt C, v⟩ : BicatCoslice (R.pt (vect k))) ⟶
      ⟨R.pt C, v⟩}
    (hs : ∃ (f : R.pt C ⟶ R.pt C) (a : v ≫ f ⟶ v),
      Nonempty (f ≅ 𝟙 _) ∧ s = BicatCoslice.homMk (X := ⟨_, v⟩) (Y := ⟨_, v⟩) f a)
    (h : s ≫ r = 𝟙 _) : r ≫ s = 𝟙 _ := by
  obtain ⟨f, a₀, ⟨ι⟩, rfl⟩ := hs
  obtain ⟨a, ha⟩ : ∃ a : v ≫ 𝟙 _ ⟶ v, BicatCoslice.homMk (X := ⟨_, v⟩) (Y := ⟨_, v⟩) f a₀ =
      BicatCoslice.homMk (X := ⟨_, v⟩) (Y := ⟨_, v⟩) (𝟙 _) a :=
    ⟨v ◁ ι.inv ≫ a₀, BicatCoslice.homMk_eq ι (by simp)⟩
  rw [ha] at h ⊢
  obtain ⟨g, b, rfl⟩ := BicatCoslice.exists_homMk r
  rw [BicatCoslice.homMk_comp, BicatCoslice.id_eq_homMk] at h
  obtain ⟨θ, hθ⟩ := BicatCoslice.homMk_eq_iff.1 h
  dsimp only at hθ
  let η : g ≅ 𝟙 _ := (Bicategory.leftUnitor g).symm ≪≫ θ
  let a' : v ⟶ v := (Bicategory.rightUnitor v).inv ≫ a
  let b' : v ⟶ v := (Bicategory.rightUnitor v).inv ≫ v ◁ η.inv ≫ b
  have hb : BicatCoslice.homMk (X := ⟨_, v⟩) (Y := ⟨_, v⟩) g b =
      BicatCoslice.homMk (X := ⟨_, v⟩) (Y := ⟨_, v⟩) (𝟙 _) ((Bicategory.rightUnitor v).hom ≫ b') :=
    BicatCoslice.homMk_eq η (by simp [b'])
  have hab : a' ≫ b' = 𝟙 v := by
    rw [← cancel_epi (Bicategory.rightUnitor v).hom, Category.comp_id, ← cancel_epi (v ◁ θ.hom)]
    refine Eq.trans ?_ hθ.symm
    calc v ◁ θ.hom ≫ (Bicategory.rightUnitor v).hom ≫ a' ≫ b'
        = 𝟙 _ ⊗≫ v ◁ θ.hom ⊗≫ (a ▷ 𝟙 _ ≫ v ◁ (θ.inv ≫ (Bicategory.leftUnitor g).hom)) ⊗≫
            b := by
          simp only [a', b', η, Iso.trans_inv, Iso.symm_inv]
          bicategory
      _ = 𝟙 _ ⊗≫ v ◁ (θ.hom ≫ θ.inv) ⊗≫ a ▷ g ⊗≫ b := by
          rw [← Bicategory.whisker_exchange]
          bicategory
      _ = _ := by
          rw [θ.hom_inv_id]
          bicategory
  have hba : b' ≫ a' = 𝟙 v := by
    have h' := regularBoundary_comp_eq_id_symm R hC (φ := iv.inv ≫ a' ≫ iv.hom)
      (ψ := iv.inv ≫ b' ≫ iv.hom) (by simp [reassoc_of% hab])
    rw [← cancel_epi iv.inv, ← cancel_mono iv.hom]
    simpa using h'
  rw [hb, show a = (Bicategory.rightUnitor v).hom ≫ a' by simp [a'], BicatCoslice.homMk_comp,
    BicatCoslice.id_eq_homMk]
  exact BicatCoslice.homMk_eq (Bicategory.leftUnitor _) (by simp [hba])

end FusionFieldTheory.Boundary
