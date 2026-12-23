/-
Locally presentable categories presented by a functor of two variables.
-/
import Canon.Lemmas.FurtherNotions.KellyProduct.Localisation

/-!
# A locally presentable category that classifies functors represented in each variable

For a functor `ι : Y ⥤ Y' ⥤ D` of small categories, the presheaves on `D` whose restrictions to
`Y` and to `Y'` are represented along given functors `V : Y ⥤ M` and `V' : Y' ⥤ N` are the objects
of a locally presentable category (`FurtherNotions.KellyProduct.exists_presentation`).
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite PrTensor BraidedDualizability.TensDual

namespace FurtherNotions.KellyProduct

/-- An object is orthogonal to the image of a morphism under a left adjoint exactly when its image
under the right adjoint is orthogonal to the morphism. -/
theorem bijective_comp_iff {C C' : Type*} [Category C] [Category C'] {G : C ⥤ C'} {R : C' ⥤ C}
    (adj : G ⊣ R) {A B : C} (f : A ⟶ B) (F : C') :
    (Function.Bijective fun g : G.obj B ⟶ F => G.map f ≫ g) ↔
      Function.Bijective fun g : B ⟶ R.obj F => f ≫ g := by
  have h : (fun g : B ⟶ R.obj F => f ≫ g) ∘ adj.homEquiv B F =
      adj.homEquiv A F ∘ fun g => G.map f ≫ g :=
    funext fun g => (adj.homEquiv_naturality_left f g).symm
  rw [← Equiv.comp_bijective _ (adj.homEquiv A F), ← h, Equiv.bijective_comp]

variable {k : Type u} [Field k] {Y Y' D : Type u} [SmallCategory Y] [SmallCategory Y']
  [SmallCategory D]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [IsLocallyPresentable.{u} M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [IsLocallyPresentable.{u} N]

/-- The presheaves on `D` whose restrictions along `ι` are represented in each variable are the
objects of a locally presentable category under `D`. -/
theorem exists_presentation (V : Y ⥤ M) [(nerve k V).Full] [(nerve k V).Faithful] (V' : Y' ⥤ N)
    [(nerve k V').Full] [(nerve k V').Faithful] (ι : Y ⥤ Y' ⥤ D) :
    ∃ (P : Type (u + 1)) (_ : Category.{u} P) (_ : Preadditive P) (_ : Linear k P) (t : D ⥤ P),
      IsLocallyPresentable.{u} P ∧ (nerve k t).Full ∧ (nerve k t).Faithful ∧
        ∀ F, (nerve k t).essImage F ↔
          (∀ y', (nerve k V).essImage ((ι.flip.obj y').op ⋙ F)) ∧
            ∀ y, (nerve k V').essImage ((ι.obj y).op ⋙ F) := by
  obtain ⟨I, A, B, f, hf⟩ := exists_essImage_nerve_iff (k := k) V
  obtain ⟨I', A', B', f', hf'⟩ := exists_essImage_nerve_iff (k := k) V'
  let G (y' : Y') := (ι.flip.obj y').op.lan (H := ModuleCat.{u} k)
  let G' (y : Y) := (ι.obj y).op.lan (H := ModuleCat.{u} k)
  obtain ⟨P, _, _, _, t, h₁, h₂, h₃, h⟩ := exists_localisation k (D := D)
    (I := Y' × I ⊕ Y × I')
    (A := Sum.elim (fun i => (G i.1).obj (A i.2)) fun i => (G' i.1).obj (A' i.2))
    (B := Sum.elim (fun i => (G i.1).obj (B i.2)) fun i => (G' i.1).obj (B' i.2))
    (Sum.rec (fun i => (G i.1).map (f i.2)) fun i => (G' i.1).map (f' i.2))
  refine ⟨P, _, _, _, t, h₁, h₂, h₃, fun F => (h F).trans (Sum.forall.trans (and_congr
    (Prod.forall.trans (forall_congr' fun y' => ?_))
    (Prod.forall.trans (forall_congr' fun y => ?_))))⟩
  · exact (forall_congr' fun i =>
      bijective_comp_iff ((ι.flip.obj y').op.lanAdjunction _) (f i) F).trans (hf _).symm
  · exact (forall_congr' fun i =>
      bijective_comp_iff ((ι.obj y).op.lanAdjunction _) (f' i) F).trans (hf' _).symm

end FurtherNotions.KellyProduct
