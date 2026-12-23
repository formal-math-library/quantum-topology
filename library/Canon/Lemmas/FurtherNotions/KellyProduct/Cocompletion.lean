/-
Locally presentable categories under a small category and a locally presentable category.
-/
import Canon.Lemmas.FurtherNotions.KellyProduct.Presentation
import Canon.Lemmas.FurtherNotions.KellyProduct.Extension

/-!
# A locally presentable category that classifies functors represented along one functor

For a functor `ι : Y ⥤ D` of small categories, the presheaves on `D` whose restriction to `Y` is
represented along a given functor `V : Y ⥤ M` are the objects of a locally presentable category
(`FurtherNotions.KellyProduct.exists_cocompletion`).
-/

universe u

open CategoryTheory Opposite PrTensor

namespace FurtherNotions.KellyProduct

variable {k : Type u} [Field k] {Y D : Type u} [SmallCategory Y] [SmallCategory D]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [IsLocallyPresentable.{u} M]

/-- The presheaves on `D` whose restriction along `ι` is represented are the objects of a locally
presentable category under `D`. -/
theorem exists_cocompletion (V : Y ⥤ M) [(nerve k V).Full] [(nerve k V).Faithful] (ι : Y ⥤ D) :
    ∃ (P : Type (u + 1)) (_ : Category.{u} P) (_ : Preadditive P) (_ : Linear k P) (t : D ⥤ P),
      IsLocallyPresentable.{u} P ∧ (nerve k t).Full ∧ (nerve k t).Faithful ∧
        ∀ F, (nerve k t).essImage F ↔ (nerve k V).essImage (ι.op ⋙ F) := by
  obtain ⟨I, A, B, f, hf⟩ := exists_essImage_nerve_iff (k := k) V
  obtain ⟨P, _, _, _, t, h₁, h₂, h₃, h⟩ := exists_localisation k fun i =>
    (ι.op.lan (H := ModuleCat.{u} k)).map (f i)
  exact ⟨P, _, _, _, t, h₁, h₂, h₃, fun F => (h F).trans ((forall_congr' fun i =>
    bijective_comp_iff (ι.op.lanAdjunction _) (f i) F).trans (hf _).symm)⟩

/-- An endofunctor of `D` that restricts to a cocontinuous endofunctor of `M` preserves the
presheaves that are represented. -/
theorem essImage_nerve_endofunctor {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
    {V : Y ⥤ M} {ι : Y ⥤ D} {t : D ⥤ P}
    (ht : ∀ F, (nerve k t).essImage F ↔ (nerve k V).essImage (ι.op ⋙ F)) {S : Y ⥤ Y} {S' : D ⥤ D}
    {F : M ⥤ M} (hF : IsCocontinuousLinear k F) (i : V ⋙ F ≅ S ⋙ V) (j : ι ⋙ S' ≅ S ⋙ ι) (l : P) :
    (nerve k t).essImage ((nerve k (S' ⋙ t)).obj l) := by
  obtain ⟨a, ⟨e⟩⟩ := (ht ((nerve k t).obj l)).1 ⟨l, ⟨Iso.refl _⟩⟩
  refine (ht _).2 ((essImage_nerve_comp V hF a).ofIso ?_)
  exact Functor.isoWhiskerRight (NatIso.op i).symm ((linearYoneda k M).obj a) ≪≫
    Functor.isoWhiskerLeft S.op e ≪≫
      Functor.isoWhiskerRight (NatIso.op j) (t.op ⋙ (linearYoneda k P).obj l)

end FurtherNotions.KellyProduct
