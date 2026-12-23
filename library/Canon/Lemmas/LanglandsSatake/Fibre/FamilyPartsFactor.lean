import Canon.Lemmas.LanglandsSatake.Fibre.PartsAdjunct

/-!
# One class from a family to a fibre

Let `Φ` be a family of classes out of the inverse image of a module `L` of the parameters into a
module of a fibre, with the degrees of its parts, one more each.  When the direct image of these
parts is in degrees at least zero with lowest cohomology the member `N`, `L` has no map to its
next cohomology and the families out of `N` are carried by a universal family `ψ`, one class of
degree one from `L` to the member followed by `ψ` is `Φ` in all degrees together.  The parts can
have different degrees, as those of a map whose relative dimension varies.

## Main results

* `LanglandsSatake.exists_factor_parts`
* `LanglandsSatake.exists_jointFactor_parts`
-/

universe w w' w₀' t t' v v₀ v' v₀' u u₀ u' u₀'

open CategoryTheory Limits DerivedCategory CategoryTheory.Abelian
open scoped Classical

noncomputable section

namespace LanglandsSatake

variable {A₀ : Type u₀} [Category.{v₀} A₀]
  {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A] [HasDerivedCategory.{t} A]
  {C₀ : Type u₀'} [Category.{v₀'} C₀] [Abelian C₀] [HasExt.{w₀'} C₀]
  {C : Type u'} [Category.{v'} C] [Abelian C] [HasExt.{w'} C] [HasDerivedCategory.{t'} C]
  (i : A₀ ⥤ A) (F : A ⥤ C) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : A₀ ⥤ C₀)
  (i' : C₀ ⥤ C) [i'.Additive] [PreservesFiniteLimits i'] [PreservesFiniteColimits i']
  (θ : i ⋙ F ≅ G ⋙ i') {R : DerivedCategory C ⥤ DerivedCategory A}
  (adj : F.mapDerivedCategory ⊣ R) {K₀ : C₀} {κ : Type} [Fintype κ] {Q : κ → C}
  {π : ∀ q, i'.obj K₀ ⟶ Q q} {ι : ∀ q, Q q ⟶ i'.obj K₀}
  {hιπ : ∀ q q', ι q ≫ π q' = if h : q = q' then eqToHom (congrArg Q h) else 0}
  (hbQ : (Bicone.mk (i'.obj K₀) π ι hιπ).IsBilimit) (j : κ → ℤ) {N : A₀}
  [(R.obj (⨁ fun q => ((singleFunctor C 0).obj (Q q))⟦j q⟧)).IsGE 0]
  (hN : Nonempty ((homologyFunctor A 0).obj
    (R.obj (⨁ fun q => ((singleFunctor C 0).obj (Q q))⟦j q⟧)) ≅ i.obj N))
  (hi' : ∀ n, Function.Surjective fun φ : Ext.{w₀'} (G.obj N) K₀ n => φ.mapExactFunctor i')
  {ψ : ∀ n, Ext.{w₀'} (G.obj N) K₀ n}
  (hψ : ∀ φ : ∀ n, Ext.{w₀'} (G.obj N) K₀ n,
    gradedMap i' φ ∈ partsClasses (Bicone.mk (i'.obj K₀) π ι hιπ) j (i'.obj (G.obj N)) →
      ∃ g : N ⟶ N, gradedPre (G.map g) ψ = φ)
  {L : A} (hL : ∀ g : L ⟶ (homologyFunctor A 1).obj
    (R.obj (⨁ fun q => ((singleFunctor C 0).obj (Q q))⟦j q⟧)), g = 0)

include adj hbQ hN hi' hψ hL in
/-- **Factorisation through the family of the fibre.** A family of one degree more out of the
inverse image of `L` is a class of degree one of `L` followed by `ψ`. -/
theorem exists_factor_parts {Φ : ∀ n, Ext.{w'} (F.obj L) (i'.obj K₀) n}
    (hΦ : Φ ∈ partsClasses (Bicone.mk (i'.obj K₀) π ι hιπ) (fun q => j q + 1) (F.obj L)) :
    ∃ g : Ext.{w} L (i.obj N) 1, gradedComp (gradedSingle (g.mapExactFunctor F))
      (gradedPre (θ.hom.app N) (gradedMap i' ψ)) = Φ := by
  classical
  obtain ⟨e⟩ := hN
  obtain ⟨u, hu⟩ := exists_single_homology_hom
    (R.obj (⨁ fun q => ((singleFunctor C 0).obj (Q q))⟦j q⟧))
  let a := (singleFunctor A 0).map e.inv ≫ u
  have ha : IsIso ((homologyFunctor A 0).map a) := by
    rw [Functor.map_comp]
    infer_instance
  obtain ⟨Ψ', hΨ', ha'⟩ := exists_partsClasses_adjunct F adj hbQ j a
  obtain ⟨g₁, hg₁⟩ := exists_gradedSingle_comp_eq F adj hbQ j a hΨ' ha' ha hL hΦ
  let Θ : ∀ n, Ext.{w'} (i'.obj (G.obj N)) (i'.obj K₀) n := gradedPre (θ.inv.app N) Ψ'
  have hΘ : Θ ∈ partsClasses (Bicone.mk (i'.obj K₀) π ι hιπ) j (i'.obj (G.obj N)) :=
    fun n q h => by
      refine (Ext.comp_assoc_of_third_deg_zero _ _ _ (zero_add n)).trans ?_
      exact (congrArg (fun t => (Ext.mk₀ (θ.inv.app N)).comp t (zero_add n)) (hΨ' n q h)).trans
        (Ext.comp_zero _ _ _ _ _)
  choose φ hφ using fun n => hi' n (Θ n)
  have hφi : gradedMap i' φ = Θ := funext hφ
  obtain ⟨g₀, hg₀⟩ := hψ φ (hφi ▸ hΘ)
  refine ⟨g₁.comp (Ext.mk₀ (i.map g₀)) (add_zero 1), ?_⟩
  have hn := θ.hom.naturality g₀
  dsimp only [Functor.comp_obj, Functor.comp_map] at hn
  have hmap : gradedMap i' (gradedPre (G.map g₀) ψ) =
      gradedPre (i'.map (G.map g₀)) (gradedMap i' ψ) := gradedMap_gradedPre i' _ _
  have hΨ : Ψ' = gradedPre (F.map (i.map g₀)) (gradedPre (θ.hom.app N) (gradedMap i' ψ)) := by
    rw [gradedPre_gradedPre, hn, ← gradedPre_gradedPre, ← hmap, hg₀, hφi]
    exact ((gradedPre_gradedPre _ _ Ψ').trans
      ((congrArg (gradedPre · Ψ') (θ.hom_inv_id_app N)).trans (gradedPre_id Ψ'))).symm
  have h₁ : gradedComp (gradedSingle (g₁.mapExactFunctor F))
      (gradedPre (F.map (i.map g₀)) (gradedPre (θ.hom.app N) (gradedMap i' ψ))) = Φ :=
    (congrArg (gradedComp _) hΨ.symm).trans hg₁
  rw [← h₁, ← gradedPost_gradedComp (gradedSingle (g₁.mapExactFunctor F))]
  refine congrArg (fun t => gradedComp t _) (funext fun n => ?_)
  by_cases h : 1 = n
  · subst h
    simp [gradedPost, gradedSingle_self, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  · simp [gradedPost, gradedSingle, h]

include adj hbQ hN hi' hψ hL in
/-- **One class for all degrees.** When `Ψ` followed by the class `e` of the fibre has the degrees
of its parts, one more each, one class `g` from `L` to the member followed by `ψ` is `Ψ` followed
by `e` in every degree. -/
theorem exists_jointFactor_parts {K : C} (Ψ : ∀ n, Ext.{w'} (F.obj L) K n)
    (e : Ext.{w'} K (i'.obj K₀) 1)
    (he : gradedComp Ψ (gradedSingle e) ∈
      partsClasses (Bicone.mk (i'.obj K₀) π ι hιπ) (fun q => j q + 1) (F.obj L)) :
    ∃ g : Ext.{w} L (i.obj N) 1, ∀ n, (Ψ n).comp e (add_comm n 1) =
      ((g.mapExactFunctor F).comp (Ext.mk₀ (θ.hom.app N)) (add_zero 1)).comp
        ((ψ n).mapExactFunctor i') rfl := by
  obtain ⟨g, hg⟩ := exists_factor_parts i F G i' θ adj hbQ j hN hi' hψ hL he
  refine ⟨g, fun n => ?_⟩
  have key : ∀ (l : ℕ) (h : n + 1 = l),
      gradedComp Ψ (gradedSingle e) l = (Ψ n).comp e h := by
    rintro _ rfl
    exact gradedComp_gradedSingle Ψ e n
  rw [← key _ (add_comm n 1), ← hg, gradedSingle_gradedComp,
    Ext.comp_assoc_of_second_deg_zero]
  rfl

end LanglandsSatake

end
