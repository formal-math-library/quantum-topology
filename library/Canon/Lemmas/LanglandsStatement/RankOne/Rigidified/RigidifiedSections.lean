import Canon.Lemmas.ClassicalLanglands.Connection.DerivativeAlong
import Canon.Lemmas.ClassicalLanglands.Connection.GlobalGenerator
import Canon.Lemmas.ClassicalLanglands.Connection.FrameConnection
import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiConnections.ChainRule
import Canon.Lemmas.LanglandsStatement.RankOne.Rigidified.LineMaps
import Canon.Lemmas.LanglandsStatement.RankOne.Rigidified.TorsorOfLine

/-!
# Sections of torsors of the multiplicative group as rigidifications

A torsor of the multiplicative group has a point over `b` exactly when the pullback of its line
along `b` is trivial. If all functions on the base come from a scheme `T` of which `s` is a
section, two maps of torsors that agree at one point over `s` are equal.

## Main results

* `AlgebraicGeometry.SchemeTorsor.exists_point_iff_nonempty_iso_unit`: rigidifications.
* `AlgebraicGeometry.SchemeTorsor.mapOver_eq_of_section`: rigidity.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)

namespace AlgebraicGeometry.SchemeTorsor

open Scheme.Modules (IsGenerator pullbackPushforwardAdjunction)

variable {k : Type u} [Field k] {Y Z : Over (Spec (CommRingCat.of k))}

/-- A torsor has a point over the base exactly when its line is trivial. -/
theorem exists_point_id_iff_nonempty_iso_unit (Q : SchemeTorsor (multiplicativeGroup k) Z) :
    (∃ σ : Z ⟶ Q.tot, σ ≫ Q.proj = 𝟙 Z) ↔
      Nonempty (Q.characterLine ≅ SheafOfModules.unit Z.left.ringCatSheaf) := by
  refine ⟨fun ⟨σ, hσ⟩ => ?_, fun ⟨e⟩ => ?_⟩
  · have h : (openι (⊤ : Z.left.Opens) ≫ σ) ≫ Q.proj = openι ⊤ := by
      rw [Category.assoc, hσ, Category.comp_id]
    obtain ⟨t, ht, -⟩ := existsUnique_lineValue_section _ h (le_refl (⊤ : Z.left.Opens)) 1
    exact ⟨(isGenerator_of_lineValue_eq_one _ h ht).exists_iso_unit.choose⟩
  · obtain ⟨p, ⟨hp, -⟩, -⟩ := existsUnique_point_top
      (Q.isUnit_lineFun (Scheme.Modules.isGenerator_of_iso_unit e)) (𝟙 Z) 1
    exact ⟨p, hp⟩

/-- **A torsor has a point over `b` exactly when the pullback of its line is trivial.** -/
theorem exists_point_iff_nonempty_iso_unit (P : SchemeTorsor (multiplicativeGroup k) Y)
    (b : Z ⟶ Y) :
    (∃ σ : Z ⟶ P.tot, σ ≫ P.proj = b) ↔
      Nonempty ((Scheme.Modules.pullback b.left).obj P.characterLine ≅
        SheafOfModules.unit Z.left.ringCatSheaf) := by
  have := isIso_adjoint_bundleComparison (MapOver.ofPullback P b)
  let ψ := asIso (((pullbackPushforwardAdjunction b.left).homEquiv P.characterLine
    (P.pullback b).characterLine).symm
      (bundleComparison (MapOver.ofPullback P b) (FDComod.character k (1 : ℤ))))
  refine ⟨fun ⟨σ, hσ⟩ => ?_, fun ⟨e⟩ => ?_⟩
  · obtain ⟨e⟩ := (exists_point_id_iff_nonempty_iso_unit (P.pullback b)).1
      ⟨(P.isPullback_pullbackFst b).lift σ (𝟙 Z) (by rw [hσ, Category.id_comp]),
        IsPullback.lift_snd _ _ _ _⟩
    exact ⟨ψ ≪≫ e⟩
  · obtain ⟨p, hp⟩ := (exists_point_id_iff_nonempty_iso_unit (P.pullback b)).2 ⟨ψ.symm ≪≫ e⟩
    exact ⟨p ≫ P.pullbackFst b, by rw [Category.assoc, pullbackFst_proj, reassoc_of% hp]⟩

variable {Y' T : Over (Spec (CommRingCat.of k))} {P : SchemeTorsor (multiplicativeGroup k) Y}
  {Q : SchemeTorsor (multiplicativeGroup k) Y'} {f : Y' ⟶ Y} {s : T ⟶ Y'} {q : Y' ⟶ T}

/-- Inverse images of functions along the identity on the same open. -/
theorem pullSection_id {g : Y ⟶ Y} (hg : g = 𝟙 Y) {U : Y.left.Opens}
    (h : U ≤ g.left ⁻¹ᵁ U) (r : Γ(Y.left, U)) : ClassicalLanglands.pullSection g h r = r := by
  subst hg
  refine (ConcreteCategory.congr_hom
    (show (𝟙 Y.left : Y.left ⟶ Y.left).appLE U U h = 𝟙 _ by
      rw [Scheme.Hom.appLE, Scheme.Hom.id_app]
      exact (Category.id_comp _).trans (Y.left.presheaf.map_id _)) r).trans ?_
  rfl

/-- **Maps of torsors agreeing at a point over a section are equal**, if all functions on the
base come from the source of the section. -/
theorem mapOver_eq_of_section (hs : s ≫ q = 𝟙 T) (hfun : Function.Surjective (q.left.app ⊤))
    {σ : T ⟶ Q.tot} (hσ : σ ≫ Q.proj = s) {m m' : MapOver f Q P}
    (h : σ ≫ m.hom = σ ≫ m'.hom) : m = m' := by
  let a := m.lift m' (𝟙 Y') (Category.id_comp f)
  have ha : a.hom ≫ m.hom = m'.hom := MapOver.lift_hom_fst _ _ _ _
  have hσa : σ ≫ a.hom = σ := by
    refine m.isPullback.hom_ext ?_ ?_
    · rw [Category.assoc, ha, h]
    · rw [Category.assoc, a.isPullback.w, Category.comp_id]
  have hle : ∀ W : Y'.left.Opens, W ≤ (𝟙 Y' : Y' ⟶ Y').left ⁻¹ᵁ W := fun _ _ hz => hz
  obtain ⟨w, hw⟩ := Scheme.Modules.exists_eq_smul_of_linear (M := Q.characterLine)
    (a := fun W => pullLine a (hle W)) (isInvertible_characterLine Q)
    (fun {W W'} i t => (map_pullLine a (hle W) i t).trans (pullLine_map a (hle W') i t).symm)
    (fun W r t => (pullLine_smul a (hle W) r t).trans (congrArg (· • _) (pullSection_id rfl _ r)))
  obtain ⟨t, ht⟩ := hfun w
  obtain ⟨U, e, hU, -, he⟩ := exists_generators Q
  have ht1 : t = 1 := by
    refine T.left.sheaf.eq_of_locally_eq' (fun i => (σ ≫ Q.proj).left ⁻¹ᵁ U i) ⊤
      (fun i => homOfLE le_top) (hU.comap (σ ≫ Q.proj).left.base.hom).ge _ _ fun i => ?_
    let W := (σ ≫ Q.proj).left ⁻¹ᵁ U i
    have h₁ : W ≤ ((σ ≫ a.hom) ≫ Q.proj).left ⁻¹ᵁ U i := by rw [hσa]
    have key := lineValue_pullLine a σ (hle (U i)) (le_refl W) h₁ (e i)
    rw [hw, lineValue_smul, lineValue_congr hσa] at key
    have hu := Q.isUnit_lineValue (he i) σ (le_refl W)
    have key' := hu.mul_right_cancel (key.trans (one_mul _).symm)
    refine Eq.trans ?_ (key'.trans (map_one (T.left.presheaf.map (homOfLE le_top).op).hom).symm)
    have hle' : W ≤ (𝟙 T : T ⟶ T).left ⁻¹ᵁ ⊤ := fun _ _ => Set.mem_univ _
    rw [← ht, Scheme.Hom.app_eq_appLE]
    refine Eq.trans ?_ (congrArg (ClassicalLanglands.pullSection (σ ≫ Q.proj) (le_refl W))
      (InvariantFrame.map_pullSection q (le_refl _) (fun _ _ => Set.mem_univ _) t)).symm
    rw [ClassicalLanglands.pullSection_comp (σ ≫ Q.proj) q (show (σ ≫ Q.proj) ≫ q = 𝟙 T by
      rw [hσ, hs]) _ _ hle']
    exact (ConcreteCategory.congr_hom
      (show (𝟙 T.left : T.left ⟶ T.left).appLE ⊤ W hle' = T.left.presheaf.map (homOfLE le_top).op
        by simp [Scheme.Hom.appLE]) t).symm
  refine MapOver.ext ?_
  have hid : a = MapOver.idMap Q rfl := mapOver_ext_pullLine hU he fun i => by
    rw [← Scheme.Modules.res_self (M := Q.characterLine) (pullLine a le_rfl (e i)),
      pullLine_idMap rfl le_rfl (fun _ hz => hz)]
    refine (Scheme.Modules.res_self (M := Q.characterLine) _).trans ((hw (U i) (e i)).trans ?_)
    rw [← ht, ht1, map_one]
    refine (congrArg (· • e i) (map_one (Y'.left.presheaf.map
      (homOfLE (le_top : U i ≤ ⊤)).op).hom)).trans ((one_smul _ _).trans ?_)
    exact (Scheme.Modules.res_self (M := Q.characterLine) _).symm
  rw [← ha, hid, MapOver.idMap_hom, Category.id_comp]

end AlgebraicGeometry.SchemeTorsor

end
