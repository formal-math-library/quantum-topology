import Canon.InfinityCat.Equivalence
import Canon.Lemmas.InfinityCat.CommutativeModules.RestrictionShape

/-!
# Restriction of modules from relative right Kan extensions

If the maps on pointed sets with a marked point and a level that give restrictions have limit
cones outside the given part, and single maps on the given part extend to such maps, then every
edge of commutative algebras has a map of modules over it that keeps underlying objects (compare
Lurie, *Higher algebra*, Corollary 3.4.3.4).

## Main results

* `InfinityCat.KeepsUnderlying`: the maps of modules that keep underlying objects.
* `InfinityCat.MarkedPointed.exists_keepsUnderlying_of_extensions`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.KanExtension

namespace InfinityCat

/-- A map `R : Mod_B(C) ⟶ Mod_A(C)` *keeps underlying objects* along `f : A ⟶ B` if a homotopy of
modules over `⟨1⟩` from `R` to the inclusion of `Mod_B(C)` lies over `f` and has invertible
components in `C`. -/
def KeepsUnderlying {C : SSet.{u}} (q : C ⟶ NFin.{u})
    {A B : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌} (f : Edge A B)
    (R : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) ⟶
      underlying (commutativeModulesOver.proj q A)) : Prop :=
  ∃ h : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) ⊗ Δ[1] ⟶ commutativeModules q,
    h ≫ commutativeModules.toAlgebras q = snd _ _ ≫ yonedaEquiv.symm f.edge ∧
      h ≫ commutativeModules.toFinPointed q = const (NFin.pt 1) ∧
      ι₀ ≫ h = R ≫ (underlying (commutativeModulesOver.proj q A)).ι ≫
        (commutativeModulesOver q A).ι ∧
      ι₁ ≫ h = (underlying (commutativeModulesOver.proj q B)).ι ≫
        (commutativeModulesOver q B).ι ∧
      IsInvertibleTransformation (h ≫ commutativeModules.forget q)

namespace MarkedPointed

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}
  {A B : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}

/-- Pairs of a marked chain and parameters with a time, as chains with levels and parameters. -/
noncomputable def regroup (K : SSet.{u}) :
    nerve MarkedPointed.{u} ⊗ (K ⊗ Δ[1]) ⟶ nerve WithLevel.{u} ⊗ K :=
  lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ timesJoin MarkedPointed.{u} 1) (snd _ _ ≫ fst _ _)

/-- The level of a regrouped chain is its time. -/
theorem level_regroup (K : SSet.{u}) :
    regroup K ≫ fst _ _ ≫ level = snd _ _ ≫ snd _ _ :=
  SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    congrArg (fun φ ↦ (φ.app d (z.1, z.2.2)).2)
      (timesJoin_timesSplit (Q := MarkedPointed.{u}) 1)

/-- The ends of an edge, as values of its map. -/
theorem app_vertex {X : SSet.{u}} {x y : X _⦋0⦌} (e : Edge x y) :
    (SSet.yonedaEquiv.symm e.edge).app _ (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) = x ∧
      (SSet.yonedaEquiv.symm e.edge).app _ (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) = y := by
  have h : ∀ i : Fin 2, SSet.stdSimplex.obj₀Equiv.{u}.symm i =
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ i.rev) := fun i ↦ by
    refine SSet.stdSimplex.ext _ _ fun j ↦ ?_
    fin_cases i <;> fin_cases j <;> rfl
  exact ⟨(congrArg _ (h 0)).trans e.src_eq, (congrArg _ (h 1)).trans e.tgt_eq⟩

/-- The chain of a regrouped chain. -/
theorem chain_regroup (K : SSet.{u}) :
    regroup K ≫ fst _ _ ≫ nerveMap (CategoryTheory.Prod.fst _ _) = fst _ _ :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- **Restriction from Kan extensions.** -/
theorem exists_keepsUnderlying_of_extensions [InnerFibration q] (f : Edge A B)
    (hlim : ∀ G ∈ restrictionFamilies q, G ≫ q = levelTarget → ∀ b, ¬ IsGivenPart b →
      NerveCone.IsColimitOver (opFunctor.map q)
        (nerveMap (outsideCone IsGivenPart.{u} b) ≫ dual (𝟭 WithLevel.{u}ᵒᵖ) G))
    (hex : ∀ g, g ≫ q = (chainsIn IsGivenPart.{u}).ι ≫ levelTarget →
      IsLevelwiseInert q (chainsIn IsGivenPart.{u}).ι g →
      ∃ G, (chainsIn IsGivenPart.{u}).ι ≫ G = g ∧ G ≫ q = levelTarget ∧
        G ∈ restrictionFamilies q) :
    ∃ R, KeepsUnderlying q f R := by
  let U : SSet.{u} := underlying (commutativeModulesOver.proj q B)
  let incl : U ⟶ commutativeModules q :=
    (underlying (commutativeModulesOver.proj q B)).ι ≫ (commutativeModulesOver q B).ι
  have hinclF : incl ≫ commutativeModules.toFinPointed q = const (NFin.pt 1) := by
    rw [Category.assoc]
    exact fibre_ι_comp (commutativeModulesOver.proj q B) _
  have hinclA : incl ≫ commutativeModules.toAlgebras q = const B := by
    rw [Category.assoc, fibre_ι_comp, comp_const]
  obtain ⟨H₁, hH₁, hH₁n, hH₁i, hH₁f⟩ := exists_toFamily incl hinclF
  rw [hinclA] at hH₁n
  obtain ⟨g, hg, hgi, hgone, hgnull⟩ := exists_given f H₁ hH₁ hH₁n hH₁i
  obtain ⟨G, hG, hGq, hGgood⟩ := exists_family_extension (Y := IsGivenPart.{u})
    (Good := restrictionFamilies q) {g | IsLevelwiseInert q (chainsIn IsGivenPart.{u}).ι g} hlim hex
    g hg hgi
  have hGg : ∀ d (z : (chainsIn IsGivenPart.{u} : SSet.{u}).obj d) (k : U.obj d),
      G.app d (z.1, k) = g.app d (z, k) := fun d z k ↦ congrArg (fun φ ↦ φ.app d (z, k)) hG
  let H : nerve MarkedPointed.{u} ⊗ (U ⊗ Δ[1]) ⟶ C := regroup U ≫ G
  have hH : H ≫ q = fst _ _ ≫ target := by
    rw [Category.assoc, hGq]
    exact (congrArg (· ≫ target) (chain_regroup U) :)
  let a : U ⊗ Δ[1] ⟶ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) :=
    snd _ _ ≫ SSet.yonedaEquiv.symm f.edge
  have hnull : ∀ d x k, x ∈ null.obj d →
      H.app d (x, k) = (algebraEval q).app d (a.app d k, target.app d x) := by
    intro d x k hx
    let w := (regroup U).app d (x, k)
    have hfst : (nerveMap (CategoryTheory.Prod.fst _ _)).app d w.1 = x :=
      congrArg (fun φ ↦ φ.app d (x, k)) (chain_regroup U)
    have hw : (nerveMap (CategoryTheory.Prod.fst _ _)).app d w.1 ∈ null.obj d := hfst.symm ▸ hx
    refine (hGg d ⟨w.1, fun i ↦ Or.inr (hw i)⟩ w.2).trans ((hgnull d _ _ hw).trans ?_)
    refine congrArg₂ (fun s t ↦ (algebraEval q).app d ((SSet.yonedaEquiv.symm f.edge).app d s,
      target.app d t)) ?_ hfst
    exact congrArg (fun φ ↦ φ.app d (x, k)) (level_regroup U)
  have hinert : ∀ t, IsInertPreserving q (lift (𝟙 _) (const t) ≫ H) := by
    intro t e he
    refine (hGgood t.1).1 ((regroup U).app _
      ((lift (𝟙 (nerve MarkedPointed.{u})) (const t)).app _ e)).1 ?_ ?_
    · rfl
    · exact he
  obtain ⟨h, hha, hhp, hhf⟩ := exists_ofFamily a H hH hnull hinert
  have hι₁ : ι₁ ≫ h = incl := by
    refine (hhf.comp ι₁).unique ?_ ((Category.assoc _ _ _).trans (by rw [hhp, comp_const])) hinclF
      (by rw [Category.assoc, hha, ι₁_snd_assoc, const_comp, hinclA]
          exact congrArg const (app_vertex f).2)
    intro d k Δ p p' e
    refine (hH₁f d k Δ p p' e).trans ?_
    let w := (regroup U).app Δ ((nerve MarkedPointed.{u} ◁ (ι₁ : U ⟶ U ⊗ Δ[1])).app Δ
      (ofMatched.app Δ p', (SSet.yonedaEquiv.symm k).app Δ p'.1.1))
    have hone : w.1 ∈ levelOne.obj Δ := fun _ ↦ rfl
    exact ((hGg Δ ⟨w.1, fun i ↦ Or.inl (hone i)⟩ w.2).trans (hgone Δ _ _ hone)).symm
  have h₀F : (ι₀ ≫ h) ≫ commutativeModules.toFinPointed q = const (NFin.pt 1) := by
    rw [Category.assoc, hhp, comp_const]
  have h₀A : (ι₀ ≫ h) ≫ commutativeModules.toAlgebras q = const A := by
    rw [Category.assoc, hha, ι₀_snd_assoc, const_comp]
    exact congrArg const (app_vertex f).1
  let R₀ : U ⟶ commutativeModulesOver q A :=
    Subcomplex.lift (ι₀ ≫ h) (range_le_fibre _ _ _ h₀A)
  have hR₀ : R₀ ≫ commutativeModulesOver.proj q A = const (NFin.pt 1) := by
    rw [commutativeModulesOver.proj, ← Category.assoc, Subcomplex.lift_ι, h₀F]
  refine ⟨Subcomplex.lift R₀ (range_le_fibre _ _ _ hR₀), h, hha, hhp, ?_, hι₁, ?_⟩
  · rw [← Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι]
  intro k
  rw [hhf.forget hhp]
  have e : SSet.yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ lift (const base) (𝟙 (U ⊗ Δ[1])) ≫ H) =
      (lift (𝟙 (nerve WithLevel.{u})) (const k) ≫ G).app _ levelEdge := by
    refine congrArg (G.app (op ⦋1⦌)) (Prod.ext ?_ rfl)
    exact ComposableArrows.ext₁ rfl rfl rfl
  exact Eq.mp (congrArg (fun z ↦ IsInvertibleEdge (Edge.mk' z)) e.symm) (hGgood k).2

end MarkedPointed

end InfinityCat
