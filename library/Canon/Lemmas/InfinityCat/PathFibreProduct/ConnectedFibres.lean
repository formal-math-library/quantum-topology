import Canon.Lemmas.HigherCat.ConnectedFibreProduct
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.InfinityCat.FibreClasses
import Canon.Lemmas.InfinityCat.PathFibreProduct.FibreHoPullback

/-!
# Connected fibres of rigidified fibre products by paths

Let `X → V ← U` be maps of left fibrations, `V` with a map `e` to `W`, and `π : T → W`.  The fibre
products by paths of `X`, of `U` and of `V` with `π` are their rigidifications.  Over a vertex
where `T` is connected, `a ≫ e` and `b ≫ e` have sections, all rigidified points of the fibre
product of `X` and `U` over `V` have their ends in the components of values of these sections and
the rigidified `V` has connected loops at the images of those, that fibre product has connected
rigidified fibre.

## Main result

* `InfinityCat.pathFibreProduct.subsingleton_π₀_fibre_rigidified`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial
open SSet HigherCat HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat.pathFibreProduct

variable {B : SSet.{u}}

/-- The map of fibres of a composite. -/
theorem fibreMap_comp {X Y Z : Over B} (f : X ⟶ Y) (g : Y ⟶ Z) (s : B _⦋0⦌) :
    pullbackFibreMap (f ≫ g).left (Over.w (f ≫ g)) (SSet.const (X := Δ[0]) s) =
      pullbackFibreMap f.left (Over.w f) _ ≫ pullbackFibreMap g.left (Over.w g) _ := by
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  simp only [Category.assoc, pullbackFibreMap_fst, pullbackFibreMap_fst_assoc, Over.comp_left]

/-- **Connected rigidified fibres.** -/
theorem subsingleton_π₀_fibre_rigidified {X U V W T : Over B} (hX : leftFibrations X.hom)
    (hU : leftFibrations U.hom) (hV : leftFibrations V.hom) (hW : leftFibrations W.hom)
    (hT : leftFibrations T.hom) (a : X ⟶ V) (b : U ⟶ V) (e : V ⟶ W) (π : T ⟶ W) (s : B _⦋0⦌)
    [Subsingleton (π₀ (pullback T.hom (SSet.const (X := Δ[0]) s)))]
    (σ : W ⟶ X) (hσ : σ ≫ a ≫ e = 𝟙 W) (σ' : W ⟶ U) (hσ' : σ' ≫ b ≫ e = 𝟙 W)
    (t : (pullback T.hom (SSet.const (X := Δ[0]) s)) _⦋0⦌)
    (hends : ∀ y : (pullback (pathFibreProduct (fst a b ≫ a ≫ e) π).hom
        (SSet.const (X := Δ[0]) s)) _⦋0⦌,
      π₀.mk ((pullbackFibreMap (fst (fst a b ≫ a ≫ e) π ≫ fst a b).left (Over.w _) _).app _ y) =
          π₀.mk ((pullbackFibreMap (π ≫ σ).left (Over.w (π ≫ σ)) _).app _ t) ∧
        π₀.mk ((pullbackFibreMap (fst (fst a b ≫ a ≫ e) π ≫ snd a b).left (Over.w _) _).app _ y) =
          π₀.mk ((pullbackFibreMap (π ≫ σ').left (Over.w (π ≫ σ')) _).app _ t))
    (h : ∀ z : Δ[0] ⟶ hoPullback (pullbackFibreMap a.left (Over.w a) _ ≫
        pullbackFibreMap e.left (Over.w e) (SSet.const (X := Δ[0]) s))
        (pullbackFibreMap π.left (Over.w π) (SSet.const (X := Δ[0]) s)),
      π₀.mk (SSet.yonedaEquiv (z ≫ hoPullback.fst _ _)) =
          π₀.mk ((pullbackFibreMap (π ≫ σ).left (Over.w (π ≫ σ)) _).app _ t) →
      Subsingleton (π₀ (hoPullback
        (z ≫ hoPullback.map (f' := pullbackFibreMap e.left (Over.w e) _)
          (g' := pullbackFibreMap π.left (Over.w π) (SSet.const (X := Δ[0]) s))
          (pullbackFibreMap a.left (Over.w a) _) (𝟙 _) (𝟙 _) (Category.comp_id _)
          ((Category.comp_id _).trans (Category.id_comp _).symm))
        (z ≫ hoPullback.map (f' := pullbackFibreMap e.left (Over.w e) _)
          (g' := pullbackFibreMap π.left (Over.w π) (SSet.const (X := Δ[0]) s))
          (pullbackFibreMap a.left (Over.w a) _) (𝟙 _) (𝟙 _) (Category.comp_id _)
          ((Category.comp_id _).trans (Category.id_comp _).symm))))) :
    Subsingleton (π₀ (pullback (pathFibreProduct (fst a b ≫ a ≫ e) π).hom
      (SSet.const (X := Δ[0]) s))) := by
  have := InfinityCat.kanComplex_fibre_of_leftFibration hX s
  have := InfinityCat.kanComplex_fibre_of_leftFibration hU s
  have := InfinityCat.kanComplex_fibre_of_leftFibration hV s
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW s
  have := InfinityCat.kanComplex_fibre_of_leftFibration hT s
  have := InfinityCat.kanComplex_fibre_of_leftFibration
    (pathFibreProduct.leftFibrations_hom a b hX hU hV) s
  let c := SSet.const (X := Δ[0]) s
  let a' := pullbackFibreMap a.left (Over.w a) c
  let b' := pullbackFibreMap b.left (Over.w b) c
  let e' := pullbackFibreMap e.left (Over.w e) c
  let π' := pullbackFibreMap π.left (Over.w π) c
  have := kanComplex_hoPullback a' b'
  have hid : pullbackFibreMap (𝟙 W : W ⟶ W).left (Over.w (𝟙 W)) c = 𝟙 _ :=
    pullback.hom_ext (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  let σ₁ := pullbackFibreMap σ.left (Over.w σ) c
  let σ₂ := pullbackFibreMap σ'.left (Over.w σ') c
  have hσ₁ : σ₁ ≫ a' ≫ e' = 𝟙 _ := by
    rw [← fibreMap_comp a e, ← fibreMap_comp σ (a ≫ e), hσ, hid]
  have hσ₂ : σ₂ ≫ b' ≫ e' = 𝟙 _ := by
    rw [← fibreMap_comp b e, ← fibreMap_comp σ' (b ≫ e), hσ', hid]
  have e₁ : pullbackFibreMap (fst a b ≫ a ≫ e).left (Over.w (fst a b ≫ a ≫ e)) c =
      toFibreHoPullback a b s ≫ hoPullback.fst a' b' ≫ a' ≫ e' := by
    rw [fibreMap_comp, fibreMap_comp, toFibreHoPullback, hoPullback.mk_fst_assoc]
  have hE : pullbackFibreMap (π ≫ σ).left (Over.w (π ≫ σ)) c = π' ≫ σ₁ ∧
      pullbackFibreMap (π ≫ σ').left (Over.w (π ≫ σ')) c = π' ≫ σ₂ :=
    ⟨fibreMap_comp π σ s, fibreMap_comp π σ' s⟩
  have hab := subsingleton_π₀_hoPullback_fst_comp a' b' e' π'
    {x | π₀.mk x = π₀.mk ((π' ≫ σ₁).app _ t)} {x | π₀.mk x = π₀.mk ((π' ≫ σ₂).app _ t)}
    (fun v v' hv hv' => π₀_mk_eq_of_section σ₁ hσ₁ t hv hv')
    (fun v v' hv hv' => π₀_mk_eq_of_section σ₂ hσ₂ t hv hv') (fun w => ?_)
    (fun z hz => h z (by rw [hE.1]; exact hz))
  swap
  · -- every point comes from one of the fibre product by paths
    let Φ : hoPullback (pullbackFibreMap (fst a b ≫ a ≫ e).left (Over.w _) c) π' ⟶
        hoPullback (hoPullback.fst a' b' ≫ a' ≫ e') π' :=
      hoPullback.map (toFibreHoPullback a b s) (𝟙 _) (𝟙 _) ((Category.comp_id _).trans e₁)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
    let Ψ : hoPullback (hoPullback.fst a' b' ≫ a' ≫ e') π' ⟶
        hoPullback (pullbackFibreMap (fst a b ≫ a ≫ e).left (Over.w _) c) π' :=
      hoPullback.map (inv (toFibreHoPullback a b s)) (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, e₁, IsIso.inv_hom_id_assoc])
        ((Category.comp_id _).trans (Category.id_comp _).symm)
    have hΦ : Ψ ≫ inv (toFibreHoPullback (fst a b ≫ a ≫ e) π s) ≫
        toFibreHoPullback (fst a b ≫ a ≫ e) π s ≫ Φ = 𝟙 _ := by
      rw [IsIso.inv_hom_id_assoc]
      exact hoPullback.hom_ext (by simp [Ψ, Φ]) (by simp [Ψ, Φ])
        (by simp [Ψ, Φ, hoPullback.map_path])
    obtain ⟨y, rfl⟩ : ∃ y, (toFibreHoPullback (fst a b ≫ a ≫ e) π s ≫ Φ).app _ y = w :=
      ⟨(Ψ ≫ inv (toFibreHoPullback (fst a b ≫ a ≫ e) π s)).app _ w,
        congrArg (fun m => m.app (Opposite.op ⦋0⦌) w) hΦ⟩
    have h₁ : (toFibreHoPullback (fst a b ≫ a ≫ e) π s ≫ Φ) ≫ hoPullback.fst _ _ ≫
        hoPullback.fst a' b' =
          pullbackFibreMap (fst (fst a b ≫ a ≫ e) π ≫ fst a b).left (Over.w _) c := by
      simp only [Φ, Category.assoc, hoPullback.map_fst_assoc]
      rw [toFibreHoPullback, hoPullback.mk_fst_assoc, toFibreHoPullback, hoPullback.mk_fst,
        ← fibreMap_comp]
    have h₂ : (toFibreHoPullback (fst a b ≫ a ≫ e) π s ≫ Φ) ≫ hoPullback.fst _ _ ≫
        hoPullback.snd a' b' =
          pullbackFibreMap (fst (fst a b ≫ a ≫ e) π ≫ snd a b).left (Over.w _) c := by
      simp only [Φ, Category.assoc, hoPullback.map_fst_assoc]
      rw [toFibreHoPullback, hoPullback.mk_fst_assoc, toFibreHoPullback, hoPullback.mk_snd,
        ← fibreMap_comp]
    obtain ⟨h', h''⟩ := hends y
    rw [← h₁, hE.1] at h'
    rw [← h₂, hE.2] at h''
    exact ⟨h', h''⟩
  have hm : Subsingleton (π₀ (hoPullback
      (pullbackFibreMap (fst a b ≫ a ≫ e).left (Over.w (fst a b ≫ a ≫ e)) c) π')) :=
    (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
      (f' := hoPullback.fst a' b' ≫ a' ≫ e') (g' := π')
      (HigherCat.isWeakEquivalence_of_isIso (toFibreHoPullback a b s)) (isWeakEquivalence_id _)
      (isWeakEquivalence_id _) ((Category.comp_id _).trans e₁)
      ((Category.comp_id _).trans (Category.id_comp _).symm)).bijective_mapπ₀.1.subsingleton
  exact (HigherCat.isWeakEquivalence_of_isIso
    (toFibreHoPullback (fst a b ≫ a ≫ e) π s)).bijective_mapπ₀.1.subsingleton

end InfinityCat.pathFibreProduct

end
