import Canon.Lemmas.CategoryTheory.FiberedCategory.PullbackFunctor
import Canon.Lemmas.InfinityCat.HomotopyIndexFibre
import Canon.Lemmas.SSet.ArrowTriangle

/-!
# The homotopy category of a base change along a functor

For `p : X ⟶ N(S)` and a functor `κ : D ⥤ S` a simplex of the base change of `p` along `N(κ)` is a
pair of one of `X` and one of `N(D)`.  As a simplex of a nerve is determined by its edges, arrows
of the homotopy category of the base change are pairs too.

## Main results

* `InfinityCat.isPullbackFunctor_homotopy`: the homotopy category of the base change is the
  pullback of that of `X`.
-/

universe v u w

open CategoryTheory Simplicial Opposite Limits SSet
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat

/-- A simplex of the base change is determined by its components. -/
theorem pullback_simplex_ext {A B C : SSet.{w}} {f : A ⟶ C} {g : B ⟶ C} {n : ℕ}
    {x y : (pullback f g) _⦋n⦌} (h₁ : (pullback.fst f g).app _ x = (pullback.fst f g).app _ y)
    (h₂ : (pullback.snd f g).app _ x = (pullback.snd f g).app _ y) : x = y := by
  apply yonedaEquiv.symm.injective
  refine pullback.hom_ext ?_ ?_
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h₁]
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h₂]

variable {D S : Type u} [Category.{v} D] [Category.{v} S] {X : SSet.{max u v}}

/-- The nerve of a functor on the edge of an arrow. -/
theorem nerveMap_app_mk₁ (κ : D ⥤ S) {a b : D} (f : a ⟶ b) :
    (nerveMap κ).app (op ⦋1⦌) (ComposableArrows.mk₁ f : (nerve D) _⦋1⦌) =
      ComposableArrows.mk₁ (κ.map f) :=
  ComposableArrows.ext₁ rfl rfl (by
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    rfl)

variable (p : X ⟶ nerve S) (κ : D ⥤ S)

variable [Quasicategory X] [Quasicategory (pullback p (nerveMap κ))]

/-- Homotopic edges with the same arrow of `D` below them are homotopic in the base change. -/
theorem homMk_eq_of_map_fst_eq {a b : (pullback p (nerveMap κ)) _⦋0⦌} {e e' : Edge a b}
    (h₁ : (pullback.snd p (nerveMap κ)).app _ e.edge = (pullback.snd p (nerveMap κ)).app _ e'.edge)
    (h₂ : HomotopyCategory.homMk (e.map (pullback.fst p (nerveMap κ))).toTruncated =
      HomotopyCategory.homMk (e'.map (pullback.fst p (nerveMap κ))).toTruncated) :
    HomotopyCategory.homMk e.toTruncated = HomotopyCategory.homMk e'.toTruncated := by
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (e.map (pullback.fst p (nerveMap κ)))
    (Edge.id _) (e'.map (pullback.fst p (nerveMap κ)))).2
    ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans ((Category.comp_id _).trans h₂))
  let π := pullback.fst p (nerveMap κ)
  let ρ := pullback.snd p (nerveMap κ)
  have hc : ∀ {n : ℕ} (x : (pullback p (nerveMap κ)) _⦋n⦌),
      p.app _ (π.app _ x) = (nerveMap κ).app _ (ρ.app _ x) := fun x =>
    congrArg (fun k : pullback p (nerveMap κ) ⟶ nerve S => k.app _ x) pullback.condition
  let s' : (nerve D) _⦋2⦌ := (nerve D).σ 1 (ρ.app _ e.edge)
  have h₂' : (nerve D).δ 2 s' = ρ.app _ e.edge := δ_comp_σ_succ_apply 1 _
  have h₁' : (nerve D).δ 1 s' = ρ.app _ e.edge := δ_comp_σ_self_apply 1 _
  have h₀' : (nerve D).δ 0 s' = ρ.app _ ((pullback p (nerveMap κ)).σ 0 b) := by
    rw [σ_naturality_apply ρ]
    refine (δ_comp_σ_of_le_apply (S := nerve D) (i := 0) (j := 0) (by decide) _).trans ?_
    rw [← δ_naturality_apply, e.tgt_eq]
  have hs : p.app _ s.simplex = (nerveMap κ).app _ s' := by
    refine nerve_ext_two ?_ ?_
    · rw [← δ_naturality_apply, ← δ_naturality_apply, s.d₂, h₂']
      exact hc e.edge
    · rw [← δ_naturality_apply, ← δ_naturality_apply, s.d₀, h₀']
      exact (congrArg (p.app _) (σ_naturality_apply π 0 b).symm).trans (hc _)
  let σ := SSet.ArrowVertex.pullbackSimplex s.simplex s' hs
  have hf := SSet.ArrowVertex.fst_pullbackSimplex s.simplex s' hs
  have hg := SSet.ArrowVertex.snd_pullbackSimplex s.simplex s' hs
  have t : Edge.CompStruct e (Edge.id b) e' := Edge.CompStruct.mk σ
    (pullback_simplex_ext (by rw [δ_naturality_apply, hf]; exact s.d₂)
      (by rw [δ_naturality_apply, hg]; exact h₂'))
    (pullback_simplex_ext (by
        rw [δ_naturality_apply, hf]; exact s.d₀.trans (σ_naturality_apply π 0 b).symm)
      (by rw [δ_naturality_apply, hg]; exact h₀'))
    (pullback_simplex_ext (by rw [δ_naturality_apply, hf]; exact s.d₁)
      (by rw [δ_naturality_apply, hg]; exact h₁'.trans h₁))
  exact ((Category.comp_id _).symm.trans
    (congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _).symm)).trans
    ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t⟩)

/-- The homotopy category of the base change of `p` along `N(κ)` is the pullback along `κ` of the
homotopy category of `X`. -/
theorem isPullbackFunctor_homotopy :
    IsPullbackFunctor (mapHomotopyCategory ((truncation 2).map (pullback.fst p (nerveMap κ))))
      (indexFunctor (pullback.snd p (nerveMap κ))) κ (indexFunctor p) where
  isHomLift_map := fun {R T} f {a b} φ hφ => by
    obtain ⟨a, rfl⟩ := HomotopyCategory.mk_surjective a
    obtain ⟨b, rfl⟩ := HomotopyCategory.mk_surjective b
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq φ
    subst_hom_lift (indexFunctor (pullback.snd p (nerveMap κ))) f
      (HomotopyCategory.homMk e.toTruncated)
    refine isHomLift_homMk p (e.map (pullback.fst p (nerveMap κ))) _ ?_
    refine (congrArg (fun k => k.app _ e.edge)
      (pullback.condition (f := p) (g := nerveMap κ))).trans ?_
    exact ((congrArg ((nerveMap κ).app _) (mk₁_arrowBelow _ e).symm).trans
      (nerveMap_app_mk₁ κ _)).trans
        (congrArg (fun h => ComposableArrows.mk₁ (κ.map h)) (indexFunctor_map _ e).symm)
  exists_obj := fun d e he => by
    obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective e
    have h : p.app _ x = (nerveMap κ).app (op ⦋0⦌) (nerveEquiv.symm d : (nerve D) _⦋0⦌) :=
      nerveEquiv.injective (he.trans rfl)
    refine ⟨HomotopyCategory.mk (SSet.ArrowVertex.pullbackMk x (nerveEquiv.symm d) h), ?_, ?_⟩
    · exact (congrArg nerveEquiv (SSet.ArrowVertex.snd_pullbackMk x _ h)).trans
        (nerveEquiv.apply_symm_apply d)
    · exact congrArg HomotopyCategory.mk (SSet.ArrowVertex.fst_pullbackMk x _ h)
  existsUnique_hom := fun {R T} f {a b} ha hb ψ hψ => by
    obtain ⟨a, rfl⟩ := HomotopyCategory.mk_surjective a
    obtain ⟨b, rfl⟩ := HomotopyCategory.mk_surjective b
    subst ha hb
    obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq ψ
    let π := pullback.fst p (nerveMap κ)
    let ρ := pullback.snd p (nerveMap κ)
    let g : (nerve D) _⦋1⦌ := ComposableArrows.mk₁ f
    have hg : p.app _ e'.edge = (nerveMap κ).app _ g := by
      refine Eq.trans ?_ (nerveMap_app_mk₁ κ f).symm
      have := hψ
      exact (mk₁_arrowBelow p e').symm.trans (congrArg ComposableArrows.arrowEquiv.symm
        ((congrArg Arrow.mk (indexFunctor_map p e')).symm.trans
          (@arrowMk_eq_of_isHomLift _ _ _ _ (indexFunctor p) _ _ (κ.map f) _ _
            (HomotopyCategory.homMk e'.toTruncated) this)))
    let E := SSet.ArrowVertex.pullbackSimplex e'.edge g hg
    have hf := SSet.ArrowVertex.fst_pullbackSimplex e'.edge g hg
    have hs := SSet.ArrowVertex.snd_pullbackSimplex e'.edge g hg
    let e : Edge a b := Edge.mk E
      (pullback_simplex_ext (by rw [δ_naturality_apply, hf]; exact e'.src_eq)
        (by
          rw [δ_naturality_apply, hs]
          exact (nerve.edgeMk f).src_eq.trans (nerveEquiv.symm_apply_apply _)))
      (pullback_simplex_ext (by rw [δ_naturality_apply, hf]; exact e'.tgt_eq)
        (by
          rw [δ_naturality_apply, hs]
          exact (nerve.edgeMk f).tgt_eq.trans (nerveEquiv.symm_apply_apply _)))
    have he : e.map π = e' := Edge.ext hf
    refine ⟨HomotopyCategory.homMk e.toTruncated, ⟨isHomLift_homMk ρ e f hs,
      congrArg (fun d : Edge _ _ => HomotopyCategory.homMk d.toTruncated) he⟩, ?_⟩
    rintro φ ⟨hφ, hφψ⟩
    obtain ⟨d, rfl⟩ := TwoCells.exists_homMk_eq φ
    have hd : arrowBelow ρ d = f :=
      (indexFunctor_map ρ d).symm.trans
        (IsHomLift.eq_of_isHomLift (indexFunctor ρ) f (HomotopyCategory.homMk d.toTruncated)).symm
    refine homMk_eq_of_map_fst_eq p κ
      (((mk₁_arrowBelow ρ d).symm.trans (congrArg ComposableArrows.mk₁ hd)).trans hs.symm) ?_
    rw [he]
    exact hφψ

end InfinityCat
