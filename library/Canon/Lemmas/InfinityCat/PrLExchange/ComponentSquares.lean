/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CategoryTheory.FiberedCategory.BaseRestriction
import Canon.Lemmas.InfinityCat.PrLExchange.FibreProducts

/-!
# Squares that preserve cartesian arrows by components

Let a square lie in the base of a family of infinity-categories, and let the members over its
corners be products, compatibly with the square.  It preserves cartesian arrows if in each factor
two opposite sides are equivalences.

## Main results

* `InfinityCat.isRestriction_indexFunctor`: homotopy categories of restricted families.
* `InfinityCat.preservesCartesianAlong_of_components`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace InfinityCat

variable {P : Type u} [Category.{u} P] {Q : Type u} [Category.{u} Q]

/-- An edge whose class lies over an arrow lies over its edge. -/
theorem app_edge_of_isHomLift {X : SSet.{u}} {p : X ⟶ nerve P} {x y : X _⦋0⦌} {e : Edge x y}
    {a b : P} {f : a ⟶ b}
    (h : (indexFunctor p).IsHomLift f (HomotopyCategory.homMk e.toTruncated)) :
    p.app _ e.edge = (nerve.edgeMk f).edge := by
  subst_hom_lift (indexFunctor p) f (HomotopyCategory.homMk e.toTruncated)
  rw [indexFunctor_map]
  exact (mk₁_arrowBelow p e).symm

/-- **The homotopy category of a restricted family** is the restriction of that of the family. -/
theorem isRestriction_indexFunctor {X X' : SSet.{u}} [Quasicategory X] [Quasicategory X']
    {p : X ⟶ nerve P} {p' : X' ⟶ nerve Q} {j : X' ⟶ X} {m : Q ⥤ P}
    (sq : IsPullback j p' p (nerveMap m)) :
    Functor.IsRestriction (indexFunctor p) (indexFunctor p') m
      (mapHomotopyCategory ((truncation 2).map j)) := by
  have hw {d} (x : X'.obj d) : p.app _ (j.app _ x) = (nerveMap m).app _ (p'.app _ x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) x
  have hm {a b : Q} (f : a ⟶ b) : (nerveMap m).app _ (nerve.edgeMk f).edge =
      (nerve.edgeMk (m.map f)).edge := CategoryTheory.nerveMap_app_mk₁ m f
  refine ⟨fun {R S f a b} φ hφ => ?_, fun {R S f a b} ha hb φ hφ => ?_, fun {R} c hc => ?_⟩
  · obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective a
    obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective b
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq φ
    exact isHomLift_homMk p (e.map j) (m.map f)
      ((hw e.edge).trans ((congrArg _ (app_edge_of_isHomLift hφ)).trans (hm f)))
  · obtain ⟨x, rfl⟩ : ∃ z : X' _⦋0⦌, HomotopyCategory.mk z = a := HomotopyCategory.mk_surjective a
    obtain ⟨y, rfl⟩ : ∃ z : X' _⦋0⦌, HomotopyCategory.mk z = b := HomotopyCategory.mk_surjective b
    obtain ⟨ε, rfl⟩ := TwoCells.exists_homMk_eq (E := X) (x := j.app _ x) (y := j.app _ y) φ
    have hx : (nerve Q).δ 1 (nerve.edgeMk f).edge = p'.app _ x := (nerve.edgeMk f).src_eq.trans
      ((congrArg nerveEquiv.symm ha).symm.trans (nerveEquiv.symm_apply_apply _))
    have hy : (nerve Q).δ 0 (nerve.edgeMk f).edge = p'.app _ y := (nerve.edgeMk f).tgt_eq.trans
      ((congrArg nerveEquiv.symm hb).symm.trans (nerveEquiv.symm_apply_apply _))
    have hε := app_edge_of_isHomLift hφ
    obtain ⟨e, he, hep⟩ := exists_app_of_isPullback sq ε.edge _ (hε.trans (hm f).symm)
    let e' : Edge x y := Edge.mk e
      (app_ext_of_isPullback sq (by rw [δ_naturality_apply, he, ε.src_eq])
        (by rw [δ_naturality_apply, hep, hx]))
      (app_ext_of_isPullback sq (by rw [δ_naturality_apply, he, ε.tgt_eq])
        (by rw [δ_naturality_apply, hep, hy]))
    have hj : e'.map j = ε := Edge.ext he
    refine ⟨HomotopyCategory.homMk e'.toTruncated, ⟨isHomLift_homMk p' e' f hep,
      congrArg (fun z : Edge _ _ => HomotopyCategory.homMk z.toTruncated) hj⟩,
        fun ψ ⟨hψ, hψ'⟩ => ?_⟩
    obtain ⟨e₂, rfl⟩ := TwoCells.exists_homMk_eq ψ
    have h₂ := app_edge_of_isHomLift hψ
    obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (e₂.map j) (Edge.id _) ε).2
      ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans ((Category.comp_id _).trans hψ'))
    let τ := (nerve Q).σ 1 (nerve.edgeMk f).edge
    have τ₂ : (nerve Q).δ 2 τ = (nerve.edgeMk f).edge := δ_comp_σ_succ_apply (1 : Fin 2) _
    have τ₁ : (nerve Q).δ 1 τ = (nerve.edgeMk f).edge := δ_comp_σ_self_apply (1 : Fin 2) _
    have τ₀ : (nerve Q).δ 0 τ = (nerve Q).σ 0 (p'.app _ y) :=
      (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) le_rfl _).trans
        (congrArg ((nerve Q).σ 0) hy)
    obtain ⟨t, ht, htp⟩ := exists_app_of_isPullback sq s.simplex τ (nerve_ext_two
      (by rw [← δ_naturality_apply, s.d₂, ← δ_naturality_apply, τ₂]
          exact (hw _).trans (congrArg _ h₂))
      (by rw [← δ_naturality_apply, s.d₀, ← δ_naturality_apply, τ₀]
          exact (congrArg _ (σ_naturality_apply j 0 y)).symm.trans
            ((hw _).trans (congrArg _ (σ_naturality_apply p' 0 y)))))
    refine ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)).symm.trans
      ((TwoCells.nonempty_compStruct_iff e₂ (Edge.id y) e').1 ⟨Edge.CompStruct.mk t ?_ ?_ ?_⟩)
    · exact app_ext_of_isPullback sq (by rw [δ_naturality_apply, ht, s.d₂]; rfl)
        (by rw [δ_naturality_apply, htp, τ₂, h₂])
    · exact app_ext_of_isPullback sq
        (by rw [δ_naturality_apply, ht, s.d₀]; exact (σ_naturality_apply j 0 _).symm)
        (by rw [δ_naturality_apply, htp, τ₀]; exact (σ_naturality_apply p' 0 _).symm)
    · exact app_ext_of_isPullback sq (by rw [δ_naturality_apply, ht, s.d₁]; exact he.symm)
        (by rw [δ_naturality_apply, htp, τ₁]; exact hep.symm)
  · obtain ⟨x, rfl⟩ : ∃ z : X _⦋0⦌, HomotopyCategory.mk z = c := HomotopyCategory.mk_surjective c
    obtain ⟨x', h₁, h₂⟩ := exists_app_of_isPullback sq x (nerveEquiv.symm R : (nerve Q) _⦋0⦌)
      (nerveEquiv.injective hc)
    exact ⟨HomotopyCategory.mk x', (congrArg nerveEquiv h₂).trans (nerveEquiv.apply_symm_apply R),
      congrArg HomotopyCategory.mk h₁⟩

variable {X S : SSet.{u}} [Quasicategory S] {q : X ⟶ S} (hq : IsCoCartesianFibration q)
include hq

/-- **A square preserves cartesian arrows by components**: if the members over its corners are
products and in each factor two opposite sides are equivalences. -/
theorem preservesCartesianAlong_of_components {g : nerve P ⟶ S} {m : Q ⥤ P} {K : Type}
    {c : K → (nerve Q ⊗ Δ[1] ⟶ S)} (hc : ∀ k, ι₀ ≫ c k = nerveMap m ≫ g)
    (h : ∀ a : (nerve Q) _⦋0⦌, ∃ R : ∀ k, (fibre q ((nerveMap m ≫ g).app _ a) : SSet.{u}) ⟶
      fibre q ((ι₁ ≫ c k).app _ a), (∀ k, ∃ e : Edge ((nerveMap m ≫ g).app _ a)
        ((ι₁ ≫ c k).app _ a), e.edge = SSet.yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ c k) ∧
          IsAssociatedFunctor q e (R k)) ∧ IsEquivalence (Pi.lift R))
    {i j k l : Q} {top : i ⟶ j} {left : i ⟶ k} {right : j ⟶ l} {bottom : k ⟶ l}
    (w : top ≫ right = left ≫ bottom)
    (hk : ∀ n, (S.IsInvertibleEdge ((ι₁ ≫ c n).app _ (nerve.edgeMk top).edge) ∧
        S.IsInvertibleEdge ((ι₁ ≫ c n).app _ (nerve.edgeMk bottom).edge)) ∨
      (S.IsInvertibleEdge ((ι₁ ≫ c n).app _ (nerve.edgeMk left).edge) ∧
        S.IsInvertibleEdge ((ι₁ ≫ c n).app _ (nerve.edgeMk right).edge))) :
    (indexFunctor (pullback.snd q g)).PreservesCartesianAlong (m.map top) (m.map left)
      (m.map right) (m.map bottom) := by
  have sq := IsPullback.of_hasPullback q g
  have sq' := IsPullback.of_hasPullback q (nerveMap m ≫ g)
  have cocart {A : Type u} [Category.{u} A] (g : nerve A ⟶ S) :
      IsCoCartesianFibration (pullback.snd q g) := hq.of_isPullback (.of_hasPullback q g)
  have := (cocart g).1
  have := (cocart (nerveMap m ≫ g)).1
  have := quasicategory_of_innerFibration (pullback.snd q g)
  have := quasicategory_of_innerFibration (pullback.snd q (nerveMap m ≫ g))
  let r : pullback q (nerveMap m ≫ g) ⟶ pullback q g :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ nerveMap m)
      (pullback.condition.trans (Category.assoc _ _ _).symm)
  have hr : IsPullback r (pullback.snd q (nerveMap m ≫ g)) (pullback.snd q g) (nerveMap m) :=
    IsPullback.of_right (by rw [pullback.lift_fst]; exact sq') (pullback.lift_snd _ _ _) sq
  obtain ⟨T, hT⟩ := exists_isFibreProduct hq hc h
  refine (isRestriction_indexFunctor hr).preservesCartesianAlong w
    (hT.preservesCartesianAlong (hasCocartesianLifts_indexFunctor _ (cocart _)) fun n => ?_)
  have := (cocart (ι₁ ≫ c n)).1
  rcases hk n with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact (isInvertibleAlong_indexFunctor hq h₁).preservesCartesianAlong
      (hasCocartesianLifts_indexFunctor _ (cocart _)) (isInvertibleAlong_indexFunctor hq h₂) w
  · exact (isInvertibleAlong_indexFunctor hq h₁).preservesCartesianAlong_vertical
      (isInvertibleAlong_indexFunctor hq h₂) w

end InfinityCat

end
