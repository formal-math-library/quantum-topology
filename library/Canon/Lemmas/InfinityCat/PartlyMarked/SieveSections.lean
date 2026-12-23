/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.SatakeTheory.Tori.Lift.SectionFamily

/-!
# Families of sections over a sieve

An inclusion `t : T ⟶ X` is a sieve if a simplex lies in `T` as soon as its last vertex does.  Let
`p : Y ⟶ T` be a map.  A simplex of the family of sections of `p` over the fibres of `t` is a
simplex of `X` with a lift to `Y` of its part in `T`, which consists of its first vertices.  So the
family is `Y` over `T`, and a horn other than that opposite to the last vertex has exactly one
extension over a simplex outside `T`.

## Main definitions and results

* `InfinityCat.IsSieve`, `InfinityCat.IsSieve.ofValue`: the inclusion of `Y` in the family, with
  `InfinityCat.IsSieve.isPullback_ofValue`.
* `InfinityCat.IsSieve.exists_horn_lift`: extension of horns.
* `InfinityCat.IsSieve.innerFibration_proj`, `InfinityCat.IsSieve.isCoCartesianEdge_proj`,
  `InfinityCat.IsSieve.exists_lift`: the family as a fibration.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SatakeTheory SatakeTheory.SectionFamily

noncomputable section

namespace InfinityCat

variable {X Y T : SSet.{u}}

/-- An inclusion is a *sieve* if it contains every simplex whose last vertex lies in it. -/
structure IsSieve (t : T ⟶ X) : Prop where
  mono : Mono t
  mem_range : ∀ {n : ℕ} (x : X _⦋n⦌) (z : T _⦋0⦌),
    t.app _ z = X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op x → ∃ y, t.app _ y = x

namespace IsSieve

variable {t : T ⟶ X} (ht : IsSieve t) (p : Y ⟶ T)

include ht

/-- Simplices of `T` with the same image are equal. -/
theorem injective {k : SimplexCategoryᵒᵖ} {x y : T.obj k} (h : t.app k x = t.app k y) : x = y :=
  have := ht.mono
  (mono_iff_injective (t.app k)).1 inferInstance h

/-- The inclusion of `Y` in the family of sections. -/
def ofValue : Y ⟶ sectionFamily t p :=
  lift (σ := p ≫ t) ((matchedPairs (p ≫ t) t).ι ≫ fst _ _) (SSet.hom_ext fun _ =>
    ConcreteCategory.hom_ext _ _ fun z => ht.injective z.2)

/-- The inclusion lies over `X`. -/
theorem ofValue_proj : ht.ofValue p ≫ proj t p = p ≫ t :=
  rfl

/-- The value of an object of `Y` in the family. -/
theorem eval_ofValue {k : SimplexCategoryᵒᵖ} (y : Y.obj k) (z : T.obj k) (h) :
    eval ((ht.ofValue p).app k y) z h = y :=
  eval_lift _ _ y z h h.symm

/-- Over `T` the family is `Y`. -/
theorem isPullback_ofValue : IsPullback (ht.ofValue p) p (proj t p) t := by
  refine IsPullback.mk' rfl (fun Z a b h _ => ?_) fun Z a b h => ?_
  · refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun z => ?_
    have e : (ht.ofValue p).app k (a.app k z) = (ht.ofValue p).app k (b.app k z) :=
      congrArg (fun φ : Z ⟶ sectionFamily t p => φ.app k z) h
    exact (ht.eval_ofValue p (a.app k z) (p.app k (a.app k z)) rfl).symm.trans
      ((eval_congr e rfl _ (congrArg ((proj t p).app k) e)).trans (ht.eval_ofValue p _ _ _))
  · refine ⟨valueMap a b h, ?_, valueMap_comp _ _ _⟩
    refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun z => ?_
    have hb : p.app k ((valueMap a b h).app k z) = b.app k z :=
      congrArg (fun φ : Z ⟶ T => φ.app k z) (valueMap_comp a b h)
    refine ext_eval ((congrArg (t.app k) hb).trans (app_eq_of_comp_eq h z))
      fun {l} γ y hy hy' => ?_
    have e : (sectionFamily t p).map γ ((ht.ofValue p).app k ((valueMap a b h).app k z)) =
      (ht.ofValue p).app l (Y.map γ ((valueMap a b h).app k z)) :=
        (NatTrans.naturality_apply (ht.ofValue p) γ _).symm
    have hy₀ : y = T.map γ (b.app k z) := ht.injective (hy'.trans
      ((NatTrans.naturality_apply (proj t p) γ _).trans
        ((congrArg (X.map γ) (app_eq_of_comp_eq h z).symm).trans
          (NatTrans.naturality_apply t γ _).symm)))
    subst hy₀
    exact (eval_congr e rfl hy (hy.trans (congrArg ((proj t p).app l) e))).trans
      ((ht.eval_ofValue p _ _ _).trans
        (map_eval _ γ _ (app_eq_of_comp_eq h z) _))

section Avoids

omit ht

variable {Z : SSet.{u}} {x : Z ⟶ X}

/-- A map that avoids `T` on vertices avoids it. -/
theorem ne_of_avoids (hx : ∀ (z : Z _⦋0⦌) (y : T _⦋0⦌), t.app _ y ≠ x.app _ z)
    {k : SimplexCategoryᵒᵖ} (z : Z.obj k) (y : T.obj k) : t.app k y ≠ x.app k z := fun h =>
  hx (Z.map (SimplexCategory.const ⦋0⦌ k.unop 0).op z)
    (T.map (SimplexCategory.const ⦋0⦌ k.unop 0).op y)
    ((NatTrans.naturality_apply t _ y).trans ((congrArg _ h).trans
      (NatTrans.naturality_apply x _ z).symm))

/-- The lift to the family of a map that avoids `T`. -/
def ofAvoids (hx : ∀ (z : Z _⦋0⦌) (y : T _⦋0⦌), t.app _ y ≠ x.app _ z) : Z ⟶ sectionFamily t p :=
  lift (σ := x)
    { app := fun _ => TypeCat.ofHom fun z => (ne_of_avoids hx z.1.1 z.1.2 z.2.symm).elim
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun z =>
        (ne_of_avoids hx z.1.1 z.1.2 z.2.symm).elim }
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z =>
      (ne_of_avoids hx z.1.1 z.1.2 z.2.symm).elim)

/-- The lift lies over the given map. -/
theorem ofAvoids_proj (hx : ∀ (z : Z _⦋0⦌) (y : T _⦋0⦌), t.app _ y ≠ x.app _ z) :
    ofAvoids p hx ≫ proj t p = x :=
  rfl

/-- A map to the family that avoids `T` is determined by the one to `X`. -/
theorem hom_ext_of_avoids {f f' : Z ⟶ sectionFamily t p} (h : f ≫ proj t p = f' ≫ proj t p)
    (hf : ∀ (z : Z _⦋0⦌) (y : T _⦋0⦌), t.app _ y ≠ (f ≫ proj t p).app _ z) : f = f' :=
  SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun z =>
    ext_eval (congrArg (fun φ : Z ⟶ X => φ.app k z) h) fun γ y hy _ =>
      (ne_of_avoids hf (Z.map γ z) y (hy.trans
        (congrArg ((proj t p).app _) (NatTrans.naturality_apply f γ z).symm))).elim

end Avoids

variable {p}

/-- **Extension of horns in the family of sections over a sieve.**  If the horn is not that
opposite to the last vertex, it is enough to extend it in `Y`. -/
theorem exists_horn_lift {n : ℕ} {i : Fin (n + 2)} (hi : i ≠ Fin.last _)
    (σ₀ : (Λ[n + 1, i] : SSet.{u}) ⟶ sectionFamily t p) (τ : Δ[n + 1] ⟶ X)
    (h : σ₀ ≫ proj t p = Λ[n + 1, i].ι ≫ τ)
    (hY : ∀ (v : (Λ[n + 1, i] : SSet.{u}) ⟶ Y) (τ₀ : Δ[n + 1] ⟶ T), v ≫ ht.ofValue p = σ₀ →
      τ₀ ≫ t = τ → v ≫ p = Λ[n + 1, i].ι ≫ τ₀ → ∃ g : Δ[n + 1] ⟶ Y,
        Λ[n + 1, i].ι ≫ g = v ∧ g ≫ p = τ₀) :
    ∃ σ : Δ[n + 1] ⟶ sectionFamily t p, Λ[n + 1, i].ι ≫ σ = σ₀ ∧ σ ≫ proj t p = τ := by
  by_cases hτ : ∃ y, t.app _ y = SSet.yonedaEquiv τ
  · obtain ⟨y, hy⟩ := hτ
    let τ₀ : Δ[n + 1] ⟶ T := SSet.yonedaEquiv.symm y
    have h₀ : τ₀ ≫ t = τ := SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
      ((congrArg (t.app _) (Equiv.apply_symm_apply SSet.yonedaEquiv _)).trans hy))
    have h₁ : σ₀ ≫ proj t p = (Λ[n + 1, i].ι ≫ τ₀) ≫ t := by rw [h, Category.assoc, h₀]
    obtain ⟨g, hg, hg'⟩ := hY ((ht.isPullback_ofValue p).lift _ _ h₁) τ₀
      (IsPullback.lift_fst _ _ _ _) h₀ (IsPullback.lift_snd _ _ _ _)
    refine ⟨g ≫ ht.ofValue p, ?_, ?_⟩
    · rw [reassoc_of% hg, IsPullback.lift_fst]
    · rw [Category.assoc, ofValue_proj, reassoc_of% hg', h₀]
  · have hz : ∀ {k : SimplexCategoryᵒᵖ} (z : (matchedPairs τ t : SSet.{u}).obj k),
        z.1.1 ∈ Λ[n + 1, i].obj k := fun {k} z => by
      refine (mem_horn_iff _ _).2 fun hu => hτ ?_
      obtain ⟨j, hj⟩ : Fin.last (n + 1) ∈ Set.range (stdSimplex.asOrderHom z.1.1) :=
        ((Set.eq_univ_iff_forall.1 hu (Fin.last _)).resolve_right fun h => hi h.symm)
      refine ht.mem_range _ (T.map (SimplexCategory.const ⦋0⦌ k.unop j).op z.1.2) ?_
      refine (NatTrans.naturality_apply t _ _).trans ((congrArg (X.map _) z.2).symm.trans
        ((NatTrans.naturality_apply τ _ _).symm.trans
          (Eq.trans (congrArg (τ.app _) ?_) (NatTrans.naturality_apply τ _ _))))
      exact stdSimplex.ext _ _ fun _ => hj
    let L : (matchedPairs τ t : SSet.{u}) ⟶ (Λ[n + 1, i] : SSet.{u}) :=
      Subcomplex.lift ((matchedPairs τ t).ι ≫ fst _ _) (by
        rintro k _ ⟨z, rfl⟩
        exact hz z)
    have hL : (L ≫ σ₀) ≫ proj t p = ((matchedPairs τ t).ι ≫ snd _ _) ≫ t := by
      rw [Category.assoc, h]
      refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun z => ?_
      exact z.2
    exact ⟨lift _ (valueMap_comp (L ≫ σ₀) _ hL), ι_comp_lift _ _ h fun _ _ _ _ _ => rfl,
      lift_proj _ _⟩

/-- The family over a sieve is an inner fibration if the given map is one. -/
theorem innerFibration_proj (hp : InnerFibration p) : InnerFibration (proj t p) := by
  rw [innerFibration_iff]
  rintro _ _ _ @⟨n, i, h0, hn⟩
  refine ⟨fun {σ₀ τ} sq => ?_⟩
  obtain ⟨σ, h₁, h₂⟩ := ht.exists_horn_lift (ne_of_lt hn) σ₀ τ sq.w fun v τ₀ _ _ hv => by
    have := hp.mem _ (horn_ι_mem_innerHornInclusions h0 hn)
    have sq : CommSq v Λ[n + 2, i].ι p τ₀ := ⟨hv⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  exact ⟨⟨⟨σ, h₁, h₂⟩⟩⟩

/-- An edge of the family is coCartesian if it is so in `Y`, in case it lies there. -/
theorem isCoCartesianEdge_proj {e : (sectionFamily t p) _⦋1⦌}
    (he : ∀ y, (ht.ofValue p).app _ y = e → IsCoCartesianEdge p y) :
    IsCoCartesianEdge (proj t p) e := by
  intro n σ₀ τ h hσ₀
  refine ht.exists_horn_lift Fin.last_pos.ne σ₀ τ h fun v τ₀ hv _ hvp => ?_
  refine he _ ?_ n v τ₀ hvp rfl
  rw [← NatTrans.comp_app_apply, hv, hσ₀]

/-- An edge of `X` lifts to a coCartesian edge of the family from any object over its source if it
lifts to `Y`, in case it lies in `T`. -/
theorem exists_lift (x : (sectionFamily t p) _⦋0⦌) (α : X _⦋1⦌)
    (hα : X.δ 1 α = (proj t p).app _ x)
    (hY : ∀ (x' : Y _⦋0⦌) (y : T _⦋1⦌), (ht.ofValue p).app _ x' = x → t.app _ y = α →
      T.δ 1 y = p.app _ x' → ∃ f : Y _⦋1⦌, Y.δ 1 f = x' ∧ p.app _ f = y ∧ IsCoCartesianEdge p f) :
    ∃ e : (sectionFamily t p) _⦋1⦌, (sectionFamily t p).δ 1 e = x ∧ (proj t p).app _ e = α ∧
      IsCoCartesianEdge (proj t p) e := by
  have sq := ht.isPullback_ofValue p
  by_cases hτ : ∃ y, t.app _ y = α
  · obtain ⟨y, rfl⟩ := hτ
    obtain ⟨x', hx, hxy⟩ := exists_app_of_isPullback sq x (T.δ 1 y)
      (hα.symm.trans (δ_naturality_apply t 1 y).symm)
    obtain ⟨f, hf, hfp, hfc⟩ := hY x' y hx rfl hxy.symm
    refine ⟨(ht.ofValue p).app _ f, ?_, congrArg (t.app _) hfp,
      ht.isCoCartesianEdge_proj fun f' hf' => ?_⟩
    · rw [← δ_naturality_apply, hf, hx]
    · obtain rfl : f' = f := app_ext_of_isPullback sq hf'
        (ht.injective (congrArg ((proj t p).app _) hf'))
      exact hfc
  · obtain ⟨σ, h₁, h₂⟩ := ht.exists_horn_lift (p := p) (n := 0) (i := 0) Fin.last_pos.ne
      (SSet.const x) (SSet.yonedaEquiv.symm α)
      (horn_one_zero_hom_ext (by
        refine Eq.trans ?_ (yonedaEquiv_symm_app_zero α).symm
        rw [hα, const_comp]
        exact const_app_vertex _ _))
      fun _ τ₀ _ hτ₀ _ => (hτ ⟨SSet.yonedaEquiv τ₀, by
        rw [← SSet.yonedaEquiv_comp, hτ₀, Equiv.apply_symm_apply]⟩).elim
    have hσ : (proj t p).app _ (SSet.yonedaEquiv σ) = α := by
      rw [← SSet.yonedaEquiv_comp, h₂, Equiv.apply_symm_apply]
    refine ⟨SSet.yonedaEquiv σ, ?_, hσ, ht.isCoCartesianEdge_proj fun y hy => ?_⟩
    · refine (δ_one_yonedaEquiv σ).trans ?_
      exact (congrArg (fun φ : (Λ[1, 0] : SSet.{u}) ⟶ _ => φ.app _ hornZeroVertex) h₁).trans
        (const_app_vertex _ _)
    · exact (hτ ⟨p.app _ y, (congrArg ((proj t p).app _) hy).trans hσ⟩).elim

end IsSieve

end InfinityCat
