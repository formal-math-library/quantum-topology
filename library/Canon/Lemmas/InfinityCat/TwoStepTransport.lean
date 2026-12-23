import Canon.Lemmas.InfinityCat.CartesianEquivalenceOver
import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Basic
import Canon.Lemmas.FurtherNotions.ModuleTensor.ToFibre
import Canon.Lemmas.FurtherNotions.ModuleTensor.TransportTrans

/-!
# Transport in two steps

Let `p : Z ⟶ N(C)` be a coCartesian fibration and `Z_A`, `Z_B` its restrictions along functors `a`
and `b` to `C`.  A functor `P` out of an equivalent of `Z_A` to an equivalent of `Z_B` that is
transport along a transformation `μ` from `a` to `b` after `r` is followed by transport to a fibre.
If the second transport is along a transformation `α`, then the composite is transport along the
composite of the two.

## Main results

* `InfinityCat.coCartesianArrowsOver.exists_lift_homotopy`
* `InfinityCat.exists_transport_of_two_steps`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open FurtherNotions (IsTransportToFibre)

namespace InfinityCat

/-- A homotopy of coCartesian edges over the values of a homotopy is a family of them. -/
theorem coCartesianArrowsOver.exists_lift_homotopy {X S W K : SSet.{u}} {p : X ⟶ S}
    (H : W ⊗ Δ[1] ⟶ S) (c : K ⟶ W) {h : K ⊗ Δ[1] ⟶ X} (hp : h ≫ p = c ▷ Δ[1] ≫ H)
    (hc : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h))) :
    ∃ σ : K ⟶ coCartesianArrowsOver p (MonoidalClosed.curry (lift (snd _ _) (fst _ _) ≫ H)),
      σ ≫ start _ _ = ι₀ ≫ h ∧ σ ≫ finish _ _ = ι₁ ≫ h := by
  have hβ : ∀ i : Fin 2, lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 K) ≫
      lift (snd Δ[1] K) (fst _ _) = lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) :=
    fun i => CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  obtain ⟨σ, -, hσ⟩ := exists_lift (p := p)
    (g := MonoidalClosed.curry (lift (snd _ _) (fst _ _) ≫ H)) c
    (lift (snd Δ[1] K) (fst _ _) ≫ h) (by
      rw [Category.assoc, hp, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
        ← Category.assoc, ← Category.assoc]
      congr 1) fun k => by
      rw [← Category.assoc, comp_lift, lift_fst, lift_snd]
      exact hc k
  refine ⟨σ, ?_, ?_⟩
  · rw [start, ← Category.assoc, hσ, curry_arrowEnd, reassoc_of% hβ 0]
    rfl
  · rw [finish, ← Category.assoc, hσ, curry_arrowEnd, reassoc_of% hβ 1]
    rfl

variable {J A B C : Type u} [Category.{0} J] [Category.{0} A] [Category.{0} B] [Category.{0} C]
  {k : J ⥤ A} {a : A ⥤ C} {r : A ⥤ B} {b : B ⥤ C} {μ : a ⟶ r ⋙ b} {x : B}
  {α : k ⋙ r ⟶ (Functor.const J).obj x}
  {Z ZJ ZA ZB D W T : SSet.{u}} {p : Z ⟶ nerve C} {pJ : ZJ ⟶ nerve J} {pA : ZA ⟶ nerve A}
  {pB : ZB ⟶ nerve B} {d : D ⟶ nerve J} {s : W ⟶ nerve A} {t : T ⟶ nerve B} {jJ : ZJ ⟶ ZA}
  {jA : ZA ⟶ Z} {jB : ZB ⟶ Z} {jD : D ⟶ W}

/-- **Transport along a transformation and then to a fibre is transport along the composite.** -/
theorem exists_transport_of_two_steps (hp : IsCoCartesianFibration p)
    (hJ : IsPullback jJ pJ pA (nerveMap k)) (hA : IsPullback jA pA p (nerveMap a)) (hjA : Mono jA)
    (hB : IsPullback jB pB p (nerveMap b)) (hD : IsPullback jD d s (nerveMap k))
    (hs : IsCoCartesianFibration s) (ht : IsCoCartesianFibration t) {mA : ZA ⟶ W} {mB : ZB ⟶ T}
    (hmA : IsEquivalenceOver pA s mA) (hmB : IsEquivalenceOver pB t mB) {P : W ⟶ T}
    (hP : P ≫ t = s ≫ nerveMap r)
    (hPμ : ∃ (v : coCartesianArrowsOver p
        (MonoidalClosed.curry (lift (snd _ _) (fst _ _) ≫ nerveHomotopy μ)) ⟶ ZA) (w : _ ⟶ ZB),
      v ≫ jA = coCartesianArrowsOver.start _ _ ∧ w ≫ jB = coCartesianArrowsOver.finish _ _ ∧
        AreNaturallyEquivalentOver t (v ≫ mA ≫ P) (w ≫ mB))
    {z : (nerve B) _⦋0⦌} (hz : nerveMap ((Functor.const J).obj x) = SSet.const z)
    {y : (nerve C) _⦋0⦌} (hy : (nerveMap b).app _ z = y) {Q : D ⟶ (fibre t z : SSet.{u})}
    (hQ : IsTransportToFibre t (d ▷ Δ[1] ≫ nerveHomotopy α) (jD ≫ P) Q) :
    ∃ θ : ZJ ⟶ D, θ ≫ jD = jJ ≫ mA ∧ IsEquivalenceOver pJ d θ ∧
      ∃ (i : ZJ ⟶ (fibre p y : SSet.{u})) (e : (fibre p y : SSet.{u}) ⟶ (fibre t z : SSet.{u})),
        IsTransportToFibre p (pJ ▷ Δ[1] ≫ nerveHomotopy (Functor.whiskerLeft k μ ≫
          Functor.whiskerRight α b)) (jJ ≫ jA) i ∧
        IsEquivalence e ∧ AreNaturallyEquivalent (θ ≫ Q) (i ≫ e) := by
  have hpA := hp.of_isPullback hA
  have hpB := hp.of_isPullback hB
  have := hp.1
  have := hpB.1
  have := ht.1
  have : Quasicategory (nerve B) := inferInstance
  -- the bar construction is the part of `Z` over `J`
  obtain ⟨θ, hθ, hθe⟩ := hmA.exists_baseChange hpA hs hJ hD
  -- first step
  obtain ⟨h₁, h₁p, h₁₀, h₁c⟩ := hp.exists_coCartesian_homotopy (jJ ≫ jA)
    (pJ ▷ Δ[1] ≫ nerveHomotopy (Functor.whiskerLeft k μ)) (by
      rw [ι₀_comp_assoc, ι₀_nerveHomotopy, Category.assoc, hA.w, hJ.w_assoc]
      rfl)
  obtain ⟨v, w, hv, hw, hvw⟩ := hPμ
  obtain ⟨σ, hσ₀, hσ₁⟩ := coCartesianArrowsOver.exists_lift_homotopy (nerveHomotopy μ)
    (pJ ≫ nerveMap k) (h := h₁) (by
      rw [h₁p, comp_whiskerRight, Category.assoc, nerveMap_whiskerRight_nerveHomotopy]) h₁c
  have hσv : σ ≫ v = jJ := by
    rw [← cancel_mono jA, Category.assoc, hv, hσ₀, h₁₀]
  have h₂ : AreNaturallyEquivalentOver t (θ ≫ jD ≫ P) ((σ ≫ w) ≫ mB) := by
    have := CatTransfer.areNaturallyEquivalentOver_comp_left σ hvw
    rw [← Category.assoc σ v, hσv, ← Category.assoc σ w, ← Category.assoc jJ, ← hθ,
      Category.assoc] at this
    exact this
  have hwB : (σ ≫ w) ≫ pB = pJ ≫ nerveMap (k ⋙ r) := by
    have h := CatTransfer.comp_eq_of_areNaturallyEquivalentOver h₂
    rw [Category.assoc, hmB.1, Category.assoc θ, Category.assoc jD, hP, hD.w_assoc,
      ← Category.assoc θ, hθe.1] at h
    exact h
  -- second step
  obtain ⟨Q', h₃⟩ := FurtherNotions.exists_isTransportToFibre (s := z) hpB (σ ≫ w)
    (H := pJ ▷ Δ[1] ≫ nerveHomotopy α)
    (by rw [ι₀_comp_assoc, ι₀_nerveHomotopy, hwB])
    (by rw [ι₁_comp_assoc, ι₁_nerveHomotopy, hz, comp_const])
  have h₄ := hQ.comp_left θ
  rw [← Category.assoc, ← comp_whiskerRight, hθe.1] at h₄
  have h₅ := h₄.areNaturallyEquivalent ht (h₃.comp_right mB hmB.1
    (CatTransfer.exists_inverse_preserving hpB ht hmB).2.1) h₂
  have : Quasicategory (fibre p y : SSet.{u}) := quasicategory_fibre p y
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback hB hy
  obtain ⟨G, hG, hG₀, hG₁, hGc⟩ := h₃
  obtain ⟨H, hH, hH₀, hH₁, hHc⟩ := FurtherNotions.exists_transport_trans hp (Functor.whiskerLeft k μ)
    (Functor.whiskerRight α b) pJ h₁p h₁c (b := G ≫ jB) (by
      rw [Category.assoc, hB.w, reassoc_of% hG, nerveHomotopy_whiskerRight]) (fun v => by
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback hp hB _).2 (hGc v)) (by
      rw [← Category.assoc, hG₀, Category.assoc, hw, hσ₁])
  refine ⟨θ, hθ, hθe, Q' ≫ e.hom, e.inv ≫ fibreMap mB hmB.1 z,
    ⟨H, hH, hH₀.trans h₁₀, ?_, hHc⟩, ?_, ?_⟩
  · rw [hH₁, reassoc_of% hG₁, Category.assoc, he]
  · exact (isEquivalence_of_isIso e.inv).comp (hmB.isEquivalence_fibreMap z)
  · rwa [Category.assoc, e.hom_inv_id_assoc]

end InfinityCat
