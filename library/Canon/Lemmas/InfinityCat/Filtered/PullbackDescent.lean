import Canon.Lemmas.InfinityCat.CompactObjects.EventuallySurjective
import Canon.Lemmas.InfinityCat.Filtered.PullbackColimit

/-!
# Descent of filtered colimits along pullback squares

If the corners `Y`, `Y₁` and `Y₂` of a pullback square of left fibrations over a base take a
cocone on a filtered diagram to a colimit, and both maps to the corner `Y₃` are surjective on
vertices, then `Y₃` takes the cocone to a colimit.  Indeed every path over the cocone ending at
a point `z` of `Y₃` lifts from its start to a path of `Y₂`, whose end lies over `z` and gives a
point of `Y`.  So the paths of `Y₁` map to those of `Y₃` by an eventually trivial map, and
triviality over the diagram descends along such a map.

## Main results

* `SSet.EventuallyTrivialAt.of_vertexLifts`: triviality in one dimension is local for squares
  through which the vertices lift.
* `SSet.Eventual.isWeakEquivalence_start_of_isPullback_of_surjective`: the descent.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace SSet

variable {A B K : SSet.{u}}

/-- A map is eventually trivial in a dimension if through each vertex of the target there is a
left fibration along which its base change is eventually trivial in that dimension. -/
theorem EventuallyTrivialAt.of_vertexLifts {n : ℕ} {p : A ⟶ B} {π : B ⟶ K}
    (h : ∀ (k : K _⦋0⦌) (x : Δ[0] ⟶ B), x ≫ π = const k →
      ∃ (A' P : SSet.{u}) (a : P ⟶ A') (b : P ⟶ A) (q : A' ⟶ B), IsPullback a b q p ∧
        leftFibrations q ∧ EventuallyTrivialAt a (q ≫ π) n ∧ ∃ y, y ≫ q = x) :
    EventuallyTrivialAt p π n := by
  intro k u v hu hv
  let c : Δ[0] ⟶ (Δ[n] : SSet.{u}) := const (stdSimplex.obj₀Equiv.symm 0)
  obtain ⟨A', P, a, b, q, sq, hq, ha, y, hy⟩ :=
    h k (c ≫ v) (by rw [Category.assoc, hv, comp_const])
  have := InfinityCat.leftAnodyne_vertexZero.{u} n _ hq
  have sq' : CommSq y c q v := ⟨hy⟩
  obtain ⟨k', e, H, U, hH, hH₀, hU, hU₀, w, hwi, hw⟩ :=
    ha k (sq.lift (∂Δ[n].ι ≫ sq'.lift) u (by rw [Category.assoc, sq'.fac_right, hu])) sq'.lift
      (sq.lift_fst _ _ _) (by rw [reassoc_of% sq'.fac_right, hv])
  refine ⟨k', e, H ≫ q, U ≫ b, by rw [Category.assoc, hH],
    by rw [reassoc_of% hH₀, sq'.fac_right], ?_, by rw [reassoc_of% hU₀, sq.lift_snd], w ≫ b,
    by rw [reassoc_of% hwi], ?_⟩
  · rw [Category.assoc, ← sq.w, reassoc_of% hU]
  · rw [Category.assoc, ← sq.w, reassoc_of% hw]

namespace Eventual

variable {Y Y₁ Y₂ Y₃ S : SSet.{u}} {p : Y ⟶ S} {p₁ : Y₁ ⟶ S} {p₂ : Y₂ ⟶ S} {p₃ : Y₃ ⟶ S}
  {h : K ⊗ Δ[1] ⟶ S}

/-- **Filtered colimits descend along surjective pullback squares.**  If three corners of a
pullback square of left fibrations over a base take a cocone on a filtered diagram to a colimit
and the two maps to the fourth are surjective on vertices, so does the fourth. -/
theorem isWeakEquivalence_start_of_isPullback_of_surjective [Quasicategory K] {α : Y ⟶ Y₁}
    {β : Y ⟶ Y₂} {a : Y₁ ⟶ Y₃} {b : Y₂ ⟶ Y₃} (sq : IsPullback α β a b) (ha : a ≫ p₃ = p₁)
    (hb : b ≫ p₃ = p₂) (hβ : β ≫ p₂ = p) (hal : leftFibrations a) (hbl : leftFibrations b)
    (hp₃ : leftFibrations p₃) (hsa : Function.Surjective (a.app (op ⦋0⦌)))
    (hsb : Function.Surjective (b.app (op ⦋0⦌))) {x : S _⦋0⦌} (hx : ι₁ ≫ h = const x)
    (hK : ∀ (A : SSet.{u}) [A.Finite] (s : A ⟶ K), ∃ (v : K _⦋0⦌) (H : A ⊗ Δ[1] ⟶ K),
      ι₀ ≫ H = s ∧ ι₁ ≫ H = const v)
    (hY : HigherCat.IsWeakEquivalence (pullback.fst
      (pullback.snd p (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h)) ι₀))
    (h₁ : HigherCat.IsWeakEquivalence (pullback.fst
      (pullback.snd p₁ (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h)) ι₀))
    (h₂ : HigherCat.IsWeakEquivalence (pullback.fst
      (pullback.snd p₂ (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h)) ι₀)) :
    HigherCat.IsWeakEquivalence (pullback.fst
      (pullback.snd p₃ (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h)) ι₀) := by
  have hp₁ : leftFibrations p₁ := ha ▸ hal.comp hp₃
  have hp₂ : leftFibrations p₂ := hb ▸ hbl.comp hp₃
  have hα : α ≫ p₁ = p := by rw [← ha, reassoc_of% sq.w, hb, hβ]
  have hβl : leftFibrations β := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq hal
  have hp : leftFibrations p := hβ ▸ hβl.comp hp₂
  refine isWeakEquivalence_start_of_eventuallyTrivial hp₃ hx hK fun z hz => ?_
  obtain ⟨y₁, hy₁⟩ := hsa z
  have hx₃ : ι₁ ≫ h = const (p₃.app _ z) := by rw [hz, hx]
  have hx₁ : ι₁ ≫ h = const (p₁.app _ y₁) := by rw [hx₃, ← hy₁, ← ha]; rfl
  have hπ₃ := leftFibrations_conePointsBase (h := h) hp₃ hx₃
  let A := conePointsMap (h := h) a ha hy₁
  have hAl : leftFibrations A := leftFibrations_conePointsMap a ha _ hal
  have tA : ∀ n, EventuallyTrivialAt A (conePointsBase p₃ h z) n := fun n =>
    EventuallyTrivialAt.of_vertexLifts fun k w _ => by
      -- the start of the path lifts to `Y₂`, and with it the path
      obtain ⟨s, hs⟩ := hsb (yonedaEquiv (ι₀ ≫ conePointsEval w))
      obtain ⟨L, hL, -⟩ := hbl.exists_homotopy_lift₀ (conePointsEval w) (const s)
        (by rw [const_comp, hs, ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply])
      obtain ⟨y₂, hy₂⟩ : ∃ y₂, ι₁ ≫ L = const y₂ :=
        ⟨yonedaEquiv (ι₁ ≫ L), by rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩
      have hbz : b.app _ y₂ = z := by
        have := congrArg (ι₁ ≫ ·) hL
        rw [reassoc_of% hy₂, ι₁_conePointsEval, const_comp] at this
        simpa [yonedaEquiv_const] using congrArg yonedaEquiv this
      let y := yonedaEquiv (sq.lift (const y₁ : (Δ[0] : SSet.{u}) ⟶ _) (const y₂)
        (by rw [const_comp, const_comp, hy₁, hbz]))
      have hy₁' : α.app _ y = y₁ := by
        rw [← yonedaEquiv_comp, sq.lift_fst, yonedaEquiv_const]
      have hy₂' : β.app _ y = y₂ := by
        rw [← yonedaEquiv_comp, sq.lift_snd, yonedaEquiv_const]
      have hx₂ : ι₁ ≫ h = const (p₂.app _ y₂) := by rw [hx₃, ← hbz, ← hb]; rfl
      have hxY : ι₁ ≫ h = const (p.app _ y) := by rw [hx₂, ← hy₂', ← hβ]; rfl
      refine ⟨_, _, conePointsMap (h := h) β hβ hy₂', conePointsMap α hα hy₁',
        conePointsMap b hb hbz, (isPullback_conePointsMap sq ha hb hα hβ _ _ _ _).flip,
        leftFibrations_conePointsMap b hb _ hbl, ?_,
        conePointsMk L (w ≫ conePointsBase p₃ h z)
          (by rw [← hb, reassoc_of% hL, conePointsEval_comp]) hy₂, conePoints_hom_ext ?_ ?_⟩
      · rw [conePointsMap_base]
        refine EventuallyTrivialAt.of_comp (leftFibrations_conePointsMap β hβ _ hβl)
          (leftFibrations_conePointsBase hp₂ hx₂) ?_
          (eventuallyTrivial_conePointsBase hp₂ hK h₂ _ hx₂ _)
        rw [conePointsMap_base]
        exact eventuallyTrivial_conePointsBase hp hK hY _ hxY _
      · rw [conePointsEval_map, conePointsEval_mk, hL]
      · rw [Category.assoc, conePointsMap_base, conePointsMk_base]
  have t₁ := eventuallyTrivial_conePointsBase hp₁ hK h₁ _ hx₁
  rw [← conePointsMap_base a ha hy₁] at t₁
  rintro (_ | n)
  · refine EventuallyTrivialAt.of_comp_left (fun k v _ => ?_) (t₁ 0)
    exact ⟨{ app := fun d => ↾fun y => absurd y.2 (by simp)
             naturality := fun d d' φ => ConcreteCategory.hom_ext _ _ fun y =>
              absurd y.2 (by simp) }, boundary.hom_ext₀⟩
  · exact EventuallyTrivialAt.succ_of_source hAl hπ₃ (tA 0) (tA n) (t₁ (n + 1))

end Eventual

end SSet
