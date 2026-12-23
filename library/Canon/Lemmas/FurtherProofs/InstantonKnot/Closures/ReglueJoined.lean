/-
Marked 3-manifolds that are cut along their surface and glued again are joined by moves.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.BoundsModTwo
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Duals
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.LabelExists
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.PushOff
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.ReglueCurve
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.ReglueSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SecondSurface

/-!
# Reglued manifolds are joined

Let a marked 3-manifold be cut along its surface and glued again after a diffeomorphism that fixes
the points of the curve. If the result has the surface and the grading of another marked manifold,
and its curve has the values of the other curve on all double covers that are trivial on the
surface, then the curves differ by a label, a knot beside the surface, and the two manifolds are
joined by moves.

## Main results

* `InstantonKnot.Marked.joined_change`: another surface, grading and curve in the same classes.
* `InstantonKnot.IsSmoothlyReglued.joined_of_isLabel`: regluing with a given label.
* `InstantonKnot.IsSmoothlyReglued.joined`: regluing with some label, off the grading.
-/

open scoped Manifold ContDiff
open Set Topology Function
open InstantonFloer.Admissible
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Union

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {θ θ' : Y → ℂ} {w κ : Set Y}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- A closed curve, with no condition on transversality. -/
theorem isTransverseCurve_neg_one (hw : IsTransverseCurve (𝓡 3) θ w) :
    IsTransverseCurve (𝓡 3) (fun _ => -1) w := by
  obtain ⟨n, c, h1, h2, h3, h4⟩ := hw
  exact ⟨n, c, h1, h2, h3, fun k t => ⟨(h4 k t).1, fun h => absurd h (by norm_num)⟩⟩

/-- Disjoint curves on which all double covers have the same values bound modulo two. -/
theorem boundsModTwo_symmDiff [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    (o : Manifold.Orientation (𝓡 3) Y) (hw : IsTransverseCurve (𝓡 3) θ w)
    (hκ : IsTransverseCurve (𝓡 3) θ' κ) (hd : Disjoint w κ)
    (h : ∀ ρ ε, HasSign ρ w ε → HasSign ρ κ ε) : BoundsModTwo (symmDiff w κ) := by
  rw [hd.symmDiff_eq_sup]
  refine boundsModTwo_of_forall_hasSign o (isTransverseCurve_union (isTransverseCurve_neg_one hw)
    (isTransverseCurve_neg_one hκ) hd) fun ρ => ?_
  obtain ⟨ε, hε⟩ := exists_hasSign hw ρ
  simpa using hε.union (h ρ ε hε) hd

end Union

namespace Marked

/-- Another surface, another grading and another curve in the same manifold. -/
def change (B : Marked) {θ η : B.Y → ℂ} {w : Set B.Y} (hθ : IsCircleMap θ)
    (hreg : ∀ y, θ y = 1 → Manifold.angularForm (𝓡 3) θ y ≠ 0) (hη : IsCircleMap η)
    (hw : IsTransverseCurve (𝓡 3) θ w) (ho : Odd (w ∩ {y | θ y = 1}).ncard) : Marked :=
  { B with
    surface := θ
    contMDiff_surface := hθ.contMDiff
    norm_surface := hθ.norm_eq_one
    regular_surface := hreg
    grading := η
    contMDiff_grading := hη.contMDiff
    norm_grading := hη.norm_eq_one
    curve := w
    isTransverseCurve := hw
    odd_ncard := ho }

/-- Marked manifolds whose classes correspond by a diffeomorphism are joined by a move. -/
theorem isMultiple_of_boundsModTwo {A B : Marked} (f : A.Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ B.Y)
    (hf : A.orientation.Preserves B.orientation f) (hg : A.genus = B.genus)
    (hs : SameClassOn univ A.surface (B.surface ∘ f))
    (hgr : SameClassOn univ A.grading (B.grading ∘ f))
    (hb : BoundsModTwo (symmDiff (f '' A.curve) B.curve)) : A.IsMultiple B := by
  refine ⟨f, 1, fun _ => -1, hf, hb, one_pos, ⟨⟨contMDiff_const, by simp⟩,
    .inl fun _ => by norm_num⟩, by simp [hg], ?_, hgr⟩
  simpa using (SameClassOn.const_mul (z := -1) (by simp) univ A.surface).symm.trans hs

/-- Changes of the surfaces and of the curve inside their classes are moves. -/
theorem joined_change {B : Marked} {θ η : B.Y → ℂ} {w : Set B.Y} (hθ : IsCircleMap θ)
    (hreg : ∀ y, θ y = 1 → Manifold.angularForm (𝓡 3) θ y ≠ 0) (hη : IsCircleMap η)
    (hw : IsTransverseCurve (𝓡 3) θ w) (ho : Odd (w ∩ {y | θ y = 1}).ncard)
    (hs : SameClassOn univ B.surface θ) (hg : SameClassOn univ B.grading η)
    (h : ∀ ρ ε, HasSign ρ w ε → HasSign ρ B.curve ε) : (B.change hθ hreg hη hw ho).Joined B := by
  obtain ⟨κ, h1, h2, h3, h4, h5⟩ := exists_curve_pushOff B.orientation
    ⟨B.contMDiff_surface, B.norm_surface⟩ B.isTransverseCurve B.odd_ncard hw
  have h6 : ∀ ρ ε, HasSign ρ κ ε → HasSign ρ B.curve ε := fun ρ ε hε => by
    obtain ⟨ε', hε'⟩ := exists_hasSign B.isTransverseCurve ρ
    rwa [hε.unique (h5 ρ ε' hε')]
  refine .trans _ (B.change ⟨B.contMDiff_surface, B.norm_surface⟩ B.regular_surface
    ⟨B.contMDiff_grading, B.norm_grading⟩ h1 h2) _ (.rel _ _ (.inl ?_)) (.rel _ _ (.inl ?_))
  · have h7 : BoundsModTwo (symmDiff (id '' w) κ) := by
      rw [image_id]
      exact boundsModTwo_symmDiff B.orientation hw h1 h4.symm fun ρ ε hε => h5 ρ ε (h ρ ε hε)
    exact isMultiple_of_boundsModTwo (.refl _ _ _) (fun y => B.orientation.preservesAt_id y) rfl
      hs.symm hg.symm h7
  · have h7 : BoundsModTwo (symmDiff (id '' κ) B.curve) := by
      rw [image_id]
      exact boundsModTwo_symmDiff B.orientation h1 B.isTransverseCurve h3 h6
    exact isMultiple_of_boundsModTwo (.refl _ _ _) (fun y => B.orientation.preservesAt_id y) rfl
      (.refl _ _) (.refl _ _) h7

end Marked

section Step

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S] {oS : Manifold.Orientation (𝓡 2) S}
  {f : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S} {A B : Marked} {u : S × ℝ → A.Y} {v : S × ℝ → B.Y} {Ψ : A.Y ≃ B.Y}
  {P : Set S} {g : ℕ} {e : S → ℂ} {θ : B.Y → ℂ}

/-- **One regluing with one label.** -/
theorem IsSmoothlyReglued.joined_of_isLabel (hS : Surface.IsOfType S g 0 0) (hg : 0 < g)
    (hA : A.genus = g) (hB : B.genus = g)
    (h : IsSmoothlyReglued A.orientation B.orientation u v f Ψ)
    (hu : (oS.prod Manifold3.realLine).Preserves A.orientation u) (hf : oS.Preserves oS f)
    (hdu : IsDual A.surface u) (hdv : IsDual θ v) (hθ : SameClassOn univ B.surface θ)
    (hP : u ⁻¹' A.curve = P ×ˢ univ) (hfP : ∀ p ∈ P, f p = p)
    (he : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ e) (hef : ∀ p, e (f p) = e p)
    (hgu : ∀ p t, A.grading (u (p, t)) = e p)
    (hgr : SameClassOn univ B.grading (A.grading ∘ Ψ.symm)) {η : Circle → S × ℝ}
    (hη : IsLabel P e η)
    (hs : (∀ p, e p ≠ 1) ∨ (IsConnected {p | e p = 1} ∧
      (∀ p, e p = 1 → p ∉ P ∧ f p = p ∧ mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e p ≠ 0) ∧
        Odd {z | e (η z).1 = 1}.ncard))
    (hχ : ∀ ρ ε, HasSign ρ (Ψ '' A.curve ∪ v '' range η) ε → HasSign ρ B.curve ε) :
    A.Joined B := by
  obtain ⟨θ', h1, h2, h3, -⟩ := exists_isDual h.isOpenEmbedding_target h.isLocalDiffeomorph_target
    one_pos
  obtain ⟨h4, h5, h6⟩ := h.isTransverseCurve h2 h3 hdu h1 A.isTransverseCurve hP hfP
  obtain ⟨h7, h8, -⟩ := hη.isTransverseCurve_union h.isOpenEmbedding_target
    h.isLocalDiffeomorph_target h1 h4 h5
  have h9 : Odd ((Ψ '' A.curve ∪ v '' range η) ∩ {z | θ' z = 1}).ncard := by
    rw [h8, h6]
    exact A.odd_ncard
  have h10 := h.isCircleMap_comp_symm ⟨A.contMDiff_grading, A.norm_grading⟩ hef hgu
  refine .trans _ (B.change h2 h3 h10 h7 h9) _ (.rel _ _ (.inr (.inl ?_)))
    (Marked.joined_change h2 h3 h10 h7 h9
      (hθ.trans (IsDual.sameClassOn h.isOpenEmbedding_target hdv h1)) hgr hχ)
  exact IsSmoothlyReglued.isBundleSum (B := B.change h2 h3 h10 h7 h9) hS hg hA hB h hu hf hdu h1 hP
    hfP he hef hη rfl hgu (h.comp_symm_apply hef hgu)
    (fun y _ => congrArg A.grading (Ψ.symm_apply_apply y)) hs

omit [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S] [T2Space S] in
/-- The curve crosses the middle of a collar in finitely many points. -/
theorem finite_of_preimage_curve (hdu : IsDual A.surface u) (hu : Injective u)
    (hP : u ⁻¹' A.curve = P ×ˢ univ) : P.Finite := by
  have h1 : (A.curve ∩ {y | A.surface y = 1}).Finite := finite_of_ncard_ne_zero fun h => by
    simpa [h] using A.odd_ncard
  refine (h1.preimage (hu.comp (Prod.mk_left_injective (0 : ℝ))).injOn).subset fun p hp => ?_
  have h2 : (p, (0 : ℝ)) ∈ u ⁻¹' A.curve := hP ▸ ⟨hp, trivial⟩
  exact ⟨h2, (hdu.eq_one_iff _).2 ⟨p, rfl⟩⟩

/-- The values of double covers on two curves differ by a character. -/
theorem exists_character {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {θ θ' : Y → ℂ} {w κ : Set Y}
    (hw : IsTransverseCurve (𝓡 3) θ w) (hκ : IsTransverseCurve (𝓡 3) θ' κ) :
    ∃ χ : PathTransport Y ℤˣ → ℤˣ, (∀ ρ ρ', χ (ρ.mul ρ') = χ ρ * χ ρ') ∧
      ∀ ρ ε, HasSign ρ w ε → HasSign ρ κ (ε * χ ρ) := by
  choose σ hσ using exists_hasSign hw
  choose σ' hσ' using exists_hasSign hκ
  refine ⟨fun ρ => σ ρ * σ' ρ, fun ρ ρ' => ?_, fun ρ ε hε => ?_⟩
  · beta_reduce
    rw [(hσ _).unique ((hσ ρ).mul (hσ ρ')), (hσ' _).unique ((hσ' ρ).mul (hσ' ρ'))]
    exact mul_mul_mul_comm _ _ _ _
  · rw [hε.unique (hσ ρ), ← mul_assoc, Int.units_mul_self, one_mul]
    exact hσ' ρ

/-- **Regluing off the grading.**  The curves need to agree only for the double covers that are
trivial on the surface. -/
theorem IsSmoothlyReglued.joined [ConnectedSpace S] (hS : Surface.IsOfType S g 0 0) (hg : 0 < g)
    (hA : A.genus = g) (hB : B.genus = g)
    (h : IsSmoothlyReglued A.orientation B.orientation u v f Ψ)
    (hu : (oS.prod Manifold3.realLine).Preserves A.orientation u) (hf : oS.Preserves oS f)
    (hdu : IsDual A.surface u) (hdv : IsDual θ v) (hθ : SameClassOn univ B.surface θ)
    (hP : u ⁻¹' A.curve = P ×ˢ univ) (hfP : ∀ p ∈ P, f p = p)
    (he : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ e) (hef : ∀ p, e (f p) = e p)
    (hgu : ∀ p t, A.grading (u (p, t)) = e p)
    (hgr : SameClassOn univ B.grading (A.grading ∘ Ψ.symm)) (hs : ∀ p, e p ≠ 1)
    {j : C(S, B.Y)} (hj : ∀ p, j p = v (p, 0))
    (hχ : ∀ ρ, (∀ c : C(Circle, S), ρ.toFun (FundamentalGroup.circleLoop (j.comp c)) = 1) →
      ∀ ε, HasSign ρ (Ψ '' A.curve) ε → HasSign ρ B.curve ε) : A.Joined B := by
  obtain ⟨θ', h1, h2, h3, -⟩ := exists_isDual h.isOpenEmbedding_target h.isLocalDiffeomorph_target
    one_pos
  obtain ⟨h4, h5, -⟩ := h.isTransverseCurve h2 h3 hdu h1 A.isTransverseCurve hP hfP
  obtain ⟨χ, h6, h7⟩ := exists_character h4 B.isTransverseCurve
  have hPf := finite_of_preimage_curve hdu h.isOpenEmbedding_source.injective hP
  obtain ⟨η, hη, h8⟩ := exists_isLabel j h6 (fun ρ hρ => by
    obtain ⟨ε, hε⟩ := exists_hasSign h4 ρ
    have := (h7 ρ ε hε).unique (hχ ρ hρ ε hε)
    simpa using this) hPf he (fun p => hgu p 0 ▸ A.norm_grading _) fun p hp => absurd hp (hs p)
  refine h.joined_of_isLabel hS hg hA hB hu hf hdu hdv hθ hP hfP he hef hgu hgr hη (.inl hs)
    fun ρ ε hε => ?_
  obtain ⟨ε', hε'⟩ := exists_hasSign h4 ρ
  have h9 := hη.hasSign h.isOpenEmbedding_target ρ
    (c := ⟨fun z => (η z).1, continuous_fst.comp hη.contMDiff.continuous⟩) (fun _ => rfl) hj
  rw [h8 ρ _ fun _ => rfl] at h9
  have h10 := hε'.union h9 (hη.isTransverseCurve_union h.isOpenEmbedding_target
    h.isLocalDiffeomorph_target h1 h4 h5).2.2
  rw [hε.unique h10]
  exact h7 ρ ε' hε'

end Step

end FurtherProofs.InstantonKnot
