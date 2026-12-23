/-
The surgery triangle for other data.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.SliceIso
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SameClass
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.GradingLaws
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Law
import Canon.Lemmas.SingularHomology.UniverseCongr

/-!
# The surgery triangle for other data

The instanton homology does not depend on the data.  So an exact triangle for one choice of data
gives one for every other choice.

## Main results

* `FurtherProofs.InstantonKnot.ExactTriangle.of_diffeomorph`: the triangle for other data, and
  for a manifold diffeomorphic to the second one.
-/

open scoped Manifold ContDiff
open Set Module InstantonFloer.Admissible
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- An isomorphism that keeps both parts of a module has an inverse that keeps them. -/
private theorem mem_iff_of_isCompl {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F]
    [Module ℂ F] {P : ZMod 2 → Submodule ℂ E} {Q : ZMod 2 → Submodule ℂ F}
    (hP : IsCompl (P 0) (P 1)) (hQ : IsCompl (Q 0) (Q 1)) (e : E ≃ₗ[ℂ] F)
    (he : ∀ q, ∀ x ∈ P q, e x ∈ Q q) (q : ZMod 2) {x : E} : e x ∈ Q q ↔ x ∈ P q := by
  have h0 : ∀ q : ZMod 2, q = 0 ∨ q = 1 := by decide
  refine ⟨fun hx => ?_, he q x⟩
  obtain ⟨h1, h2⟩ : IsCompl (P q) (P (q + 1)) ∧ IsCompl (Q q) (Q (q + 1)) := by
    obtain rfl | rfl := h0 q
    exacts [⟨hP, hQ⟩, ⟨hP.symm, hQ.symm⟩]
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h1.sup_eq_top ▸ Submodule.mem_top (x := x))
  have h3 : e b ∈ Q q := by
    rw [map_add] at hx
    exact (Submodule.add_mem_iff_right _ (he q a ha)).1 hx
  have h4 := Submodule.disjoint_def.1 h2.disjoint _ h3 (he _ b hb)
  rwa [e.map_eq_zero_iff.1 h4, add_zero]

/-- Exactness of maps between isomorphic modules. -/
private theorem range_eq_ker_conj {E₁ E₂ E₃ F₁ F₂ F₃ : Type*} [AddCommGroup E₁] [Module ℂ E₁]
    [AddCommGroup E₂] [Module ℂ E₂] [AddCommGroup E₃] [Module ℂ E₃] [AddCommGroup F₁] [Module ℂ F₁]
    [AddCommGroup F₂] [Module ℂ F₂] [AddCommGroup F₃] [Module ℂ F₃] (u : E₁ ≃ₗ[ℂ] F₁)
    (v : E₂ ≃ₗ[ℂ] F₂) (w : E₃ ≃ₗ[ℂ] F₃) {g : F₁ →ₗ[ℂ] F₂} {h : F₂ →ₗ[ℂ] F₃}
    (e : LinearMap.range g = LinearMap.ker h) :
    LinearMap.range (v.symm.toLinearMap ∘ₗ g ∘ₗ u.toLinearMap) =
      LinearMap.ker (w.symm.toLinearMap ∘ₗ h ∘ₗ v.toLinearMap) :=
  (LinearMap.exact_iff.1 ((Function.Exact.iff_of_ladder_linearEquiv (e₁ := u) (e₂ := v) (e₃ := w)
    (by ext; simp) (by ext; simp)).1 (LinearMap.exact_iff.2 e.symm))).symm

variable {A B B₁ C : Marked} {κ : ℝ × ℂ → A.Y} {f : A.Y → B.Y} {f₁ : A.Y → B₁.Y} {f' : A.Y → C.Y}

/-- **The surgery triangle for other data.**  The second manifold may be replaced by a diffeomorphic
one, if the diffeomorphism is that of the exteriors. -/
theorem ExactTriangle.of_diffeomorph (L : BasicLaws) (G : GradingLaws) (φ : B.Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ B₁.Y)
    (hφ : B.orientation.Preserves B₁.orientation φ)
    (hc : BoundsModTwo (symmDiff (φ '' B.curve) B₁.curve))
    (hf : ∀ y ∉ solidTorus κ, f₁ y = φ (f y)) {a₁ : FloerData A.orientation A.curve}
    {d₁ : OrientationData a₁} {b₁ : FloerData B₁.orientation B₁.curve} {d₁' : OrientationData b₁}
    {c₁ : FloerData C.orientation C.curve} {d₁'' : OrientationData c₁}
    (T : ExactTriangle κ f₁ f' d₁ d₁' d₁'') {a : FloerData A.orientation A.curve}
    (d : OrientationData a) {b : FloerData B.orientation B.curve} (d' : OrientationData b)
    {c : FloerData C.orientation C.curve} (d'' : OrientationData c) :
    Nonempty (ExactTriangle κ f f' d d' d'') := by
  have hid (M : Marked) :
      BoundsModTwo (symmDiff (Diffeomorph.refl (𝓡 3) M.Y ∞ '' M.curve) M.curve) := by
    simpa using boundsModTwo_empty
  obtain ⟨u, hu, hu', hu''⟩ := G.exists_equiv_of_diffeomorph (.refl _ A.Y _) (.id _) (hid A) d d₁
  obtain ⟨v, hv, hv', hv''⟩ := G.exists_equiv_of_diffeomorph φ hφ hc d' d₁'
  obtain ⟨w, hw, hw', hw''⟩ :=
    G.exists_equiv_of_diffeomorph (.refl _ C.Y _) (.id _) (hid C) d'' d₁''
  have hb : B.betti = B₁.betti :=
    (AlgebraicTopology.singularHomologyCongr ℤ φ.toHomeomorph 1).finrank_eq
  refine ⟨{
    fst := v.symm.toLinearMap ∘ₗ T.fst ∘ₗ u.toLinearMap
    snd := w.symm.toLinearMap ∘ₗ T.snd ∘ₗ v.toLinearMap
    thd := u.symm.toLinearMap ∘ₗ T.thd ∘ₗ w.toLinearMap
    range_fst := range_eq_ker_conj u v w T.range_fst
    range_snd := range_eq_ker_conj v w u T.range_snd
    range_thd := range_eq_ker_conj w u v T.range_thd
    fst_muPoint := fun x => v.injective (by simp [hu', hv', T.fst_muPoint])
    snd_muPoint := fun x => w.injective (by simp [hv', hw', T.snd_muPoint])
    thd_muPoint := fun x => u.injective (by simp [hu', hw', T.thd_muPoint])
    mu := fun {θ θ' θ''} hθ hθ' hθ'' h h' => ?_
    degree := T.degree
    mem_parityPart := fun {ε ε' ε''} hε hε' hε'' p => ?_
    degree_of_betti_fst := hb ▸ T.degree_of_betti_fst
    degree_of_betti_snd := hb ▸ T.degree_of_betti_snd
    degree_of_betti_thd := T.degree_of_betti_thd }⟩
  · have h0 : (θ' ∘ φ.symm) ∘ φ = θ' := funext fun y => congrArg θ' (φ.symm_apply_apply y)
    have hθ₁ : IsCircleMap (θ' ∘ φ.symm) :=
      ⟨hθ'.contMDiff.comp φ.symm.contMDiff, fun y => hθ'.norm_eq_one _⟩
    obtain ⟨h1, h2, h3⟩ := T.mu hθ hθ₁ hθ'' (h.congr (fun _ _ => rfl) fun y hy => by
      simp [hf y hy]) h'
    have hu (x) : u (d.muOfMap θ x) = d₁.muOfMap θ (u x) := hu θ hθ x
    have hv (x) : v (d'.muOfMap θ' x) = d₁'.muOfMap (θ' ∘ φ.symm) (v x) := by rw [← hv _ hθ₁, h0]
    have hw (x) : w (d''.muOfMap θ'' x) = d₁''.muOfMap θ'' (w x) := hw θ'' hθ'' x
    exact ⟨fun x => v.injective (by simp [hu, hv, h1]), fun x => w.injective (by simp [hv, hw, h2]),
      fun x => u.injective (by simp [hu, hw, h3])⟩
  · obtain ⟨ε₁, hε₁⟩ := G.exists_isCanonicalParity d₁
    obtain ⟨ε₁', hε₁'⟩ := G.exists_isCanonicalParity d₁'
    obtain ⟨ε₁'', hε₁''⟩ := G.exists_isCanonicalParity d₁''
    have hcompl {M : Marked} {m : FloerData M.orientation M.curve} {d : OrientationData m} {ε}
        (h : GaugeAnalysis.IsCanonicalParity d ε) := L.isCompl_parityPart d (G.isParity d h)
    obtain ⟨h1, h2, h3⟩ := T.mem_parityPart hε₁ hε₁' hε₁'' p
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · refine (mem_iff_of_isCompl (hcompl hε') (hcompl hε₁') v (hv'' _ _ hε' hε₁') _).1 ?_
      simpa using h1 _ (hu'' _ _ hε hε₁ _ _ hx)
    · refine (mem_iff_of_isCompl (hcompl hε'') (hcompl hε₁'') w (hw'' _ _ hε'' hε₁'') _).1 ?_
      simpa using h2 _ (hv'' _ _ hε' hε₁' _ _ hx)
    · refine (mem_iff_of_isCompl (hcompl hε) (hcompl hε₁) u (hu'' _ _ hε hε₁) _).1 ?_
      simpa using h3 _ (hw'' _ _ hε'' hε₁'' _ _ hx)

end FurtherProofs.InstantonKnot
