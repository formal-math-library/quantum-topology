/-
The map of Roger and Yang by its values at generalized curves.
-/
import Canon.Lemmas.FurtherTheory.Proofs.RogerYang.CrossinglessValue
import Canon.Skein.RogerYang.ClassicalLimit.Proofs.PlaneCurves

/-!
# The formula of Roger and Yang

Roger and Yang define their map on generators: a puncture goes to the length of its horocycle, and
a generalized curve `α` to `(-1) ^ c(α) λ(α)`, both as functions on decorated Teichmüller space.
Here `c(α)` is the curling number, and `λ(α)` is the product of the lambda lengths of the arcs of
`α` and of `2 cosh (ℓ / 2)` for its closed curves of length `ℓ`.

## Main results

* `FurtherTheory.RogerYang.exists_hasLambdaLength`: every arc of a link has a lambda length.
* `FurtherTheory.RogerYang.isClassicalMap_iff`: the map is given by this formula.
-/

open scoped Manifold ContDiff MatrixGroups
open Set Teichmuller Skein Skein.FrameSign Skein.RogerYang
open Skein.KRel Skein.RogerYang.Classical Published2.RogerYang

noncomputable section

universe v

namespace FurtherTheory.RogerYang

/-- Every arc of a link has a lambda length at every point of decorated Teichmüller space. -/
theorem exists_hasLambdaLength {Sbar : Type*} [TopologicalSpace Sbar]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]
    (o : Manifold.Orientation (𝓡 2) Sbar) {S : Type*} [TopologicalSpace S] {ι : S → Sbar}
    {g n : ℕ} (hS : Surface.IsPuncturedSurface ι g n) (hn : 1 ≤ n) (x : DecoratedSpace ι)
    {p q : ℕ} {c : Fin p → ℝ × ℝ → Sbar × ℝ} {a : Fin q → ℝ × ℝ → Sbar × ℝ}
    (h : IsLinkParam (range ι)ᶜ c a) (i : Fin q) :
    ∃ r : ℝ, HasLambdaLength x (fun t => (a i (t, 0)).1) r := by
  obtain ⟨p, hpA, j, N, D, Ψ, hx, hj, hN, hinj, htr, hτ, -, hD, hΨ, hΓ, ⟨E⟩⟩ :=
    exists_pointModels o hS hn x
  obtain ⟨u, hu⟩ := exists_isArcData (E := E) hS.2.1.isEmbedding hS.2.2.1 hΓ
    (IsLinkParam.single_rect h i)
  have hc : ContinuousOn (fun t => (a i (t, 0)).1) (Icc 0 1) :=
    (continuous_fst.comp_continuousOn (h.2.2.1 i).continuousOn).comp
      (continuous_id.prodMk continuous_const).continuousOn fun t ht => ⟨ht, by norm_num⟩
  obtain ⟨l, q₀, q₁, g₀, g₁, -, -, hl, hk, hg₀, hg₁, -, -, hl₀, hl₁⟩ :=
    hu.exists_cuspCoordinates hΓ.isUniformization hc
  exact ⟨_, p, hpA, l, q₀, q₁, g₀, g₁, hx, hl, hk, hg₀, hg₁, hl₀, hl₁, rfl⟩

/-- **The map of Roger and Yang is given by their formula.**  A homomorphism `Φ` from the classical
limit to the functions on decorated Teichmüller space is the map of Roger and Yang if and only if it
sends every puncture to the length of its horocycle and every generalized curve `γ` that crosses
itself in double points only to `(-1) ^ c(γ) λ(γ)`.  Here `c(γ)` is the curling number, and `λ(γ)`
is the product of the numbers `2 cosh (ℓ / 2)` for the closed curves of length `ℓ` and of the lambda
lengths of the arcs. -/
theorem isClassicalMap_iff {Sbar : Type v} [TopologicalSpace Sbar]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]
    {o : Manifold.Orientation (𝓡 2) Sbar} {U : TopologicalSpace.Opens Sbar} {g n : ℕ}
    (hU : Surface.IsPuncturedSurface (Subtype.val : U → Sbar) g n) (hn : 1 ≤ n)
    (hgn : 2 < 2 * g + n) {R : Type*} [CommRing R] {u : ↥(range (Subtype.val : U → Sbar))ᶜ → Rˣ}
    {ev : R →+* (DecoratedSpace (Subtype.val : U → Sbar) → ℂ)}
    {Φ : ClassicalLimit o R u →+* (DecoratedSpace (Subtype.val : U → Sbar) → ℂ)} :
    IsClassicalMap ev Φ ↔
      (∀ r, Φ (algebraMap R _ r) = ev r) ∧
      (∀ v x, Φ (algebraMap R _ (u v)) x = (x.horocycleLength ⟨v.1, v.2⟩ : ℝ)) ∧
      ∀ γ : Multicurve (range (Subtype.val : U → Sbar))ᶜ,
        IsGeneric (range (Subtype.val : U → Sbar))ᶜ γ.curve →
        ∀ x (f : Fin γ.n → C(Circle, U)) (l : Fin γ.m → ℝ),
          (∀ i (s : ℝ), (f i (Circle.exp (2 * Real.pi * s))).1 = γ.curve (.inl i) s) →
          (∀ i, HasLambdaLength x (γ.curve (.inr i)) (l i)) →
          Φ (ClassicalLimit.mk o R u γ.link) x = (-1) ^ γ.curlingNumber (Subtype.val : U → Sbar) *
            ((∏ i, 2 * Real.cosh (FiniteAreaSpace.lengthFunction (f i) x.forget / 2)) *
              ∏ i, l i : ℝ) := by
  constructor
  · refine fun h => ⟨fun r => funext fun x => (h x).1 r, fun v x => ((h x).1 _).trans ((h x).2.1 v),
      fun γ hγ x f l hf hl => ?_⟩
    have h' := (γ.isShadow.exists_isLift γ.finite).choose_spec.choose_spec
    exact map_mk_eq_neg_one_pow_mul hU hn (h x) hγ (h'.isLinkParam γ.isShadow) rfl
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) hf hl
  · rintro ⟨h₁, h₂, h₃⟩ x
    refine ⟨fun r => congrFun (h₁ r) x, fun v => ?_, fun L p q c a hL => ?_⟩
    · rw [← h₂ v x, h₁]
      rfl
    · have hγ := isGeneric_of_isCrossingless (γ := hL.multicurve) hL (fun _ _ => rfl)
        fun _ _ _ => rfl
      choose f hf using fun i => exists_circleMap hU.2.1.isEmbedding
        (hL.multicurve.isShadow.contMDiff i).continuous (hL.multicurve.isShadow.periodic i)
        fun s => not_not.1 (hL.multicurve.isShadow.notMem i s)
      choose l hl using exists_hasLambdaLength o hU hn x hL.1
      have hw := forgetsHeights_of_isPuncturedSurface o hU hn hgn u
      refine (congrArg (Φ · x) (hw.mk_eq_of_isCrossingless hL)).trans ?_
      rw [h₃ _ hγ x f l hf hl]
      exact (classicalValue_eq_neg_one_pow_mul o hU hn x (γ := hL.multicurve) hL (fun _ _ => rfl)
        (fun _ _ _ => rfl) hf hl).symm

end FurtherTheory.RogerYang
