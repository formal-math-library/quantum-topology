/-
The map of Roger and Yang on generalized curves that cross themselves.
-/
import Canon.Bridge.Proofs.RogerYang.SpanReduced
import Canon.Lemmas.FurtherTheory.RogerYang.Curling.ArcValue
import Canon.Lemmas.FurtherTheory.RogerYang.Curling.CurlingNumber
import Canon.Lemmas.FurtherTheory.RogerYang.Curling.LoopValue
import Canon.Lemmas.Skein.RogerYang.Classical.Assembly
import Canon.Lemmas.Skein.RogerYang.Classical.PointValues
import Canon.Lemmas.Skein.RogerYang.ClassicalLimit
import Canon.Published2.RogerYang.ClassicalEvaluation

/-!
# The sign of a generalized curve

Roger and Yang send a generalized curve `α` of a punctured surface to `(-1) ^ c(α) λ(α)`.  Here
`c(α)` is its curling number and `λ(α)` the product of the lambda lengths of its arcs and of
`2 cosh (ℓ / 2)` for its closed curves of length `ℓ`.  The evaluations of the classical limit are
determined by their values at curves without crossings, and they have the values of Roger and Yang
at all generalized curves.

## Main results

* `FurtherTheory.RogerYang.evaluation_unique`: at a point there is only one evaluation.
* `FurtherTheory.RogerYang.map_mk_eq_prod`: the value of a link from its bands.
* `FurtherTheory.RogerYang.map_mk_eq_neg_one_pow_mul`: the value of a generalized curve.
-/

open scoped Manifold ContDiff MatrixGroups
open UpperHalfPlane Set Teichmuller Skein Skein.FrameSign Skein.RogerYang
open Skein.RogerYang.Classical Published2.RogerYang

noncomputable section

namespace FurtherTheory.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {S : Type*} [TopologicalSpace S] {ι : S → Sbar}
  {genus n : ℕ} {o : Manifold.Orientation (𝓡 2) Sbar} {R : Type*} [CommRing R]
  {u : ((range ι)ᶜ : Set Sbar) → Rˣ} {ev : R →+* ℂ} {φ φ' : ClassicalLimit o R u →+* ℂ}
  {x : DecoratedSpace ι}

/-- **There is only one evaluation** at a point. -/
theorem evaluation_unique (hS : Surface.IsPuncturedSurface ι genus n)
    (h : IsClassicalEvaluation x ev φ) (h' : IsClassicalEvaluation x ev φ') : φ = φ' := by
  obtain ⟨e, he⟩ := ClassicalLimit.exists_linearEquiv_skeinModule o R u
  refine RingHom.ext fun b => ?_
  obtain ⟨y, rfl⟩ := e.symm.surjective b
  induction (Span.span_reduced_of_isPuncturedSurface o R 1 u hS ▸ Submodule.mem_top :
    y ∈ Submodule.span R (Span.reducedSet ι o R 1 u)) using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨L, p, q, c, a, hL, -, -, rfl⟩ := hy
    rw [← he, e.symm_apply_apply, h.2.2 L p q c a hL, h'.2.2 L p q c a hL]
  | zero => rw [map_zero, map_zero, map_zero]
  | add y z _ _ hy hz => rw [map_add, map_add, map_add, hy, hz]
  | smul r y _ hy =>
    rw [map_smul, Algebra.smul_def, map_mul, map_mul, hy, h.1, h'.1]

variable {j N : Sbar → EuclideanSpace ℝ (Fin 3)} {p : ℍ → S} {Γ : Subgroup SL(2, ℝ)}

/-- **The value of a link** is the product of the values of its bands. -/
theorem map_mk_eq_prod (hS : Surface.IsPuncturedSurface ι genus n)
    (h : IsClassicalEvaluation x ev φ) {hpA : IsFiniteAreaUniformization p}
    (hx : FiniteAreaSpace.mk p hpA = x.forget) (hN : Continuous N)
    (hinj : ∀ y, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j y))
    (htr : ∀ y, N y ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j y))
    (hτ : IsParallelization ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N))
    (hΓ : IsSpinGroup ι j N p Γ) {E : ∀ v, EndModel ι j N p Γ v (x.horocycleLength v : ℝ)}
    (hE : AreSigned E) {L : Link (range ι)ᶜ} {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ}
    {a : Fin m → ℝ × ℝ → Sbar × ℝ} (hL : IsLinkParam (range ι)ᶜ c a)
    (e : L.1 = bandSystemSet c a) :
    φ (ClassicalLimit.mk o R u L) =
      (∏ i, knotValue ι j N p Γ (c i)) * ∏ i, arcBandValue E (a i) := by
  have hι : Topology.IsEmbedding ι := hS.2.1.isEmbedding
  have : T2Space S := hι.t2Space
  obtain ⟨W, hW, hiso, hstack, hempty⟩ := exists_linkValue_of_bandValue (V := (range ι)ᶜ)
    (knotValue ι j N p Γ) (arcBandValue E) (knotValue_eq_of_reparam hΓ hι hτ)
    (arcBandValue_eq_of_reparam hι hS.2.2.1 hΓ hinj htr hτ) (knotValue_eq_of_family hΓ hι hτ)
    (arcBandValue_eq_of_family hι hS.2.2.1 hΓ hinj htr hτ)
  let := ev.toAlgebra
  obtain ⟨Φ, hΦ, hΦW⟩ := exists_addMonoidHom_of_linkValue o (u := u) (s := 1) ev (map_one ev) W hiso
    (fun _ _ _ h => linkValue_crossingTriple hS hτ hΓ E hW h)
    (fun v _ _ _ hv => by
      rw [h.2.1]
      exact linkValue_puncture hι hS.2.2.1 hΓ hinj htr hτ (fun v => (x.horocycleLength v).2) hW v hv)
    (fun _ _ h => linkValue_trivialLoopUnion hW hΓ hι hτ h)
    (fun _ _ _ h => linkValue_punctureLoopUnion hW hΓ hS hpA hτ h)
  obtain ⟨φ', hφ'⟩ := ClassicalLimit.exists_algHom o R u { Φ with map_smul' := hΦ }
    (fun α β => by
      change Φ _ = Φ _ * Φ _
      rw [hΦW, hΦW, hΦW, hstack]) (by
      change Φ _ = 1
      rw [hΦW, hempty])
  have hval : ∀ L, φ' (ClassicalLimit.mk o R u L) = W L := fun L => (hφ' L).trans (hΦW L)
  rw [evaluation_unique hS h (φ' := φ') ⟨φ'.commutes, h.2.1, fun L n m c a hL => ?_⟩]
  · exact (hval L).trans (hW L n m c a hL e)
  · refine (hval L).trans ((hW L n m c a hL.1 hL.2.1).trans ?_)
    exact congrArg₂ _ (Finset.prod_congr rfl fun i _ => knotValue_eq_loopValue hΓ hι hτ hN hx hL i)
      (Finset.prod_congr rfl fun k _ => arcBandValue_eq_arcValue_of_nonneg hS hΓ hx hinj htr hL k
        (hE.nonneg_of_isCrossingless hι hS.2.2.1 hΓ hinj htr hL k))

/-- **The value of a generalized curve.**  Let the generalized curve `γ` cross itself in double
points only.  An evaluation of the classical limit sends every link with vertical framing over `γ`
to `(-1) ^ c(γ) λ(γ)`: here `c(γ)` is the curling number, and `λ(γ)` is the product of the numbers
`2 cosh (ℓ / 2)` for the closed curves of length `ℓ` and of the lambda lengths of the arcs. -/
theorem map_mk_eq_neg_one_pow_mul (hS : Surface.IsPuncturedSurface ι genus n) (hn : 1 ≤ n)
    (h : IsClassicalEvaluation x ev φ) {γ : Multicurve (range ι)ᶜ}
    (hγ : IsGeneric (range ι)ᶜ γ.curve) {L : Link (range ι)ᶜ}
    {c : Fin γ.n → ℝ × ℝ → Sbar × ℝ} {a : Fin γ.m → ℝ × ℝ → Sbar × ℝ}
    (hL : IsLinkParam (range ι)ᶜ c a) (e : L.1 = bandSystemSet c a)
    (hc : ∀ i s t, |t| ≤ 1 → (c i (s, t)).1 = γ.curve (.inl i) s)
    (ha : ∀ i, ∀ q ∈ bandRect, (a i q).1 = γ.curve (.inr i) q.1) {f : Fin γ.n → C(Circle, S)}
    (hf : ∀ i (s : ℝ), ι (f i (Circle.exp (2 * Real.pi * s))) = γ.curve (.inl i) s)
    {r : Fin γ.m → ℝ} (hr : ∀ i, HasLambdaLength x (γ.curve (.inr i)) (r i)) :
    φ (ClassicalLimit.mk o R u L) = (-1) ^ γ.curlingNumber ι *
      (((∏ i, 2 * Real.cosh (FiniteAreaSpace.lengthFunction (f i) x.forget / 2)) * ∏ i, r i : ℝ) :
        ℂ) := by
  have hι := hS.2.1
  have : T2Space S := hι.isEmbedding.t2Space
  obtain ⟨p, hpA, j, N, D, Ψ, hx, hj, hN, hinj, htr, hτ, -, hD, hΨ, hΓ, ⟨E₀⟩⟩ :=
    exists_pointModels o hS hn x
  obtain ⟨E, hE⟩ := exists_areSigned hι.isEmbedding hS.2.2.1 hj hN hinj htr hD hΨ hΓ E₀
  rw [map_mk_eq_prod hS h hx hN hinj htr hτ hΓ hE hL e,
    Finset.prod_congr rfl fun i _ => hγ.knotValue_eq_neg_one_pow_mul hD hΨ hΓ hι hτ hN hx
      γ.isShadow hL (hc i) (hf i),
    Finset.prod_congr rfl fun i _ => hγ.arcBandValue_eq γ.isShadow hS hΓ hinj htr hx hE
      (IsLinkParam.single_rect hL i) (ha i) (hr i),
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum, Multicurve.curlingNumber, pow_add]
  push_cast
  ring

end FurtherTheory.RogerYang
