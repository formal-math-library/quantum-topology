/-
Exactness at one slice of the surgery triangle from numbers of paths.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.PathCalculus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.ChainMaps
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Relation

/-!
# Exactness from numbers of paths

Two maps of Floer complexes are exact in the middle if there are paths with known numbers between
data which are joined from two halves in two ways.  The numbers of paths are additive up to
homotopy, and two reflections of the data turn their sum into a bijection.

## Main definitions

* `FurtherProofs.AdmissibleFloer.IsPathSystem D E S R`: numbers of paths between the data `S`.
* `FurtherProofs.InstantonKnot.Bordism.IsPathMap`: the numbers of paths on a bordism.

## Main results

* `FurtherProofs.AdmissibleFloer.range_eq_ker_of_eventually`: **exactness** from data which are
  joined in two orders.
* `FurtherProofs.InstantonKnot.Bordism.ComparisonLaws.isPathSystem`: the numbers of paths on a
  bordism are additive.
-/

noncomputable section

open Filter InstantonFloer.Admissible

namespace FurtherProofs.AdmissibleFloer

variable {V W U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U]

/-- Numbers of paths between data: `R p q a` says that a path from `p` to `q` has the number `a`.
Paths exist between the regular data `S`, and up to homotopy the numbers are additive. -/
structure IsPathSystem (D : V →ₗ[ℂ] V) (E : W →ₗ[ℂ] W) {P : Type*} (S : Set P)
    (R : P → P → (V →ₗ[ℂ] W) → Prop) : Prop where
  exists_number {p q : P} : p ∈ S → q ∈ S → ∃ a, R p q a
  exists_add_sub_eq {p q s : P} {a b c : V →ₗ[ℂ] W} : R p q a → R q s b → R p s c →
    ∃ K, a + b - c = E ∘ₗ K - K ∘ₗ D

variable {D : V →ₗ[ℂ] V} {E : W →ₗ[ℂ] W} {F : U →ₗ[ℂ] U} {f : V →ₗ[ℂ] W} {g : W →ₗ[ℂ] U}
  {k : U →ₗ[ℂ] V} {h₁ : V →ₗ[ℂ] U} {c₁ : ℂ} {P : Type*} {S : Set P}
  {R : P → P → (W →ₗ[ℂ] W) → Prop}

/-- Sums of maps which are known up to homotopy. -/
theorem add_sub_eq_of_homotopic {a b c K L J G : V →ₗ[ℂ] W} (h : a + b - c = G ∘ₗ D - E ∘ₗ G) :
    a + E ∘ₗ K - K ∘ₗ D + (b + E ∘ₗ L - L ∘ₗ D) - (c + E ∘ₗ J - J ∘ₗ D) =
      E ∘ₗ (K + L - J - G) - (K + L - J - G) ∘ₗ D := by
  rw [eq_sub_of_add_eq (eq_add_of_sub_eq h)]
  simp only [LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_sub, LinearMap.sub_comp]
  abel

/-- **Exactness in the middle of a triangle** from paths and two reflections. -/
theorem range_eq_ker_of_isPathSystem [FiniteDimensional ℂ W] (hf : E ∘ₗ f = f ∘ₗ D)
    (hg : F ∘ₗ g = g ∘ₗ E) (hk : D ∘ₗ k = k ∘ₗ F) (hE : E ∘ₗ E = 0) (hc₁ : c₁ ≠ 0)
    (e₁ : F ∘ₗ h₁ + h₁ ∘ₗ D = c₁ • g ∘ₗ f) (hR : IsPathSystem E E S R) {x s t x' s' t' : P}
    (hs : s ∈ S) (hs' : s' ∈ S) (hx : x ∈ S) (hxx : R x x' 0)
    (hM : ∀ {a a' w}, R s t a → R s' t' a' → R s s' w →
      ∃ B K : W →ₗ[ℂ] W, Function.Bijective B ∧ a - a' - 2 • w = B + E ∘ₗ K - K ∘ₗ E)
    {χ χ' c c' : ℂ} (hcc : χ * c = χ' * c') {u v : W →ₗ[ℂ] V} (hu : R x s (χ • f ∘ₗ u))
    (hv : R s t (χ • f ∘ₗ v))
    (e₂ : D ∘ₗ (v + 2 • u) + (v + 2 • u) ∘ₗ E = c • k ∘ₗ g) {u' v' : U →ₗ[ℂ] W}
    (hu' : R x' s' (χ' • u' ∘ₗ g)) (hv' : R s' t' (χ' • v' ∘ₗ g))
    (e₃ : E ∘ₗ (v' + 2 • u') + (v' + 2 • u') ∘ₗ F = c' • f ∘ₗ k) :
    LinearMap.range (homologyMap f hf) = LinearMap.ker (homologyMap g hg) := by
  obtain ⟨w, hw⟩ := hR.exists_number hs hs'
  obtain ⟨z, hz⟩ := hR.exists_number hx hs'
  obtain ⟨K₁, h1⟩ := hR.exists_add_sub_eq hu hw hz
  obtain ⟨K₂, h2⟩ := hR.exists_add_sub_eq hxx hu' hz
  obtain ⟨B, K, hB, h3⟩ := hM hv hv' hw
  refine range_eq_ker_of_relation (h₂ := χ • (v + 2 • u)) (h₃ := χ' • (v' + 2 • u'))
    (c := χ * c) (K := K + 2 • (K₁ - K₂)) hf hg hE hc₁ e₁ hk ?_ ?_ hB ?_
  · rw [LinearMap.comp_smul, LinearMap.smul_comp, ← smul_add, e₂, smul_smul]
  · rw [LinearMap.comp_smul, LinearMap.smul_comp, ← smul_add, e₃, smul_smul, hcc]
  · have h4 : χ • f ∘ₗ (v + 2 • u) - χ' • (v' + 2 • u') ∘ₗ g =
        χ • f ∘ₗ v - χ' • v' ∘ₗ g - 2 • w + 2 • (χ • f ∘ₗ u + w - z - (0 + χ' • u' ∘ₗ g - z)) := by
      simp only [LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_smul, LinearMap.smul_comp,
        smul_add]
      module
    rw [LinearMap.comp_smul, LinearMap.smul_comp, h4, h3, h1, h2]
    simp only [LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_sub, LinearMap.sub_comp,
      LinearMap.comp_smul, LinearMap.smul_comp]
    module

/-- **Exactness in the middle of a triangle** from data which are joined in two orders.  Here
`X₁ m x` says that `x` is joined from the data of the first two bordisms on the `m`-th neck, and
`J n p d` says that `d` is joined from `p` and the data of the third one on the `n`-th neck. -/
theorem range_eq_ker_of_eventually [FiniteDimensional ℂ W] (hf : E ∘ₗ f = f ∘ₗ D)
    (hg : F ∘ₗ g = g ∘ₗ E) (hk : D ∘ₗ k = k ∘ₗ F) (hE : E ∘ₗ E = 0) (hc₁ : c₁ ≠ 0)
    (e₁ : F ∘ₗ h₁ + h₁ ∘ₗ D = c₁ • g ∘ₗ f) (hR : IsPathSystem E E S R) {T T' : P → P → Prop}
    (hM : ∀ {s t s' t' a a' w}, T s t → T' s' t' → R s t a → R s' t' a' → R s s' w →
      ∃ B K : W →ₗ[ℂ] W, Function.Bijective B ∧ a - a' - 2 • w = B + E ∘ₗ K - K ∘ₗ E)
    {P₁ P₂ ι : Type*} {l : Filter ι} [l.NeBot] {R₁ : P₁ → P₁ → (W →ₗ[ℂ] V) → Prop}
    {R₂ : P₂ → P₂ → (U →ₗ[ℂ] W) → Prop} {T₁ : P₁ → P₁ → Prop} {T₂ : P₂ → P₂ → Prop}
    {X₁ : ι → P₁ → Prop} {X₂ : ι → P₂ → Prop} {c : ℂ} {χ₁ χ₂ χ χ' : ι → ℂ}
    (hN : ∀ᶠ m in l, ∃ x s t u v, X₁ m x ∧ T₁ s t ∧ R₁ x s u ∧ R₁ s t v ∧
      D ∘ₗ (v + 2 • u) + (v + 2 • u) ∘ₗ E = (χ₁ m * c) • k ∘ₗ g)
    (hN' : ∀ᶠ n in l, ∃ x s t u v, X₂ n x ∧ T₂ s t ∧ R₂ x s u ∧ R₂ s t v ∧
      E ∘ₗ (v + 2 • u) + (v + 2 • u) ∘ₗ F = (χ₂ n * c) • f ∘ₗ k)
    {J : ι → P₁ → P → Prop} {J' : ι → P₂ → P → Prop}
    (hJ : ∀ {p q a}, R₁ p q a → ∀ᶠ n in l, (∃ d, J n p d) ∧ ∃ d, J n q d)
    (hJ' : ∀ {p q a}, R₂ p q a → ∀ᶠ m in l, (∃ d, J' m p d) ∧ ∃ d, J' m q d)
    (hU : ∀ {p q a}, R₁ p q a → ∀ᶠ n in l, ∀ d e, J n p d → J n q e →
      d ∈ S ∧ e ∈ S ∧ R d e (χ n • f ∘ₗ a))
    (hU' : ∀ {p q a}, R₂ p q a → ∀ᶠ m in l, ∀ d e, J' m p d → J' m q e →
      d ∈ S ∧ e ∈ S ∧ R d e (χ' m • a ∘ₗ g))
    (hT : ∀ {s t}, T₁ s t → ∀ᶠ n in l, ∀ d ∈ S, ∀ e, J n s d → J n t e → T d e)
    (hT' : ∀ {s t}, T₂ s t → ∀ᶠ m in l, ∀ d ∈ S, ∀ e, J' m s d → J' m t e → T' d e)
    (hV : ∀ᶠ m in l, ∀ᶠ n in l, ∀ᶠ n' in l, ∀ᶠ m' in l, ∀ x, ∀ d ∈ S, ∀ x', ∀ d' ∈ S, X₁ m x →
      J n x d → X₂ n' x' → J' m' x' d' → R d d' 0)
    (hW : k ≠ 0 → ∀ᶠ m in l, ∀ᶠ n in l, ∀ᶠ n' in l, ∀ᶠ m' in l, χ n * χ₁ m = χ' m' * χ₂ n') :
    LinearMap.range (homologyMap f hf) = LinearMap.ker (homologyMap g hg) := by
  have hW' : ∀ᶠ m in l, ∀ᶠ n in l, ∀ᶠ n' in l, ∀ᶠ m' in l,
      k = 0 ∨ χ n * χ₁ m = χ' m' * χ₂ n' := by
    by_cases hk0 : k = 0
    · exact .of_forall fun _ => .of_forall fun _ => .of_forall fun _ => .of_forall fun _ => .inl hk0
    · exact (hW hk0).mono fun _ h => h.mono fun _ h => h.mono fun _ h => h.mono fun _ => .inr
  obtain ⟨m, ⟨x, s, t, u, v, hx, hst, hu, hv, e₂⟩, hm, hm'⟩ := (hN.and (hV.and hW')).exists
  obtain ⟨n, ⟨⟨d, hd⟩, d₁, hd₁⟩, ⟨-, d₂, hd₂⟩, hu, hv, hst, hn, hn'⟩ :=
    ((hJ hu).and <| (hJ hv).and <| (hU hu).and <| (hU hv).and <| (hT hst).and <| hm.and hm').exists
  obtain ⟨n', ⟨x', s', t', u', v', hx', hst', hu', hv', e₃⟩, hm, hm'⟩ :=
    (hN'.and (hn.and hn')).exists
  obtain ⟨m', ⟨⟨d', hd'⟩, d₁', hd₁'⟩, ⟨-, d₂', hd₂'⟩, hu', hv', hst', hxx, hχ⟩ :=
    ((hJ' hu').and <| (hJ' hv').and <| (hU' hu').and <| (hU' hv').and <| (hT' hst').and <|
      hm.and hm').exists
  obtain ⟨h1, h2, h3⟩ := hu d d₁ hd hd₁
  obtain ⟨h0, h4, h5⟩ := hu' d' d₁' hd' hd₁'
  have h6 := hxx x d h1 x' d' h0 hx hd hx' hd'
  have h7 := fun {a a' w} => hM (a := a) (a' := a') (w := w) (hst d₁ h2 d₂ hd₁ hd₂)
    (hst' d₁' h4 d₂' hd₁' hd₂')
  rcases hχ with rfl | hχ
  · exact range_eq_ker_of_isPathSystem (c := 0) (c' := 0) hf hg hk hE hc₁ e₁ hR h2 h4 h1 h6 h7 (by
      rw [mul_zero, mul_zero]) h3 (hv d₁ d₂ hd₁ hd₂).2.2 (e₂.trans (by simp)) h5
        (hv' d₁' d₂' hd₁' hd₂').2.2 (e₃.trans (by simp))
  · exact range_eq_ker_of_isPathSystem hf hg hk hE hc₁ e₁ hR h2 h4 h1 h6 h7
      (by rw [← mul_assoc, hχ, mul_assoc]) h3 (hv d₁ d₂ hd₁ hd₂).2.2 e₂ h5
        (hv' d₁' d₂' hd₁' hd₂').2.2 e₃

end FurtherProofs.AdmissibleFloer

namespace FurtherProofs.InstantonKnot

open scoped Manifold ContDiff
open AdmissibleFloer Manifold FurtherProofs.PropertyP

namespace Entries

variable {N N' : FloerSlice} (a b : Entries (fun _ : Unit => N) fun _ : Unit => N')

theorem chainMap_add : (a + b).chainMap = a.chainMap + b.chainMap :=
  Finsupp.lhom_ext fun s z => Finsupp.ext fun t => by
    simp [chainMap, mapOfMatrix_single_apply, mul_add]

theorem chainMap_smul (c : ℂ) : (c • a).chainMap = c • a.chainMap :=
  Finsupp.lhom_ext fun s z => Finsupp.ext fun t => by
    simp [chainMap, mapOfMatrix_single_apply, mul_left_comm]

theorem chainMap_sub : (a - b).chainMap = a.chainMap - b.chainMap :=
  Finsupp.lhom_ext fun s z => Finsupp.ext fun t => by
    simp [chainMap, mapOfMatrix_single_apply, mul_sub]

end Entries

namespace Bordism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {N N' : FloerSlice}
  {W : F.Ends (slice (fun _ : Unit => N) fun _ : Unit => N') (endSign Unit Unit)}
  {Q : Perturbation F} {o₀ : ∀ N : FloerSlice, N.datum.Signs} {r r' : Unit → ℕ}
  {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))}

/-- The map `f` is the number of a path from `p` to `q`, up to homotopy. -/
def IsPathMap (σ : SignSystem W Q o₀ r r')
    (𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))) (p q : Family F Unit)
    (f : (N.Generator →₀ ℂ) →ₗ[ℂ] N'.Generator →₀ ℂ) : Prop :=
  ∃ a, IsPathNumber σ 𝒟 p q a ∧ ∃ K, f =
    a.chainMap + N'.orientation.differential ∘ₗ K - K ∘ₗ N.orientation.differential

/-- **The numbers of paths on a bordism** with one end on each side. -/
theorem ComparisonLaws.isPathSystem {σ : SignSystem W Q o₀ r r'} (h : ComparisonLaws σ 𝒟) :
    IsPathSystem N.orientation.differential N'.orientation.differential
      {p | p.IsRegularIn W Q 𝒟 0} (IsPathMap σ 𝒟) where
  exists_number hp hq := by
    obtain ⟨a, ha⟩ := h.exists_isPathNumber hp hq
    exact ⟨_, a, ha, 0, rfl⟩
  exists_add_sub_eq := by
    rintro p q s _ _ _ ⟨a, ha, K, rfl⟩ ⟨b, hb, L, rfl⟩ ⟨c, hc, J, rfl⟩
    obtain ⟨G, hG⟩ := h.exists_add_sub_eq ha hb hc
    refine ⟨K + L - J - G.chainMap, add_sub_eq_of_homotopic ?_⟩
    rw [← Entries.chainMap_differentialRight, ← Entries.chainMap_differentialLeft,
      ← Entries.chainMap_sub, ← Entries.chainMap_add, ← Entries.chainMap_sub, hG]

end Bordism

end FurtherProofs.InstantonKnot
