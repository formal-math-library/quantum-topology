/-
The relation of the triangle from paths of data and two reflections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.DataImages
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Frame

/-!
# The relation of the triangle from two reflections

The numbers of paths between data are additive up to homotopy, so they depend on the ends of the
path alone.  Two reflections turn the numbers of certain paths into their negatives.  Then the
number of a path from `g` to its image for the first reflection and that of a path from `g'` to its
image for the second one differ by twice the numbers of paths from `g` to `g'` and from `p'` to `p`,
up to the numbers of paths from `p` and `p'` to their images.

## Main results

* `FurtherProofs.AdmissibleFloer.IsPathSystem.exists_eq_of_reflections`: the relation.
* `FurtherProofs.InstantonKnot.Bordism.ComparisonLaws.exists_eq_of_reflections`: the relation for
  data on a bordism.
* `FurtherProofs.InstantonKnot.Bordism.ComparisonLaws.isPathMap_zero`: the number of a path which
  stays at one place is zero.
* `FurtherProofs.InstantonKnot.Entries.bijective_of_reflections`: the difference is bijective if
  the matrices of the last three paths are triangular.
-/

noncomputable section

open Function Set FurtherProofs.AdmissibleFloer
open scoped Manifold ContDiff Quaternion
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.AdmissibleFloer

/-- **Paths and two reflections.**  The first reflection maps `p` and `g` to `q` and `k`, the second
one maps `p'` and `g'` to `q'` and `k'`. -/
theorem IsPathSystem.exists_eq_of_reflections {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {D : V →ₗ[ℂ] V} {E : W →ₗ[ℂ] W} {P : Type*} {S : Set P}
    {R : P → P → (V →ₗ[ℂ] W) → Prop} (hR : IsPathSystem D E S R) {g k p q g' k' p' q' : P}
    (hk : k ∈ S) (hp : p ∈ S) (hg : g ∈ S) (hk' : k' ∈ S) (hp' : p' ∈ S)
    (h : ∃ a, R p g a ∧ R q k (-a)) (h' : ∃ a, R p' g' a ∧ R q' k' (-a)) {a a' b c c' w : V →ₗ[ℂ] W}
    (hw : R g g' w) (ha : R g k a) (ha' : R g' k' a') (hb : R p' p b) (hc : R p q c)
    (hc' : R p' q' c') : ∃ L, a - a' - 2 • w = 2 • b + c - c' + (E ∘ₗ L - L ∘ₗ D) := by
  obtain ⟨u, hu, hu₁⟩ := h
  obtain ⟨u', hu', hu₁'⟩ := h'
  obtain ⟨v, hv⟩ := hR.exists_number hp hk
  obtain ⟨v', hv'⟩ := hR.exists_number hp' hk'
  obtain ⟨t, ht⟩ := hR.exists_number hp' hg
  obtain ⟨L₁, h1⟩ := hR.exists_add_sub_eq hu ha hv
  obtain ⟨L₂, h2⟩ := hR.exists_add_sub_eq hc hu₁ hv
  obtain ⟨L₃, h3⟩ := hR.exists_add_sub_eq hu' ha' hv'
  obtain ⟨L₄, h4⟩ := hR.exists_add_sub_eq hc' hu₁' hv'
  obtain ⟨L₅, h5⟩ := hR.exists_add_sub_eq hb hu ht
  obtain ⟨L₆, h6⟩ := hR.exists_add_sub_eq ht hw hu'
  refine ⟨L₁ - L₂ - (L₃ - L₄) - 2 • (L₅ + L₆), ?_⟩
  simp only [LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_sub, LinearMap.sub_comp,
    LinearMap.comp_smul, LinearMap.smul_comp]
  linear_combination (norm := module) h1 - h2 - (h3 - h4) - (2 : ℕ) • (h5 + h6)

private theorem eq_add_comp_zero {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] (D : V →ₗ[ℂ] V) (E : W →ₗ[ℂ] W) (f : V →ₗ[ℂ] W) : f = f + E ∘ₗ 0 - 0 ∘ₗ D := by
  rw [LinearMap.comp_zero, LinearMap.zero_comp, add_zero, sub_zero]

/-- Maps whose double is homotopic to them are homotopic to zero. -/
private theorem zero_eq_add_comp {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] {D : V →ₗ[ℂ] V} {E : W →ₗ[ℂ] W} {f a K L : V →ₗ[ℂ] W}
    (h : f + f - f = E ∘ₗ L - L ∘ₗ D) (h' : f = a + E ∘ₗ K - K ∘ₗ D) :
    0 = a + E ∘ₗ (K - L) - (K - L) ∘ₗ D := by
  rw [LinearMap.comp_sub, LinearMap.sub_comp]
  linear_combination (norm := module) h' - h

end FurtherProofs.AdmissibleFloer

namespace FurtherProofs.InstantonKnot

/-- **Triangular matrices.**  The matrix `b` has entries on the diagonal, all others and those of
`c` and `c'` go down with `e`. -/
theorem Entries.bijective_of_reflections {N : FloerSlice} (e : N.Generator → ℝ)
    {b c c' : Entries (fun _ : Unit => N) fun _ : Unit => N} (hb : ∀ x, b x x ≠ 0)
    (hbe : ∀ x y, x ≠ y → e (x ()) ≤ e (y ()) → b x y = 0)
    (hc : ∀ x y, e (x ()) ≤ e (y ()) → c x y = 0)
    (hc' : ∀ x y, e (x ()) ≤ e (y ()) → c' x y = 0) :
    Bijective ⇑(2 • b.chainMap + c.chainMap - c'.chainMap) := by
  rw [← Nat.cast_smul_eq_nsmul ℂ, ← chainMap_smul, ← chainMap_add, ← chainMap_sub]
  refine bijective_mapOfMatrix e (fun s => ?_) fun s t hst he => ?_
  · have h1 := hc (fun _ => s) (fun _ => s) le_rfl
    have h2 := hc' (fun _ => s) (fun _ => s) le_rfl
    simp [h1, h2, hb]
  · have h1 := hc (fun _ => s) (fun _ => t) he
    have h2 := hc' (fun _ => s) (fun _ => t) he
    have h3 := hbe (fun _ => s) (fun _ => t) (fun h => hst (congrFun h ())) he
    simp [h1, h2, h3]

namespace Bordism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {N N' : FloerSlice}
  {W : F.Ends (slice (fun _ : Unit => N) fun _ : Unit => N') (endSign Unit Unit)}
  {Q : Perturbation F} {o₀ : ∀ N : FloerSlice, N.datum.Signs} {r r' : Unit → ℕ}
  {σ : SignSystem W Q o₀ r r'} {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))}
  {𝒟' : Fin 2 → Set (T.Stretch × ((M → FormSpace) → M → FormSpace))}

/-- Paths in a larger set of data. -/
theorem IsPathMap.mono {p q : Family F Unit} {f : (N.Generator →₀ ℂ) →ₗ[ℂ] N'.Generator →₀ ℂ}
    (h : IsPathMap σ 𝒟 p q f) {𝒟₁ : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))}
    (h𝒟 : 𝒟 ⊆ 𝒟₁) : IsPathMap σ 𝒟₁ p q f := by
  obtain ⟨a, ⟨P, hP, h1⟩, h2⟩ := h
  exact ⟨a, ⟨P, ⟨⟨hP.toIsOver, fun l => h𝒟 (hP.mem l)⟩, hP.isRegularTo⟩, h1⟩, h2⟩

/-- **The path which stays at one place.** -/
theorem ComparisonLaws.isPathMap_zero (h : ComparisonLaws σ 𝒟) {p : Family F Unit}
    (hp : p.IsRegularIn W Q 𝒟 0) : IsPathMap σ 𝒟 p p 0 := by
  obtain ⟨f, hf⟩ := h.isPathSystem.exists_number hp hp
  obtain ⟨L, hL⟩ := h.isPathSystem.exists_add_sub_eq hf hf hf
  obtain ⟨a, ha, K, hK⟩ := hf
  exact ⟨a, ha, K - L, zero_eq_add_comp hL hK⟩

/-- **The relation of the triangle** for data on a bordism and two reflections.  The data `g'` and
`q` are the images of `g` and `p`. -/
theorem ComparisonLaws.exists_eq_of_reflections (h : ComparisonLaws σ 𝒟)
    (h' : ∀ l, ComparisonLaws σ (𝒟' l)) {i : Fin 2 → Equiv.Perm M}
    {U : Fin 2 → M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {C K : Fin 2 → Set M}
    (hi : ∀ l, F.IsSymmetry (fun _ : ℝ => i l) (fun _ => U l) (C l)) (hC : ∀ l, IsCompact (C l))
    (hs : ∀ l, ((hi l).isEquivalence 0 (hC l)).HasSign (-1)) (hCK : ∀ l, C l ⊆ interior (K l))
    (hQ : ∀ l, Disjoint Q.support (K l))
    (h𝒟 : ∀ l, ∀ z ∈ 𝒟' l, z ∈ 𝒟 ∧ F.IsTermOff (K l) z.2 ∧ (hi l).image z ∈ 𝒟)
    {g g' p q : Fin 2 → Family F Unit} (hg : ∀ l, (g l).IsRegularIn W Q (𝒟' l) 0)
    (hg' : ∀ l, ((g' l).metric (), (g' l).term ()) = (hi l).image ((g l).metric (), (g l).term ()))
    (hp : ∀ l, (p l).IsRegularIn W Q (𝒟' l) 0)
    (hq : ∀ l, ((q l).metric (), (q l).term ()) = (hi l).image ((p l).metric (), (p l).term ()))
    {a c : Fin 2 → (N.Generator →₀ ℂ) →ₗ[ℂ] N'.Generator →₀ ℂ}
    {b w : (N.Generator →₀ ℂ) →ₗ[ℂ] N'.Generator →₀ ℂ}
    (ha : ∀ l, IsPathMap σ 𝒟 (g l) (g' l) (a l)) (hw : IsPathMap σ 𝒟 (g 0) (g 1) w)
    (hc : ∀ l, IsPathMap σ 𝒟 (p l) (q l) (c l)) (hb : IsPathMap σ 𝒟 (p 1) (p 0) b) :
    ∃ L, a 0 - a 1 - 2 • w = 2 • b + c 0 - c 1 +
      (N'.orientation.differential ∘ₗ L - L ∘ₗ N.orientation.differential) := by
  have h0 := h.isPathSystem
  have hm (l) {p : Family F Unit} (hp : p.IsRegularIn W Q (𝒟' l) 0) : p.IsRegularIn W Q 𝒟 0 :=
    ⟨⟨hp.toIsOver, fun l' => (h𝒟 l _ (hp.mem l')).1⟩, hp.isRegularTo⟩
  -- regular families with the given images
  have h1 {p q : Fin 2 → Family F Unit} (hp : ∀ l, (p l).IsRegularIn W Q (𝒟' l) 0)
      (hq : ∀ l, ((q l).metric (), (q l).term ()) = (hi l).image ((p l).metric (), (p l).term ())) :
      ∃ q' : Fin 2 → Family F Unit, (∀ l, (q' l).IsRegularIn W Q 𝒟 0) ∧
        (∀ l, ((q' l).metric (), (q' l).term ()) =
          (hi l).image ((p l).metric (), (p l).term ())) ∧
        ∀ l a, IsPathMap σ 𝒟 (p l) (q l) a → IsPathMap σ 𝒟 (p l) (q' l) a := by
    choose q' h1 h2 using fun l =>
      (hp l).exists_image (hC l) (hCK l) (hQ l) (hi l) fun z hz => (h𝒟 l z hz).2
    refine ⟨q', h1, fun l => h2 l (), fun l a => ?_⟩
    rintro ⟨a, ⟨P, hP, h3, h4, h5⟩, hK⟩
    have h6 := (hq l).trans (h2 l ()).symm
    refine ⟨a, ⟨P, hP, h3, fun t ht => (h4 t ht).mono fun m hm => ?_, h5⟩, hK⟩
    exact ⟨hm.1.trans (congrArg Prod.fst h6), hm.2.trans (congrArg Prod.snd h6)⟩
  obtain ⟨k, hk, hk', hgk⟩ := h1 hg hg'
  obtain ⟨k₁, hk₁, hk₁', hpk⟩ := h1 hp hq
  have h2 (l) : ∃ u, IsPathMap σ 𝒟 (p l) (g l) u ∧ IsPathMap σ 𝒟 (k₁ l) (k l) (-u) := by
    obtain ⟨u, hu⟩ := (h' l).exists_isPathNumber (hp l) (hg l)
    have h3 := hu.image (hC l) (hCK l) (hQ l) (hi l) (hs l) (fun z hz => (h𝒟 l z hz).2) (hk₁' l)
      (hk' l)
    obtain ⟨P, hP, h4⟩ := hu
    refine ⟨u.chainMap, ⟨u, ⟨P, ⟨⟨hP.toIsOver, fun l' => (h𝒟 l _ (hP.mem l')).1⟩, hP.isRegularTo⟩,
      h4⟩, 0, eq_add_comp_zero _ _ _⟩, _, h3, 0, Eq.trans ?_ (eq_add_comp_zero _ _ _)⟩
    refine Finsupp.lhom_ext fun s z => Finsupp.ext fun t => ?_
    simp [Entries.chainMap, mapOfMatrix_single_apply]
  exact h0.exists_eq_of_reflections (hk 0) (hm 0 (hp 0)) (hm 0 (hg 0)) (hk 1) (hm 1 (hp 1)) (h2 0)
    (h2 1) hw (hgk 0 _ (ha 0)) (hgk 1 _ (ha 1)) hb (hpk 0 _ (hc 0)) (hpk 1 _ (hc 1))

end Bordism

end FurtherProofs.InstantonKnot
