/-
Labels of generators by the values of a first Chern class, and triangles with a torsion corner.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.TopClass.TorsionTriangle
import Canon.Lemmas.FloerTheory.Invariance.Proofs.CollapseClasses
import Canon.Lemmas.FloerAnalysis.Stab.ModelTurns
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Turns

/-!
# Labels of generators

For a class of discs from a common point of two tori to itself the Maslov index less twice the
multiplicity at the basepoint is the value of the first Chern class of the structure of the point on
the periodic domain of the class.  The point has the label `κ` when this value is that of the class
`κ` of the surface along the part of the boundary on the first family.  The label is kept by discs,
and by triangles with a torsion generator of two families in the corner when the windings that the
domains of the two other corners have in common lie in the right span.

## Main definitions

* `FurtherProofs.FloerNaturality.HasLabel κ a b z x`: the point `x` has the label `κ`.

## Main results

* `FurtherProofs.FloerNaturality.HasLabel.of_class`: labels are kept by discs;
* `FurtherProofs.FloerNaturality.HasLabel.output`,
  `FurtherProofs.FloerNaturality.HasLabel.first`: labels along triangles.
-/

open Set Filter Function Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.HS FloerAnalysis.Stab Bruschlinsky
open FloerTheory.AbsoluteGrading (circleSum circleSum_cls)
open scoped Manifold

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g d : ℕ} {a b c : Fin d → Circle → S} {z : S} {κ κ' : H1 S}

/-- The common point `x` has the label `κ`: for each class of discs from it to itself the index less
twice the multiplicity at `z` is the value of `κ` along the turns round the first family. -/
def HasLabel (κ : H1 S) (a b : Fin d → Circle → S) (z : S) (x : SymmetricProductSpace S d) : Prop :=
  ∀ (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x) (μ : ℤ) (f : S → ℤ)
    (p : Fin d → ℤ) (ha : ∀ k, Continuous (a k)), IsMaslovIndex (range ∘ a) (range ∘ b) φ μ →
    IsDomain (range ∘ a) (range ∘ b) φ f → HasTurns a b f p → μ - 2 * f z = circleSum a ha p κ

section Discs

variable (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
include ha hb hab

/-- **Labels are kept by discs.** -/
theorem HasLabel.of_class {x y : SymmetricProductSpace S d}
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ b)) (h : HasLabel κ a b z x)
    (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y) : HasLabel κ a b z y := by
  intro γ μ f p hac hμ hf hp
  obtain ⟨ν, hν, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab φ
  obtain ⟨e, he⟩ := exists_isDomain φ
  obtain ⟨ψ, hψ, hψf⟩ := FloerTheory.exists_class_disc_sub_target ha hb hab hx hx hy
    ((isMaslovIndex_juxtapose ha hb hab hx hy hy hν hμ _).2 rfl) (isDomain_juxtapose hx hy hy he hf)
    hν he
  rw [add_sub_cancel_left] at hψ hψf
  exact h ψ μ f p hac hψ hψf hp

end Discs

omit [Nonempty S] in
/-- The turns of a domain that differs from a domain with other upper circles by one without turns
along the first family. -/
theorem HasTurns.eq_of_sub {f e e' : S → ℤ} {p q : Fin d → ℤ} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hc : IsCurveFamily c) (hab : Crosses a b) (hac : Crosses a c)
    (hf : HasTurns a b f p) (he : HasTurns a c e q)
    (he' : ∀ w, (∀ k, w ∉ range (b k)) → (∀ k, w ∉ range (c k)) → ∀ᶠ y in 𝓝 w, e' y = e' w)
    (h : ∀ w, (∀ k, w ∉ range (a k)) → (∀ k, w ∉ range (b k)) → (∀ k, w ∉ range (c k)) →
      f w = e w - e' w) : p = q := by
  funext k
  obtain ⟨t, hb', hc'⟩ := exists_angle_notMem_two hb ha hc hab hac k
  have hneg : Tendsto (fun ε : ℝ => -ε) (𝓝[>] 0) (𝓝 0) :=
    (continuous_neg.tendsto' 0 0 neg_zero).mono_left nhdsWithin_le_nhds
  have hev := (tendsto_sidePoint (a k) t).eventually (he' _ hb' hc')
  obtain ⟨ε, h₁, h₂, ⟨hp, hm⟩, ⟨hp', hm'⟩, h₃, h₄⟩ := ((hf k t hb').and <| (he k t hc').and <|
    (eventually_sidePoint_mem_offCurves ha hb hb').and <|
    (eventually_sidePoint_mem_offCurves ha hc hc').and <|
    (hev.filter_mono nhdsWithin_le_nhds).and (hneg.eventually hev)).exists
  have key : ∀ {w}, w ∈ offCurves (range ∘ a) (range ∘ b) → w ∈ offCurves (range ∘ a) (range ∘ c) →
      f w = e w - e' w := fun {w} h₁ h₂ =>
    h w (notMem_of_mem_offCurves h₁).1 (notMem_of_mem_offCurves h₁).2 (notMem_of_mem_offCurves h₂).2
  rw [key hp hp', key hm hm', h₃, h₄] at h₁
  omega

omit [RiemannSurface S] [Nonempty S] in
/-- The multiplicities of a class are the values of its domain. -/
private theorem isClassMultiplicity_iff {x y : SymmetricProductSpace S d}
    {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y} {f : S → ℤ}
    (hf : IsDomain (range ∘ a) (range ∘ b) φ f) {w : S} (ha : ∀ k, w ∉ range (a k))
    (hb : ∀ k, w ∉ range (b k)) {n : ℤ} :
    IsClassMultiplicity (range ∘ a) (range ∘ b) w φ n ↔ n = f w :=
  hf w (FloerTheory.mem_offCurves_of_notMem ha hb) n

section Triangles

variable (hS : _root_.Surface.IsOfType S g 0 0) (hd : 2 ≤ d ∨ (d = 1 ∧ g ≤ 1))
  (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
  (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
  (hae : ∀ k, Topology.IsEmbedding (a k)) (hbe : ∀ k, Topology.IsEmbedding (b k))
  (hce : ∀ k, Topology.IsEmbedding (c k))
  (hza : ∀ k, z ∉ range (a k)) (hzb : ∀ k, z ∉ range (b k)) (hzc : ∀ k, z ∉ range (c k))
  {x : ↥(torus (range ∘ a) ∩ torus (range ∘ b))} {θ : ↥(torus (range ∘ b) ∩ torus (range ∘ c))}
  {y : ↥(torus (range ∘ a) ∩ torus (range ∘ c))}
  (hθ : IsTorsionGenerator (range ∘ b) (range ∘ c) z θ)

include hS hd hb hc hbc hzb hzc hθ in
/-- Turns with sum zero are those of a loop at a torsion generator, and its index is twice its
multiplicity. -/
private theorem exists_loop_of_torsion {q r : Fin d → ℤ}
    (h : circleSum b hb.continuous q + circleSum c hc.continuous r = 0) :
    ∃ (η : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) θ.1 θ.1) (f : S → ℤ),
      IsDomain (range ∘ b) (range ∘ c) η f ∧ IsMaslovIndex (range ∘ b) (range ∘ c) η (2 * f z) ∧
      HasTurns b c f q ∧ HasTurns c b f r := by
  obtain ⟨η, hη⟩ := FloerTheory.TriangleEdges.exists_loop_of_combination hS hd hb hc θ.2 (p := q)
    (q := r) fun u => by
      simpa [circleSum_cls] using LinearMap.congr_fun h (cls u)
  obtain ⟨f, hf⟩ := exists_isDomain η
  obtain ⟨ν, hν, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex hb hc hbc η
  exact ⟨η, f, hf, hθ η ν (f z) hν ((isClassMultiplicity_iff hf hzb hzc).2 rfl) ▸ hν, hη f hf⟩

variable (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x.1 θ.1 y.1)
include hS hd ha hb hc hab hbc hac hae hbe hce hza hzb hzc hθ ψ

omit hae hce in
/-- A loop at the last corner of a triangle, with windings common to all three families, gives one
at the first corner with the same turns round the first family. -/
private theorem exists_loop_first {γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) y.1 y.1}
    {ν : ℤ} {e : S → ℤ} {p : Fin d → ℤ} (hν : IsMaslovIndex (range ∘ a) (range ∘ c) γ ν)
    (he : IsDomain (range ∘ a) (range ∘ c) γ e) (hp : HasTurns a c e p)
    (hL : circleSum a ha.continuous p ∈ windingSpan (range (range ∘ b))) :
    ∃ (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x.1 x.1) (μ : ℤ) (f : S → ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ b) φ μ ∧ IsDomain (range ∘ a) (range ∘ b) φ f ∧
        HasTurns a b f p ∧ μ - 2 * f z = ν - 2 * e z := by
  have := hS.compactSpace
  obtain ⟨p', r, hp', hr⟩ := exists_hasTurns ha hc he
  obtain rfl : p' = p := hp'.unique ha hc hac hp
  have hsum := hp.circleSum_add_eq_zero ha hc hac (fun w hw => he.eventually_eq ha hc hw) hr
  obtain ⟨q, hq⟩ := exists_circleSum_eq hbe hL
  obtain ⟨η, e', he', hν', -, hr'⟩ := exists_loop_of_torsion hS hd hb hc hbc hzb hzc hθ (q := q)
    (r := r) (by rwa [hq])
  -- the triangle with one loop or the other
  obtain ⟨μ, hμ, -⟩ := Polygon.existsUnique_isTriangleIndex ha hb hc hab hbc hac ψ
  obtain ⟨f, hf⟩ := exists_isTriangleMultiplicities ψ
  obtain ⟨φ, hφ, hφm⟩ := exists_class_difference_third ha hb hc hab hbc hac x.2.1 x.2.2 x.2.1 x.2.2
    θ.2.1 θ.2.2 y.2.1 y.2.2 (Polygon.isTriangleIndex_spliceSecond ha hb hc hab hbc hac hν' hμ)
    (Polygon.isTriangleIndex_spliceThird ha hb hc hab hbc hac hμ hν)
    (f₀ := fun w => e' w + f w) (f := fun w => f w + e w)
    (fun w h₁ h₂ h₃ => isTriangleMultiplicity_spliceSecond h₁ h₂ h₃
      ((isClassMultiplicity_iff he' h₂ h₃).2 rfl) (hf w h₁ h₂ h₃))
    (fun w h₁ h₂ h₃ => isTriangleMultiplicity_spliceThird h₁ h₂ h₃ (hf w h₁ h₂ h₃)
      ((isClassMultiplicity_iff he h₁ h₃).2 rfl)) fun k => by
      obtain ⟨t, hta, htb⟩ := exists_angle_notMem_two ha hc hb (Duality.crosses_symm hac)
        (Duality.crosses_symm hbc) k
      obtain ⟨j, hj⟩ := exists_hasJump_third ha hb hc hf hta htb
      exact ⟨t, j + r k, hta, htb, hj.add (hr k t hta), add_comm j (r k) ▸ (hr' k t htb).add hj⟩
  obtain ⟨f', hf'⟩ := exists_isDomain φ
  have hval : ∀ w, (∀ k, w ∉ range (a k)) → (∀ k, w ∉ range (b k)) → (∀ k, w ∉ range (c k)) →
      f' w = e w - e' w := fun w h₁ h₂ h₃ =>
    ((isClassMultiplicity_iff hf' h₁ h₂).1 (hφm w h₁ h₂ h₃)).symm.trans (by ring)
  obtain ⟨p, -, hp₁, -⟩ := exists_hasTurns ha hb hf'
  obtain rfl := hp₁.eq_of_sub ha hb hc hab hac hp (fun w h₁ h₂ =>
    he'.eventually_eq hb hc (FloerTheory.mem_offCurves_of_notMem h₁ h₂)) hval
  exact ⟨φ, _, f', hφ, hf', hp₁, by rw [hval z hza hzb hzc]; ring⟩

/-- **The label of the last corner** of a triangle is that of the first corner when the windings
that the first and third family have in common are among those of the second. -/
theorem HasLabel.output (hx : HasLabel κ a b z x)
    (hspan : windingSpan (range (range ∘ a)) ⊓ windingSpan (range (range ∘ c)) ≤
      windingSpan (range (range ∘ b))) : HasLabel κ a c z y := by
  intro γ ν e p hac' hν he hp
  have := hS.compactSpace
  obtain ⟨-, r, -, hr⟩ := exists_hasTurns ha hc he
  have hsum := hp.circleSum_add_eq_zero ha hc hac (fun w hw => he.eventually_eq ha hc hw) hr
  obtain ⟨φ, μ, f, hμ, hf, hp', h⟩ := exists_loop_first hS hd ha hb hc hab hbc hac hbe hza hzb hzc
    hθ ψ hν he hp <| hspan ⟨circleSum_mem_windingSpan hae p, eq_neg_of_add_eq_zero_left hsum ▸
      neg_mem (circleSum_mem_windingSpan hce r)⟩
  exact h.symm.trans (hx φ μ f p hac' hμ hf hp')

/-- **Labels of the first and the last corner** of a triangle agree on the windings that all three
families have in common. -/
theorem HasLabel.apply_eq (hx : HasLabel κ a b z x) (hy : HasLabel κ' a c z y) {L : H1 S →ₗ[ℤ] ℤ}
    (hLa : L ∈ windingSpan (range (range ∘ a))) (hLb : L ∈ windingSpan (range (range ∘ b)))
    (hLc : L ∈ windingSpan (range (range ∘ c))) : L κ = L κ' := by
  obtain ⟨p, rfl⟩ := exists_circleSum_eq hae hLa
  obtain ⟨r, hr⟩ := exists_circleSum_eq hce (neg_mem hLc)
  obtain ⟨γ, hγ⟩ := FloerTheory.TriangleEdges.exists_loop_of_combination hS hd ha hc y.2 (p := p)
    (q := r) fun u => by
      simpa [circleSum_cls] using
        LinearMap.congr_fun ((add_comm _ _).trans (eq_neg_iff_add_eq_zero.1 hr)) (cls u)
  obtain ⟨ν, hν, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hc hac γ
  obtain ⟨e, he⟩ := exists_isDomain γ
  obtain ⟨φ, μ, f, hμ, hf, hp, h⟩ := exists_loop_first hS hd ha hb hc hab hbc hac hbe hza hzb hzc
    hθ ψ hν he (hγ e he).1 hLb
  exact (hx φ μ f p ha.continuous hμ hf hp).symm.trans
    (h.trans (hy γ ν e p ha.continuous hν he (hγ e he).1))

/-- **The label of the first corner** of a triangle is that of the last corner when the windings
that the first and second family have in common are among those of the third. -/
theorem HasLabel.first (hy : HasLabel κ a c z y)
    (hspan : windingSpan (range (range ∘ a)) ⊓ windingSpan (range (range ∘ b)) ≤
      windingSpan (range (range ∘ c))) : HasLabel κ a b z x := by
  intro φ ν e p hac' hν he hp
  have := hS.compactSpace
  obtain ⟨p', q, hp', hq⟩ := exists_hasTurns ha hb he
  obtain rfl : p' = p := hp'.unique ha hb hab hp
  have hsum := hp.circleSum_add_eq_zero ha hb hab (fun w hw => he.eventually_eq ha hb hw) hq
  obtain ⟨r, hr⟩ := exists_circleSum_eq hce <| neg_mem <| hspan
    ⟨neg_eq_of_add_eq_zero_right hsum ▸ neg_mem (circleSum_mem_windingSpan hae p'),
      circleSum_mem_windingSpan hbe q⟩
  obtain ⟨η, e', he', hν', hq', -⟩ := exists_loop_of_torsion hS hd hb hc hbc hzb hzc hθ (q := q)
    (r := r) ((add_comm _ _).trans (eq_neg_iff_add_eq_zero.1 hr))
  -- the triangle with one loop or the other
  obtain ⟨μ, hμ, -⟩ := Polygon.existsUnique_isTriangleIndex ha hb hc hab hbc hac ψ
  obtain ⟨f, hf⟩ := exists_isTriangleMultiplicities ψ
  obtain ⟨γ, hγ, hγm⟩ := exists_class_difference_second ha hb hc hab hbc hac x.2.1 x.2.2
    θ.2.1 θ.2.2 y.2.1 y.2.2 y.2.1 y.2.2
    (Polygon.isTriangleIndex_spliceSecond ha hb hc hab hbc hac hν' hμ)
    (Polygon.isTriangleIndex_spliceFirst ha hb hc hab hbc hac hν hμ)
    (f₀ := fun w => e' w + f w) (f := fun w => e w + f w)
    (fun w h₁ h₂ h₃ => isTriangleMultiplicity_spliceSecond h₁ h₂ h₃
      ((isClassMultiplicity_iff he' h₂ h₃).2 rfl) (hf w h₁ h₂ h₃))
    (fun w h₁ h₂ h₃ => isTriangleMultiplicity_spliceFirst h₁ h₂ h₃
      ((isClassMultiplicity_iff he h₁ h₂).2 rfl) (hf w h₁ h₂ h₃)) fun k => by
      obtain ⟨t, hta, htc⟩ := exists_angle_notMem_two ha hb hc (Duality.crosses_symm hab) hbc k
      obtain ⟨j, hj⟩ := exists_hasJump_second ha hb hc hf hta htc
      exact ⟨t, q k + j, hta, htc, (hq k t hta).add hj, (hq' k t htc).add hj⟩
  obtain ⟨f', hf'⟩ := exists_isDomain γ
  have hval : ∀ w, (∀ k, w ∉ range (a k)) → (∀ k, w ∉ range (c k)) → (∀ k, w ∉ range (b k)) →
      f' w = e w - e' w := fun w h₁ h₃ h₂ =>
    ((isClassMultiplicity_iff hf' h₁ h₃).1 (hγm w h₁ h₂ h₃)).symm.trans
        (add_sub_add_right_eq_sub _ _ _)
  obtain ⟨p, -, hp₁, -⟩ := exists_hasTurns ha hc hf'
  obtain rfl := hp₁.eq_of_sub ha hc hb hac hab hp (fun w h₁ h₂ =>
    he'.eventually_eq hb hc (FloerTheory.mem_offCurves_of_notMem h₂ h₁)) hval
  have := hy γ _ f' _ hac' hγ hf' hp₁
  rw [hval z hza hzc hzb] at this
  linarith

end Triangles

end FurtherProofs.FloerNaturality
