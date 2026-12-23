/-
Steps of a cancellation read as classes of index zero: they make no cycle in any multiplicity.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Characters
import Canon.Lemmas.FloerAnalysis.CLS.DomainJump
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.StrongContinuation
import Canon.Lemmas.FloerAnalysis.HS.TriangleDifference
import Canon.Lemmas.FloerAnalysis.TRI.TriangleClassIndex

/-!
# The classes of the steps of a cancellation

A chain map of a small move of one family of circles is cancelled along leading small triangles
and bigons.  A disc less the bigon of its source or of its target, and a triangle through `θ` less
the small triangle with its first corner, are classes of discs of one pair, of index zero, whose
values at far points are those of the disc or triangle when the bigons, the small triangles and
the loops at `θ` vanish there.  Composed along a cycle of steps they give a non-negative class of
index zero from a generator to itself, which is zero when the pair has a strong antichain of
domains.  So the steps make no cycle, whatever their multiplicities at the basepoints (Ozsváth
and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*, proof of
Proposition 9.8, with Lemma 4.14 for strongly admissible diagrams).

## Main results

* `FloerTheory.exists_class_disc_sub_source`, `FloerTheory.exists_class_disc_sub_target`: a disc less
  a bigon.
* `FloerTheory.exists_class_triangle_sub_source`: a triangle less the small triangle at its first
  corner.
* `FloerTheory.not_transGen_self_of_classes`: no cycle.
-/

open Set Manifold3 HeegaardFloer HeegaardFloer.WhitneyPath FloerAnalysis FloerAnalysis.HS
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {Q : Set S}

section Discs

variable {p q r : SymmetricProductSpace S d}
  (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
  (hab : CurveFamily.Crosses a b) (hp : p ∈ torus (range ∘ a) ∩ torus (range ∘ b))
  (hq : q ∈ torus (range ∘ a) ∩ torus (range ∘ b)) (hr : r ∈ torus (range ∘ a) ∩ torus (range ∘ b))

include ha hb hab hp hq in
/-- The reversed class has the opposite index and domain. -/
theorem exists_reversed {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) p q} {μ : ℤ}
    {f : S → ℤ} (hμ : IsMaslovIndex (range ∘ a) (range ∘ b) φ μ)
    (hf : IsDomain (range ∘ a) (range ∘ b) φ f) :
    ∃ ψ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) q p,
      IsMaslovIndex (range ∘ a) (range ∘ b) ψ (-μ) ∧ IsDomain (range ∘ a) (range ∘ b) ψ (-f) := by
  obtain ⟨ψ, he, hψ⟩ := FarFloer.Signs.exists_inverse hp hq φ
  obtain ⟨ν, hν, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab ψ
  have h0 : IsMaslovIndex (range ∘ a) (range ∘ b) (juxtapose φ ψ) 0 :=
    he ▸ MaslovSplice.maslovIndex_refl ha hb hab hp
  obtain rfl : ν = -μ := by
    have := (isMaslovIndex_juxtapose ha hb hab hp hq hp hμ hν 0).1 h0
    omega
  exact ⟨ψ, hν, hψ f hf⟩

include ha hb hab hp hq hr in
/-- **A disc less the bigon at its source** joins the target of the bigon to the target of the
disc, with the differences of indices and domains. -/
theorem exists_class_disc_sub_source
    {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) p r}
    {β : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) p q} {μ ν : ℤ} {f g : S → ℤ}
    (hμ : IsMaslovIndex (range ∘ a) (range ∘ b) φ μ) (hf : IsDomain (range ∘ a) (range ∘ b) φ f)
    (hν : IsMaslovIndex (range ∘ a) (range ∘ b) β ν) (hg : IsDomain (range ∘ a) (range ∘ b) β g) :
    ∃ ψ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) q r,
      IsMaslovIndex (range ∘ a) (range ∘ b) ψ (μ - ν) ∧
        IsDomain (range ∘ a) (range ∘ b) ψ (f - g) := by
  obtain ⟨β', hν', hg'⟩ := exists_reversed ha hb hab hp hq hν hg
  refine ⟨juxtapose β' φ, (isMaslovIndex_juxtapose ha hb hab hq hp hr hν' hμ _).2 (by ring), ?_⟩
  rw [sub_eq_neg_add]
  exact isDomain_juxtapose hq hp hr hg' hf

include ha hb hab hp hq hr in
/-- **A disc less the bigon at its target** joins the source of the disc to the source of the
bigon, with the differences of indices and domains. -/
theorem exists_class_disc_sub_target
    {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) p r}
    {β : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) q r} {μ ν : ℤ} {f g : S → ℤ}
    (hμ : IsMaslovIndex (range ∘ a) (range ∘ b) φ μ) (hf : IsDomain (range ∘ a) (range ∘ b) φ f)
    (hν : IsMaslovIndex (range ∘ a) (range ∘ b) β ν) (hg : IsDomain (range ∘ a) (range ∘ b) β g) :
    ∃ ψ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) p q,
      IsMaslovIndex (range ∘ a) (range ∘ b) ψ (μ - ν) ∧
        IsDomain (range ∘ a) (range ∘ b) ψ (f - g) := by
  obtain ⟨β', hν', hg'⟩ := exists_reversed ha hb hab hq hr hν hg
  refine ⟨juxtapose φ β', (isMaslovIndex_juxtapose ha hb hab hp hr hq hμ hν' _).2 (by ring), ?_⟩
  rw [sub_eq_add_neg]
  exact isDomain_juxtapose hp hr hq hf hg'

end Discs

section Triangles

variable {x y θ x' y' : SymmetricProductSpace S d}

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- A point off two families is off their curves. -/
theorem mem_offCurves_of_notMem {u v : Fin d → Circle → S} {p : S} (hu : ∀ k, p ∉ range (u k))
    (hv : ∀ k, p ∉ range (v k)) : p ∈ offCurves (range ∘ u) (range ∘ v) := by
  simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
  exact ⟨hu, hv⟩

variable (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
  (hc : CurveFamily.IsCurveFamily c) (hab : CurveFamily.Crosses a b)
  (hbc : CurveFamily.Crosses b c) (hac : CurveFamily.Crosses a c)
  (hQ : ∀ p ∈ Q, (∀ k, p ∉ range (a k)) ∧ (∀ k, p ∉ range (b k)) ∧ ∀ k, p ∉ range (c k))

include ha hb hc hab hbc hac hQ in
/-- **A triangle less the small triangle at its first corner.**  When the loops at `θ` take all
jumps across the second family with index zero and values zero at `Q`, the last corners of two
triangles with one first corner are joined by a class of discs whose index and whose values at
`Q` are the differences. -/
theorem exists_class_triangle_sub_source
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hθ : θ ∈ torus (range ∘ b) ∩ torus (range ∘ c))
    (hx' : x' ∈ torus (range ∘ a) ∩ torus (range ∘ c))
    (hy' : y' ∈ torus (range ∘ a) ∩ torus (range ∘ c))
    (hfree : ∀ n : Fin d → ℤ, ∃ (φ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) θ θ)
      (f : S → ℤ), IsDomain (range ∘ b) (range ∘ c) φ f ∧
        IsMaslovIndex (range ∘ b) (range ∘ c) φ 0 ∧ (∀ p ∈ Q, f p = 0) ∧
        ∀ k t, (∀ j, b k (Circle.exp t) ∉ range (c j)) → HasJump f (b k) t (n k))
    {ψ₀ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ x'}
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ y'}
    {μ₀ μ : ℤ} (hμ₀ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ₀ μ₀)
    (hμ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ) {f₀ f : S → ℤ}
    (hf₀ : IsTriangleMultiplicities a b c ψ₀ f₀) (hf : IsTriangleMultiplicities a b c ψ f) :
    ∃ (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) x' y') (g : S → ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ c) φ (μ - μ₀) ∧
        IsDomain (range ∘ a) (range ∘ c) φ g ∧ ∀ p ∈ Q, g p = f p - f₀ p := by
  choose t hta htc using fun k => exists_angle_notMem_two ha hb hc
    (Isotopy.crosses_swap hab) hbc k
  choose j₀ hj₀ using fun k => exists_hasJump_second ha hb hc hf₀ (hta k) (htc k)
  choose j hj using fun k => exists_hasJump_second ha hb hc hf (hta k) (htc k)
  obtain ⟨π₀, e, he, heμ, heQ, hje⟩ := hfree fun k => j₀ k - j k
  have hF : IsTriangleMultiplicities a b c (spliceSecond π₀ ψ) (e + f) := fun p h₁ h₂ h₃ =>
    isTriangleMultiplicity_spliceSecond (a := range ∘ a) (b := range ∘ b) (c := range ∘ c)
      h₁ h₂ h₃ ((he p (mem_offCurves_of_notMem h₂ h₃) _).2 rfl) (hf p h₁ h₂ h₃)
  obtain ⟨φ, hφ, hmult⟩ := exists_class_difference_second ha hb hc hab hbc hac hx.1 hx.2 hθ.1 hθ.2
    hx'.1 hx'.2 hy'.1 hy'.2 hμ₀ (Polygon.isTriangleIndex_spliceSecond ha hb hc hab hbc hac heμ hμ)
    hf₀ hF fun k => ⟨t k, j₀ k, hta k, htc k, by
      have h := (hje k (t k) (htc k)).add (hj k)
      rwa [sub_add_cancel] at h, hj₀ k⟩
  obtain ⟨g, hg⟩ := exists_isDomain φ
  refine ⟨φ, g, by simpa using hφ, hg, fun p hp => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hQ p hp
  have := (hg p (mem_offCurves_of_notMem h₁ h₃) _).1 (hmult p h₁ h₂ h₃)
  simpa [heQ p hp] using this.symm

end Triangles

/-- **Steps with classes of index zero make no cycle.**  Let each step give a class of index zero
between the generators of its ends, with values at `Q` that are non-negative and not all zero and
with values zero at `W`, which is empty for steps of all multiplicities and holds the basepoints
for those of multiplicity zero.  If every such class from a generator to itself vanishes at `Q`,
the steps make no cycle. -/
theorem not_transGen_self_of_classes (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hab : CurveFamily.Crosses a b) {P : Type*}
    {W : Set S} {pt : P → SymmetricProductSpace S d}
    (hpt : ∀ i, pt i ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hloop : ∀ i (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) (pt i) (pt i))
      (f : S → ℤ), IsMaslovIndex (range ∘ a) (range ∘ b) φ 0 →
      IsDomain (range ∘ a) (range ∘ b) φ f → (∀ v ∈ W, f v = 0) → (∀ v ∈ Q, 0 ≤ f v) →
        ∀ v ∈ Q, f v = 0)
    {rel : P → P → Prop}
    (hrel : ∀ i j, rel i j →
      ∃ (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) (pt i) (pt j)) (f : S → ℤ),
        IsMaslovIndex (range ∘ a) (range ∘ b) φ 0 ∧ IsDomain (range ∘ a) (range ∘ b) φ f ∧
        (∀ v ∈ W, f v = 0) ∧ (∀ v ∈ Q, 0 ≤ f v) ∧ ∃ v ∈ Q, f v ≠ 0)
    (i : P) : ¬ Relation.TransGen rel i i := by
  intro h
  have key : ∀ j, Relation.TransGen rel i j →
      ∃ (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) (pt i) (pt j)) (f : S → ℤ),
        IsMaslovIndex (range ∘ a) (range ∘ b) φ 0 ∧ IsDomain (range ∘ a) (range ∘ b) φ f ∧
        (∀ v ∈ W, f v = 0) ∧ (∀ v ∈ Q, 0 ≤ f v) ∧ ∃ v ∈ Q, f v ≠ 0 := by
    intro j hj
    induction hj with
    | single h => exact hrel _ _ h
    | tail _ h ih =>
      obtain ⟨φ, f, hμ, hf, hfW, hf0, v, hv, hfv⟩ := ih
      obtain ⟨ψ, g, hν, hg, hgW, hg0, -⟩ := hrel _ _ h
      refine ⟨juxtapose φ ψ, f + g,
        (isMaslovIndex_juxtapose ha hb hab (hpt _) (hpt _) (hpt _) hμ hν _).2 (add_zero 0).symm,
        isDomain_juxtapose (hpt _) (hpt _) (hpt _) hf hg,
        fun u hu => by simp [hfW u hu, hgW u hu],
        fun u hu => add_nonneg (hf0 u hu) (hg0 u hu), v, hv, ?_⟩
      have h1 := hf0 v hv
      have h2 := hg0 v hv
      simp only [Pi.add_apply]
      omega
  obtain ⟨φ, f, hμ, hf, hfW, hf0, v, hv, hfv⟩ := key i h
  exact hfv (hloop i φ f hμ hf hfW hf0 v hv)

end FloerTheory
