/-
Lemmas only: selected triangles at multiplicity zero form no cycle.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.TranslatePair
import Canon.Lemmas.FloerAnalysis.SURG.DiagTriangle

/-!
# The part of multiplicity zero is triangular

Let triangles be given at the generators of a first pair, each to its partner in the third, with
multiplicity zero at test points that separate the crossings along the first family.  Any other
non-negative class of the same selection then has at the test points multiplicities `f x - f y`
for potentials `f`, so the relation that some class leads from `x` to the partner of `y` strictly
lowers some potential and raises none: it has no cycle.  This is the triangularity of the map of a
surgery of very negative framing (Ozsváth and Szabó 2003, Section 9).

## Main results

* `FloerTheory.NegativeDefinite.not_transGen_of_potential`: potentials forbid cycles.
* `FloerTheory.NegativeDefinite.exists_edge_crossCount_eq_zero`: an edge does not pass a point
  beside which the multiplicity vanishes.
* `FloerTheory.NegativeDefinite.eq_of_separated_crossings`: classes that vanish at separating test
  points have one first vertex.
* `FloerTheory.NegativeDefinite.isTriangleMultiplicity_of_pairing`: the multiplicities of a class
  of the same value.
* `FloerTheory.NegativeDefinite.not_transGen_of_spirals`: no cycle.
-/

open scoped Manifold Topology Real
open Set Filter Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.BasepointChange

noncomputable section

namespace FloerTheory.NegativeDefinite

/-- **Potentials forbid cycles.**  A relation along which none of the potentials rises, and along
which they all stay only from a point to itself, has no cycle of distinct points. -/
theorem not_transGen_of_potential {G ι : Type*} (f : ι → G → ℤ) (D : Set ι) {r : G → G → Prop}
    (hle : ∀ x y, r x y → ∀ p ∈ D, f p y ≤ f p x)
    (heq : ∀ x y, r x y → (∀ p ∈ D, f p y = f p x) → x = y) (x : G) :
    ¬ Relation.TransGen (fun x y => x ≠ y ∧ r x y) x x := by
  suffices key : ∀ y, Relation.TransGen (fun x y => x ≠ y ∧ r x y) x y →
      (∀ p ∈ D, f p y ≤ f p x) ∧ ∃ p ∈ D, f p y < f p x by
    intro h
    obtain ⟨-, p, -, hp⟩ := key x h
    exact lt_irrefl _ hp
  intro y h
  induction h with
  | single h =>
    refine ⟨hle _ _ h.2, ?_⟩
    by_contra hno
    push Not at hno
    exact h.1 (heq _ _ h.2 fun p hp => le_antisymm (hle _ _ h.2 p hp) (hno p hp))
  | tail _ h ih =>
    obtain ⟨hxy, p, hp, hlt⟩ := ih
    exact ⟨fun q hq => (hle _ _ h.2 q hq).trans (hxy q hq),
      p, hp, (hle _ _ h.2 p hp).trans_lt hlt⟩

/-- Both ends moved by whole turns are passed as often. -/
theorem crossCount_add_add_int_mul (θ s t : ℝ) (j : ℤ) :
    crossCount θ (s + j * (2 * π)) (t + j * (2 * π)) = crossCount θ s t := by
  have e : ∀ r : ℝ, ⌊(r + j * (2 * π) - θ) / (2 * π)⌋ = ⌊(r - θ) / (2 * π)⌋ + j := fun r => by
    rw [show (r + j * (2 * π) - θ) / (2 * π) = (r - θ) / (2 * π) + j by field_simp; ring,
      Int.floor_add_intCast]
  simp only [crossCount, e]
  ring

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {θ x x' v : SymmetricProductSpace S d} {D : Set S}

/-- **Edges beside zero multiplicity.**  A class that vanishes at test points has angles of its
first and third vertices on the first family such that the edge passes no angle whose two sides
are among the test points. -/
theorem exists_edge_crossCount_eq_zero (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c)
    (hD : ∀ p ∈ D, p ∉ circleSet a ∧ p ∉ circleSet b ∧ p ∉ circleSet c)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v)
    (hψ : ∀ p ∈ D, IsTriangleMultiplicity p ψ 0) :
    ∃ s t : Fin d → ℝ, SymmetricProductSpace.mk (fun k => a k (Circle.exp (s k))) = x ∧
      SymmetricProductSpace.mk (fun k => a k (Circle.exp (t k))) = v ∧
      ∀ k w, a k (Circle.exp w) ∉ circleSet b ∪ circleSet c →
        (∀ᶠ ε : ℝ in 𝓝[>] 0, sidePoint (a k) w ε ∈ D ∧ sidePoint (a k) w (-ε) ∈ D) →
          crossCount w (s k) (t k) = 0 := by
  induction ψ using Quot.ind with
  | mk u =>
  obtain ⟨f, hf, hdom⟩ := HS.exists_isTriangleDomain ha hb hc u.2
  obtain ⟨s, t, hs, ht, hjump⟩ := hdom.lower
  refine ⟨s, t, hs, ht, fun k w hw hside => ?_⟩
  have hzero : ∀ p ∈ D, f p = 0 := fun p hp => by
    obtain ⟨h₁, h₂, h₃⟩ := hD p hp
    have hk₁ : ∀ i, p ∉ (range ∘ a) i := fun i hi => h₁ (mem_iUnion.2 ⟨i, hi⟩)
    have hk₂ : ∀ i, p ∉ (range ∘ b) i := fun i hi => h₂ (mem_iUnion.2 ⟨i, hi⟩)
    have hk₃ : ∀ i, p ∉ (range ∘ c) i := fun i hi => h₃ (mem_iUnion.2 ⟨i, hi⟩)
    exact (hf p h₁ h₂ h₃).unique ((isTriangleMultiplicity_mk_iff hk₁ hk₂ hk₃ u.2).1 (hψ p hp))
  exact (hjump k w hw).unique (hside.mono fun ε hε => by
    rw [hzero _ hε.1, hzero _ hε.2, sub_zero])

/-- **The first vertex.**  If two crossings of the first family with the second that no test angle
separates are equal, two classes with one third vertex that vanish at the test points have one
first vertex. -/
theorem eq_of_separated_crossings (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c)
    (hD : ∀ p ∈ D, p ∉ circleSet a ∧ p ∉ circleSet b ∧ p ∉ circleSet c) (W : Fin d → Set ℝ)
    (hW : ∀ k, ∀ w ∈ W k, a k (Circle.exp w) ∉ circleSet b ∪ circleSet c ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0, sidePoint (a k) w ε ∈ D ∧ sidePoint (a k) w (-ε) ∈ D)
    (hsep : ∀ k s s', a k (Circle.exp s) ∈ circleSet b → a k (Circle.exp s') ∈ circleSet b →
      (∀ w ∈ W k, crossCount w s s' = 0) → Circle.exp s = Circle.exp s')
    (hx : x ∈ torus (range ∘ b)) (hx' : x' ∈ torus (range ∘ b))
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v)
    (hψ : ∀ p ∈ D, IsTriangleMultiplicity p ψ 0)
    (ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x' θ v)
    (hψ' : ∀ p ∈ D, IsTriangleMultiplicity p ψ' 0) : x = x' := by
  obtain ⟨s, t, hs, ht, hst⟩ := exists_edge_crossCount_eq_zero ha hb hc hD ψ hψ
  obtain ⟨s', t', hs', ht', hst'⟩ := exists_edge_crossCount_eq_zero ha hb hc hD ψ' hψ'
  rw [← hs, ← hs']
  refine congrArg _ (funext fun k => congrArg (a k) ?_)
  obtain ⟨m, hm⟩ := exists_turns_of_mk_eq ha (ht'.trans ht.symm) k
  have he : Circle.exp (s' k + m * (2 * π)) = Circle.exp (s' k) := by
    rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  rw [← he]
  refine hsep k _ _
    (Surgery.mem_circleSet_of_mem_torus hx (by rw [← hs]; exact SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩)) ?_
    fun w hw => ?_
  · rw [he]
    exact Surgery.mem_circleSet_of_mem_torus hx'
      (by rw [← hs']; exact SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩)
  · obtain ⟨hoff, hside⟩ := hW k w hw
    rw [← crossCount_add w (s k) (t k), hst k w hoff hside, zero_add, hm,
      crossCount_add_add_int_mul, crossCount_swap, hst' k w hoff hside, neg_zero]

/-- **The multiplicities of a class of the same value.**  A class of the value of a given one with
a disc spliced at its first vertex, both without multiplicity at the basepoint, has at the points
where the domains of pairing zero vanish the multiplicities of the given one and those of the disc
relative to the basepoint. -/
theorem isTriangleMultiplicity_of_pairing [CompactSpace S] [ConnectedSpace S] {z : S}
    (hT : IsPointedTriple a b c z) (hD : D ⊆ offTriple a b c)
    (hQ : HasQuadraticIndex a b c z x θ v) {P : S → ℤ} (hP : IsTriplyPeriodicDomain a b c z P)
    (hzero : ∀ R, IsTriplyPeriodicDomain a b c z R →
      ∀ q q', HasIntersectionPairing a b c z P R q → HasIntersectionPairing a b c z R P q' →
        q + q' = 0 → ∀ p ∈ D, R p = 0)
    (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x')
    {ψ₀ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x' θ v}
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v} {l : ℤ}
    (hl₁ : HasTriangleChernPairing z (spliceFirst φ ψ₀) P l)
    (hl : HasTriangleChernPairing z ψ P l) (hψz : IsTriangleMultiplicity z ψ 0)
    (hψ₀z : IsTriangleMultiplicity z ψ₀ 0) {p : S} (hp : p ∈ D) {n₀ n₁ m₁ : ℤ}
    (hn₀ : IsTriangleMultiplicity p ψ₀ n₀)
    (hn₁ : IsClassMultiplicity (range ∘ a) (range ∘ b) p φ n₁)
    (hm₁ : IsClassMultiplicity (range ∘ a) (range ∘ b) z φ m₁) :
    IsTriangleMultiplicity p ψ (n₁ - m₁ + n₀) := by
  have ha : IsCurveFamily a := Diag.isCurveFamily_of_isSmoothEmbedding hT.2.1.1 hT.2.1.2.1
  have hb : IsCurveFamily b := Diag.isCurveFamily_of_isSmoothEmbedding hT.2.2.1.1 hT.2.2.1.2.1
  have hc : IsCurveFamily c :=
    Diag.isCurveFamily_of_isSmoothEmbedding hT.2.2.2.1.1 hT.2.2.2.1.2.1
  have hz : z ∈ offTriple a b c := by
    rintro ((h | h) | h)
    exacts [hT.2.1.2.2.2 h, hT.2.2.1.2.2.2 h, hT.2.2.2.1.2.2.2 h]
  have hpo := hD hp
  obtain ⟨R, hR, k, hk⟩ := exists_isTranslatedBy_of_vertices ha hb hc z (spliceFirst φ ψ₀) ψ
  obtain ⟨q, hq⟩ := hP.exists_intersectionPairing hR
  obtain ⟨q', hq'⟩ := hR.exists_intersectionPairing hP
  have e := hQ.pairing_translate (AbsoluteGrading.hasFreeSides_of_isPointedTriple hT)
    (show IsTranslatedBy (spliceFirst φ ψ₀) ψ R from ⟨k, hk⟩) hR hP hq hq' hl₁ hl
  have hRp := hzero R hR q q' hq hq' (by linarith) p hp
  obtain ⟨_, _, _, hb₀⟩ := id hR
  have hoff : ∀ {w : S}, w ∈ offTriple a b c →
      ((∀ i, w ∉ (range ∘ a) i) ∧ ∀ i, w ∉ (range ∘ b) i) ∧ ∀ i, w ∉ (range ∘ c) i :=
    fun {w} hw => by simpa [offTriple, circleSet] using hw
  have hspl : ∀ {w : S} {n n' : ℤ}, w ∈ offTriple a b c → IsTriangleMultiplicity w ψ₀ n →
      IsClassMultiplicity (range ∘ a) (range ∘ b) w φ n' →
      IsTriangleMultiplicity w (spliceFirst φ ψ₀) (n' + n) := fun {w n n'} hw h₀ h₁ =>
    isTriangleMultiplicity_spliceFirst (hoff hw).1.1 (hoff hw).1.2 (hoff hw).2 h₁ h₀
  have huniq : ∀ {w : S} (χ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b))
      (torus (range ∘ c)) x θ v) {n n' : ℤ}, w ∈ offTriple a b c →
      IsTriangleMultiplicity w χ n → IsTriangleMultiplicity w χ n' → n = n' :=
    fun χ _ _ hw h₁ h₂ => (existsUnique_isTriangleMultiplicity (hoff hw).1.1 (hoff hw).1.2
      (hoff hw).2 χ).unique h₁ h₂
  obtain ⟨nz, hnz, hnz'⟩ := hk z hz
  obtain ⟨np, hnp, hnp'⟩ := hk p hpo
  obtain rfl := huniq _ hz hnz (hspl hz hψ₀z hm₁)
  obtain rfl := huniq _ hpo hnp (hspl hpo hn₀ hn₁)
  have hk₀ := huniq ψ hz hnz' hψz
  rw [hb₀.2.1] at hk₀
  rw [hRp] at hnp'
  rwa [show n₁ + n₀ + 0 + k = n₁ - m₁ + n₀ by omega] at hnp'

/-- **No cycle.**  If the triangles to the partners vanish at separating test points and every
related pair has a class without negative multiplicity there whose multiplicities are differences
of potentials, the relation has no cycle. -/
theorem not_transGen_of_spirals (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c)
    (hD : ∀ p ∈ D, p ∉ circleSet a ∧ p ∉ circleSet b ∧ p ∉ circleSet c) (W : Fin d → Set ℝ)
    (hW : ∀ k, ∀ w ∈ W k, a k (Circle.exp w) ∉ circleSet b ∪ circleSet c ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0, sidePoint (a k) w ε ∈ D ∧ sidePoint (a k) w (-ε) ∈ D)
    (hsep : ∀ k s s', a k (Circle.exp s) ∈ circleSet b → a k (Circle.exp s') ∈ circleSet b →
      (∀ w ∈ W k, crossCount w s s' = 0) → Circle.exp s = Circle.exp s')
    {G G' : Type*} (e : G → G') (gx : G → SymmetricProductSpace S d) (hgx : Injective gx)
    (hmem : ∀ g, gx g ∈ torus (range ∘ b)) (gv : G' → SymmetricProductSpace S d)
    (ψ₀ : ∀ g, TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
      (gx g) θ (gv (e g)))
    (hψ₀ : ∀ g, ∀ p ∈ D, IsTriangleMultiplicity p (ψ₀ g) 0) (f : S → G → ℤ) {r : G → G → Prop}
    (hr : ∀ g g', r g g' → ∃ ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b))
        (torus (range ∘ c)) (gx g) θ (gv (e g')),
      ∀ p ∈ D, 0 ≤ f p g - f p g' ∧ IsTriangleMultiplicity p ψ (f p g - f p g'))
    (g : G) : ¬ Relation.TransGen (fun g g' => g ≠ g' ∧ r g g') g g := by
  refine not_transGen_of_potential f D (fun g g' h p hp => ?_) (fun g g' h heq => ?_) g
  · obtain ⟨_, hψ⟩ := hr g g' h
    linarith [(hψ p hp).1]
  · obtain ⟨ψ, hψ⟩ := hr g g' h
    refine hgx (eq_of_separated_crossings ha hb hc hD W hW hsep (hmem g) (hmem g') ψ
      (fun p hp => ?_) (ψ₀ g') (hψ₀ g'))
    have := (hψ p hp).2
    rwa [heq p hp, sub_self] at this

end FloerTheory.NegativeDefinite

end
