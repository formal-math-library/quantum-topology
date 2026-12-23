/-
Lemmas only: the triangles through a generator of a small pair have finitely many multiplicities.
-/
import Canon.Lemmas.FurtherTheory.TriangleLevels.WeightedLeibniz
import Canon.Lemmas.FloerTheory.Invariance.Proofs.CollapseClasses
import Canon.Lemmas.FloerAnalysis.HS.SmallTranslateIso
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.LevelCounts

/-!
# The support of the counts of triangles

Let the loops at `θ` take all jumps with index zero and values zero at finitely many far points,
and let every class of index zero from a generator to itself in the pair of the last corners that is
non-negative at these points vanish there, as when they meet every region of a strongly admissible
diagram.  Then of two triangles of index zero with the same three corners neither has smaller
values at the points without having the same, so the values form an antichain of tuples of natural
numbers and are finitely many: the weighted counts of triangles through `θ` have finite support in
the multiplicity (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Lemma 4.14 and Section 8).

## Main results

* `FurtherTheory.finite_values_of_loops_third`: finitely many values at the far points, by loops at
  the last corner.
* `FurtherTheory.hasFiniteSupport_triangleWeightCount_third`: finite support of the counts.
-/

open Set Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.HS FloerAnalysis.Degeneration
open FurtherTheory.TriangleLevels (triangleWeightCount)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

open FloerTheory
variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {Q : Set S}

section Values

variable {x θ v : SymmetricProductSpace S d}
  (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
  (hc : CurveFamily.IsCurveFamily c) (hab : CurveFamily.Crosses a b)
  (hbc : CurveFamily.Crosses b c) (hac : CurveFamily.Crosses a c) (hQfin : Q.Finite)
  (hQ : ∀ p ∈ Q, (∀ k, p ∉ range (a k)) ∧ (∀ k, p ∉ range (b k)) ∧ ∀ k, p ∉ range (c k))

include hQfin in
omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- An antichain of tuples of values at finitely many points that are not negative is finite. -/
theorem finite_of_antichain {V : Set (Q → ℤ)} (h0 : ∀ k ∈ V, ∀ q, 0 ≤ k q)
    (hanti : ∀ k ∈ V, ∀ k' ∈ V, k ≤ k' → k = k') : V.Finite := by
  have := hQfin.to_subtype
  let T : Set (Q → ℕ) := (fun k q => (k q).toNat) '' V
  have hT : T.Finite := by
    refine IsAntichain.finite_of_wellQuasiOrdered (r := (· ≤ ·)) ?_ wellQuasiOrdered_le
    rintro _ ⟨k, hk, rfl⟩ _ ⟨k', hk', rfl⟩ hne hle
    refine hne (congrArg (fun (k : Q → ℤ) q => (k q).toNat) (hanti k hk k' hk' fun q => ?_))
    have := hle q
    have := h0 k hk q
    have := h0 k' hk' q
    dsimp only at *
    omega
  refine (hT.image fun k q => (k q : ℤ)).subset fun k hk => ⟨_, ⟨k, hk, rfl⟩, funext fun q => ?_⟩
  exact Int.toNat_of_nonneg (h0 k hk q)

include ha hb hc hab hbc hac hQfin hQ in
/-- **Finitely many values, by the loops at the last corner.** -/
theorem finite_values_of_loops_third
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hθ : θ ∈ torus (range ∘ b) ∩ torus (range ∘ c))
    (hv : v ∈ torus (range ∘ a) ∩ torus (range ∘ c))
    (hfree : ∀ n : Fin d → ℤ, ∃ (φ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) θ θ)
      (f : S → ℤ), IsDomain (range ∘ b) (range ∘ c) φ f ∧
        IsMaslovIndex (range ∘ b) (range ∘ c) φ 0 ∧ (∀ p ∈ Q, f p = 0) ∧
        ∀ k t, (∀ j, b k (Circle.exp t) ∉ range (c j)) → HasJump f (b k) t (n k))
    (hloop : ∀ (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) v v) (g : S → ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ c) φ 0 → IsDomain (range ∘ a) (range ∘ c) φ g →
        (∀ p ∈ Q, 0 ≤ g p) → ∀ p ∈ Q, g p = 0) (μ : ℤ) :
    {k : Q → ℤ | ∃ (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
      x θ v) (f : S → ℤ), IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ ∧
        IsTriangleMultiplicities a b c ψ f ∧ (∀ p ∈ Q, 0 ≤ f p) ∧ k = fun q : Q => f q}.Finite := by
  refine finite_of_antichain hQfin ?_ ?_
  · rintro _ ⟨ψ, f, -, -, h0, rfl⟩ q
    exact h0 q q.2
  · rintro _ ⟨ψ₀, f₀, hμ₀, hf₀, -, rfl⟩ _ ⟨ψ, f, hμ, hf, -, rfl⟩ hle
    obtain ⟨φ, g, hφ, hg, hgQ⟩ := exists_class_triangle_sub_source ha hb hc hab hbc hac hQ hx hθ
      hv hv hfree hμ₀ hμ hf₀ hf
    rw [sub_self] at hφ
    refine funext fun q => ?_
    have := hloop φ g hφ hg
      (fun p hp => by rw [hgQ p hp]; exact sub_nonneg.2 (hle ⟨p, hp⟩)) q q.2
    rw [hgQ q q.2, sub_eq_zero] at this
    exact this.symm

end Values

section Counts

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {T : ℝ} {K : ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T K)
  {Q : Set D.Surface} (hQfin : Q.Finite) (hQ : ∀ p ∈ Q, ∀ n k, p ∉ range (D.curve n k))
  {R : Type*} [CommRing R]
  (s : ∀ (x : Gen (D.curve i) (D.curve j)) (y : Gen (D.curve j) (D.curve l))
    (v : Gen (D.curve i) (D.curve l)), MinusTriangle.RigidTriangles (range ∘ D.curve i)
      (range ∘ D.curve j) (range ∘ D.curve l) K x.1 y.1 v.1 → R)
  {p : D.Surface} (hp : p ∈ Q) {θ : D.Generator j l}
  {G : Set (D.Generator i j)} {G' : Set (D.Generator i l)}

include hfam hQ in
/-- A rigid triangle has values at the points that are not negative and give its multiplicity. -/
theorem exists_values_of_rigid {x : D.Generator i j} {v : D.Generator i l}
    (t : MinusTriangle.RigidTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      K x.1 θ.1 v.1) :
    ∃ f : D.Surface → ℤ, IsTriangleMultiplicities (D.curve i) (D.curve j) (D.curve l) t.1.1 f ∧
      (∀ q ∈ Q, 0 ≤ f q) ∧ ∀ q ∈ Q, ∀ n, IsTriangleMultiplicity q t.1.1 n → n = f q := by
  obtain ⟨f, -, hnn, hm⟩ := exists_nonneg_domain_of_mem_triangleModuli Δ hfam t.2.2
  have hoff : ∀ q ∈ Q, ∀ n, q ∉ circleSet (D.curve n) := fun q hq n h => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact hQ q hq n k hk
  exact ⟨f, fun w h₁ h₂ h₃ => (hm w (fun h => by obtain ⟨k, hk⟩ := mem_iUnion.1 h; exact h₁ k hk)
      (fun h => by obtain ⟨k, hk⟩ := mem_iUnion.1 h; exact h₂ k hk)
      (fun h => by obtain ⟨k, hk⟩ := mem_iUnion.1 h; exact h₃ k hk) _).2 rfl,
    fun q hq => hnn q ⟨⟨mem_univ _, fun h => h.elim (hoff q hq i) (hoff q hq j)⟩, hoff q hq l⟩,
    fun q hq n hn => (hm q (hoff q hq i) (hoff q hq j) (hoff q hq l) n).1 hn⟩

include hfam hQ hp in
/-- The weighted counts have finite support once the values at the points are finitely many. -/
theorem hasFiniteSupport_of_finite_values
    (hfin : ∀ (x : G) (v : G'), {k : Q → ℤ | ∃ (ψ : TriangleClass (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x.1.1 θ.1 v.1.1)
      (f : D.Surface → ℤ),
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 ∧
        IsTriangleMultiplicities (D.curve i) (D.curve j) (D.curve l) ψ f ∧
        (∀ q ∈ Q, 0 ≤ f q) ∧ k = fun q : Q => f q}.Finite) :
    FlavourLevels.HasFiniteSupport
      (fun (x : G) (v : G') (n : ℤ) => triangleWeightCount s p x.1 θ v.1 n) where
  neg x v n hn := by
    have : IsEmpty (MinusTriangle.LevelTriangle (D.curve i) (D.curve j) (D.curve l) p K
        x.1 θ v.1 n) := ⟨fun t => by
      obtain ⟨f, -, h0, hm⟩ := exists_values_of_rigid Δ hfam hQ t.1
      exact hn.not_ge (hm p hp n t.2 ▸ h0 p hp)⟩
    exact finsum_of_isEmpty _
  finite x v := by
    refine ((hfin x v).image fun k => k ⟨p, hp⟩).subset fun n hn => ?_
    obtain ⟨t⟩ := TriangleLevels.nonempty_of_triangleWeightCount_ne_zero hn
    obtain ⟨f, hf, h0, hm⟩ := exists_values_of_rigid Δ hfam hQ t.1
    exact ⟨fun q => f q, ⟨t.1.1.1, f, t.1.1.2, hf, h0, rfl⟩, (hm p hp n t.2).symm⟩

include hij hjl hil hfam hQfin hQ hp in
/-- **Finite support, by the loops at the last corners.** -/
theorem hasFiniteSupport_triangleWeightCount_third
    (hfree : ∀ n : Fin D.d → ℤ, ∃ (φ : WhitneyClass (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) θ.1 θ.1) (f : D.Surface → ℤ),
        IsDomain (range ∘ D.curve j) (range ∘ D.curve l) φ f ∧
        IsMaslovIndex (range ∘ D.curve j) (range ∘ D.curve l) φ 0 ∧ (∀ q ∈ Q, f q = 0) ∧
        ∀ k t, (∀ m, D.curve j k (Circle.exp t) ∉ range (D.curve l m)) →
          HasJump f (D.curve j k) t (n k))
    (hloop : ∀ v ∈ G', ∀ (φ : WhitneyClass (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve l)) (v : D.Generator i l).1 v.1) (g : D.Surface → ℤ),
      IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve l) φ 0 →
        IsDomain (range ∘ D.curve i) (range ∘ D.curve l) φ g →
        (∀ q ∈ Q, 0 ≤ g q) → ∀ q ∈ Q, g q = 0) :
    FlavourLevels.HasFiniteSupport
      (fun (x : G) (v : G') (n : ℤ) => triangleWeightCount s p x.1 θ v.1 n) :=
  hasFiniteSupport_of_finite_values Δ hfam hQ s hp fun x v =>
    finite_values_of_loops_third (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
      (D.isCurveFamily_curve l) (D.transverse i j hij) (D.transverse j l hjl)
      (D.transverse i l hil) hQfin (fun q hq => ⟨hQ q hq i, hQ q hq j, hQ q hq l⟩)
      x.1.2 θ.2 v.1.2 hfree (hloop v.1 v.2) 0

end Counts

end FurtherTheory
