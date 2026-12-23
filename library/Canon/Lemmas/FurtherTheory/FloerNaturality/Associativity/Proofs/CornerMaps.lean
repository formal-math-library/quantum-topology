/-
The maps with cycles in the corners of triangles are associative up to homotopy.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Associativity.Corners
import Canon.Lemmas.FurtherTheory.FloerNaturality.Associativity.Proofs.Associator

/-!
# Maps with cycles in the corners

The counts of triangles with a cycle in one corner are the maps of changes of circles.  For four
families of circles there are two cycles, and the remaining corner may be the first, the second or
the third one.  The two ways of composing the counts agree up to a null homotopy with both cycles in
the corners of rectangles (Ozsváth and Szabó, *Holomorphic disks and topological invariants for
closed three-manifolds*, Theorem 8.16).

## Main definitions

* `Associativity.rightProduct`, `Associativity.leftProduct`: the coefficients of the product with a
  chain from the right and from the left.

## Main results

* `Associativity.IsAssociator.convolve_right`: cycles in the second and third corner.
* `Associativity.IsAssociator.convolve_outer`: cycles in the first and third corner.
* `Associativity.IsAssociator.convolve_left`: cycles in the first and second corner.
* `Associativity.IsAssociator.finite_setOf_ne_zero`: finitely many multiplicities.
-/

open Set HeegaardFloer FloerAnalysis FloerTheory.TriangleEdges
open FloerAnalysis.FlavourLevels (convolve IsSummable)
open scoped ENNReal

noncomputable section

namespace FurtherTheory.FloerNaturality.Associativity

variable {N : ℕ} {D : MultiDiagram N} {i j l o : Fin N}

/-- The coefficients of the product `x ↦ x · θ` with a chain of the second pair. -/
abbrev rightProduct (m : Fin D.k) (K : D.FamilyOn)
    (θ : D.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2) :
    D.Generator i j → D.Generator i l → ℤ → ZMod 2 :=
  cornerSum (triangles m K) θ

/-- The coefficients of the product `y ↦ θ · y` with a chain of the first pair. -/
abbrev leftProduct (m : Fin D.k) (K : D.FamilyOn)
    (θ : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2) :
    D.Generator j l → D.Generator i l → ℤ → ZMod 2 :=
  cornerSum (fun y x v => triangles m K x y v) θ

/-- Triangles of a regular family have no negative multiplicities. -/
theorem triangles_of_neg {Δ : MultiAnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {J : Fin N → Fin N → D.PathOn} {K : D.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K)
    (m : Fin D.k) (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) {n : ℤ}
    (hn : n < 0) : triangles m K x y v n = 0 := by
  obtain ⟨-, T, -, hfam⟩ := hK
  refine (congrArg (fun A : Set _ => ((A.ncard : ℕ) : ZMod 2))
    (eq_empty_iff_forall_notMem.2 ?_)).trans (by simp)
  rintro u ⟨ψ, -, hm, hu⟩
  exact absurd (Δ.multiplicity_nonneg_of_triangle hfam hu
    (Δ.marked_finite_and_off.2 _ (Δ.w_mem m)) ((hm n).2 rfl)).1 hn.not_ge

namespace IsAssociator

variable {m : Fin D.k} {J : Fin N → Fin N → D.PathOn} {K₁ K₂ K₃ K₄ : D.FamilyOn}
  {H : D.Generator i j → D.Generator j l → D.Generator l o → D.Generator i o → ℤ → ZMod 2}
  (hH : IsAssociator m J K₁ K₂ K₃ K₄ H)

include hH

/-- The associator has no negative multiplicities. -/
theorem of_neg (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
    (v : D.Generator i o) {n : ℤ} (hn : n < 0) : H x y z v n = 0 := by
  by_contra h
  obtain ⟨R, -, hR, hnn⟩ := hH.exists_class x y z v n h
  exact hn.not_ge (hnn _ (D.w_notMem_familySet m) n hR)

/-- **The associator has finitely many multiplicities** between corners where comparable rectangle
classes of index minus one have one multiplicity at the basepoint. -/
theorem finite_setOf_ne_zero (Δ : MultiAnalyticData D) (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o)
    (hio : i ≠ o) {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o}
    {v : D.Generator i o} (h : ∀ (R R' : D.RectClass x y z v) (n n' : ℤ),
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R (-1) →
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R' (-1) →
      HasRectangleWinding (D.w m) R n → HasRectangleWinding (D.w m) R' n' →
      (∀ q ∉ ⋃ a, familySet D.curve a, ∀ k k', HasRectangleWinding q R k →
        HasRectangleWinding q R' k' → k ≤ k') → n = n') :
    {n | H x y z v n ≠ 0}.Finite := by
  classical
  have hoff := Δ.marked_finite_and_off
  have : Finite Δ.marked := hoff.1.to_subtype
  choose f hfc _ hf using fun R : D.RectClass x y z v =>
    D.exists_rectangleDomain_of_class hij hjl hlo hio R
  choose R hμ hn hnn using fun n : {n | H x y z v n ≠ 0} => hH.exists_class x y z v n.1 n.2
  set g : {n | H x y z v n ≠ 0} → Δ.marked → ℕ := fun n q => (f (R n) q).toNat
  have h0 : ∀ n (q : Δ.marked), ((g n q : ℕ) : ℤ) = f (R n) q := fun n q =>
    Int.toNat_of_nonneg (hnn n q (hoff.2 q q.2) _ ((hf _ _ (hoff.2 q q.2) _).2 rfl))
  have hg : ∀ n n', g n ≤ g n' → n = n' := fun n n' hle => Subtype.ext <|
    h (R n) (R n') n.1 n'.1 (hμ n) (hμ n') (hn n) (hn n') fun q hq k k' hk hk' => by
      obtain ⟨q', hq', hqq⟩ := Δ.meetsEveryRegion q hq
      have hc : ∀ χ, f χ q = f χ q' := fun χ => (isPreconnected_connectedComponentIn).constant
        ((hfc χ).mono (connectedComponentIn_subset _ _)) (mem_connectedComponentIn hq) hqq
      rw [(hf _ _ hq _).1 hk, (hf _ _ hq _).1 hk', hc, hc, ← h0 n ⟨q', hq'⟩, ← h0 n' ⟨q', hq'⟩]
      exact Int.ofNat_le.2 (hle ⟨q', hq'⟩)
  have hfin : (range g).Finite := by
    refine IsAntichain.finite_of_wellQuasiOrdered (r := (· ≤ ·)) ?_ wellQuasiOrdered_le
    rintro _ ⟨n, rfl⟩ _ ⟨n', rfl⟩ hne hle
    exact hne (congrArg g (hg n n' hle))
  have := hfin.to_subtype
  have : Finite {n | H x y z v n ≠ 0} := Finite.of_injective (rangeFactorization g) fun n n' e =>
    hg n n' (le_of_eq (congrArg Subtype.val e))
  exact toFinite _

variable {Δ : MultiAnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hij : i ≠ j) (hjl : j ≠ l)
  (hlo : l ≠ o) (hil : i ≠ l) (hjo : j ≠ o) (hio : i ≠ o) (hK₁ : Δ.IsRegularFamily p J i j l K₁)
  (hK₂ : Δ.IsRegularFamily p J i l o K₂) (hK₃ : Δ.IsRegularFamily p J j l o K₃)
  (hK₄ : Δ.IsRegularFamily p J i j o K₄)

include hij hjl hlo hil hjo hio hK₁ hK₂ hK₃ hK₄

/-- **Associativity with cycles in the second and third corner.** -/
theorem convolve_right (θ₁ : D.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2)
    (θ₂ : D.Generator l o × ↥(Iic (0 : ℤ)) →₀ ZMod 2)
    (hθ₁ : ∀ y' (k : ℤ), k ≤ 0 →
      θ₁.sum (fun y r => r * discs m (J j l) y.1 y' ((y.2 : ℤ) - k)) = 0)
    (hθ₂ : ∀ z' (k : ℤ), k ≤ 0 →
      θ₂.sum (fun z r => r * discs m (J l o) z.1 z' ((z.2 : ℤ) - k)) = 0)
    (hs : IsSummable (rightProduct m K₃ θ₂ : D.Generator j l → _) (Iic 0)) {x : D.Generator i j}
    {v : D.Generator i o}
    (hanti : ∀ y ∈ θ₁.support, ∀ z ∈ θ₂.support, HasRectangleAntichain x y.1 z.1 v) (n : ℤ) :
    convolve (rightProduct m K₁ θ₁) (rightProduct m K₂ θ₂) x v n +
      rightProduct m K₄ (levelMap (rightProduct m K₃ θ₂) (Iic 0) θ₁) x v n +
      convolve (discs m (J i j)) (cornersSum θ₁ θ₂ H) x v n +
      convolve (cornersSum θ₁ θ₂ H) (discs m (J i o)) x v n = 0 := by
  have := (D.pair i j hij).finite_generator
  have := (D.pair j l hjl).finite_generator
  have := (D.pair l o hlo).finite_generator
  have := (D.pair i l hil).finite_generator
  have := (D.pair j o hjo).finite_generator
  have := (D.pair i o hio).finite_generator
  exact convolve_corners_assoc θ₁ θ₂ (fun x y v n => triangles_of_neg hK₁ m x y v)
    (fun x y v n => triangles_of_neg hK₂ m x y v) (fun x y v n => triangles_of_neg hK₃ m x y v)
    (fun x y v n => triangles_of_neg hK₄ m x y v) (fun x y z v n => hH.of_neg x y z v)
    (fun x x' n => DiscLevels.count_of_neg x x') (fun x x' n => DiscLevels.count_of_neg x x')
    (fun x x' n => DiscLevels.count_of_neg x x') (fun x x' n => DiscLevels.count_of_neg x x') hs
    hθ₁ hθ₂ (fun y hy z hz n => hH.assoc x y.1 z.1 v (hanti y hy z hz) n) n

/-- **Associativity with cycles in the first and third corner.** -/
theorem convolve_outer (θ₁ : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2)
    (θ₂ : D.Generator l o × ↥(Iic (0 : ℤ)) →₀ ZMod 2)
    (hθ₁ : ∀ x' (k : ℤ), k ≤ 0 →
      θ₁.sum (fun x r => r * discs m (J i j) x.1 x' ((x.2 : ℤ) - k)) = 0)
    (hθ₂ : ∀ z' (k : ℤ), k ≤ 0 →
      θ₂.sum (fun z r => r * discs m (J l o) z.1 z' ((z.2 : ℤ) - k)) = 0)
    {y : D.Generator j l} {v : D.Generator i o}
    (hanti : ∀ x ∈ θ₁.support, ∀ z ∈ θ₂.support, HasRectangleAntichain x.1 y z.1 v) (n : ℤ) :
    convolve (leftProduct m K₁ θ₁) (rightProduct m K₂ θ₂) y v n +
      convolve (rightProduct m K₃ θ₂) (leftProduct m K₄ θ₁) y v n +
      convolve (discs m (J j l)) (cornersSum θ₁ θ₂ fun y x z v => H x y z v) y v n +
      convolve (cornersSum θ₁ θ₂ fun y x z v => H x y z v) (discs m (J i o)) y v n = 0 := by
  have := (D.pair i j hij).finite_generator
  have := (D.pair j l hjl).finite_generator
  have := (D.pair l o hlo).finite_generator
  have := (D.pair i l hil).finite_generator
  have := (D.pair j o hjo).finite_generator
  have := (D.pair i o hio).finite_generator
  exact convolve_outer_corners_assoc θ₂ θ₁ (fun x y v n => triangles_of_neg hK₁ m x y v)
    (fun x y v n => triangles_of_neg hK₂ m x y v) (fun x y v n => triangles_of_neg hK₃ m x y v)
    (fun x y v n => triangles_of_neg hK₄ m x y v) (fun x y z v n => hH.of_neg x y z v)
    (fun x x' n => DiscLevels.count_of_neg x x') (fun x x' n => DiscLevels.count_of_neg x x')
    (fun x x' n => DiscLevels.count_of_neg x x') (fun x x' n => DiscLevels.count_of_neg x x')
    hθ₁ hθ₂ (fun x hx z hz n => hH.assoc x.1 y z.1 v (hanti x hx z hz) n) n

/-- **Associativity with cycles in the first and second corner.** -/
theorem convolve_left (θ₁ : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2)
    (θ₂ : D.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2)
    (hθ₁ : ∀ x' (k : ℤ), k ≤ 0 →
      θ₁.sum (fun x r => r * discs m (J i j) x.1 x' ((x.2 : ℤ) - k)) = 0)
    (hθ₂ : ∀ y' (k : ℤ), k ≤ 0 →
      θ₂.sum (fun y r => r * discs m (J j l) y.1 y' ((y.2 : ℤ) - k)) = 0)
    (hs : IsSummable (leftProduct m K₁ θ₁ : D.Generator j l → _) (Iic 0)) {z : D.Generator l o}
    {v : D.Generator i o}
    (hanti : ∀ x ∈ θ₁.support, ∀ y ∈ θ₂.support, HasRectangleAntichain x.1 y.1 z v) (n : ℤ) :
    convolve (leftProduct m K₃ θ₂) (leftProduct m K₄ θ₁) z v n +
      leftProduct m K₂ (levelMap (leftProduct m K₁ θ₁) (Iic 0) θ₂) z v n +
      convolve (discs m (J l o)) (cornersSum θ₂ θ₁ fun z y x v => H x y z v) z v n +
      convolve (cornersSum θ₂ θ₁ fun z y x v => H x y z v) (discs m (J i o)) z v n = 0 := by
  have := (D.pair i j hij).finite_generator
  have := (D.pair j l hjl).finite_generator
  have := (D.pair l o hlo).finite_generator
  have := (D.pair i l hil).finite_generator
  have := (D.pair j o hjo).finite_generator
  have := (D.pair i o hio).finite_generator
  exact convolve_first_corners_assoc θ₂ θ₁ (fun x y v n => triangles_of_neg hK₁ m x y v)
    (fun x y v n => triangles_of_neg hK₂ m x y v) (fun x y v n => triangles_of_neg hK₃ m x y v)
    (fun x y v n => triangles_of_neg hK₄ m x y v) (fun x y z v n => hH.of_neg x y z v)
    (fun x x' n => DiscLevels.count_of_neg x x') (fun x x' n => DiscLevels.count_of_neg x x')
    (fun x x' n => DiscLevels.count_of_neg x x') (fun x x' n => DiscLevels.count_of_neg x x') hs
    hθ₁ hθ₂ (fun x hx y hy n => hH.assoc x.1 y.1 z v (hanti x hx y hy) n) n

end IsAssociator

end FurtherTheory.FloerNaturality.Associativity
