/-
Chains of discs with a lower bound on their indices at the vertices of triangles.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.BoundedCharts

/-!
# Chains of discs of bounded index

A chain of discs at a vertex of a triangle splices into the class of the triangle: multiplicities
and turns add up, and the index rises by the sum of lower bounds on the indices of the discs.  The
discs may be holomorphic for different complex structures.  For chains of holomorphic discs of one
path these are `FloerAnalysis.MultiDiagram.exists_spliceFirst_chain` and its companions.

## Main definitions

* `FurtherTheory.FloerNaturality.IsIndexChain`: the chains.
* `FurtherTheory.FloerNaturality.IsNonnegChain`: those of discs of non-negative index.
* `FurtherTheory.FloerNaturality.HasPositiveIndexOn`: non-constant discs of a path have positive
  index on a set of generators.

## Main results

* `FurtherTheory.FloerNaturality.HasPositiveIndexOn.isIndexChain`: chains of discs of a path.
* `FurtherTheory.FloerNaturality.IsIndexChain.exists_spliceFirst`,
  `FurtherTheory.FloerNaturality.IsIndexChain.exists_spliceSecond`,
  `FurtherTheory.FloerNaturality.IsIndexChain.exists_spliceThird`: the spliced classes.
-/

open Complex Filter Set Metric HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.FloerNaturality

/-- What adds up at every step of a chain adds up along the chain. -/
theorem chain_induction {G M : Type*} [AddCommMonoid M] {Q : G → M → Prop} {L : ℕ}
    {p : Fin (L + 1) → G} {a : Fin L → M}
    (hstep : ∀ k m, Q (p k.succ) m → Q (p k.castSucc) (m + a k)) {m : M}
    (h : Q (p (Fin.last L)) m) : Q (p 0) (m + ∑ k, a k) := by
  induction L with
  | zero => simpa using h
  | succ L ih =>
    have h' := hstep 0 _ (ih (p := p ∘ Fin.succ) (a := a ∘ Fin.succ)
      (fun k m hm => by simpa [Fin.castSucc_succ] using hstep k.succ m hm)
      (by simpa [Fin.succ_last] using h))
    rw [Fin.sum_univ_succ, add_comm (a 0), ← add_assoc]
    exact h'

/-- The same from the first member of the chain to the last. -/
theorem chain_induction_last {G M : Type*} [AddCommMonoid M] {Q : G → M → Prop} {L : ℕ}
    {p : Fin (L + 1) → G} {a : Fin L → M}
    (hstep : ∀ k m, Q (p k.castSucc) m → Q (p k.succ) (m + a k)) {m : M} (h : Q (p 0) m) :
    Q (p (Fin.last L)) (m + ∑ k, a k) := by
  induction L with
  | zero => simpa using h
  | succ L ih =>
    rw [Fin.sum_univ_castSucc, ← add_assoc, ← Fin.succ_last]
    exact hstep (Fin.last L) _ (ih (p := p ∘ Fin.castSucc) (a := a ∘ Fin.castSucc)
      (fun k m hm => by simpa [Fin.castSucc_succ] using hstep k.castSucc m hm) (by simpa using h))

/-- The multiplicity of the class of a disc does not depend on the names of its ends. -/
theorem hasClassMultiplicity_of_isWhitneyDisk {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b : Fin d → Set S}
    {x y x' y' : SymmetricProductSpace S d}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {p : S} {n : ℤ}
    (h : IsWhitneyDisk (torus a) (torus b) x y u) (h' : IsWhitneyDisk (torus a) (torus b) x' y' u)
    (hn : HasClassMultiplicity SymmetricProductSpace.mk a b p (Quot.mk _ ⟨u, h⟩) n) :
    HasClassMultiplicity SymmetricProductSpace.mk a b p (Quot.mk _ ⟨u, h'⟩) n :=
  hasClassMultiplicity_congr_ends ((h.1 StripPath.bottomPoint rfl).symm.trans (h'.1 _ rfl))
    ((h.2.1 StripPath.topPoint rfl).symm.trans (h'.2.1 _ rfl)) h h' hn

variable {N : ℕ} {D : MultiDiagram N}

/-- Among the discs `w` those at the indices `ι k` have index at least `ν k` and join `x₀` to `x₁`
through the generators `p`. -/
structure IsIndexChain {a b : Fin N} (x₀ x₁ : D.Generator a b) {m : ℕ}
    (w : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) {l : ℕ}
    (ι : Fin l → Fin m) (p : Fin (l + 1) → D.Generator a b) (ν : Fin l → ℤ) : Prop where
  /-- No disc is used twice. -/
  injective : Function.Injective ι
  /-- The chain starts at `x₀`. -/
  first : p 0 = x₀
  /-- It ends at `x₁`. -/
  last : p (Fin.last l) = x₁
  /-- The discs join the generators of the chain and have at least the given indices. -/
  index : ∀ k, ∃ (h : IsWhitneyDisk (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b))
    (p k.castSucc).1 (p k.succ).1 (w (ι k))) (μ : ℤ),
      IsMaslovIndex (range ∘ D.curve a) (range ∘ D.curve b)
        (Quot.mk _ ⟨w (ι k), h⟩ : D.DiscClass (p k.castSucc) (p k.succ)) μ ∧ ν k ≤ μ

/-- Among the discs `w` those at the indices `ι k` have non-negative index and join `x₀` to `x₁`
through the generators `p`. -/
abbrev IsNonnegChain {a b : Fin N} (x₀ x₁ : D.Generator a b) {m : ℕ}
    (w : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) {l : ℕ}
    (ι : Fin l → Fin m) (p : Fin (l + 1) → D.Generator a b) : Prop :=
  IsIndexChain x₀ x₁ w ι p 0

/-- The set `s` of generators contains with one end of a Whitney disc the other one, and
non-constant holomorphic discs of the path between its members have index at least one. -/
structure HasPositiveIndexOn (D : MultiDiagram N) {a b : Fin N}
    (P : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
    (s : Set (D.Generator a b)) : Prop where
  /-- Discs do not leave the set. -/
  mem_iff : ∀ {p q : D.Generator a b}, D.DiscClass p q → (p ∈ s ↔ q ∈ s)
  /-- The discs of the path have positive index. -/
  one_le : ∀ {p q : D.Generator a b}, p ∈ s → ∀ φ : D.DiscClass p q,
    ∀ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) P (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b))
      p.1 q.1 φ, (∃ z z', w z ≠ w z') →
    ∀ μ, IsMaslovIndex (range ∘ D.curve a) (range ∘ D.curve b) φ μ → 1 ≤ μ

section DiscChain

variable {a b : Fin N} {P : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
  {x₀ x₁ : D.Generator a b} {m : ℕ} {xs ys : Fin m → SymmetricProductSpace D.Surface D.d}
  {w : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {l : ℕ}
  {ι : Fin l → Fin m} {p : Fin (l + 1) → D.Generator a b} {s : Set (D.Generator a b)}

/-- A chain of discs stays in the set or off it. -/
theorem HasPositiveIndexOn.mem_iff_of_isDiscChain (h1 : HasPositiveIndexOn D P s)
    (h : D.IsDiscChain P x₀ x₁ xs ys w ι p) (k : Fin (l + 1)) : p k ∈ s ↔ x₀ ∈ s := by
  induction k using Fin.induction with
  | zero => rw [h.first]
  | succ k ih =>
    obtain ⟨hw, -⟩ := h.mem k
    exact (h1.mem_iff (Quot.mk _ ⟨w (ι k), hw⟩)).symm.trans ih

/-- Chains in a set on which non-constant discs have positive index. -/
theorem HasPositiveIndexOn.isIndexChain (h1 : HasPositiveIndexOn D P s) (hab : a ≠ b)
    (h : D.IsDiscChain P x₀ x₁ xs ys w ι p) (hx : x₀ ∈ s) : IsIndexChain x₀ x₁ w ι p 1 where
  injective := h.injective
  first := h.first
  last := h.last
  index k := by
    obtain ⟨hw, hmem, z, hne⟩ := h.mem k
    obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex (D.isCurveFamily_curve a)
      (D.isCurveFamily_curve b) (D.transverse a b hab)
      (Quot.mk _ ⟨w (ι k), hw⟩ : D.DiscClass (p k.castSucc) (p k.succ))
    exact ⟨hw, μ, hμ, h1.one_le ((h1.mem_iff_of_isDiscChain h _).2 hx) _ _ hmem
      ⟨z, StripPath.topPoint, fun he => hne (he.trans (hw.2.1 _ rfl))⟩ μ hμ⟩

/-- Where all non-constant discs have positive index, they have it on the set of all generators. -/
theorem hasPositiveIndexOn_univ (h1 : D.HasPositiveIndex a b P) :
    HasPositiveIndexOn D P (univ : Set (D.Generator a b)) :=
  ⟨fun _ => Iff.rfl, fun _ φ => h1 _ _ φ⟩

/-- Chains of a path for which non-constant discs have positive index. -/
theorem isIndexChain_of_isDiscChain (hab : a ≠ b) (h1 : D.HasPositiveIndex a b P)
    (h : D.IsDiscChain P x₀ x₁ xs ys w ι p) : IsIndexChain x₀ x₁ w ι p 1 :=
  (hasPositiveIndexOn_univ h1).isIndexChain hab h (mem_univ _)

end DiscChain

/-- Smaller bounds on the indices. -/
theorem IsIndexChain.mono {a b : Fin N} {x₀ x₁ : D.Generator a b} {m : ℕ}
    {w : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {l : ℕ}
    {ι : Fin l → Fin m} {p : Fin (l + 1) → D.Generator a b} {ν ν' : Fin l → ℤ}
    (h : IsIndexChain x₀ x₁ w ι p ν) (hν : ν' ≤ ν) : IsIndexChain x₀ x₁ w ι p ν' :=
  { h with
    index := fun k => (h.index k).imp fun _ ⟨μ, hμ, hle⟩ => ⟨μ, hμ, (hν k).trans hle⟩ }

variable {i j l : Fin N} {κ : Type*} {q : κ → D.Surface} {κ' : Type*}
  {h : κ' → C(SymmetricProductSpace D.Surface D.d, Circle)} {t : κ' → ℝ × ℝ}

namespace IsIndexChain

/-- A chain of discs at the first vertex splices into a class of triangles, to which it adds the
bounds on its indices, its multiplicities and its turns. -/
theorem exists_spliceFirst (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hq : ∀ o a k, q o ∉ (range ∘ D.curve a) k) {x x' : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l} {m : ℕ} {xs ys : Fin m → SymmetricProductSpace D.Surface D.d}
    {w : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {L : ℕ}
    {ι : Fin L → Fin m} {p : Fin (L + 1) → D.Generator i j} {ν : Fin L → ℤ}
    (hch : IsIndexChain x x' w ι p ν)
    (hw : ∀ k, IsWhitneyDisk (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (xs k) (ys k)
      (w k)) {n : κ → Fin m → ℤ}
    (hn : ∀ o k, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i)
      (range ∘ D.curve j) (q o) (Quot.mk _ ⟨w k, hw k⟩) (n o k))
    {c : D.TriClass x' y v} {n₀ : κ → ℤ} {μ : ℤ} (hc : D.IndexAtLeast c μ)
    (hn₀ : ∀ o, IsTriangleMultiplicity (q o) c (n₀ o)) {f : Fin m → κ' → ℝ}
    (hf : ∀ k a (Θ : C(closedBall (0 : ℂ) 1, ℝ)), (∀ z, Circle.exp (Θ z) = h a (w k z)) →
      Θ StripPath.topPoint - Θ StripPath.bottomPoint = f k a) (ht : HasTurns h c t) :
    ∃ c' : D.TriClass x y v, D.IndexAtLeast c' (μ + ∑ k, ν k) ∧
      (∀ o, IsTriangleMultiplicity (q o) c' (n₀ o + ∑ k, n o (ι k))) ∧
      HasTurns h c' (fun a => ((t a).1 + ∑ k, f (ι k) a, (t a).2 + ∑ k, f (ι k) a)) := by
  obtain rfl := hch.first
  obtain rfl := hch.last
  have key := chain_induction (p := p)
    (Q := fun (x : D.Generator i j) (s : ℤ × (κ → ℤ) × (κ' → ℝ × ℝ)) => ∃ c' : D.TriClass x y v,
      D.IndexAtLeast c' s.1 ∧ (∀ o, IsTriangleMultiplicity (q o) c' (s.2.1 o)) ∧
        HasTurns h c' s.2.2)
    (a := fun k => (ν k, fun o => n o (ι k), fun a => (f (ι k) a, f (ι k) a))) (m := (μ, n₀, t))
    (fun k s ⟨c₁, ⟨ν₁, hν₁, hle⟩, hn₁, ht₁⟩ => ?_) ⟨c, hc, hn₀, ht⟩
  · simpa [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.add_def, Prod.add_def] using key
  · obtain ⟨hwd, μ', hμ', hle'⟩ := hch.index k
    refine ⟨spliceFirst (Quot.mk _ ⟨w (ι k), hwd⟩) c₁, ⟨μ' + ν₁,
      Polygon.isTriangleIndex_spliceFirst (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
        (D.isCurveFamily_curve l) (D.transverse i j hij) (D.transverse j l hjl)
        (D.transverse i l hil) hμ' hν₁, (add_comm s.1 (ν k)).trans_le (add_le_add hle' hle)⟩,
      fun o => ?_, ht₁.spliceFirst hwd (hf (ι k))⟩
    rw [show (s + _ : ℤ × (κ → ℤ) × (κ' → ℝ × ℝ)).2.1 o = n o (ι k) + s.2.1 o from add_comm _ _]
    exact isTriangleMultiplicity_spliceFirst (hq o i) (hq o j) (hq o l)
      (hasClassMultiplicity_of_isWhitneyDisk (hw _) hwd (hn o _)) (hn₁ o)

/-- A chain of discs at the second vertex splices into a class of triangles, to which it adds the
bounds on its indices, its multiplicities and its turns. -/
theorem exists_spliceSecond (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hq : ∀ o a k, q o ∉ (range ∘ D.curve a) k) {x : D.Generator i j} {y y' : D.Generator j l}
    {v : D.Generator i l} {m : ℕ} {xs ys : Fin m → SymmetricProductSpace D.Surface D.d}
    {w : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {L : ℕ}
    {ι : Fin L → Fin m} {p : Fin (L + 1) → D.Generator j l} {ν : Fin L → ℤ}
    (hch : IsIndexChain y y' w ι p ν)
    (hw : ∀ k, IsWhitneyDisk (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) (xs k) (ys k)
      (w k)) {n : κ → Fin m → ℤ}
    (hn : ∀ o k, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve j)
      (range ∘ D.curve l) (q o) (Quot.mk _ ⟨w k, hw k⟩) (n o k))
    {c : D.TriClass x y' v} {n₀ : κ → ℤ} {μ : ℤ} (hc : D.IndexAtLeast c μ)
    (hn₀ : ∀ o, IsTriangleMultiplicity (q o) c (n₀ o)) {f : Fin m → κ' → ℝ}
    (hf : ∀ k a (Θ : C(closedBall (0 : ℂ) 1, ℝ)), (∀ z, Circle.exp (Θ z) = h a (w k z)) →
      Θ StripPath.topPoint - Θ StripPath.bottomPoint = f k a) (ht : HasTurns h c t) :
    ∃ c' : D.TriClass x y v, D.IndexAtLeast c' (μ + ∑ k, ν k) ∧
      (∀ o, IsTriangleMultiplicity (q o) c' (n₀ o + ∑ k, n o (ι k))) ∧
      HasTurns h c' (fun a => ((t a).1 - ∑ k, f (ι k) a, (t a).2)) := by
  obtain rfl := hch.first
  obtain rfl := hch.last
  have key := chain_induction (p := p)
    (Q := fun (y : D.Generator j l) (s : ℤ × (κ → ℤ) × (κ' → ℝ × ℝ)) => ∃ c' : D.TriClass x y v,
      D.IndexAtLeast c' s.1 ∧ (∀ o, IsTriangleMultiplicity (q o) c' (s.2.1 o)) ∧
        HasTurns h c' s.2.2)
    (a := fun k => (ν k, fun o => n o (ι k), fun a => (-f (ι k) a, 0))) (m := (μ, n₀, t))
    (fun k s ⟨c₁, ⟨ν₁, hν₁, hle⟩, hn₁, ht₁⟩ => ?_) ⟨c, hc, hn₀, ht⟩
  · simpa [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.add_def, Prod.add_def,
      sub_eq_add_neg] using key
  · obtain ⟨hwd, μ', hμ', hle'⟩ := hch.index k
    refine ⟨spliceSecond (Quot.mk _ ⟨w (ι k), hwd⟩) c₁, ⟨μ' + ν₁,
      Polygon.isTriangleIndex_spliceSecond (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
        (D.isCurveFamily_curve l) (D.transverse i j hij) (D.transverse j l hjl)
        (D.transverse i l hil) hμ' hν₁, (add_comm s.1 (ν k)).trans_le (add_le_add hle' hle)⟩,
      fun o => ?_, ?_⟩
    · rw [show (s + _ : ℤ × (κ → ℤ) × (κ' → ℝ × ℝ)).2.1 o = n o (ι k) + s.2.1 o from add_comm _ _]
      exact isTriangleMultiplicity_spliceSecond (hq o i) (hq o j) (hq o l)
        (hasClassMultiplicity_of_isWhitneyDisk (hw _) hwd (hn o _)) (hn₁ o)
    · convert ht₁.spliceSecond hwd (hf (ι k)) using 1
      funext a
      exact Prod.ext (sub_eq_add_neg _ _).symm (add_zero _)

/-- A chain of discs at the third vertex splices into a class of triangles, to which it adds the
bounds on its indices, its multiplicities and its turns. -/
theorem exists_spliceThird (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hq : ∀ o a k, q o ∉ (range ∘ D.curve a) k) {x : D.Generator i j} {y : D.Generator j l}
    {v v' : D.Generator i l} {m : ℕ} {xs ys : Fin m → SymmetricProductSpace D.Surface D.d}
    {w : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {L : ℕ}
    {ι : Fin L → Fin m} {p : Fin (L + 1) → D.Generator i l} {ν : Fin L → ℤ}
    (hch : IsIndexChain v' v w ι p ν)
    (hw : ∀ k, IsWhitneyDisk (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l)) (xs k) (ys k)
      (w k)) {n : κ → Fin m → ℤ}
    (hn : ∀ o k, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i)
      (range ∘ D.curve l) (q o) (Quot.mk _ ⟨w k, hw k⟩) (n o k))
    {c : D.TriClass x y v'} {n₀ : κ → ℤ} {μ : ℤ} (hc : D.IndexAtLeast c μ)
    (hn₀ : ∀ o, IsTriangleMultiplicity (q o) c (n₀ o)) {f : Fin m → κ' → ℝ}
    (hf : ∀ k a (Θ : C(closedBall (0 : ℂ) 1, ℝ)), (∀ z, Circle.exp (Θ z) = h a (w k z)) →
      Θ StripPath.topPoint - Θ StripPath.bottomPoint = f k a) (ht : HasTurns h c t) :
    ∃ c' : D.TriClass x y v, D.IndexAtLeast c' (μ + ∑ k, ν k) ∧
      (∀ o, IsTriangleMultiplicity (q o) c' (n₀ o + ∑ k, n o (ι k))) ∧
      HasTurns h c' (fun a => ((t a).1, (t a).2 + ∑ k, f (ι k) a)) := by
  obtain rfl := hch.first
  obtain rfl := hch.last
  have key := chain_induction_last (p := p)
    (Q := fun (v : D.Generator i l) (s : ℤ × (κ → ℤ) × (κ' → ℝ × ℝ)) => ∃ c' : D.TriClass x y v,
      D.IndexAtLeast c' s.1 ∧ (∀ o, IsTriangleMultiplicity (q o) c' (s.2.1 o)) ∧
        HasTurns h c' s.2.2)
    (a := fun k => (ν k, fun o => n o (ι k), fun a => (0, f (ι k) a))) (m := (μ, n₀, t))
    (fun k s ⟨c₁, ⟨ν₁, hν₁, hle⟩, hn₁, ht₁⟩ => ?_) ⟨c, hc, hn₀, ht⟩
  · simpa [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.add_def, Prod.add_def] using key
  · obtain ⟨hwd, μ', hμ', hle'⟩ := hch.index k
    refine ⟨spliceThird c₁ (Quot.mk _ ⟨w (ι k), hwd⟩), ⟨ν₁ + μ',
      Polygon.isTriangleIndex_spliceThird (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
        (D.isCurveFamily_curve l) (D.transverse i j hij) (D.transverse j l hjl)
        (D.transverse i l hil) hν₁ hμ', add_le_add hle hle'⟩,
      fun o => isTriangleMultiplicity_spliceThird (hq o i) (hq o j) (hq o l) (hn₁ o)
        (hasClassMultiplicity_of_isWhitneyDisk (hw _) hwd (hn o _)), ?_⟩
    convert ht₁.spliceThird hwd (hf (ι k)) using 1
    funext a
    exact Prod.ext (add_zero _) rfl

end IsIndexChain

end FurtherTheory.FloerNaturality
