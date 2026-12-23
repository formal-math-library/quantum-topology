/-
Lemmas only: guards against domains of loops and of pairs of equivalent families.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Associativity.Antichain
import Canon.Lemmas.FurtherTheory.FloerNaturality.Edges.Proofs.Differences
import Canon.Lemmas.FurtherTheory.FloerNaturality.Translate.Proofs.Guards
import Canon.Lemmas.FurtherTheory.TriangleLevels.Proofs.AntichainEnds
import Canon.Lemmas.FloerTheory.HFInvariance.Finger.Proofs.LoopGuard
import Canon.Lemmas.FloerAnalysis.HS.Proofs.SmallTriangleLimit

/-!
# Guards of blocks

Let some families of a multi-diagram span the same windings.  The condition that the domain of a
loop at a generator together with periodic domains of pairs of these families is not bounded below
by half the index of the loop, unless it is constant, gives all antichains of domains of discs,
triangles and rectangles with one corner there and torsion corners between these families (Ozsváth
and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*, Section 8.4).

## Main definitions

* `FurtherTheory.FloerNaturality.HasDomainGuard`: the condition for a group of functions.
* `FurtherTheory.FloerNaturality.HasBlockGuard`: that for the periodic domains of a block.
* `FurtherTheory.FloerNaturality.DifferByLoops`: rectangles that differ by loops at the last corner.

## Main results

* `FurtherTheory.FloerNaturality.HasDomainGuard.hasLoopGuard`: discs.
* `FurtherTheory.FloerNaturality.HasBlockGuard.hasTriangleAntichain`: triangles.
* `FurtherTheory.FloerNaturality.HasDomainGuard.hasRectangleAntichain`: rectangles.
* `FurtherTheory.FloerNaturality.HasBlockGuard.of_triangles`: guards pass along triangles.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
open FloerTheory (mem_offCurves_of_notMem HasLoopGuard)
open scoped Manifold

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {i j l o : Fin N} {T T' : Set (Fin N)} {W W' : Set D.Surface}
  {B B' : AddSubgroup (D.Surface → ℤ)}

/-- A loop of index `2 m` at a generator of `S` whose domain and a member of `B` have a sum that is
at least `m` off the circles and equal to `m` at `W` has the constant sum `m`. -/
def HasDomainGuard (D : MultiDiagram N) (B : AddSubgroup (D.Surface → ℤ)) (W : Set D.Surface)
    (S : Set (D.Generator i j)) : Prop :=
  ∀ x ∈ S, ∀ (φ : D.DiscClass x x) (m : ℤ) (g : D.Surface → ℤ), ∀ P ∈ B,
    IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ (2 * m) →
    IsDomain (range ∘ D.curve i) (range ∘ D.curve j) φ g → (∀ p ∈ W, g p + P p = m) →
    (∀ p ∉ ⋃ a, familySet D.curve a, m ≤ g p + P p) →
      ∀ p ∉ ⋃ a, familySet D.curve a, g p + P p = m

/-- The guard against periodic domains of pairs of families in `T`. -/
abbrev HasBlockGuard (D : MultiDiagram N) (T : Set (Fin N)) (W : Set D.Surface)
    (S : Set (D.Generator i j)) : Prop :=
  HasDomainGuard D (blockDomains D T) W S

/-- Every class of rectangles has its windings. -/
theorem exists_isRectangleMultiplicities {x : D.Generator i j} {y : D.Generator j l}
    {z : D.Generator l o} {v : D.Generator i o} (R : D.RectClass x y z v) :
    ∃ f, HS.IsRectangleMultiplicities (D.curve i) (D.curve j) (D.curve l) (D.curve o) R f := by
  classical
  refine ⟨fun w => if h : ∃ n, HasRectangleWinding w R n then h.choose else 0,
    fun w h₁ h₂ h₃ h₄ => ?_⟩
  have h := (existsUnique_hasRectangleWinding (a := range ∘ D.curve i) (b := range ∘ D.curve j)
    (c := range ∘ D.curve l) (e := range ∘ D.curve o) h₁ h₂ h₃ h₄ R).exists
  simp only [dif_pos h]
  exact h.choose_spec

/-- Classes of one index with the corners `x`, `y`, `z`, `v` differ by loops at the last corner and
members of `B`. -/
def DifferByLoops (B : AddSubgroup (D.Surface → ℤ)) (x : D.Generator i j) (y : D.Generator j l)
    (z : D.Generator l o) (v : D.Generator i o) : Prop :=
  ∀ (R₀ R : D.RectClass x y z v) (μ : ℤ) (f₀ f : D.Surface → ℤ),
    Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R₀ μ →
    Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R μ →
    HS.IsRectangleMultiplicities (D.curve i) (D.curve j) (D.curve l) (D.curve o) R₀ f₀ →
    HS.IsRectangleMultiplicities (D.curve i) (D.curve j) (D.curve l) (D.curve o) R f →
    ∃ (φ : D.DiscClass v v) (m : ℤ) (g : D.Surface → ℤ), ∃ P ∈ B,
      IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve o) φ (2 * m) ∧
      IsDomain (range ∘ D.curve i) (range ∘ D.curve o) φ g ∧
      ∀ q ∉ ⋃ a, familySet D.curve a, g q + P q = f q - f₀ q + m

namespace HasBlockGuard

/-- Nothing or the basepoints are off the circles. -/
theorem notMem_of_mem_w : ∀ p ∈ range D.w, p ∉ ⋃ a, familySet D.curve a := by
  rintro _ ⟨m, rfl⟩
  exact D.w_notMem_familySet m

/-- A point off all circles is off each. -/
theorem notMem_range {r : D.Surface} (hr : r ∉ ⋃ a, familySet D.curve a) (a : Fin N) (k : Fin D.d) :
    r ∉ range (D.curve a k) := fun h => hr (mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨k, h⟩⟩)

end HasBlockGuard

open HasBlockGuard (notMem_of_mem_w notMem_range)

namespace HasDomainGuard

/-- A guard stays one for fewer functions and generators and when more values are prescribed. -/
theorem mono {S S' : Set (D.Generator i j)} (hS : HasDomainGuard D B W S) (hB : B' ≤ B)
    (hW : W ⊆ W') (hSS : S' ⊆ S) : HasDomainGuard D B' W' S' :=
  fun x hx φ m g P hP hμ hg hgW => hS x (hSS hx) φ m g P (hB hP) hμ hg fun p hp => hgW p (hW hp)

/-- Comparable functions that differ by a loop and a member of `B` are equal. -/
theorem eq_of_le {S : Set (D.Generator i j)} (hS : HasDomainGuard D B W S) {x : D.Generator i j}
    (hx : x ∈ S) (hW : ∀ p ∈ W, p ∉ ⋃ a, familySet D.curve a) {f₀ f : D.Surface → ℤ}
    (h : ∃ (φ : D.DiscClass x x) (m : ℤ) (g : D.Surface → ℤ), ∃ P ∈ B,
      IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ (2 * m) ∧
      IsDomain (range ∘ D.curve i) (range ∘ D.curve j) φ g ∧
      ∀ q ∉ ⋃ a, familySet D.curve a, g q + P q = f q - f₀ q + m)
    (hfW : ∀ p ∈ W, f₀ p = f p) (hle : ∀ p ∉ ⋃ a, familySet D.curve a, f₀ p ≤ f p) :
    ∀ p ∉ ⋃ a, familySet D.curve a, f₀ p = f p := by
  obtain ⟨φ, m, g, P, hP, hμ, hg, he⟩ := h
  have := hS x hx φ m g P hP hμ hg (fun p hp => by rw [he p (hW p hp), hfW p hp]; ring)
    fun p hp => by have := hle p hp; rw [he p hp]; omega
  intro p hp
  have h₁ := this p hp
  rw [he p hp] at h₁
  omega

section Rectangles

variable {S : Set (D.Generator i o)} {x : D.Generator i j} {y : D.Generator j l}
  {z : D.Generator l o} {v : D.Generator i o} (hv : v ∈ S) (hloop : DifferByLoops B x y z v)
  {R R' : D.RectClass x y z v} {μ : ℤ}
  (hμ : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R μ)
  (hμ' : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R' μ)

include hv hloop hμ hμ'

/-- Comparable classes of rectangles of one index have one domain. -/
theorem hasRectangleWinding_of_le (hS : HasDomainGuard D B W S)
    (hW : ∀ p ∈ W, p ∉ ⋃ a, familySet D.curve a)
    (hw : ∀ p ∈ W, ∀ k, HasRectangleWinding p R k → HasRectangleWinding p R' k)
    (hle : ∀ q ∉ ⋃ a, familySet D.curve a, ∀ k k', HasRectangleWinding q R k →
      HasRectangleWinding q R' k' → k ≤ k') {q : D.Surface} (hq : q ∉ ⋃ a, familySet D.curve a)
    {k : ℤ} (hk : HasRectangleWinding q R k) : HasRectangleWinding q R' k := by
  obtain ⟨f, hf⟩ := exists_isRectangleMultiplicities R
  obtain ⟨f', hf'⟩ := exists_isRectangleMultiplicities R'
  have h₁ : ∀ {r}, r ∉ ⋃ a, familySet D.curve a → HasRectangleWinding r R (f r) := fun hr =>
    hf _ (notMem_range hr i) (notMem_range hr j) (notMem_range hr l) (notMem_range hr o)
  have h₂ : ∀ {r}, r ∉ ⋃ a, familySet D.curve a → HasRectangleWinding r R' (f' r) := fun hr =>
    hf' _ (notMem_range hr i) (notMem_range hr j) (notMem_range hr l) (notMem_range hr o)
  have huniq : ∀ {r}, r ∉ ⋃ a, familySet D.curve a → ∀ {R : D.RectClass x y z v} {n n' : ℤ},
      HasRectangleWinding r R n → HasRectangleWinding r R n' → n = n' := fun hr R _ _ =>
    (existsUnique_hasRectangleWinding (a := range ∘ D.curve i) (b := range ∘ D.curve j)
      (c := range ∘ D.curve l) (e := range ∘ D.curve o) (notMem_range hr i) (notMem_range hr j)
      (notMem_range hr l) (notMem_range hr o) R).unique
  rw [huniq hq hk (h₁ hq), hS.eq_of_le hv hW (hloop R R' μ f f' hμ hμ' hf hf')
    (fun p hp => huniq (hW p hp) (hw p hp _ (h₁ (hW p hp))) (h₂ (hW p hp)))
    (fun p hp => hle p hp _ _ (h₁ hp) (h₂ hp)) q hq]
  exact h₂ hq

omit hμ hμ' in
/-- **Rectangles.**  A guard gives antichains of the domains of rectangles. -/
theorem hasRectangleAntichain (hS : HasDomainGuard D B (range D.w) S) :
    Associativity.HasRectangleAntichain x y z v := fun _ _ _ hμ hμ' hw hle _ hq _ =>
  hS.hasRectangleWinding_of_le hv hloop hμ hμ' notMem_of_mem_w
    (by rintro _ ⟨m, rfl⟩; exact hw m) hle hq

/-- With nothing prescribed comparable classes have one multiplicity at a basepoint. -/
theorem rectangle_winding_eq (hS : HasDomainGuard D B ∅ S) (m : Fin D.k)
    (hle : ∀ q ∉ ⋃ a, familySet D.curve a, ∀ k k', HasRectangleWinding q R k →
      HasRectangleWinding q R' k' → k ≤ k') {n n' : ℤ} (hn : HasRectangleWinding (D.w m) R n)
    (hn' : HasRectangleWinding (D.w m) R' n') : n = n' :=
  (existsUnique_hasRectangleWinding (a := range ∘ D.curve i) (b := range ∘ D.curve j)
    (c := range ∘ D.curve l) (e := range ∘ D.curve o) (notMem_range (D.w_notMem_familySet m) i)
    (notMem_range (D.w_notMem_familySet m) j) (notMem_range (D.w_notMem_familySet m) l)
    (notMem_range (D.w_notMem_familySet m) o) R').unique
    (hS.hasRectangleWinding_of_le hv hloop hμ hμ' (fun _ h => absurd h (notMem_empty _))
      (fun _ h => absurd h (notMem_empty _)) hle (D.w_notMem_familySet m) hn) hn'

end Rectangles

/-- **Discs.**  A guard is one of loops. -/
theorem hasLoopGuard {S : Set (D.Generator i j)} (hS : HasDomainGuard D B W S) (hij : i ≠ j) :
    HasLoopGuard (D.pair i j hij) W (⋃ a, familySet D.curve a)ᶜ S := by
  intro x hx φ f hμ hf hfW hpos p hp
  have hQ : MeetsEveryRegion (range ∘ D.curve i) (range ∘ D.curve j)
      (⋃ a, familySet D.curve a)ᶜ := meetsEveryRegion_of_dense
    (D.isCurveFamily_curve i).isClosed_range (D.isCurveFamily_curve j).isClosed_range
    isClosed_empty (fun q _ => D.dense_compl_curves q) fun _ h => absurd h (notMem_empty _)
  obtain ⟨q, hq, e⟩ := exists_mem_eq_of_meetsEveryRegion (D := D.pair i j hij) hQ hf hp
  rw [← e]
  simpa using hS x hx φ 0 f 0 (zero_mem _) hμ hf (fun v hv => by simpa using hfW v hv)
    (fun v hv => by simpa using hpos v hv) q hq

end HasDomainGuard

namespace HasBlockGuard

/-- A guard stays one for fewer families and generators and when more values are prescribed. -/
theorem mono {S S' : Set (D.Generator i j)} (hS : HasBlockGuard D T W S) (hT : T' ⊆ T)
    (hW : W ⊆ W') (hSS : S' ⊆ S) : HasBlockGuard D T' W' S' :=
  HasDomainGuard.mono hS (AddSubgroup.closure_mono (by
    rintro P ⟨a, ha, b, hb, h⟩
    exact ⟨a, hT ha, b, hT hb, h⟩)) hW hSS

section Triangles

variable (hk : D.k = 1) (m₀ : Fin D.k) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hT : IsBlock D T)
  (hj : j ∈ T) (hl : l ∈ T) {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
  (hy : IsTorsionGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m₀) y)

include hk m₀ hij hjl hil hT hj hl hy

/-- Comparable classes of triangles of one index have one domain. -/
theorem isTriangleMultiplicity_of_le {S : Set (D.Generator i l)} (hS : HasBlockGuard D T W S)
    (hv : v ∈ S) {ψ ψ' : D.TriClass x y v} {μ : ℤ}
    (hμ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ)
    (hμ' : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ' μ)
    (hW : ∀ p ∈ W, p ∉ ⋃ a, familySet D.curve a)
    (hw : ∀ p ∈ W, ∀ k, IsTriangleMultiplicity p ψ k → IsTriangleMultiplicity p ψ' k)
    (hle : ∀ q ∉ ⋃ a, familySet D.curve a, ∀ k k', IsTriangleMultiplicity q ψ k →
      IsTriangleMultiplicity q ψ' k' → k ≤ k') {q : D.Surface}
    (hq : q ∉ ⋃ a, familySet D.curve a) {k : ℤ} (hk' : IsTriangleMultiplicity q ψ k) :
    IsTriangleMultiplicity q ψ' k := by
  obtain ⟨f, hf⟩ := HS.exists_isTriangleMultiplicities ψ
  obtain ⟨f', hf'⟩ := HS.exists_isTriangleMultiplicities ψ'
  have h₁ : ∀ {r}, r ∉ ⋃ a, familySet D.curve a → IsTriangleMultiplicity r ψ (f r) := fun hr =>
    hf _ (notMem_range hr i) (notMem_range hr j) (notMem_range hr l)
  have h₂ : ∀ {r}, r ∉ ⋃ a, familySet D.curve a → IsTriangleMultiplicity r ψ' (f' r) := fun hr =>
    hf' _ (notMem_range hr i) (notMem_range hr j) (notMem_range hr l)
  have huniq : ∀ {r}, r ∉ ⋃ a, familySet D.curve a → ∀ {ψ : D.TriClass x y v} {n n' : ℤ},
      IsTriangleMultiplicity r ψ n → IsTriangleMultiplicity r ψ n' → n = n' := fun hr ψ _ _ =>
    (existsUnique_isTriangleMultiplicity (a := range ∘ D.curve i) (b := range ∘ D.curve j)
      (c := range ∘ D.curve l) (notMem_range hr i) (notMem_range hr j) (notMem_range hr l)
      ψ).unique
  rw [huniq hq hk' (h₁ hq), hS.eq_of_le hv hW
    (exists_loop_of_triangles hk m₀ hij hjl hil hT hj hl hy hμ hμ' hf hf')
    (fun p hp => huniq (hW p hp) (hw p hp _ (h₁ (hW p hp))) (h₂ (hW p hp)))
    (fun p hp => hle p hp _ _ (h₁ hp) (h₂ hp)) q hq]
  exact h₂ hq

/-- **Triangles.**  A guard gives antichains of the domains of triangles. -/
theorem hasTriangleAntichain {S : Set (D.Generator i l)} (hS : HasBlockGuard D T (range D.w) S)
    (hv : v ∈ S) : FurtherTheory.TriangleLevels.HasTriangleAntichain ∅ x y v :=
  fun _ _ _ hμ hμ' hw hle _ hq _ => hS.isTriangleMultiplicity_of_le hk m₀ hij hjl hil hT hj hl hy hv
    hμ hμ' notMem_of_mem_w (by rintro _ ⟨m, rfl⟩; exact hw m)
    (fun q hq => hle q hq (notMem_empty q)) hq

/-- With nothing prescribed comparable classes have one multiplicity at a basepoint. -/
theorem triangle_multiplicity_eq {S : Set (D.Generator i l)} (hS : HasBlockGuard D T ∅ S)
    (hv : v ∈ S) (ψ ψ' : D.TriClass x y v) (n n' : ℤ)
    (hμ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0)
    (hμ' : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ' 0)
    (hn : IsTriangleMultiplicity (D.w m₀) ψ n) (hn' : IsTriangleMultiplicity (D.w m₀) ψ' n')
    (hle : ∀ q ∉ ⋃ a, familySet D.curve a, ∀ k k', IsTriangleMultiplicity q ψ k →
      IsTriangleMultiplicity q ψ' k' → k ≤ k') : n = n' :=
  (existsUnique_isTriangleMultiplicity (a := range ∘ D.curve i) (b := range ∘ D.curve j)
    (c := range ∘ D.curve l) (notMem_range (D.w_notMem_familySet m₀) i)
    (notMem_range (D.w_notMem_familySet m₀) j) (notMem_range (D.w_notMem_familySet m₀) l)
    ψ').unique
    (hS.isTriangleMultiplicity_of_le hk m₀ hij hjl hil hT hj hl hy hv hμ hμ'
      (fun _ h => absurd h (notMem_empty _)) (fun _ h => absurd h (notMem_empty _)) hle
      (D.w_notMem_familySet m₀) hn) hn'

omit y v hy in
/-- **Guards pass along triangles** with a torsion corner. -/
theorem of_triangles {S : Set (D.Generator i j)} (hS : HasBlockGuard D T W S)
    (hW : ∀ p ∈ W, p ∉ ⋃ a, familySet D.curve a) {S' : Set (D.Generator i l)}
    (h : ∀ v ∈ S', ∃ x ∈ S, ∃ y : D.Generator j l,
      IsTorsionGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m₀) y ∧
        Nonempty (D.TriClass x y v)) : HasBlockGuard D T W S' := by
  intro v hv φ m g P hP hμ hg hgW hle
  obtain ⟨x, hx, y, hy, ⟨ψ₀⟩⟩ := h v hv
  have ha := D.isCurveFamily_curve i
  have hb := D.isCurveFamily_curve j
  have hc := D.isCurveFamily_curve l
  have hab := (D.pair i j hij).crosses
  have hbc := (D.pair j l hjl).crosses
  have hac := (D.pair i l hil).crosses
  obtain ⟨μ₀, hμ₀, -⟩ := Polygon.existsUnique_isTriangleIndex ha hb hc hab hbc hac ψ₀
  obtain ⟨f₀, hf₀⟩ := HS.exists_isTriangleMultiplicities ψ₀
  obtain ⟨φ', m', g', P', hP', hμ', hg', he⟩ := exists_loop_of_triangles_first hk m₀ hij hjl hil hT
    hj hl hy hμ₀ (Polygon.isTriangleIndex_spliceThird ha hb hc hab hbc hac hμ₀ hμ) hf₀ (f := f₀ + g)
    fun w h₁ h₂ h₃ => isTriangleMultiplicity_spliceThird (a := range ∘ D.curve i)
      (b := range ∘ D.curve j) (c := range ∘ D.curve l) h₁ h₂ h₃ (hf₀ w h₁ h₂ h₃)
      ((hg w (mem_offCurves_of_notMem h₁ h₃) _).2 rfl)
  have key := hS x hx φ' (m + m') g' (P' + P) (add_mem hP' hP) (by convert hμ' using 1; ring) hg'
    (fun p hp => by
      have h₁ := he p (hW p hp)
      have h₂ := hgW p hp
      simp only [Pi.add_apply] at h₁ ⊢
      omega) fun p hp => by
      have h₁ := he p hp
      have h₂ := hle p hp
      simp only [Pi.add_apply] at h₁ ⊢
      omega
  intro p hp
  have h₁ := he p hp
  have h₂ := key p hp
  simp only [Pi.add_apply] at h₁ h₂
  omega

end Triangles

end HasBlockGuard

end FurtherTheory.FloerNaturality

end
