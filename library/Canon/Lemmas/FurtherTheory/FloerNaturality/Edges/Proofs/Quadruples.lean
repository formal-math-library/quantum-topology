/-
Lemmas only: the antichains of a triangle step with one more translate.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Edges.Proofs.GuardFaces
import Canon.Lemmas.FurtherTheory.FloerNaturality.Edges.Proofs.StepGuard

/-!
# Quadruples of a triangle step

A small translate of one of the two equivalent families of an admissible triple gives a quadruple
whose rectangles satisfy the finiteness that associativity needs, in any order of the three
equivalent families (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Sections 8.4 and 9.1).

## Main results

* `FurtherTheory.FloerNaturality.differByLoops_upper`,
  `FurtherTheory.FloerNaturality.differByLoops_lower`,
  `FurtherTheory.FloerNaturality.differByLoops_outer`: rectangles with two torsion corners.
* `FurtherTheory.FloerNaturality.hasBlockGuard_translate_upper`,
  `FurtherTheory.FloerNaturality.hasBlockGuard_translate_lower`: steps with a translate.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (IsBandFamily bandCurve)
open FloerTheory.TriangleEdges
open scoped Manifold

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {N n : ℕ}

/-- Some families of a block are a block of a face. -/
theorem IsBlock.face {D : MultiDiagram N} {e : Fin n → Fin N} (he : Injective e) (hn : 2 ≤ n)
    {T : Set (Fin n)} {T' : Set (Fin N)} (hT : IsBlock D T') (h : e '' T ⊆ T') :
    IsBlock (D.face e he hn) T := fun a ha b hb =>
  hT (e a) (h ⟨a, ha, rfl⟩) (e b) (h ⟨b, hb, rfl⟩)

/-- Translates join a block of two families. -/
theorem IsBlock.addTranslate {M : MultiDiagram N} {j l : Fin N} (hT : IsBlock M {j, l})
    {G : Fin M.d → ℝ × ℝ → M.Surface} {u : ℝ × ℝ} (hM : IsMarkedTranslate M j G u)
    (h : M.IsFurtherFamily (bandCurve G u)) :
    IsBlock (M.addFamily h) {j.castSucc, l.castSucc, Fin.last N} := by
  obtain ⟨hj, hu, -, Q, -, hG, -⟩ := hM
  have hiso := hG.isSmoothCircleIsotopy_bandCurve (v := 0) (v' := u) (by simp) hu
  have hspan : windingSpan (range (range ∘ bandCurve G u)) =
      windingSpan (range (range ∘ M.curve j)) := hj ▸
    (windingSpan_le_of_isotopy (MOV.isSmoothCircleIsotopy_symm hiso)).antisymm
      (windingSpan_le_of_isotopy hiso)
  have key : ∀ a ∈ ({j.castSucc, l.castSucc, Fin.last N} : Set (Fin (N + 1))),
      windingSpan (range (range ∘ (M.addFamily h).curve a)) =
        windingSpan (range (range ∘ M.curve j)) := by
    rintro a (rfl | rfl | rfl)
    · simp
    · simpa using hT l (Or.inr rfl) j (Or.inl rfl)
    · simpa using hspan
  exact fun a ha b hb => (key a ha).trans (key b hb).symm

section Rectangles

variable {D : MultiDiagram N} {i j l o : Fin N} {T : Set (Fin N)} {W : Set D.Surface}
  {S : Set (D.Generator i o)} (hk : D.k = 1) (m₀ : Fin D.k) (hij : i ≠ j) (hjl : j ≠ l)
  (hlo : l ≠ o) (hio : i ≠ o) (hil : i ≠ l) (hjo : j ≠ o) (hT : IsBlock D T)
  {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o}

include hk m₀ hij hjl hlo hio hil hjo hT

/-- Rectangles with torsion corners between the last three families differ by loops. -/
theorem differByLoops_upper (hj : j ∈ T) (hl : l ∈ T) (ho : o ∈ T)
    (hy : IsTorsionGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m₀) y)
    (hz : IsTorsionGenerator (range ∘ D.curve l) (range ∘ D.curve o) (D.w m₀) z) :
    DifferByLoops (blockDomains D T) x y z v := fun _ _ _ _ _ hμ₀ hμ hf₀ hf =>
  exists_loop_of_rectangles hk m₀ hij hjl hlo hio hil hjo hT hj hl ho hy hz hμ₀ hμ hf₀ hf

/-- Rectangles with torsion corners between the first three families differ by loops. -/
theorem differByLoops_lower (hi : i ∈ T) (hj : j ∈ T) (hl : l ∈ T)
    (hx : IsTorsionGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m₀) x)
    (hy : IsTorsionGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m₀) y) :
    DifferByLoops (blockDomains D T) x y z v := fun _ _ _ _ _ hμ₀ hμ hf₀ hf =>
  exists_loop_of_rectangles_lower hk m₀ hij hjl hlo hio hil hjo hT hi hj hl hx hy hμ₀ hμ hf₀ hf

/-- Rectangles with torsion corners between the first two and between the last two families differ
by loops. -/
theorem differByLoops_outer (hi : i ∈ T) (hj : j ∈ T) {T' : Set (Fin N)} (hT' : IsBlock D T')
    (hl : l ∈ T') (ho : o ∈ T')
    (hx : IsTorsionGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m₀) x)
    (hz : IsTorsionGenerator (range ∘ D.curve l) (range ∘ D.curve o) (D.w m₀) z) :
    DifferByLoops (blockDomains D T ⊔ blockDomains D T') x y z v :=
  fun _ _ _ _ _ hμ₀ hμ hf₀ hf => exists_loop_of_rectangles_outer hk m₀ hij hjl hlo hio hil hjo hT hi
    hj hT' hl ho hx hz hμ₀ hμ hf₀ hf

end Rectangles

variable {X : BasedThreeManifold} {fl : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {D : AnalyticDiagram X.orientation} {J : D.StructurePath} {D' : AnalyticDiagram X.orientation}
  {J' : D'.StructurePath} {hd : 0 < D.genus + 1 - 1} {W : Set D.Surface}

/-- **A change of the upper circles with a translate** of one of the two equivalent families. -/
theorem hasBlockGuard_translate_upper (σ : UpperTriangleStep fl s D J D' J')
    (hW : D.basepoint ∈ W ∨ (-1 : ℤ) ∈ fl.levels) (hWw : W ⊆ {D.basepoint}) {j : Fin 3}
    (hj : j ≠ 0) {G : Fin (D.genus + 1 - 1) → ℝ × ℝ → D.Surface} {u : ℝ × ℝ}
    (hM : IsMarkedTranslate (triple σ.toTripleData hd) j G u)
    (h : (triple σ.toTripleData hd).IsFurtherFamily (bandCurve G u)) :
    IsBlock ((triple σ.toTripleData hd).addFamily h) {1, 2, 3} ∧
      HasBlockGuard (i := 0) (j := 1) ((triple σ.toTripleData hd).addFamily h) {1, 2, 3} W
        (D.spinGenerators s) ∧
      HasBlockGuard (i := 0) (j := 2) ((triple σ.toTripleData hd).addFamily h) {1, 2, 3} W
        ((upperOutput hd σ).spinGenerators s) := by
  have hw : range (triple σ.toTripleData hd).w = {D.basepoint} := range_const
  have hspan := windingSpan_eq_of_areEquivalentFamilies σ.isEquivalent
  have key : ∀ l : Fin 3, ({j, l} : Set (Fin 3)) = {1, 2} → j ≠ l →
      ({j.castSucc, l.castSucc, Fin.last 3} : Set (Fin 4)) = {1, 2, 3} →
      IsBlock ((triple σ.toTripleData hd).addFamily h) {1, 2, 3} ∧
      HasBlockGuard (i := 0) (j := 1) ((triple σ.toTripleData hd).addFamily h) {1, 2, 3} W
        (D.spinGenerators s) ∧
      HasBlockGuard (i := 0) (j := 2) ((triple σ.toTripleData hd).addFamily h) {1, 2, 3} W
        ((upperOutput hd σ).spinGenerators s) := fun l hl hjl hset => by
    have hT : IsBlock (triple σ.toTripleData hd) {j, l} := hl ▸ by
      rintro a (rfl | rfl) b (rfl | rfl)
      exacts [rfl, hspan, hspan.symm, rfl]
    refine ⟨hset ▸ hT.addTranslate hM h, hset ▸ ?_, hset ▸ ?_⟩
    · exact (hl ▸ hasBlockGuard_upper σ hW).addTranslate hjl hM h (hw ▸ hWw)
        fun x hx => ⟨x, hx, rfl⟩
    · exact (hl ▸ hasBlockGuard_upperOutput σ hW).addTranslate hjl hM h (hw ▸ hWw)
        fun x hx => ⟨x, hx, rfl⟩
  obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
  · exact key 2 rfl (by decide) rfl
  · exact key 1 (pair_comm _ _) (by decide) (insert_comm _ _ _)

/-- **A change of the lower circles with a translate** of one of the two equivalent families. -/
theorem hasBlockGuard_translate_lower (σ : LowerTriangleStep fl s D J D' J')
    (hW : D.basepoint ∈ W ∨ (-1 : ℤ) ∈ fl.levels) (hWw : W ⊆ {D.basepoint}) {j : Fin 3}
    (hj : j ≠ 1) {G : Fin (D.genus + 1 - 1) → ℝ × ℝ → D.Surface} {u : ℝ × ℝ}
    (hM : IsMarkedTranslate (triple σ.toTripleData hd) j G u)
    (h : (triple σ.toTripleData hd).IsFurtherFamily (bandCurve G u)) :
    IsBlock ((triple σ.toTripleData hd).addFamily h) {2, 0, 3} ∧
      HasBlockGuard (i := 0) (j := 1) ((triple σ.toTripleData hd).addFamily h) {2, 0, 3} W
        (D.spinGenerators s) ∧
      HasBlockGuard (i := 2) (j := 1) ((triple σ.toTripleData hd).addFamily h) {2, 0, 3} W
        ((lowerOutput hd σ).spinGenerators s) := by
  have hw : range (triple σ.toTripleData hd).w = {D.basepoint} := range_const
  have hspan := windingSpan_eq_of_areEquivalentFamilies σ.isEquivalent
  have key : ∀ l : Fin 3, ({j, l} : Set (Fin 3)) = {2, 0} → j ≠ l →
      ({j.castSucc, l.castSucc, Fin.last 3} : Set (Fin 4)) = {2, 0, 3} →
      IsBlock ((triple σ.toTripleData hd).addFamily h) {2, 0, 3} ∧
      HasBlockGuard (i := 0) (j := 1) ((triple σ.toTripleData hd).addFamily h) {2, 0, 3} W
        (D.spinGenerators s) ∧
      HasBlockGuard (i := 2) (j := 1) ((triple σ.toTripleData hd).addFamily h) {2, 0, 3} W
        ((lowerOutput hd σ).spinGenerators s) := fun l hl hjl hset => by
    have hT : IsBlock (triple σ.toTripleData hd) {j, l} := hl ▸ by
      rintro a (rfl | rfl) b (rfl | rfl)
      exacts [rfl, hspan.symm, hspan, rfl]
    refine ⟨hset ▸ hT.addTranslate hM h, hset ▸ ?_, hset ▸ ?_⟩
    · exact (hl ▸ hasBlockGuard_lower σ hW).addTranslate hjl hM h (hw ▸ hWw)
        fun x hx => ⟨x, hx, rfl⟩
    · exact (hl ▸ hasBlockGuard_lowerOutput σ hW).addTranslate hjl hM h (hw ▸ hWw)
        fun x hx => ⟨x, hx, rfl⟩
  obtain rfl | rfl : j = 2 ∨ j = 0 := by omega
  · exact key 0 rfl (by decide) rfl
  · exact key 2 (pair_comm _ _) (by decide) (insert_comm _ _ _)

end FurtherTheory.FloerNaturality

end
