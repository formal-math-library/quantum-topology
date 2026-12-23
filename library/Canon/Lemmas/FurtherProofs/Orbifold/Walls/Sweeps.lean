/-
Families of equations over the line, which sweep a part between walls.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.FaceFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.Faces.Constant

/-!
# Sweeps

A part between walls is cut along two other walls, which may meet each other.  A sweep is a family
of equations over the line: for large times there is a long neck at the first wall, and for large
negative times at the second one.  The data inside of the two walls are given.

## Main definitions

* `FurtherProofs.Orbifold.WallPart.IsAlmostComplete X P c`: families whose solutions can be
  counted.
* `FurtherProofs.Orbifold.WallPart.IsSweep n n' S V V' P c`: sweeps.

## Main results

* `FurtherProofs.Orbifold.WallPart.IsAlmostComplete.hasFace`: constant faces.
-/

open scoped Manifold ContDiff
open Manifold Filter
open FurtherProofs.InstantonKnot (Slab)
open FurtherProofs.SingularCube (contDiff_faceTime faceMap faceTime faceTime_faceMap)

noncomputable section

namespace FurtherProofs.Orbifold.WallPart

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r c c' : ℝ} {S : Slab r}

section AlmostComplete

variable {κ : Type} [Finite κ] {N : κ → SliceDatum (𝓡 3)} {w : ∀ k, Wall F (N k) r} {ε : κ → ℝ}
  {X : WallPart w ε} {Λ Λ' : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] {P : Family X.bundle Λ}

/-- **Almost complete families** of equations on a part, which are cylindrical from the time `c` on:
the solutions are regular up to the dimension zero. -/
structure IsAlmostComplete (X : WallPart w ε) (P : Family X.bundle Λ) (c : ℝ) : Prop where
  isIn : P.IsIn X.ends X.late X.data
  isCylindricalAfter : P.IsCylindricalAfter X.ends c
  isAlmostComplete : P.IsAlmostComplete X.ends

omit [T2Space M] in
theorem IsComplete.isAlmostComplete (h : X.IsComplete P c) : X.IsAlmostComplete P c :=
  ⟨h.isIn, h.isCylindricalAfter, Family.IsComplete.isAlmostComplete h.isComplete⟩

omit [T2Space M] in
theorem IsAlmostComplete.mono (h : X.IsAlmostComplete P c) (hc : c ≤ c') :
    X.IsAlmostComplete P c' :=
  ⟨h.isIn, h.isCylindricalAfter.mono hc, h.isAlmostComplete⟩

/-- **Constant faces**: far out a family does not depend on one more parameter. -/
theorem IsAlmostComplete.hasFace [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Λ']
    (h : X.IsAlmostComplete P c) (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M)
    (hN : ∀ k, (N k).IsMorse) (e : (Λ × ℝ) ≃L[ℝ] Λ') {g : Λ → ℝ} (hg : ContDiff ℝ ∞ g) :
    X.HasFace c (faceTime e g) fun P' =>
      ∃ a, ∀ l, a ≤ faceTime e g l → P'.CoincidesAt l P (e.symm l).1 := by
  have := OrbifoldSpace.sigmaCompactSpace_quotient (𝓘(ℝ, ℝ).prod (𝓡 3)) X.part
  have hf : ContDiff ℝ ∞ fun l => (e.symm l).1 := contDiff_fst.comp e.symm.contDiff
  refine ⟨(contDiff_faceTime e hg).continuous, ⟨P.comp hf, h.isIn.comp hf,
    ⟨fun l => h.isCylindricalAfter.isStraight _, h.isCylindricalAfter.time_le,
      h.isCylindricalAfter.isSliceTermAfter, h.isCylindricalAfter.isLocalOver,
      h.isCylindricalAfter.isLocalOver_localTerm⟩, h.isAlmostComplete.isCompleteAlong_comp
        (hM.hasIndexStep.openPart X.part) hN h.isIn.toIsCylindrical X.exists_time_pos e hf
        (fun _ => rfl) _, 0, fun l _ => (P.agreesAt_comp hf l).coincidesAt⟩, ?_⟩
  rintro Q Q' ⟨a, ha⟩ ⟨b, hb⟩
  exact ⟨max a b, fun l hl => (hb l ((le_max_right _ _).trans hl)).trans
    (ha l ((le_max_left _ _).trans hl))⟩

end AlmostComplete

section Sweep

variable {κ κ₁ κ₂ κ₃ κ₄ κ₁' κ₂' κ₃' κ₄' : Type} [Finite κ] [Finite κ₂] [Finite κ₄]
  {N : κ → SliceDatum (𝓡 3)} {N₁ : κ₁ → SliceDatum (𝓡 3)} {N₂ : κ₂ → SliceDatum (𝓡 3)}
  {N₃ : κ₃ → SliceDatum (𝓡 3)} {N₄ : κ₄ → SliceDatum (𝓡 3)} {w : ∀ k, Wall F (N k) r}
  {w₁ : ∀ k, Wall F (N₁ k) r} {w₂ : ∀ k, Wall F (N₂ k) r} {w₃ : ∀ k, Wall F (N₃ k) r}
  {w₄ : ∀ k, Wall F (N₄ k) r} {ε : κ → ℝ} {ε₁ : κ₁ → ℝ} {ε₂ : κ₂ → ℝ} {ε₃ : κ₃ → ℝ} {ε₄ : κ₄ → ℝ}
  {X : WallPart w ε} {Y : WallPart w₁ ε₁} {Z : WallPart w₂ ε₂} {Y' : WallPart w₃ ε₃}
  {Z' : WallPart w₄ ε₄} {K K' : SliceDatum (𝓡 3)} {u : Wall F K r} {u' : Wall F K' r}
  {N₁' : κ₁' → SliceDatum (𝓡 3)} {N₂' : κ₂' → SliceDatum (𝓡 3)} {N₃' : κ₃' → SliceDatum (𝓡 3)}
  {N₄' : κ₄' → SliceDatum (𝓡 3)} {ε₁' : κ₁' → ℝ} {ε₂' : κ₂' → ℝ} {ε₃' : κ₃' → ℝ} {ε₄' : κ₄' → ℝ}
  {i₁ i₂ i₃ i₄ i₅ i₆}

/-- **Sweeps** of the part `X` are families over the line.  For large times `t` there is a neck at
the first wall, which is longer by `t`, with the data `V` before it, and for large times `-t` there
is one at the second wall, with the data `V'` before it. -/
structure IsSweep (n : X.Neck Y Z u N₁' N₂' ε₁' ε₂' i₁ i₂ i₃)
    (n' : X.Neck Y' Z' u' N₃' N₄' ε₃' ε₄' i₄ i₅ i₆) (S : Slab r) (V : Family Y.bundle Unit)
    (V' : Family Y'.bundle Unit) (P : Family X.bundle ℝ) (c : ℝ) : Prop where
  isAlmostComplete : X.IsAlmostComplete P c
  exists_joins : ∃ Q, Z.IsAlmostComplete Q c ∧ ∀ᶠ t in atTop, n.Joins S t P t V () Q ()
  exists_joins_neg : ∃ Q, Z'.IsAlmostComplete Q c ∧ ∀ᶠ t in atTop, n'.Joins S t P (-t) V' () Q ()

end Sweep

end FurtherProofs.Orbifold.WallPart
