/-
Triangles with strips at any vertex count the triangles with the other path there.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerChange.Proofs.CyclicCounts
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerChange.Proofs.TurnedStrips

/-!
# Strips at the vertices of triangles

Triangles followed by strips at the top vertex count triangles with the other path there.  Since
counts of triangles have a cyclic symmetry the same holds for strips that come before triangles at
one of the other two vertices.

## Main results

* `FurtherProofs.FloerNaturality.IsTriangleCount.splice_fst`: strips at the first vertex.
* `FurtherProofs.FloerNaturality.IsTriangleCount.splice_snd`: strips at the second vertex.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.FlavourLevels (convolve)
open scoped Manifold ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N}

/-- The strips of the turned family are the strips of the family in the other direction. -/
theorem strips_turnedStrips (m : Fin D.k) (hij : i ≠ j) (S : ℝ → D.PathOn) (x y : D.Generator j i)
    (n : ℤ) :
    strips m (turnedStrips S) x y n = strips m S (swapGenerator y) (swapGenerator x) n :=
  continuationCount_turnedStrips (D := D.pair i j hij) (K := S) (D.w m) (swapGenerator y)
    (swapGenerator x) n

/-- Convolutions read with the two factors in the other order. -/
theorem convolve_swap {R A B C A' B' C' : Type*} [CommRing R] (e : B' ≃ B) {a : C → B → ℤ → R}
    {b : B → A → ℤ → R} {a' : B' → C' → ℤ → R} {b' : A' → B' → ℤ → R} {x : C} {x' : C'} {y : A}
    {y' : A'} (ha : ∀ z n, a' z x' n = a x (e z) n) (hb : ∀ z n, b' y' z n = b (e z) y n) (n : ℤ) :
    convolve b' a' y' x' n = convolve a b x y n := by
  refine (finsum_congr fun z => ?_).trans (finsum_comp_equiv e)
  refine Finset.sum_nbij' (fun k => n - k) (fun k => n - k) (fun k hk => ?_) (fun k hk => ?_)
    (fun k _ => sub_sub_cancel n k) (fun k _ => sub_sub_cancel n k) fun k _ => ?_
  · rw [Finset.mem_Icc] at hk ⊢
    omega
  · rw [Finset.mem_Icc] at hk ⊢
    omega
  · rw [ha, hb, sub_sub_cancel, mul_comm]

/-- The generators of a pair and of the pair in the other order. -/
def swapGeneratorEquiv : D.Generator i j ≃ D.Generator j i :=
  ⟨swapGenerator, swapGenerator, fun _ => rfl, fun _ => rfl⟩

variable {Δ : MultiAnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : Fin D.k}
  {J J' : Fin N → Fin N → D.PathOn} {G₁ : Set (D.Generator i j)} {G₂ : Set (D.Generator j l)}
  {G₃ : Set (D.Generator i l)}
  {c : D.Generator i j → D.Generator j l → D.Generator i l → ℤ → ZMod 2}

/-- **Triangles followed by strips**, in a setting. -/
theorem IsTriangleCount.splice_top (h : IsTriangleCount Δ p m J G₁ G₂ G₃ c)
    (H : IsTriangleSetting Δ J G₁ G₂ G₃) (hp : 2 < p) (hp' : p ≠ ⊤) (eij : J' i j = J i j)
    (ejl : J' j l = J j l) {S : ℝ → D.PathOn} {T : ℝ}
    (hS : IsLowRegularJoining (Δ.pairData i l H.ne.2.2) p G₃ S (J i l) (J' i l) T) :
    IsTriangleCount Δ p m J' G₁ G₂ G₃ (fun x y => convolve (fun x v => c x y v) (strips m S) x) ∧
      IsTriangleSetting Δ J' G₁ G₂ G₃ := by
  have hcl : FlavourLevels.IsClassClosed (D.pair i l H.ne.2.2) G₃ := fun x y ⟨φ⟩ =>
    H.positive₃.mem_iff φ
  exact ⟨h.splice H.one H.ne.1 H.ne.2.1 H.ne.2.2 hp hp' H.path₁ H.path₂ eij ejl hS H.positive₁
    H.positive₂ hcl H.triangles, ⟨H.ne, H.one, eij ▸ H.path₁, ejl ▸ H.path₂, hS.isPath_top,
      eij ▸ H.positive₁, ejl ▸ H.positive₂,
      hasPositiveIndexOn_of_isLowRegular hp hp' H.ne.2.2 hS.isPath_top hcl hS.top, H.triangles⟩⟩

/-- The turned joining at one of the vertices. -/
theorem isLowRegularJoining_turned {hij : i ≠ j} {G : Set (D.Generator i j)} {S : ℝ → D.PathOn}
    {P Q : D.PathOn} {T : ℝ} (hS : IsLowRegularJoining (Δ.pairData i j hij) p G S P Q T) :
    IsLowRegularJoining (Δ.pairData j i hij.symm) p (swapGenerator ⁻¹' G) (turnedStrips S)
      (fun s => Q (1 - s)) (fun s => P (1 - s)) T :=
  isLowRegularJoining_turnedStrips hS

/-- The paths turned three times are the paths. -/
theorem turnPaths_turnPaths_turnPaths (J : Fin N → Fin N → D.PathOn) (hij : i ≠ j) (hjl : j ≠ l)
    (hil : i ≠ l) :
    turnPaths (turnPaths (turnPaths J l) j) i i j = J i j ∧
      turnPaths (turnPaths (turnPaths J l) j) i j l = J j l ∧
        turnPaths (turnPaths (turnPaths J l) j) i i l = J i l := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [turnPaths_self, turnPaths_of_ne J hil, sub_sub_cancel]
  · simp only [turnPaths_of_ne _ hij.symm, turnPaths_self, sub_sub_cancel]
  · simp only [turnPaths_self, turnPaths_of_ne _ hjl.symm, sub_sub_cancel]

/-- **Strips before triangles, at the second vertex.** -/
theorem IsTriangleCount.splice_snd (h : IsTriangleCount Δ p m J G₁ G₂ G₃ c)
    (H : IsTriangleSetting Δ J G₁ G₂ G₃) (hp : 2 < p) (hp' : p ≠ ⊤) (eij : J' i j = J i j)
    (eil : J' i l = J i l) {S : ℝ → D.PathOn} {T : ℝ}
    (hS : IsLowRegularJoining (Δ.pairData j l H.ne.2.1) p G₂ S (J' j l) (J j l) T) :
    IsTriangleCount Δ p m J' G₁ G₂ G₃ fun x => convolve (strips m S) (c x) := by
  obtain ⟨hij, hjl, hil⟩ := H.ne
  obtain ⟨h₂, H₂⟩ := (h.turn H hp hp').splice_top (J' := turnPaths J' l) H.turn hp hp'
    (by rw [turnPaths_self, turnPaths_self, eil])
    (by rw [turnPaths_of_ne _ hil, turnPaths_of_ne _ hil, eij]) (S := turnedStrips S) (T := T)
    (by rw [turnPaths_self, turnPaths_self]; exact isLowRegularJoining_turned hS)
  obtain ⟨e₁, e₂, e₃⟩ := turnPaths_turnPaths_turnPaths J' hij hjl hil
  have h₄ := ((h₂.turn H₂ hp hp').turn H₂.turn hp hp').congr_paths e₁.symm e₂.symm e₃.symm
  exact fun b => (h₄ b).imp fun K hK => ⟨hK.1, fun x hx y hy v hv n hn =>
    (hK.2 x hx y hy v hv n hn).trans (convolve_swap swapGeneratorEquiv
      (fun z n => strips_turnedStrips m hjl S z _ n) (fun z n => rfl) n)⟩

/-- **Strips before triangles, at the first vertex.** -/
theorem IsTriangleCount.splice_fst (h : IsTriangleCount Δ p m J G₁ G₂ G₃ c)
    (H : IsTriangleSetting Δ J G₁ G₂ G₃) (hp : 2 < p) (hp' : p ≠ ⊤) (ejl : J' j l = J j l)
    (eil : J' i l = J i l) {S : ℝ → D.PathOn} {T : ℝ}
    (hS : IsLowRegularJoining (Δ.pairData i j H.ne.1) p G₁ S (J' i j) (J i j) T) :
    IsTriangleCount Δ p m J' G₁ G₂ G₃ fun x y =>
      convolve (strips m S) (fun x v => c x y v) x := by
  obtain ⟨hij, hjl, hil⟩ := H.ne
  obtain ⟨h₂, H₂⟩ := ((h.turn H hp hp').turn H.turn hp hp').splice_top
    (J' := turnPaths (turnPaths J' l) j) H.turn.turn hp hp'
    (by simp only [turnPaths_self, ejl])
    (by simp only [turnPaths_of_ne _ hjl.symm, turnPaths_self, eil])
    (S := turnedStrips S) (T := T)
    (by simp only [turnPaths_self, turnPaths_of_ne _ hil]; exact isLowRegularJoining_turned hS)
  obtain ⟨e₁, e₂, e₃⟩ := turnPaths_turnPaths_turnPaths J' hij hjl hil
  have h₄ := (h₂.turn H₂ hp hp').congr_paths e₁.symm e₂.symm e₃.symm
  exact fun b => (h₄ b).imp fun K hK => ⟨hK.1, fun x hx y hy v hv n hn =>
    (hK.2 x hx y hy v hv n hn).trans (convolve_swap swapGeneratorEquiv
      (fun z n => strips_turnedStrips m hij S z _ n) (fun z n => rfl) n)⟩

end FurtherProofs.FloerNaturality
