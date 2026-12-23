/-
The entries at the seam are the counts of the class maps.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.LevelTriangles
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedBasepoint
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedCopies

/-!
# The entries at the seam

Without turns the far basepoint reads as the point below the meridian.  Below a level the entry of
the second map into the copy `E` of a label, which is the label or that moved by `n + q m`, then
counts the triangles at the corner of the residue of `E` modulo `q` whose multiplicities at the
two points beside the meridian differ by the level `E / q` less that of their end: the coefficient
of the class map of that level.

## Main definitions

* `KnotFloer.SurgeryFormula.residueCopyEquiv`: the names of the copies.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.coefficientsInto_secondMap_selected`: the entries.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted HeegaardFloer
  HeegaardFloer.CurveFamily
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- The copies of all residues are all copies. -/
theorem residueCopy_bijective {q m : ℕ} [NeZero q] [NeZero m] :
    Bijective fun p : Fin q × ZMod m => residueCopy p.1 p.2 := by
  have : NeZero (q * m) := ⟨mul_ne_zero (NeZero.ne q) (NeZero.ne m)⟩
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun t => ?_, by simp [ZMod.card]⟩
  obtain ⟨E, rfl⟩ := ZMod.intCast_surjective t
  have hq : (0 : ℤ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨h0, h1⟩ : 0 ≤ E % (q : ℤ) ∧ E % (q : ℤ) < q :=
    ⟨Int.emod_nonneg _ hq.ne', Int.emod_lt_of_pos _ hq⟩
  refine ⟨(⟨(E % (q : ℤ)).toNat, by omega⟩, ((E / (q : ℤ) : ℤ) : ZMod m)), ?_⟩
  show residueCopy _ _ = _
  rw [residueCopy_intCast]
  simp only [Int.toNat_of_nonneg h0]
  rw [Int.mul_ediv_add_emod]

/-- *The names of the copies*: the generator with one label modulo the number of all copies. -/
def residueCopyEquiv (V : Type*) (q m : ℕ) [NeZero q] [NeZero m] :
    (V × Fin q) × ZMod m ≃ V × ZMod (q * m) :=
  (Equiv.prodAssoc V (Fin q) (ZMod m)).trans
    ((Equiv.refl V).prodCongr (Equiv.ofBijective _ residueCopy_bijective))

/-- The name. -/
theorem residueCopyEquiv_apply {V : Type*} {q m : ℕ} [NeZero q] [NeZero m] (v : V) (k : Fin q)
    (l : ZMod m) : residueCopyEquiv V q m ((v, k), l) = (v, residueCopy k l) := rfl

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} {F : WindingFrame S (t + 1)} {p : S} {N : ℕ} {B : ℤ}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K}
  {φT : Fin t → E3 → Y} {ι : S → Y} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ}
  {ε b c η φ : ℝ} {γ δ : Circle → S}
  {Hb : Fin (t + 1) → ℝ → ℝ} {M : Fin (t + 1) → ℝ × ℝ → ℝ} {R : ℝ × ℝ → ℝ} {Hδ : ℝ → ℝ}
  {e : ℕ} {cs : Fin e → Circle → S} {Q K₀ C₀ : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {qf : S → ZMod 4 → S} {z : Finset S}
  {R₀ : Set ℝ}

namespace IsTwistedSystem

open FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.IsTwistedSystem (families)

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)
  (hM : F.IsBandLifts Hb M)
  (hδ : IsFractionalLift F a₀ δ₀ q (n + q * m) ε (b + c) (twistLevel q n m a ε (b + c)) δ
    (M F.μ) R Hδ)
  (hp : ∀ i, p ∉ circleSet (families F φ γ δ i)) (Δ : MultiAnalyticData (D.quadruple p hp))
  {L : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x} {τ : ℝ}
  (hL : IsTriangleFamily (range ∘ (D.quadruple p hp).curve 0)
    (range ∘ (D.quadruple p hp).curve 2) (range ∘ (D.quadruple p hp).curve 3) Δ.marked
    Δ.nearDiagonal Δ.metric Jab Jbc Jac τ L)
  {θ' : Fin q → Gen (fractionalFamily F δ) F.core}
  (hθ' : ∀ k, (θ' k).1 = SymmetricProductSpace.mk fun i =>
    fractionalFamily F δ i (spiralCorner F.μ a₀ δ₀ q (n + q * m) k i))
  (hB : HasRadiusBound F δ p N B) (hright : B + 2 * |n| < m - a - 1)
  (P : IsFarPicture F cs Q K₀ C₀ circ lo hi ch qf z p R₀)
  (G : IsFarGap T φT ι F σ (K₀ ∪ C₀) R₀ η) (ha : a = 0) {η₀ : ℝ} (hη₀ : 0 < η₀)
  (hquad : ∀ s ∈ Ioo F.s₀ (F.s₀ + η₀), ∀ x ∈ Ioo (-1 : ℝ) 0, F.band F.μ (s, x) ∈
    connectedComponentIn (univ \ (circleSet F.lower ∪ circleSet cs)) p)
  [NeZero q] [NeZero m]
  {J₂ J₃ J₅ : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  (h₂ : TriangleEnds (baseValue N) F.lower (fractionalFamily F δ) F.core (twistedPoints F p) J₂ J₅
    J₃ L)
  {wt : Gen F.lower F.core × Fin q → ZMod m}
  (hwt : ∀ v k, wt (v, k) = ((a + F.coreGrading Hb v.1 : ℤ) : ZMod m))
  {x : Gen F.lower (fractionalFamily F δ)} {lab A : ℤ}
  (hrange : lab ∈ Ico A (A + (n + q * m)))
  (hlab : (lab : ZMod (n + q * m).natAbs) = -(q * surgeryLabel (n + q * m).natAbs
    (fractionalFamily F δ) (familyLifts F M Hδ) x.1))
  {C : ℤ} {v : Gen F.lower F.core} (hC : |F.coreGrading Hb v.1| ≤ C)
  {j : ℤ} (hj : j < N)

include D hM hδ hp Δ hL hθ' hB hright P G ha hη₀ hquad h₂ hwt hrange hlab hC hj

/-- **The entries at the seam.**  Below the level the entry of the second map into the copy of
`lab + s`, with `s` zero or `n + q m`, is the parity of the number of the selected triangles of
the level `(lab + s) / q` at the corner of the residue of `lab + s`, by their multiplicity below
the meridian. -/
theorem coefficientsInto_secondMap_selected (hn : n ≠ 0) {s : ℤ}
    (hs : s = 0 ∨ s = n + q * m) {k₀ : ℤ}
    (hlo : A - k₀ * (n + q * m) ≤ -(q * (B + 1 + C)))
    (hhi : q * (B + |n| * (B + 2) + (m - a - 1) * (B + 1) + C + a + 1) ≤ A + k₀ * (n + q * m))
    (hbig : |n| * (k₀ + 1) < q * m) {r : Fin q} (hr : (lab + s) % (q : ℤ) = (r : ℕ)) :
    coefficientsInto (secondMap N m F.lower (fractionalFamily F δ) F.core (twistedPoints F p) L θ')
        wt x ((residueCopyEquiv (Gen F.lower F.core) q m).symm
          (v, ((lab + s : ℤ) : ZMod (q * m)))) j =
      (Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ F.lower)
          (range ∘ fractionalFamily F δ) (range ∘ F.core) L
          (LevelTriangles.selection (range ∘ F.lower) (range ∘ fractionalFamily F δ)
            (range ∘ F.core) F.wPoint F.zPoint (F.coreGrading Hb) ((lab + s) / q))
          x.1 (θ' r).1 v.1 //
        IsTriangleMultiplicity F.wPoint u.1.1.1 j} : ZMod 2) := by
  have hq : (0 : ℤ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hE := Int.mul_ediv_add_emod (lab + s) q
  have hcopy : residueCopy r (((lab + s) / (q : ℤ) : ℤ) : ZMod m) =
      ((lab + s : ℤ) : ZMod (q * m)) := by
    rw [residueCopy_intCast, ← hr, hE]
  rw [show (residueCopyEquiv (Gen F.lower F.core) q m).symm
      (v, ((lab + s : ℤ) : ZMod (q * m))) = ((v, r), (((lab + s) / (q : ℤ) : ℤ) : ZMod m)) by
    rw [Equiv.symm_apply_eq, residueCopyEquiv_apply, hcopy],
    D.coefficientsInto_secondMap_copy hM hδ hp Δ hL hθ' hB hright hwt hrange hlab hC hj h₂ hn hs
      hlo hhi hbig hcopy]
  refine congrArg Nat.cast (Nat.card_congr (Equiv.trans (Equiv.subtypeEquivRight fun u => ?_)
    (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun u : Weighted.Triangle F.lower (fractionalFamily F δ) F.core L x (θ' r) v =>
        LevelTriangles.selection (range ∘ F.lower) (range ∘ fractionalFamily F δ)
          (range ∘ F.core) F.wPoint F.zPoint (F.coreGrading Hb) ((lab + s) / q) x.1 (θ' r).1 v.1
          u.1.1)
      fun u => IsTriangleMultiplicity F.wPoint u.1.1 j).symm))
  rw [D.isTriangleMultiplicity_wPoint P G ha hη₀ hquad u.1.1 j]
  have key : ∀ i i' : ℤ, (q : ℤ) * (i' - i + F.coreGrading Hb v.1 + a) + (r : ℕ) = lab + s ↔
      i' - i = (lab + s) / q - F.coreGrading Hb v.1 := fun i i' => by
    subst ha
    rw [← hr]
    constructor
    · intro e
      have := mul_left_cancel₀ hq.ne' (show (q : ℤ) * (i' - i + F.coreGrading Hb v.1 + (0 : ℕ)) =
        q * ((lab + s) / q) by linarith)
      push_cast at this
      linarith
    · intro e
      rw [e]
      push_cast
      linarith
  constructor
  · rintro ⟨h0, i, i', hi, hi', he⟩
    exact ⟨⟨i, i', hi, hi', (key i i').1 he⟩, h0⟩
  · rintro ⟨⟨i, i', hi, hi', he⟩, h0⟩
    exact ⟨h0, i, i', hi, hi', (key i i').2 he⟩

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
