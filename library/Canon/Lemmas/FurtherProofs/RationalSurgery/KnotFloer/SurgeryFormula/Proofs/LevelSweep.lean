/-
The null homotopies of the labels of a level from the sweeps of its residues.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.LevelNumbers
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SeamClassMaps
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SeamCounts
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SweepClass
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SweepCounts

/-!
# The sweeps of a level

At the bottom of the seam the entries into the copy of a label moved by `n` are the selected
triangles at the corner of the next residue.  So the sweep of the residue of a label gives counts
between the copies of one degree and a homotopy from the coefficients at `z` of the class map
followed by them to these entries.  This is what the target of a level asks of each residue.

## Main results

* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_levelSweep`: the counts and the homotopies.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Finsupp Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Weighted FloerAnalysis.Diag HeegaardFloer
  HeegaardFloer.CurveFamily FloerAnalysis.FlavourLevels
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
@[reducible] private def FU : Type := MvPolynomial (Fin 1) (ZMod 2)

namespace SurgeryGeometry

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {T : Knot.Tube K} {q : ℕ} {n : ℤ} (G : SurgeryGeometry T q n)

/-- **The sweep of each residue of a level.**  Let every pair of residues one window apart have
counts between the copies that commute below the level, have one degree, and carry the counts at
`z` of a number at the first corner up to homotopy to those at `w` of the number moved by the
middle slope at the second.  At the bottom of the seam they carry the coefficients at `z` of the
class map of each label below `|n| hi` to its entries into the copy of the label moved by `n`. -/
theorem exists_levelSweep {κ Cb Kj W' : ℤ} {B : ℕ → ℤ} {N₁ : ℕ}
    (ν : LevelNumbers q n κ Cb Kj W' B N₁) [NeZero ν.m] [NeZero q] (hn : n ≠ 0) {c₀ : ℝ}
    (D₀ : IsTwistedSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q n ν.m 0 G.ε G.b c₀ G.η
      G.φ G.γ (G.δ c₀ ν.m 0))
    {Hb : Fin (G.t + 1) → ℝ → ℝ}
    {M : Fin (G.t + 1) → ℝ × ℝ → ℝ} (hM : G.F.IsBandLifts Hb M) {R : ℝ × ℝ → ℝ} {H₀ : ℝ → ℝ}
    (hH₀ : IsFractionalLift G.F G.a₀ G.δ₀ q (n + q * ν.m) G.ε (G.b + c₀)
      (twistLevel q n ν.m 0 G.ε (G.b + c₀)) (G.δ c₀ ν.m 0) (M G.F.μ) R H₀)
    {Δ₀ : MultiAnalyticData (D₀.quadruple G.p (D₀.base_notMem G.picture G.gap))}
    {J₀₂' J₂₃' J₀₃ Jab' Jbc' Jac' : ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
      TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x}
    {L₂' : ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
      TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x}
    {τ₀ : ℝ}
    (hL' : IsTriangleFamily
      (range ∘ (D₀.quadruple G.p (D₀.base_notMem G.picture G.gap)).curve 0)
      (range ∘ (D₀.quadruple G.p (D₀.base_notMem G.picture G.gap)).curve 2)
      (range ∘ (D₀.quadruple G.p (D₀.base_notMem G.picture G.gap)).curve 3) Δ₀.marked
      Δ₀.nearDiagonal Δ₀.metric Jab' Jbc' Jac' τ₀ L₂')
    (ht₀ : TriangleEnds (baseValue ν.N) G.F.lower (fractionalFamily G.F (G.δ c₀ ν.m 0)) G.F.core
      (twistedPoints G.F G.p) J₀₂' J₂₃' J₀₃ L₂')
    {wt₀ : Gen G.F.lower G.F.core × Fin q → ZMod ν.m}
    (hwt₀ : ∀ v i, wt₀ (v, i) = ((G.F.coreGrading Hb v.1 : ℤ) : ZMod ν.m))
    (hCb : ∀ v : Gen G.F.lower G.F.core, |G.F.coreGrading Hb v.1| ≤ Cb)
    (hB₀ : HasRadiusBound G.F (G.δ c₀ ν.m 0) G.p ν.N (B ν.N))
    {lab₀ : Gen G.F.lower (fractionalFamily G.F (G.δ c₀ ν.m 0)) → ℤ}
    (hlab₀ : ∀ x, lab₀ x = levelLabel q (n + q * ν.m) ((n.natAbs : ℤ) * ν.aw - q * κ)
      (fractionalFamily G.F (G.δ c₀ ν.m 0)) (familyLifts G.F M H₀) x.1 + q * κ)
    (hkeep₀ : ∀ x y j,
      DiscLevels.count G.F.lower (fractionalFamily G.F (G.δ c₀ ν.m 0)) G.F.wPoint J₀₂' x y j ≠ 0 →
        lab₀ x = lab₀ y)
    -- the knot complex and the class maps
    {C : KnotComplex (Gen G.F.lower G.F.core)}
    (hC : ∀ v, C.alexander v = G.F.coreGrading Hb v.1 + κ)
    {Ψ : ∀ t, ({x // lab₀ x = t} →₀ FU) →ₗ[FU] (Gen G.F.lower G.F.core →₀ FU)}
    (hΨ : ∀ (x : Gen G.F.lower (fractionalFamily G.F (G.δ c₀ ν.m 0))) v (j : ℕ) (r : Fin q),
      lab₀ x % (q : ℤ) = (r : ℕ) →
      (Ψ (lab₀ x) (single ⟨x, rfl⟩ 1) v).coeff (single 0 j) =
        (Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ G.F.lower)
            (range ∘ fractionalFamily G.F (G.δ c₀ ν.m 0)) (range ∘ G.F.core) L₂'
            (LevelTriangles.selection (range ∘ G.F.lower)
              (range ∘ fractionalFamily G.F (G.δ c₀ ν.m 0)) (range ∘ G.F.core) G.F.wPoint G.F.zPoint
              (G.F.coreGrading Hb) (lab₀ x / q - κ)) x.1 (D₀.secondCorner r).1 v.1 //
          IsTriangleMultiplicity G.F.wPoint u.1.1.1 (j : ℤ)} : ZMod 2))
    -- the sweeps
    (hsweep : ∀ r r' : Fin q,
      (strandWindow q (n + q * ν.m) (r' : ℕ) - strandWindow q (n + q * ν.m) (r : ℕ) - 1) % (q : ℤ) =
        0 →
      ∃ kz : Gen G.F.lower G.F.core → Gen G.F.lower G.F.core → ℤ → ZMod 2,
        (∀ x y j, j < 0 → kz x y j = 0) ∧
        (∃ e, ∀ x y, ∀ j < (ν.N : ℤ), kz x y j ≠ 0 →
          C.maslov y = C.maslov x - 2 * C.alexander x + 2 * j + e) ∧
        (∀ x y, ∀ j < (ν.N : ℤ),
          convolve (DiscLevels.count G.F.lower G.F.core G.F.zPoint J₀₃) kz x y j =
            convolve kz (DiscLevels.count G.F.lower G.F.core G.F.wPoint J₀₃) x y j) ∧
        ∀ (lab : Gen G.F.lower (fractionalFamily G.F (G.δ c₀ ν.m 0)) → ℤ)
          (fz fh : Gen G.F.lower (fractionalFamily G.F (G.δ c₀ ν.m 0)) → Gen G.F.lower G.F.core →
            ℤ → ZMod 2) (t : ℤ),
          (∀ x x', ∀ j < (ν.N : ℤ),
            DiscLevels.count G.F.lower (fractionalFamily G.F (G.δ c₀ ν.m 0)) G.F.wPoint J₀₂' x x' j
              ≠ 0 → lab x = lab x') →
          (∀ x v, lab x = t → ∀ j < (ν.N : ℤ), fz x v j =
            (Nat.card {u : Weighted.Triangle G.F.lower (fractionalFamily G.F (G.δ c₀ ν.m 0))
                G.F.core L₂' x (D₀.secondCorner r) v //
              IsTriangleMultiplicity G.F.zPoint u.1.1 j ∧
                ∃ i, IsTriangleMultiplicity G.F.wPoint u.1.1 i ∧
                  q * (j - i + G.F.coreGrading Hb v.1 + ((0 : ℕ) : ℤ)) + (r : ℕ) = t} : ZMod 2)) →
          (∀ x v, lab x = t → ∀ j < (ν.N : ℤ), fh x v j =
            (Nat.card {u : Weighted.Triangle G.F.lower (fractionalFamily G.F (G.δ c₀ ν.m 0))
                G.F.core L₂' x (D₀.secondCorner r') v //
              IsTriangleMultiplicity G.F.wPoint u.1.1 j ∧
                ∃ i, IsTriangleMultiplicity G.F.zPoint u.1.1 i ∧
                  q * (i - j + G.F.coreGrading Hb v.1 + ((0 : ℕ) : ℤ)) + (r' : ℕ) =
                    t + (n + q * ν.m)} : ZMod 2)) →
          ∃ Hh : {x // lab x = t} → Gen G.F.lower G.F.core → ℤ → ZMod 2,
            (∀ x v j, j < 0 → Hh x v j = 0) ∧
            ∀ (x : {x // lab x = t}) v, ∀ j < (ν.N : ℤ),
              convolve (fun x : {x // lab x = t} => fz x) kz x v j + fh x v j =
                convolve (fun x x' : {x // lab x = t} => DiscLevels.count G.F.lower
                  (fractionalFamily G.F (G.δ c₀ ν.m 0)) G.F.wPoint J₀₂' x.1 x'.1) Hh x v j +
                convolve Hh (DiscLevels.count G.F.lower G.F.core G.F.wPoint J₀₃) x v j) :
    ∀ r : Fin q, ∃ kz : Gen G.F.lower G.F.core → Gen G.F.lower G.F.core → ℤ → ZMod 2,
      (∀ x y j, j < 0 → kz x y j = 0) ∧
      (∃ e : ℤ, ∀ x y, ∀ j < (ν.N : ℤ), kz x y j ≠ 0 →
        columnDegree C (Equiv.refl _) y = rowDegree C (Equiv.refl _) x + 2 * j + e) ∧
      (∀ x y, ∀ j < (ν.N : ℤ),
        convolve (DiscLevels.count G.F.lower G.F.core G.F.zPoint J₀₃) kz x y j =
        convolve kz (DiscLevels.count G.F.lower G.F.core G.F.wPoint J₀₃) x y j) ∧
      ∀ t ∈ Set.Ico ((n.natAbs : ℤ) * ν.aw) (n.natAbs * (ν.aw + (ν.k + n.sign))),
        t < (n.natAbs : ℤ) * ν.hi → t % (q : ℤ) = ((r : ℕ) : ℤ) →
        ∃ K : {x // lab₀ x = t} → Gen G.F.lower G.F.core → ℤ → ZMod 2,
          (∀ x y j, j < 0 → K x y j = 0) ∧ ∀ (x : {x // lab₀ x = t}) y, ∀ j < (ν.N : ℤ),
            convolve (coeffCounts (Ψ t) (Equiv.refl _) fun v => C.alexander v - t / q) kz x y j +
              coefficientsInto (secondMap ν.N ν.m G.F.lower (fractionalFamily G.F (G.δ c₀ ν.m 0))
                G.F.core (twistedPoints G.F G.p) L₂' D₀.secondCorner) wt₀ x.1
                ((residueCopyEquiv (Gen G.F.lower G.F.core) q ν.m).symm
                  (y, ((t - q * κ + n : ℤ) : ZMod (q * ν.m)))) j =
            convolve (fun x y : {x // lab₀ x = t} => DiscLevels.count G.F.lower
                (fractionalFamily G.F (G.δ c₀ ν.m 0)) G.F.wPoint J₀₂' x.1 y.1) K x y j +
              convolve K (DiscLevels.count G.F.lower G.F.core G.F.wPoint J₀₃) x y j := by
  classical
  have hq : (0 : ℤ) < q := by exact_mod_cast G.q_pos
  have hN' : 0 < n + q * (ν.m : ℤ) := D₀.middleSlope_pos
  obtain ⟨η₀, hη₀, hquad⟩ := G.exists_quadrant
  -- the entries are the selected triangles at the next corner
  have hsel : ∀ x v (r' : Fin q), (lab₀ x + (n + q * ν.m)) % (q : ℤ) = ((r' : ℕ) : ℤ) →
      ∀ j < (ν.N : ℤ),
      coefficientsInto (secondMap ν.N ν.m G.F.lower (fractionalFamily G.F (G.δ c₀ ν.m 0))
        G.F.core (twistedPoints G.F G.p) L₂' D₀.secondCorner) wt₀ x
        ((residueCopyEquiv (Gen G.F.lower G.F.core) q ν.m).symm
          (v, ((lab₀ x - q * κ + n : ℤ) : ZMod (q * ν.m)))) j =
      (Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ G.F.lower)
          (range ∘ fractionalFamily G.F (G.δ c₀ ν.m 0)) (range ∘ G.F.core) L₂'
          (LevelTriangles.selection (range ∘ G.F.lower)
            (range ∘ fractionalFamily G.F (G.δ c₀ ν.m 0)) (range ∘ G.F.core) G.F.wPoint G.F.zPoint
            (G.F.coreGrading Hb) ((lab₀ x + (n + q * ν.m)) / q - κ)) x.1
          (D₀.secondCorner r').1 v.1 //
        IsTriangleMultiplicity G.F.wPoint u.1.1.1 j} : ZMod 2) := by
    intro x v r' hr' j hj
    have e : lab₀ x - q * κ + (n + q * ν.m) = lab₀ x + (n + q * ν.m) - q * κ := by ring
    have hdiv : (lab₀ x - q * κ + (n + q * ν.m)) / (q : ℤ) =
        (lab₀ x + (n + q * ν.m)) / q - κ := by
      rw [e, Int.sub_mul_ediv_left _ _ hq.ne']
    have hcast : ((lab₀ x - q * κ + n : ℤ) : ZMod (q * ν.m)) =
        ((lab₀ x - q * κ + (n + q * ν.m) : ℤ) : ZMod (q * ν.m)) := by
      have h0 : ((q : ℤ) : ZMod (q * ν.m)) * ((ν.m : ℤ) : ZMod (q * ν.m)) = 0 := by
        rw [Int.cast_natCast, Int.cast_natCast, ← Nat.cast_mul, ZMod.natCast_self]
      push_cast at h0 ⊢
      linear_combination -h0
    rw [hcast, ← hdiv]
    refine D₀.coefficientsInto_secondMap_selected hM hH₀ (D₀.base_notMem G.picture G.gap) Δ₀ hL'
      (fun _ => rfl) hB₀ (by have := ν.right; have := Int.natCast_nonneg ν.a; push_cast; linarith)
      G.picture G.gap rfl hη₀ hquad ht₀ (fun v i => by simpa using hwt₀ v i)
      (by rw [hlab₀, add_sub_cancel_right]; exact levelLabel_mem hN')
      (by rw [hlab₀, add_sub_cancel_right]; exact levelLabel_cast hN') (hCb v) hj hn (Or.inr rfl)
      ν.turns_low ((le_of_eq (by push_cast; ring)).trans ν.turns_high₀) ν.turns_lt ?_
    rwa [e, Int.sub_mul_emod_self_left]
  intro r
  obtain ⟨r', hnext, hwindow⟩ :=
    exists_next_residue G.q_pos D₀.second.strands.coprime (N := n + q * ν.m) r
  obtain ⟨kz, nkz, ⟨e, he⟩, hkz, hnull⟩ := hsweep r r' hwindow
  refine ⟨kz, nkz, ⟨e, fun x y j hj h => by
    simpa only [columnDegree, rowDegree, Equiv.refl_apply] using he x y j hj h⟩, hkz, ?_⟩
  intro t _ _ hr
  obtain ⟨K, hK, hKe⟩ := D₀.second.exists_sweep_classMap (a := 0) D₀.isMiddleCluster hnull
    (fun {x v} u i h => ht₀.nonneg x _ v u 1 i h) (fun x y j _ h => hkeep₀ x y j h) hr
    (hnext t hr) (Equiv.refl _) (fun v => hC v) (f := Ψ t)
    (fun ⟨x, hx⟩ v j => by subst hx; exact hΨ x v j r hr)
    (eh := fun x v => coefficientsInto (secondMap ν.N ν.m G.F.lower
      (fractionalFamily G.F (G.δ c₀ ν.m 0)) G.F.core (twistedPoints G.F G.p) L₂' D₀.secondCorner)
      wt₀ x ((residueCopyEquiv (Gen G.F.lower G.F.core) q ν.m).symm
        (v, ((lab₀ x - q * κ + n : ℤ) : ZMod (q * ν.m)))))
    (fun x v hx j hj => by subst hx; exact hsel x v r' (hnext _ hr) j hj)
  refine ⟨K, hK, fun x y j hj => ?_⟩
  obtain ⟨x, rfl⟩ := x
  exact hKe ⟨x, rfl⟩ y j hj

end SurgeryGeometry

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
