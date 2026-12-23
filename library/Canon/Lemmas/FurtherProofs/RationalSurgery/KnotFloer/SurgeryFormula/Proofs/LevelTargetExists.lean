/-
The target of a level from its bridge, class maps, hooks and sweeps.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.LevelNumbers
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.LevelTargetSquare
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SweepSeenLevel
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.TargetOfSweep

/-!
# The target of a level

For the numbers of a level, the bridge from the twisted diagram down to the one without left turns,
the class maps there with their hooks and one sweep for each residue give the target of the second
map: the square goes to the split counts, each sweep carries the class at `z` to no boundary since
enough labels of its residue are below the bound of the counts into their own copies, and its
homotopy changes the counts into the moved copy to flips.

## Main results

* `KnotFloer.SurgeryFormula.SurgeryGeometry.nonempty_levelTarget`: the target.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted FloerAnalysis.Diag
  HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis.FlavourLevels
  FurtherProofs.RationalSurgery.FloerAnalysis.GradedTower Finsupp
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
@[reducible] private def FU : Type := MvPolynomial (Fin 1) (ZMod 2)

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {T : Knot.Tube K} {q : ℕ} {n : ℤ} (G : SurgeryGeometry T q n)

/-- **The target of a level** from the bridge, the class maps with their hooks and a sweep for
each residue. -/
theorem SurgeryGeometry.nonempty_levelTarget {κ Cb Kj W' : ℤ} {B : ℕ → ℤ} {N₁ : ℕ}
    (ν : LevelNumbers q n κ Cb Kj W' B N₁) [NeZero ν.m] [NeZero q] (hn : n ≠ 0) (hW' : 0 ≤ W')
    {c c₀ : ℝ}
    (D : IsTwistedSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q n ν.m ν.a G.ε G.b c G.η
      G.φ G.γ (G.δ c ν.m ν.a))
    (D₀ : IsTwistedSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q n ν.m 0 G.ε G.b c₀ G.η
      G.φ G.γ (G.δ c₀ ν.m 0))
    {Hb H : Fin (G.t + 1) → ℝ → ℝ}
    (hW : IsWindingData (G.F.band G.F.μ) G.F.lower G.F.core G.F.longFamily (G.F.level G.F.μ) G.F.μ
      G.F.s₀ (fun _ => id) G.F.map Hb H)
    {M : Fin (G.t + 1) → ℝ × ℝ → ℝ} (hM : G.F.IsBandLifts Hb M) {R : ℝ × ℝ → ℝ}
    {Hw Hδ H₀ : ℝ → ℝ}
    (hHw : IsFractionalLift G.F G.a₀ G.δ₀ q n G.ε G.b (fun j θ => G.b + turnLevel q n G.ε j θ) G.γ
      (M G.F.μ) R Hw)
    (hHδ : IsFractionalLift G.F G.a₀ G.δ₀ q (n + q * ν.m) G.ε (G.b + c)
      (twistLevel q n ν.m ν.a G.ε (G.b + c)) (G.δ c ν.m ν.a) (M G.F.μ) R Hδ)
    (hH₀ : IsFractionalLift G.F G.a₀ G.δ₀ q (n + q * ν.m) G.ε (G.b + c₀)
      (twistLevel q n ν.m 0 G.ε (G.b + c₀)) (G.δ c₀ ν.m 0) (M G.F.μ) R H₀)
    {Δ : MultiAnalyticData (D.quadruple G.p (D.base_notMem G.picture G.gap))}
    {Δ₀ : MultiAnalyticData (D₀.quadruple G.p (D₀.base_notMem G.picture G.gap))}
    {J₀₁ J₀₂ J₀₃ J₁₂ J₂₃ Jab Jbc Jac J₀₂' J₂₃' Jab' Jbc' Jac' :
      ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
        TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x}
    {L₁ L₂ L₃ L₄ L₂' : ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
      TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x}
    {Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
      TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x}
    (h : TwistedInputs ν.N ν.m G.F.lower (shiftedFamily G.F G.φ G.γ)
      (fractionalFamily G.F (G.δ c ν.m ν.a)) G.F.core (twistedPoints G.F G.p) J₀₁ J₀₂ J₀₃ J₁₂ J₂₃
      L₁ L₂ L₃ L₄ Jr (fun i : Fin q => D.firstCorner ((i : ℕ) : ℤ)) D.secondCorner)
    {τ₀ τ₀' : ℝ}
    (hL : IsTriangleFamily
      (range ∘ (D.quadruple G.p (D.base_notMem G.picture G.gap)).curve 0)
      (range ∘ (D.quadruple G.p (D.base_notMem G.picture G.gap)).curve 2)
      (range ∘ (D.quadruple G.p (D.base_notMem G.picture G.gap)).curve 3) Δ.marked Δ.nearDiagonal
      Δ.metric Jab Jbc Jac τ₀ L₂)
    (hL' : IsTriangleFamily
      (range ∘ (D₀.quadruple G.p (D₀.base_notMem G.picture G.gap)).curve 0)
      (range ∘ (D₀.quadruple G.p (D₀.base_notMem G.picture G.gap)).curve 2)
      (range ∘ (D₀.quadruple G.p (D₀.base_notMem G.picture G.gap)).curve 3) Δ₀.marked
      Δ₀.nearDiagonal Δ₀.metric Jab' Jbc' Jac' τ₀' L₂')
    (hd₀ : DiscEnds (baseValue ν.N) G.F.lower (fractionalFamily G.F (G.δ c₀ ν.m 0))
      (twistedPoints G.F G.p) J₀₂')
    (ht₀ : TriangleEnds (baseValue ν.N) G.F.lower (fractionalFamily G.F (G.δ c₀ ν.m 0)) G.F.core
      (twistedPoints G.F G.p) J₀₂' J₂₃' J₀₃ L₂')
    {wt wt₀ : Gen G.F.lower G.F.core × Fin q → ZMod ν.m}
    (hwt : ∀ v i, wt (v, i) = ((ν.a + G.F.coreGrading Hb v.1 : ℤ) : ZMod ν.m))
    (hwt₀ : ∀ v i, wt₀ (v, i) = ((G.F.coreGrading Hb v.1 : ℤ) : ZMod ν.m))
    (hCb : ∀ v : Gen G.F.lower G.F.core, |G.F.coreGrading Hb v.1| ≤ Cb)
    (hB : HasRadiusBound G.F (G.δ c ν.m ν.a) G.p ν.N (B ν.N))
    (hB₀ : HasRadiusBound G.F (G.δ c₀ ν.m 0) G.p ν.N (B ν.N))
    -- the twisted triangle
    {G₁ : Type} [Finite G₁] (hcard : (Nat.card G₁ : ℤ) ≤ W')
    {g : G₁ ⊕ (Gen G.F.lower G.F.core × Fin q) × ZMod ν.m ≃
      Gen G.F.lower (fractionalFamily G.F (G.δ c ν.m ν.a))}
    {c₁ : G₁ → G₁ → ℤ → ZMod 2}
    {f₁ : G₁ → Gen G.F.lower (fractionalFamily G.F (G.δ c ν.m ν.a)) → ℤ → ZMod 2}
    {Hn : G₁ → (Gen G.F.lower G.F.core × Fin q) × ZMod ν.m → ℤ → ZMod 2}
    {Ω : Type*} [LinearOrder Ω] {A : Gen G.F.lower (fractionalFamily G.F (G.δ c ν.m ν.a)) → Ω}
    (T₂ : IsTwistedTriangle {j : ℤ | j < (ν.N : ℤ)} g c₁
      (coefficientsAt (middleDifferential ν.N ν.m G.F.lower
        (fractionalFamily G.F (G.δ c ν.m ν.a)) (twistedPoints G.F G.p) J₀₂))
      (coefficientsBetween (labelledDifferential ν.N ν.m G.F.lower G.F.core
        (twistedPoints G.F G.p) J₀₃ (ι := Fin q)) wt wt) f₁
      (coefficientsInto (secondMap ν.N ν.m G.F.lower (fractionalFamily G.F (G.δ c ν.m ν.a)) G.F.core
        (twistedPoints G.F G.p) L₂ D.secondCorner) wt) Hn A)
    -- the labels and the class maps
    {lab₀ : Gen G.F.lower (fractionalFamily G.F (G.δ c₀ ν.m 0)) → ℤ}
    (hlab₀ : ∀ x, lab₀ x = levelLabel q (n + q * ν.m) ((n.natAbs : ℤ) * ν.aw - q * κ)
      (fractionalFamily G.F (G.δ c₀ ν.m 0)) (familyLifts G.F M H₀) x.1 + q * κ)
    {gr : Gen G.F.lower (fractionalFamily G.F (G.δ c₀ ν.m 0)) → ℤ}
    (hbgr : IsGradedBy
      (DiscLevels.count G.F.lower (fractionalFamily G.F (G.δ c₀ ν.m 0)) G.F.wPoint J₀₂') gr)
    (hkeep₀ : ∀ x y j,
      DiscLevels.count G.F.lower (fractionalFamily G.F (G.δ c₀ ν.m 0)) G.F.wPoint J₀₂' x y j ≠ 0 →
        lab₀ x = lab₀ y)
    (hsq : ∀ x y j, convolve
      (DiscLevels.count G.F.lower (fractionalFamily G.F (G.δ c₀ ν.m 0)) G.F.wPoint J₀₂')
      (DiscLevels.count G.F.lower (fractionalFamily G.F (G.δ c₀ ν.m 0)) G.F.wPoint J₀₂') x y j = 0)
    {C : KnotComplex (Gen G.F.lower G.F.core)} (hC : HasFlipEquivalence C)
    {Ψ : ∀ t, ({x // lab₀ x = t} →₀ FU) →ₗ[FU] (Gen G.F.lower G.F.core →₀ FU)}
    {δ : ∀ t, ({x // lab₀ x = t} →₀ FU) →ₗ[FU] ({x // lab₀ x = t} →₀ FU)}
    (hlev : ∀ t, HasLevelLE (Ψ t) C.alexander (t / q))
    (hδ : ∀ t (x y : {x // lab₀ x = t}) (j : ℕ),
      DiscLevels.count G.F.lower (fractionalFamily G.F (G.δ c₀ ν.m 0)) G.F.wPoint J₀₂' x.1 y.1 j =
        (δ t (single x 1) y).coeff (single 0 j))
    (hfd : ∀ t, Ψ t ∘ₗ δ t = C.differential ∘ₗ Ψ t)
    (hdeg : ∀ t (x : {x // lab₀ x = t}) v, ∀ μ ∈ (Ψ t (single x 1) v).support,
      C.maslov v - 2 * (μ 0 : ℤ) = gr x.1)
    (hΨ : ∀ (x : Gen G.F.lower (fractionalFamily G.F (G.δ c₀ ν.m 0))) v (j : ℕ) (r : Fin q),
      lab₀ x % (q : ℤ) = (r : ℕ) →
      (Ψ (lab₀ x) (Finsupp.single ⟨x, rfl⟩ 1) v).coeff (Finsupp.single 0 j) =
        (Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ G.F.lower)
            (range ∘ fractionalFamily G.F (G.δ c₀ ν.m 0)) (range ∘ G.F.core) L₂'
            (LevelTriangles.selection (range ∘ G.F.lower)
              (range ∘ fractionalFamily G.F (G.δ c₀ ν.m 0)) (range ∘ G.F.core) G.F.wPoint G.F.zPoint
              (G.F.coreGrading Hb) (lab₀ x / q - κ)) x.1 (D₀.secondCorner r).1 v.1 //
          IsTriangleMultiplicity G.F.wPoint u.1.1.1 (j : ℤ)} : ZMod 2))
    (hhook : ∀ t ∈ Ico ((n.natAbs : ℤ) * ν.aw) (n.natAbs * (ν.aw + (ν.k + n.sign))),
      (n.natAbs : ℤ) * ν.hi ≤ t → Bijective (hookPart (Ψ t) C.alexander (t / q)))
    (hhom : ∀ t ∈ Ico ((n.natAbs : ℤ) * ν.aw) (n.natAbs * (ν.aw + (ν.k + n.sign))),
      t < (n.natAbs : ℤ) * ν.hi → Bijective (homologyMap (hookPart (Ψ t) C.alexander (t / q))
        (hookPart_comm (hlev t) (hfd t))))
    -- the complex of the knot
    (hc₀ : ∀ x y (j : ℕ), DiscLevels.count G.F.lower G.F.core G.F.wPoint J₀₃ x y j =
      (C.differential (single x 1) y).coeff (single 0 j))
    {cz : Gen G.F.lower G.F.core → Gen G.F.lower G.F.core → ℤ → ZMod 2}
    (hnegz : ∀ x y j, j < 0 → cz x y j = 0)
    (hcz : ∀ x y j, cz x y j = coeffCounts C.differential (Equiv.refl _)
      (fun v => C.alexander v - C.alexander x) x y j)
    (hspread : ∀ x y, columnDegree C (Equiv.refl _) y - rowDegree C (Equiv.refl _) x + 1 < 2 * ν.N)
    {Me : Gen G.F.lower G.F.core → ℤ} {σ : ℤ} (hσ : ∀ v, C.maslov v = Me v + σ)
    (hcol : HasSphereColumn C) (hrow : HasSphereRow C)
    -- the sweeps
    (hsweep : ∀ r : Fin q, ∃ kz : Gen G.F.lower G.F.core → Gen G.F.lower G.F.core → ℤ → ZMod 2,
      (∀ x y j, j < 0 → kz x y j = 0) ∧
      (∃ e : ℤ, ∀ x y, ∀ j < (ν.N : ℤ), kz x y j ≠ 0 →
        columnDegree C (Equiv.refl _) y = rowDegree C (Equiv.refl _) x + 2 * j + e) ∧
      (∀ x y, ∀ j < (ν.N : ℤ), convolve cz kz x y j =
        convolve kz (DiscLevels.count G.F.lower G.F.core G.F.wPoint J₀₃) x y j) ∧
      ∀ t ∈ Ico ((n.natAbs : ℤ) * ν.aw) (n.natAbs * (ν.aw + (ν.k + n.sign))),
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
              convolve K (DiscLevels.count G.F.lower G.F.core G.F.wPoint J₀₃) x y j)
    -- the square of the bridge
    {gm : Gen G.F.lower (fractionalFamily G.F (G.δ c ν.m ν.a)) →
      Gen G.F.lower (fractionalFamily G.F (G.δ c₀ ν.m 0)) → ℤ → ZMod 2}
    {km : (Gen G.F.lower G.F.core × Fin q) × ZMod ν.m →
      (Gen G.F.lower G.F.core × Fin q) × ZMod ν.m → ℤ → ZMod 2}
    {Hs : Gen G.F.lower (fractionalFamily G.F (G.δ c ν.m ν.a)) →
      (Gen G.F.lower G.F.core × Fin q) × ZMod ν.m → ℤ → ZMod 2}
    (S : IsNaturalitySquare {j : ℤ | j < (ν.N : ℤ)}
      (coefficientsAt (middleDifferential ν.N ν.m G.F.lower (fractionalFamily G.F (G.δ c ν.m ν.a))
        (twistedPoints G.F G.p) J₀₂))
      (coefficientsBetween (labelledDifferential ν.N ν.m G.F.lower G.F.core (twistedPoints G.F G.p)
        J₀₃ (ι := Fin q)) wt wt)
      (coefficientsInto (secondMap ν.N ν.m G.F.lower (fractionalFamily G.F (G.δ c ν.m ν.a)) G.F.core
        (twistedPoints G.F G.p) L₂ D.secondCorner) wt)
      (coefficientsAt (middleDifferential ν.N ν.m G.F.lower (fractionalFamily G.F (G.δ c₀ ν.m 0))
        (twistedPoints G.F G.p) J₀₂'))
      (coefficientsBetween (labelledDifferential ν.N ν.m G.F.lower G.F.core (twistedPoints G.F G.p)
        J₀₃ (ι := Fin q)) wt wt)
      (coefficientsInto (secondMap ν.N ν.m G.F.lower (fractionalFamily G.F (G.δ c₀ ν.m 0)) G.F.core
        (twistedPoints G.F G.p) L₂' D₀.secondCorner) wt₀) gm km Hs)
    (hgm : IsHatBijective
      (coefficientsAt (middleDifferential ν.N ν.m G.F.lower (fractionalFamily G.F (G.δ c ν.m ν.a))
        (twistedPoints G.F G.p) J₀₂))
      (coefficientsAt (middleDifferential ν.N ν.m G.F.lower (fractionalFamily G.F (G.δ c₀ ν.m 0))
        (twistedPoints G.F G.p) J₀₂')) gm)
    (hkm : IsHatBijective
      (coefficientsBetween (labelledDifferential ν.N ν.m G.F.lower G.F.core (twistedPoints G.F G.p)
        J₀₃ (ι := Fin q)) wt wt)
      (coefficientsBetween (labelledDifferential ν.N ν.m G.F.lower G.F.core (twistedPoints G.F G.p)
        J₀₃ (ι := Fin q)) wt wt) km)
    {M₂ : Gen G.F.lower (fractionalFamily G.F (G.δ c ν.m ν.a)) → ℤ} {σ₂ : ℤ → ℤ}
    (hgl : ∀ x y j, gm x y j ≠ 0 →
      lab₀ y = levelLabel q (n + q * ν.m) ((n.natAbs : ℤ) * ν.aw - q * κ)
          (fractionalFamily G.F (G.δ c ν.m ν.a)) (familyLifts G.F M Hδ) x.1 + q * κ ∧
        gr y = M₂ x + σ₂ (levelLabel q (n + q * ν.m) ((n.natAbs : ℤ) * ν.aw - q * κ)
          (fractionalFamily G.F (G.δ c ν.m ν.a)) (familyLifts G.F M Hδ) x.1 + q * κ) + 2 * j)
    (hkl : ∀ u u' j, km u u' j ≠ 0 → u' = u ∧ j = 0) :
    Nonempty (LevelTarget hC (fun l => l / (q : ℤ)) ν.N ν.n' n.natAbs ν.k n.sign ν.aw ν.lo ν.hi
      (coefficientsAt (middleDifferential ν.N ν.m G.F.lower
        (fractionalFamily G.F (G.δ c ν.m ν.a)) (twistedPoints G.F G.p) J₀₂))
      (coefficientsBetween (labelledDifferential ν.N ν.m G.F.lower G.F.core
        (twistedPoints G.F G.p) J₀₃ (ι := Fin q)) wt wt)
      (coefficientsInto (secondMap ν.N ν.m G.F.lower (fractionalFamily G.F (G.δ c ν.m ν.a)) G.F.core
        (twistedPoints G.F G.p) L₂ D.secondCorner) wt)
      (fun x => levelLabel q (n + q * ν.m) ((n.natAbs : ℤ) * ν.aw - q * κ)
        (fractionalFamily G.F (G.δ c ν.m ν.a)) (familyLifts G.F M Hδ) x.1 + q * κ)
      (shiftedCopy ν.size_eq (q * κ)) M₂ fun u => Me u.1.1) := by
  classical
  have hq : (0 : ℤ) < q := by exact_mod_cast G.q_pos
  have : NeZero n.natAbs := ⟨Int.natAbs_ne_zero.2 hn⟩
  have hPk : (n.natAbs : ℤ) * ν.k = q * ν.m := by exact_mod_cast ν.size_eq.symm
  have : NeZero ν.k := ⟨fun e => by
    have := ν.size_eq
    rw [e, mul_zero] at this
    exact (Nat.mul_ne_zero G.q_pos.ne' ν.size_pos.ne') this⟩
  have : NeZero (n.natAbs * ν.k) := ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have hstep : n.sign = 1 ∨ n.sign = -1 := by
    rcases lt_trichotomy n 0 with h | h | h
    · exact .inr (Int.sign_eq_neg_one_of_neg h)
    · exact absurd h hn
    · exact .inl (Int.sign_eq_one_of_pos h)
  have hns : (n.natAbs : ℤ) * n.sign = n := by rw [mul_comm, Int.sign_mul_natAbs]
  have hwin : (n.natAbs : ℤ) * (ν.aw + (ν.k + n.sign)) =
      (n.natAbs : ℤ) * ν.aw - q * κ + (n + q * ν.m) + q * κ := by
    linear_combination hns + hPk
  have hN : 0 < ν.N := ν.level_pos.trans_le ν.level_le
  have h2 : (2 : ℤ) ≤ ν.k := by linarith [ν.lo_lt_hi, ν.hi_lt]
  have hm2 : n.natAbs < q * ν.m := by
    have : 1 ≤ (n.natAbs : ℤ) := by exact_mod_cast Int.natAbs_pos.2 hn
    have : (n.natAbs : ℤ) < (q : ℤ) * ν.m := by nlinarith [hPk]
    exact_mod_cast this
  have hr := ν.right
  have hwh := ν.wide_high
  have ha₀ : (0 : ℤ) ≤ ν.a := Int.natCast_nonneg _
  obtain ⟨km', Hs', S', hgm', hkm', hk'⟩ := G.exists_levelSquare D D₀ hW hM hHw hHδ hH₀ h hL hL'
    hd₀ ht₀ hwt hwt₀ hN hn ν.size_eq hB hB₀ hr (by linarith) ν.left hCb ν.window ν.window_top
    (lo := ν.lo) (hi := ν.hi) ν.wide_low (by linarith) ν.turns_low ν.turns_high₀ ν.turns_lt hm2
    hlab₀ (lab₂ := fun x => levelLabel q (n + q * ν.m) ((n.natAbs : ℤ) * ν.aw - q * κ)
      (fractionalFamily G.F (G.δ c ν.m ν.a)) (familyLifts G.F M Hδ) x.1 + q * κ) (fun _ => rfl)
    S hgm hkm (fun x y j hne => (hgl x y j hne).1) (fun u u' j hne => (hkl u u' j hne).1)
    (fun x y j hne => (hkeep₀ x y j hne).symm) hΨ
  have hlab : ∀ x, lab₀ x ∈ Ico ((n.natAbs : ℤ) * ν.aw)
      (n.natAbs * (ν.aw + (ν.k + n.sign))) := fun x => by
    rw [hlab₀, hwin]
    obtain ⟨h₁, h₂⟩ := levelLabel_mem (q := q) (A := (n.natAbs : ℤ) * ν.aw - q * κ)
      (c := fractionalFamily G.F (G.δ c₀ ν.m 0)) (H := familyLifts G.F M H₀) (x := x.1)
      D₀.middleSlope_pos
    exact ⟨by linarith, by linarith⟩
  obtain ⟨cl, hcl⟩ := hcol
  obtain ⟨cl', hcl'⟩ := hrow
  have hfin : ∀ {c : ℝ} {a : ℕ} (D : IsTwistedSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀
      G.σ q n ν.m a G.ε G.b c G.η G.φ G.γ (G.δ c ν.m a)),
      Finite (Gen G.F.lower (fractionalFamily G.F (G.δ c ν.m a))) := fun D =>
    (finite_generators (D.isCurveFamily 0) (D.isCurveFamily 2)
      (D.crosses 0 2 (by decide))).to_subtype
  have := hfin D
  have := hfin D₀
  have : Finite (Gen G.F.lower G.F.core) :=
    (finite_generators (D.isCurveFamily 0) (D.isCurveFamily 3)
      (D.crosses 0 3 (by decide))).to_subtype
  have nev : ∀ x v j, j < (0 : ℤ) → (if (n.natAbs : ℤ) * ν.lo ≤ lab₀ x then
      classCounts Ψ (Equiv.refl _) (fun _ _ => 0) x v j else 0) = 0 := fun x v j hj => by
    split_ifs
    exacts [coeffCounts_neg _ _ _ _ _ hj, rfl]
  refine nonempty_levelTarget_of_sweep (hC := hC) S' hgm' hkm' (Equiv.refl _)
    (fun x y j hj => DiscLevels.count_of_neg x y hj) hc₀ hnegz hcz hbgr hkeep₀ hsq hlab
    (fun t _ => hlev t) (fun t _ => hδ t) (fun t _ => hfd t) hhook hhom (fun t _ => hdeg t)
    (fun x y j _ => rfl) nev (fun x hx y j _ => if_neg (not_lt.2 hx)) hspread hcl hcl' ?_
    (σ₂ := σ₂) (σQ := fun _ => σ) (fun x y j hne => (hgl x y j hne).1)
    (fun x y j hne => (hgl x y j hne).2) ?_
  · intro t ht htN
    obtain ⟨hr0, hr1⟩ : 0 ≤ t % (q : ℤ) ∧ t % (q : ℤ) < q :=
      ⟨Int.emod_nonneg _ hq.ne', Int.emod_lt_of_pos _ hq⟩
    set r : Fin q := ⟨(t % (q : ℤ)).toNat, by omega⟩
    have hrt : t % (q : ℤ) = ((r : ℕ) : ℤ) := (Int.toNat_of_nonneg hr0).symm
    obtain ⟨kz, nkz, ⟨e, he⟩, hkz, hK⟩ := hsweep r
    have hnull : ∀ t ∈ Ico ((n.natAbs : ℤ) * ν.aw) (n.natAbs * (ν.aw + (ν.k + n.sign))),
        t < (n.natAbs : ℤ) * ν.hi → t % (q : ℤ) = ((r : ℕ) : ℤ) →
        ∃ K : {x // lab₀ x = t} → Gen G.F.lower G.F.core → ℤ → ZMod 2,
          (∀ x y j, j < 0 → K x y j = 0) ∧ ∀ (x : {x // lab₀ x = t}) y, ∀ j < (ν.N : ℤ),
            convolve (coeffCounts (Ψ t) (Equiv.refl _) fun v => C.alexander v - t / q) kz x y j +
              (if lab₀ x.1 < (n.natAbs : ℤ) * ν.hi then
                coefficientsInto (secondMap ν.N ν.m G.F.lower
                  (fractionalFamily G.F (G.δ c₀ ν.m 0)) G.F.core (twistedPoints G.F G.p) L₂'
                  D₀.secondCorner) wt₀ x.1 ((residueCopyEquiv (Gen G.F.lower G.F.core) q ν.m).symm
                    (y, ((lab₀ x.1 - q * κ + n : ℤ) : ZMod (q * ν.m)))) j else 0) =
            convolve (fun x y : {x // lab₀ x = t} => DiscLevels.count G.F.lower
                (fractionalFamily G.F (G.δ c₀ ν.m 0)) G.F.wPoint J₀₂' x.1 y.1) K x y j +
              convolve K (DiscLevels.count G.F.lower G.F.core G.F.wPoint J₀₃) x y j := by
      intro t ht htN htr
      obtain ⟨K, nK, hKe⟩ := hK t ht htN htr
      refine ⟨K, nK, fun x y j hj => ?_⟩
      rw [x.2, if_pos htN]
      exact hKe x y j hj
    suffices hne : ∀ v, levelDifferential (DiscLevels.count G.F.lower G.F.core G.F.wPoint J₀₃)
        plusLevels v ≠ copyMap C (Equiv.refl _) kz ((copyModel (Equiv.refl _)
          (fun v => -C.alexander v) (mem_bRegion'_iff C.alexander)).symm cl') from
      ⟨kz, nkz, fun x y j hj => eq_degreePartCounts_of_seen he hspread hne x y hj, hkz, hne,
        hnull t ht htN hrt⟩
    refine ne_boundary_of_window hN r hstep (M := ν.lo) (N' := ν.hi) (by linarith [ν.lo_lt_hi])
      (by linarith [ν.lo_lt_hi, ν.hi_mem]) (by linarith [ν.hi_mem]) ?_ T₂ S' hgm' hkm' hbgr hkeep₀
      hlab (Equiv.refl _) (fun x y j hj => DiscLevels.count_of_neg x y hj) hc₀ hnegz hcz
      (fun t _ => hlev t) (fun t _ => hδ t) (fun t _ => hfd t)
      (fun x y hx => if_neg (not_le.2 hx)) (fun x v j hj => ?_)
      (fun x hx y j _ => if_neg (not_lt.2 hx)) nkz hkz hnull hcl hcl'
    · have := mul_le_mul_of_nonneg_left hcard hq.le
      linarith [ν.low_room, Int.natCast_natAbs n]
    · split_ifs
      exacts [twistedCoeff_of_neg hj _ _, rfl]
  · intro u p j hne
    obtain ⟨hp, u', hne', hv⟩ := hk' u p j hne
    obtain ⟨rfl, rfl⟩ := hkl u u' j hne'
    exact ⟨hp, by rw [Equiv.refl_apply, hσ, hv]; ring⟩

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
