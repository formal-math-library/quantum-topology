/-
The square from the second map of a level to the split of the counts of the seam.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.GlueData
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.LevelSource
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SeamClassMaps
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SeamCounts
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SeamSquare
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SweepMoves

/-!
# The square of a level in the names of the labels

At the end of the bridge, where no turn is left of the meridian, both basepoints see the same
multiplicities.  So the square of the bridge becomes, in the names of the labels moved by `q κ`, a
square from the second map of the level to the split of the class counts into the copy of each
label and of the entries into the copy of the label moved by `n`, once the two bounds are wide
enough for the two copies of the source.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.isClassMultiplicity_core_wPoint`: one multiplicity of
  the classes of the cores.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_levelSquare`: the square.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted FloerAnalysis.Diag
  HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis.FlavourLevels
open FloerAnalysis.Degeneration (Gen existsUnique_mult)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
@[reducible] private def FU : Type := MvPolynomial (Fin 1) (ZMod 2)

/-- Hat bijectivity only sees the counts of multiplicity zero. -/
private theorem isHatBijective_of_eq_zero {G G' : Type*} {c c₁ : G → G → ℤ → ZMod 2}
    {c' c₁' : G' → G' → ℤ → ZMod 2} {f f₁ : G → G' → ℤ → ZMod 2} (h : IsHatBijective c c' f)
    (hc : ∀ x y, c x y 0 = c₁ x y 0) (hc' : ∀ x y, c' x y 0 = c₁' x y 0)
    (hf : ∀ x y, f x y 0 = f₁ x y 0) : IsHatBijective c₁ c₁' f₁ := by
  rwa [IsHatBijective, ← levelMap_hat_congr hc, ← levelMap_hat_congr hc', ← levelMap_hat_congr hf]

/-- The counts of discs only see the multiplicities of the classes at their point. -/
private theorem count_congr_point {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {α β : Fin d → Circle → S} {z z' : S}
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {x y : Gen α β} {n : ℤ}
    (h : ∀ (φ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ β)) x.1 y.1) (k : ℤ),
      IsClassMultiplicity (range ∘ α) (range ∘ β) z φ k ↔
        IsClassMultiplicity (range ∘ α) (range ∘ β) z' φ k) :
    DiscLevels.count α β z J x y n = DiscLevels.count α β z' J x y n :=
  if_congr Iff.rfl rfl (congrArg _ (funext fun φ => propext (and_congr_right fun _ =>
    forall_congr' fun k => iff_congr (h φ k) Iff.rfl)))

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {T : Knot.Tube K} {q : ℕ} {n : ℤ} (G : SurgeryGeometry T q n)

namespace IsTwistedSystem

variable {c : ℝ} {m : ℕ}
  (D : IsTwistedSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q n m 0 G.ε G.b c G.η
    G.φ G.γ (G.δ c m 0))

include D

/-- **One multiplicity** of a class of discs of the cores at the two basepoints. -/
theorem isClassMultiplicity_core_wPoint {x y : SymmetricProductSpace G.S (G.t + 1)}
    (ψ : WhitneyClass (torus (range ∘ G.F.lower)) (torus (range ∘ G.F.core)) x y) (i : ℤ) :
    IsClassMultiplicity (range ∘ G.F.lower) (range ∘ G.F.core) G.F.wPoint ψ i ↔
      IsClassMultiplicity (range ∘ G.F.lower) (range ∘ G.F.core) G.p ψ i := by
  obtain ⟨η₀, hη₀, hquad⟩ := G.exists_quadrant
  have hw := D.wPoint_mem_region G.picture G.gap rfl hη₀ hquad
  have hp := connectedComponentIn_nonempty_iff.1 ⟨_, hw⟩
  refine isClassMultiplicity_iff_of_isPreconnected G.F.isCurveFamily_lower G.F.isCurveFamily_core
    isPreconnected_connectedComponentIn (fun u hu hm => ?_) hw (mem_connectedComponentIn hp) ψ i
  have hu' := connectedComponentIn_subset _ _ hu
  exact hm.elim (fun h => hu'.1.2 (Or.inl h)) hu'.2

/-- **The middle counts without left turns** are those of the discs at the basepoint below the
meridian. -/
theorem coefficientsAt_middle_wPoint {N : ℕ}
    {J : ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
      TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x}
    (hd : DiscEnds (baseValue N) G.F.lower (fractionalFamily G.F (G.δ c m 0))
      (twistedPoints G.F G.p) J)
    (x y : Gen G.F.lower (fractionalFamily G.F (G.δ c m 0))) {j : ℤ} (hj : j < N) :
    coefficientsAt (middleDifferential N m G.F.lower (fractionalFamily G.F (G.δ c m 0))
        (twistedPoints G.F G.p) J) x y j =
      DiscLevels.count G.F.lower (fractionalFamily G.F (G.δ c m 0)) G.F.wPoint J x y j := by
  obtain ⟨η₀, hη₀, hquad⟩ := G.exists_quadrant
  have hfam : IsCurveFamily (fractionalFamily G.F (G.δ c m 0)) := D.isCurveFamily 2
  have hcross : Crosses G.F.lower (fractionalFamily G.F (G.δ c m 0)) := D.crosses 0 2 (by decide)
  refine (TwistedInputs.twistedCoeff_discSum G.F.isCurveFamily_lower hfam
    hcross hd.off (hd.finite x y) (hd.nonneg x y) (fun t => ?_) hj).trans ?_
  · -- the segment between the two points misses both families
    set S₀ := (fun u => G.F.band G.F.μ (G.F.s₀, u)) '' Icc (-(1 / 4)) (1 / 4)
    have hS : IsPreconnected S₀ := isPreconnected_Icc.image _
      (((G.F.isBand G.F.μ).contMDiff.continuous.comp (by fun_prop)).continuousOn)
    have hS₂ : S₀ ⊆ (circleSet G.F.lower ∪ circleSet (fractionalFamily G.F (G.δ c m 0)))ᶜ := by
      rintro _ ⟨u, hu, rfl⟩ h
      exact D.segment_notMem (abs_le.2 hu) (h.elim (fun h => Or.inl (Or.inl h)) Or.inr)
    obtain ⟨r, hr, -⟩ := existsUnique_mult t.1.1 (hd.off 1)
    have hr' : IsClassMultiplicity (range ∘ G.F.lower)
        (range ∘ fractionalFamily G.F (G.δ c m 0)) (twistedPoints G.F G.p 2) t.1.1 r :=
      (isClassMultiplicity_iff_of_isPreconnected G.F.isCurveFamily_lower hfam hS
        hS₂ ⟨-(1 / 4), ⟨le_rfl, by norm_num⟩, rfl⟩ ⟨1 / 4, ⟨by norm_num, le_rfl⟩, rfl⟩ t.1.1
        r).1 hr
    rw [Degeneration.exponent_apply hd.off hr, Degeneration.exponent_apply hd.off hr', sub_self]
  · exact count_congr_point fun φ k =>
      (D.isClassMultiplicity_wPoint G.picture G.gap rfl hη₀ hquad φ k).symm

end IsTwistedSystem

variable {G}

/-- The entries between the copies of the labelled complex are those of the cores at the
basepoint below the meridian, on the copies of one name. -/
private theorem coefficientsBetween_labelled {m a : ℕ} {c₀ : ℝ} {Hb H : Fin (G.t + 1) → ℝ → ℝ}
    (D₀ : IsTwistedSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q n m 0 G.ε G.b c₀ G.η
      G.φ G.γ (G.δ c₀ m 0))
    (hW : IsWindingData (G.F.band G.F.μ) G.F.lower G.F.core G.F.longFamily (G.F.level G.F.μ) G.F.μ
      G.F.s₀ (fun _ => id) G.F.map Hb H)
    {N : ℕ} {J : ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
      TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x}
    (hd : DiscEnds (baseValue N) G.F.lower G.F.core (twistedPoints G.F G.p) J)
    {wt : Gen G.F.lower G.F.core × Fin q → ZMod m}
    (hwt : ∀ v i, wt (v, i) = ((a + G.F.coreGrading Hb v.1 : ℤ) : ZMod m))
    (u u' : (Gen G.F.lower G.F.core × Fin q) × ZMod m) {j : ℤ} (hj : j < N) :
    coefficientsBetween (labelledDifferential N m G.F.lower G.F.core (twistedPoints G.F G.p) J
        (ι := Fin q)) wt wt u u' j =
      if (u.1.2, u.2) = (u'.1.2, u'.2) then
        DiscLevels.count G.F.lower G.F.core G.F.wPoint J u.1.1 u'.1.1 j else 0 := by
  classical
  obtain ⟨⟨v, k⟩, l⟩ := u
  obtain ⟨⟨v', k'⟩, l'⟩ := u'
  simp only [coefficientsBetween, labelledDifferential, Matrix.blockDiagonal_apply,
    Matrix.of_apply]
  by_cases hk : k = k'
  swap
  · rw [if_neg hk, map_zero, if_neg fun e => hk (Prod.mk.inj e).1]
  subst hk
  rw [if_pos rfl, hwt, hwt]
  have hdiff : ∀ t : Degeneration.Disc G.F.lower G.F.core J v v',
      (Degeneration.exponent G.F.lower G.F.core (twistedPoints G.F G.p) t.1.1 2 : ZMod m) -
          Degeneration.exponent G.F.lower G.F.core (twistedPoints G.F G.p) t.1.1 1 =
        ((G.F.coreGrading Hb v.1 - G.F.coreGrading Hb v'.1 : ℤ) : ZMod m) := fun t => by
    obtain ⟨i, hi, -⟩ := existsUnique_mult t.1.1 (hd.off 1)
    obtain ⟨i', hi', -⟩ := existsUnique_mult t.1.1 (hd.off 2)
    rw [Degeneration.exponent_apply hd.off hi, Degeneration.exponent_apply hd.off hi',
      ← WindingFrame.level_coreGrading (a := 0) (b := 0) hW v v' t.1.1 i i' hi hi']
    have h1 := hd.nonneg v v' t 1 i hi
    have h2 := hd.nonneg v v' t 2 i' hi'
    rw [Int.cast_sub, ← Int.cast_natCast (R := ZMod m) i.toNat,
      ← Int.cast_natCast (R := ZMod m) i'.toNat, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2]
  by_cases hl : l = l'
  · subst hl
    rw [if_pos rfl, show l - ((a + G.F.coreGrading Hb v'.1 : ℤ) : ZMod m) -
        (l - ((a + G.F.coreGrading Hb v.1 : ℤ) : ZMod m)) =
          ((G.F.coreGrading Hb v.1 - G.F.coreGrading Hb v'.1 : ℤ) : ZMod m) by push_cast; ring]
    refine (TwistedInputs.twistedCoeff_discSum G.F.isCurveFamily_lower G.F.isCurveFamily_core
      (D₀.crosses 0 3 (by decide)) hd.off (hd.finite v v') (hd.nonneg v v') hdiff hj).trans ?_
    exact count_congr_point fun φ i => (D₀.isClassMultiplicity_core_wPoint G φ i).symm
  · rw [if_neg fun e => hl (Prod.mk.inj e).2]
    have he := twistedCoeff_finsum_exponentOf (N := N) (m := m)
      (T := Degeneration.Disc G.F.lower G.F.core J v v')
      (P := fun t i => IsClassMultiplicity (range ∘ G.F.lower) (range ∘ G.F.core)
        (twistedPoints G.F G.p i) t.1.1)
      (fun t i => existsUnique_mult t.1.1 (hd.off i)) (fun t i k => hd.nonneg v v' t i k)
      (finite_support_of_values (fun _ => weight_labelledValue_eq_zero _ (labelStep m))
        (hd.finite v v')) hj
      (l' - ((a + G.F.coreGrading Hb v'.1 : ℤ) : ZMod m) -
        (l - ((a + G.F.coreGrading Hb v.1 : ℤ) : ZMod m)))
    refine he.trans ((congrArg Nat.cast (Nat.card_eq_zero.2 (.inl ⟨?_⟩))).trans Nat.cast_zero)
    rintro ⟨t, -, i, i', hi, hi', h⟩
    apply hl
    rw [← Int.cast_sub, WindingFrame.level_coreGrading (a := 0) (b := 0) hW v v' t.1.1 i i' hi
      hi'] at h
    push_cast at h
    linear_combination h

variable (G)

/-- **The square of a level in the names of the labels.**  A square of the bridge, keeping the
labels and the copies, gives a square from the second map of the level to the class counts from
`|n| lo` on and the entries at the label moved by `n` below `|n| hi`, for bounds wide at the
level. -/
theorem SurgeryGeometry.exists_levelSquare {m a k : ℕ} [NeZero m] {c c₀ : ℝ}
    (D : IsTwistedSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q n m a G.ε G.b c G.η
      G.φ G.γ (G.δ c m a))
    (D₀ : IsTwistedSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q n m 0 G.ε G.b c₀ G.η
      G.φ G.γ (G.δ c₀ m 0))
    {Hb H : Fin (G.t + 1) → ℝ → ℝ}
    (hW : IsWindingData (G.F.band G.F.μ) G.F.lower G.F.core G.F.longFamily (G.F.level G.F.μ) G.F.μ
      G.F.s₀ (fun _ => id) G.F.map Hb H)
    {M : Fin (G.t + 1) → ℝ × ℝ → ℝ} (hM : G.F.IsBandLifts Hb M) {R : ℝ × ℝ → ℝ}
    {Hw Hδ H₀ : ℝ → ℝ}
    (hHw : IsFractionalLift G.F G.a₀ G.δ₀ q n G.ε G.b (fun j θ => G.b + turnLevel q n G.ε j θ) G.γ
      (M G.F.μ) R Hw)
    (hHδ : IsFractionalLift G.F G.a₀ G.δ₀ q (n + q * m) G.ε (G.b + c)
      (twistLevel q n m a G.ε (G.b + c)) (G.δ c m a) (M G.F.μ) R Hδ)
    (hH₀ : IsFractionalLift G.F G.a₀ G.δ₀ q (n + q * m) G.ε (G.b + c₀)
      (twistLevel q n m 0 G.ε (G.b + c₀)) (G.δ c₀ m 0) (M G.F.μ) R H₀)
    {N : ℕ} {Δ : MultiAnalyticData (D.quadruple G.p (D.base_notMem G.picture G.gap))}
    {Δ₀ : MultiAnalyticData (D₀.quadruple G.p (D₀.base_notMem G.picture G.gap))}
    {J₀₁ J₀₂ J₀₃ J₁₂ J₂₃ Jab Jbc Jac J₀₂' J₂₃' Jab' Jbc' Jac' :
      ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
        TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x}
    {L₁ L₂ L₃ L₄ L₂' : ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
      TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x}
    {Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
      TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x}
    (h : TwistedInputs N m G.F.lower (shiftedFamily G.F G.φ G.γ)
      (fractionalFamily G.F (G.δ c m a)) G.F.core (twistedPoints G.F G.p) J₀₁ J₀₂ J₀₃ J₁₂ J₂₃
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
    (hd₀ : DiscEnds (baseValue N) G.F.lower (fractionalFamily G.F (G.δ c₀ m 0))
      (twistedPoints G.F G.p) J₀₂')
    (ht₀ : TriangleEnds (baseValue N) G.F.lower (fractionalFamily G.F (G.δ c₀ m 0)) G.F.core
      (twistedPoints G.F G.p) J₀₂' J₂₃' J₀₃ L₂')
    {wt wt₀ : Gen G.F.lower G.F.core × Fin q → ZMod m}
    (hwt : ∀ v i, wt (v, i) = ((a + G.F.coreGrading Hb v.1 : ℤ) : ZMod m))
    (hwt₀ : ∀ v i, wt₀ (v, i) = ((G.F.coreGrading Hb v.1 : ℤ) : ZMod m))
    -- the bounds
    (hN : 0 < N) {B B₀ Cb κ aw lo hi K₀ : ℤ} [NeZero q] (hn : n ≠ 0) (hqm : q * m = n.natAbs * k)
    (hB : HasRadiusBound G.F (G.δ c m a) G.p N B) (hB₀ : HasRadiusBound G.F (G.δ c₀ m 0) G.p N B₀)
    (hright : B + 2 * |n| < m - a - 1) (hright₀ : B₀ + 2 * |n| < m - 1) (hleft : B < a + 1)
    (hCb : ∀ v : Gen G.F.lower G.F.core, |G.F.coreGrading Hb v.1| ≤ Cb)
    (hA : (n.natAbs : ℤ) * aw - q * κ ≤ -(q * (1 + B + Cb)))
    (hA₂ : q * (m + B + 2 * |n| + Cb) ≤ (n.natAbs : ℤ) * aw - q * κ + 2 * (n + q * m))
    (hlo : (n.natAbs : ℤ) * lo - q * κ ≤ -(q * (1 + B + Cb)))
    (hhi : q * (B + 3 * |n| + Cb + 1) ≤ (n.natAbs : ℤ) * hi - q * κ)
    (hK₁ : (n.natAbs : ℤ) * aw - q * κ - K₀ * (n + q * m) ≤ -(q * (B₀ + 1 + Cb)))
    (hK₂ : q * (B₀ + |n| * (B₀ + 2) + (m - 1) * (B₀ + 1) + Cb + 1) ≤
      (n.natAbs : ℤ) * aw - q * κ + K₀ * (n + q * m))
    (hK₃ : |n| * (K₀ + 1) < q * m) (hm2 : n.natAbs < q * m)
    {lab₀ : Gen G.F.lower (fractionalFamily G.F (G.δ c₀ m 0)) → ℤ}
    (hlab₀ : ∀ x, lab₀ x = levelLabel q (n + q * m) ((n.natAbs : ℤ) * aw - q * κ)
      (fractionalFamily G.F (G.δ c₀ m 0)) (familyLifts G.F M H₀) x.1 + q * κ)
    {lab₂ : Gen G.F.lower (fractionalFamily G.F (G.δ c m a)) → ℤ}
    (hlab₂ : ∀ x, lab₂ x = levelLabel q (n + q * m) ((n.natAbs : ℤ) * aw - q * κ)
      (fractionalFamily G.F (G.δ c m a)) (familyLifts G.F M Hδ) x.1 + q * κ)
    -- the square of the bridge
    {gm : Gen G.F.lower (fractionalFamily G.F (G.δ c m a)) →
      Gen G.F.lower (fractionalFamily G.F (G.δ c₀ m 0)) → ℤ → ZMod 2}
    {km : (Gen G.F.lower G.F.core × Fin q) × ZMod m →
      (Gen G.F.lower G.F.core × Fin q) × ZMod m → ℤ → ZMod 2}
    {Hs : Gen G.F.lower (fractionalFamily G.F (G.δ c m a)) →
      (Gen G.F.lower G.F.core × Fin q) × ZMod m → ℤ → ZMod 2}
    (S : IsNaturalitySquare {j : ℤ | j < (N : ℤ)}
      (coefficientsAt (middleDifferential N m G.F.lower (fractionalFamily G.F (G.δ c m a))
        (twistedPoints G.F G.p) J₀₂))
      (coefficientsBetween (labelledDifferential N m G.F.lower G.F.core (twistedPoints G.F G.p)
        J₀₃ (ι := Fin q)) wt wt)
      (coefficientsInto (secondMap N m G.F.lower (fractionalFamily G.F (G.δ c m a)) G.F.core
        (twistedPoints G.F G.p) L₂ D.secondCorner) wt)
      (coefficientsAt (middleDifferential N m G.F.lower (fractionalFamily G.F (G.δ c₀ m 0))
        (twistedPoints G.F G.p) J₀₂'))
      (coefficientsBetween (labelledDifferential N m G.F.lower G.F.core (twistedPoints G.F G.p)
        J₀₃ (ι := Fin q)) wt wt)
      (coefficientsInto (secondMap N m G.F.lower (fractionalFamily G.F (G.δ c₀ m 0)) G.F.core
        (twistedPoints G.F G.p) L₂' D₀.secondCorner) wt₀) gm km Hs)
    (hgm : IsHatBijective
      (coefficientsAt (middleDifferential N m G.F.lower (fractionalFamily G.F (G.δ c m a))
        (twistedPoints G.F G.p) J₀₂))
      (coefficientsAt (middleDifferential N m G.F.lower (fractionalFamily G.F (G.δ c₀ m 0))
        (twistedPoints G.F G.p) J₀₂')) gm)
    (hkm : IsHatBijective
      (coefficientsBetween (labelledDifferential N m G.F.lower G.F.core (twistedPoints G.F G.p)
        J₀₃ (ι := Fin q)) wt wt)
      (coefficientsBetween (labelledDifferential N m G.F.lower G.F.core (twistedPoints G.F G.p)
        J₀₃ (ι := Fin q)) wt wt) km)
    (hgl : ∀ x y j, gm x y j ≠ 0 → lab₀ y = lab₂ x)
    (hkl : ∀ u u' j, km u u' j ≠ 0 → u' = u)
    (hkeep₀ : ∀ x y j,
      DiscLevels.count G.F.lower (fractionalFamily G.F (G.δ c₀ m 0)) G.F.wPoint J₀₂' x y j ≠ 0 →
        lab₀ y = lab₀ x)
    -- the class maps
    {Ψ : ∀ t, ({x // lab₀ x = t} →₀ FU) →ₗ[FU] (Gen G.F.lower G.F.core →₀ FU)}
    (hΨ : ∀ (x : Gen G.F.lower (fractionalFamily G.F (G.δ c₀ m 0))) v (j : ℕ) (r : Fin q),
      lab₀ x % (q : ℤ) = (r : ℕ) →
      (Ψ (lab₀ x) (Finsupp.single ⟨x, rfl⟩ 1) v).coeff (Finsupp.single 0 j) =
        (Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ G.F.lower)
            (range ∘ fractionalFamily G.F (G.δ c₀ m 0)) (range ∘ G.F.core) L₂'
            (LevelTriangles.selection (range ∘ G.F.lower)
              (range ∘ fractionalFamily G.F (G.δ c₀ m 0)) (range ∘ G.F.core) G.F.wPoint G.F.zPoint
              (G.F.coreGrading Hb) (lab₀ x / q - κ)) x.1 (D₀.secondCorner r).1 v.1 //
          IsTriangleMultiplicity G.F.wPoint u.1.1.1 (j : ℤ)} : ZMod 2)) :
    ∃ (km' : (Gen G.F.lower G.F.core × Fin q) × ZMod m →
        Gen G.F.lower G.F.core × ZMod (n.natAbs * k) → ℤ → ZMod 2)
      (Hs' : Gen G.F.lower (fractionalFamily G.F (G.δ c m a)) →
        Gen G.F.lower G.F.core × ZMod (n.natAbs * k) → ℤ → ZMod 2),
      IsNaturalitySquare {j : ℤ | j < (N : ℤ)}
        (coefficientsAt (middleDifferential N m G.F.lower (fractionalFamily G.F (G.δ c m a))
          (twistedPoints G.F G.p) J₀₂))
        (coefficientsBetween (labelledDifferential N m G.F.lower G.F.core (twistedPoints G.F G.p)
          J₀₃ (ι := Fin q)) wt wt)
        (coefficientsInto (secondMap N m G.F.lower (fractionalFamily G.F (G.δ c m a)) G.F.core
          (twistedPoints G.F G.p) L₂ D.secondCorner) wt)
        (DiscLevels.count G.F.lower (fractionalFamily G.F (G.δ c₀ m 0)) G.F.wPoint J₀₂')
        (copiesCoeff (DiscLevels.count G.F.lower G.F.core G.F.wPoint J₀₃) (n.natAbs * k))
        (splitCoeff lab₀
          (fun x v j => if (n.natAbs : ℤ) * lo ≤ lab₀ x then
            classCounts Ψ (Equiv.refl _) (fun _ _ => 0) x v j else 0)
          (fun x v j => if lab₀ x < (n.natAbs : ℤ) * hi then
            coefficientsInto (secondMap N m G.F.lower (fractionalFamily G.F (G.δ c₀ m 0)) G.F.core
              (twistedPoints G.F G.p) L₂' D₀.secondCorner) wt₀ x
              ((residueCopyEquiv (Gen G.F.lower G.F.core) q m).symm
                (v, ((lab₀ x - q * κ + n : ℤ) : ZMod (q * m)))) j else 0)
          (n.natAbs * k) (n.natAbs * n.sign)) gm km' Hs' ∧
      IsHatBijective
        (coefficientsAt (middleDifferential N m G.F.lower (fractionalFamily G.F (G.δ c m a))
          (twistedPoints G.F G.p) J₀₂))
        (DiscLevels.count G.F.lower (fractionalFamily G.F (G.δ c₀ m 0)) G.F.wPoint J₀₂') gm ∧
      IsHatBijective
        (coefficientsBetween (labelledDifferential N m G.F.lower G.F.core (twistedPoints G.F G.p)
          J₀₃ (ι := Fin q)) wt wt)
        (copiesCoeff (DiscLevels.count G.F.lower G.F.core G.F.wPoint J₀₃) (n.natAbs * k)) km' ∧
      ∀ u v j, km' u v j ≠ 0 → v.2 = shiftedCopy hqm (q * κ) u ∧
        ∃ u', km u u' j ≠ 0 ∧ v.1 = u'.1.1 := by
  classical
  have : NeZero n.natAbs := ⟨Int.natAbs_ne_zero.2 hn⟩
  have hqm0 : q * m ≠ 0 := mul_ne_zero (NeZero.ne q) (NeZero.ne m)
  have : NeZero (n.natAbs * k) := ⟨hqm ▸ hqm0⟩
  have hns : (n.natAbs : ℤ) * n.sign = n := by rw [mul_comm, Int.sign_mul_natAbs]
  have hq : (0 : ℤ) < q := by exact_mod_cast G.q_pos
  obtain ⟨η₀, hη₀, hquad⟩ := G.exists_quadrant
  have hfin : ∀ i l : Fin 4, i ≠ l → Finite (Gen
      (IsTwistedSystem.families G.F G.φ G.γ (G.δ c₀ m 0) i)
      (IsTwistedSystem.families G.F G.φ G.γ (G.δ c₀ m 0) l)) := fun i l hil =>
    (finite_generators (D₀.isCurveFamily i) (D₀.isCurveFamily l) (D₀.crosses i l hil)).to_subtype
  have : Finite (Gen G.F.lower G.F.core) := hfin 0 3 (by decide)
  have hmid := D₀.coefficientsAt_middle_wPoint G hd₀
  set name : Gen G.F.lower G.F.core × ZMod (q * m) ≃ Gen G.F.lower G.F.core × ZMod (n.natAbs * k) :=
    (Equiv.refl _).prodCongr
      ((ZMod.ringEquivCongr hqm).toEquiv.trans (Equiv.addRight ((q * κ : ℤ) : ZMod (n.natAbs * k))))
  set e : (Gen G.F.lower G.F.core × Fin q) × ZMod m ≃
      Gen G.F.lower G.F.core × ZMod (n.natAbs * k) :=
    (residueCopyEquiv (Gen G.F.lower G.F.core) q m).trans name
  have he : ∀ u, e u = (u.1.1, shiftedCopy hqm (q * κ) u) := fun _ => rfl
  have hesymm : ∀ (v : Gen G.F.lower G.F.core) (t : ℤ),
      e.symm (v, ((t : ℤ) : ZMod (n.natAbs * k))) =
        (residueCopyEquiv (Gen G.F.lower G.F.core) q m).symm
          (v, ((t - q * κ : ℤ) : ZMod (q * m))) := fun v t => by
    rw [Equiv.symm_apply_eq, Equiv.trans_apply, Equiv.apply_symm_apply]
    simp only [name, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, Equiv.trans_apply,
      Equiv.coe_addRight, RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, map_intCast]
    rw [← Int.cast_add, sub_add_cancel]
  -- the labelled entries in the names
  set d' := coefficientsBetween (labelledDifferential N m G.F.lower G.F.core
    (twistedPoints G.F G.p) J₀₃ (ι := Fin q)) wt wt with hd'
  set c₁ : Gen G.F.lower G.F.core → Gen G.F.lower G.F.core → ℤ → ZMod 2 := fun v v' j =>
    if j < (N : ℤ) then DiscLevels.count G.F.lower G.F.core G.F.wPoint J₀₃ v v' j else 0
  have hcopies : ∀ u u' j, d' u u' j = copiesCoeff c₁ (n.natAbs * k) (e u) (e u') j := by
    intro u u' j
    have hiff : shiftedCopy hqm (q * κ) u = shiftedCopy hqm (q * κ) u' ↔
        (u.1.2, u.2) = (u'.1.2, u'.2) := by
      simp only [shiftedCopy, add_left_inj, EquivLike.apply_eq_iff_eq]
      exact residueCopy_bijective.1.eq_iff (a := (u.1.2, u.2)) (b := (u'.1.2, u'.2))
    by_cases hj : j < (N : ℤ)
    · rw [hd', coefficientsBetween_labelled D₀ hW h.discsQ hwt u u' hj, copiesCoeff]
      simp only [he, hiff, c₁, if_pos hj]
    · rw [copiesCoeff]
      simp only [c₁, if_neg hj, ite_self]
      exact by_contra fun hne => hj (lt_of_twistedCoeff_ne_zero hne)
  -- the source goes into the two copies of the label
  have hf : ∀ x u, ∀ j < (N : ℤ),
      coefficientsInto (secondMap N m G.F.lower (fractionalFamily G.F (G.δ c m a)) G.F.core
        (twistedPoints G.F G.p) L₂ D.secondCorner) wt x u j ≠ 0 →
      shiftedCopy hqm (q * κ) u = (lab₂ x : ZMod (n.natAbs * k)) ∧
          (n.natAbs : ℤ) * lo ≤ lab₂ x ∨
        shiftedCopy hqm (q * κ) u =
            (lab₂ x : ZMod (n.natAbs * k)) + ((n.natAbs * n.sign : ℤ) : ZMod (n.natAbs * k)) ∧
          lab₂ x < (n.natAbs : ℤ) * hi := by
    intro x u j hj hne
    rw [hlab₂, hns]
    rcases D.shiftedCopy_of_secondMap hM hHδ h hqm (q * κ) (D.base_notMem G.picture G.gap) Δ hL
        (fun _ => rfl) le_rfl hB hright hleft hwt hCb hA hA₂
        (M₀ := (n.natAbs : ℤ) * lo - q * κ) (N₀ := (n.natAbs : ℤ) * hi - q * κ) hlo hhi hj hne
      with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · exact Or.inl ⟨e₁, by linarith⟩
    · refine Or.inr ⟨e₁.trans ?_, by linarith⟩
      push_cast
      ring
  have hstep : ((n.natAbs * n.sign : ℤ) : ZMod (n.natAbs * k)) ≠ 0 := by
    rw [hns, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd, ← hqm, Int.natCast_dvd]
    intro hdvd
    exact absurd (Nat.le_of_dvd (Int.natAbs_pos.2 hn) hdvd) (not_le.2 hm2)
  -- the class counts are the entries into the copy of the label
  have hev : ∀ x v, ∀ j < (N : ℤ),
      classCounts Ψ (Equiv.refl _) (fun _ _ => 0) x v j =
        coefficientsInto (secondMap N m G.F.lower (fractionalFamily G.F (G.δ c₀ m 0)) G.F.core
          (twistedPoints G.F G.p) L₂' D₀.secondCorner) wt₀ x
          (e.symm (v, (lab₀ x : ZMod (n.natAbs * k)))) j := by
    intro x v j hj
    obtain ⟨hr0, hr1⟩ : 0 ≤ lab₀ x % (q : ℤ) ∧ lab₀ x % (q : ℤ) < q :=
      ⟨Int.emod_nonneg _ hq.ne', Int.emod_lt_of_pos _ hq⟩
    set r : Fin q := ⟨(lab₀ x % (q : ℤ)).toNat, by omega⟩
    have hr : lab₀ x % (q : ℤ) = (r : ℕ) := (Int.toNat_of_nonneg hr0).symm
    have hl : levelLabel q (n + q * m) ((n.natAbs : ℤ) * aw - q * κ)
        (fractionalFamily G.F (G.δ c₀ m 0)) (familyLifts G.F M H₀) x.1 = lab₀ x - q * κ := by
      rw [hlab₀, add_sub_cancel_right]
    have hsel := D₀.coefficientsInto_secondMap_selected hM hH₀ (D₀.base_notMem G.picture G.gap) Δ₀
      (θ' := D₀.secondCorner) hL' (fun _ => rfl) hB₀ (by push_cast; linarith) G.picture G.gap rfl
      hη₀ hquad ht₀
      (wt := wt₀) (fun v i => by rw [hwt₀, Nat.cast_zero, zero_add])
      (levelLabel_mem D₀.middleSlope_pos) (levelLabel_cast D₀.middleSlope_pos) (hCb v) hj hn
      (Or.inl rfl) hK₁ (by simp only [Nat.cast_zero, sub_zero, add_zero]; linarith) hK₃ (r := r)
      (by rw [add_zero, hl, Int.sub_mul_emod_self_left, hr])
    rw [hl, add_zero, show (lab₀ x - q * κ) / (q : ℤ) = lab₀ x / q - κ from
      Int.sub_mul_ediv_left _ _ hq.ne'] at hsel
    rw [hesymm, hsel]
    simp only [classCounts, coeffCounts, add_zero, Equiv.refl_apply]
    by_cases hj0 : 0 ≤ j
    · obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = i := ⟨_, (Int.toNat_of_nonneg hj0).symm⟩
      rw [if_pos hj0, Int.toNat_natCast, hΨ x v i r hr]
    · rw [if_neg hj0, Nat.card_eq_zero.2 (.inl ⟨fun u => ?_⟩), Nat.cast_zero]
      exact hj0 (ht₀.nonneg x _ v u.1.1 0 j
        ((D₀.isTriangleMultiplicity_wPoint G.picture G.gap rfl hη₀ hquad _ j).1 u.2))
  obtain ⟨Hs', S', hk'⟩ := IsNaturalitySquare.exists_seamSquare S e hcopies hkm
    (copy := shiftedCopy hqm (q * κ))
    (fun u u' j hne => by rw [hkl u u' j hne, he]) (lab := lab₂) (lab' := lab₀) hstep
    (M := (n.natAbs : ℤ) * lo) (N := (n.natAbs : ℤ) * hi)
    (fun x y j _ hne => by
      rw [hlab₂, hlab₂, D.levelLabel_of_middleDifferential hM hHw hHδ h hne])
    (fun x y j hj hne => hkeep₀ x y j (hmid x y hj ▸ hne))
    (fun x y j _ hne => hgl x y j hne) hf
    (ev := fun x v j => if (n.natAbs : ℤ) * lo ≤ lab₀ x then
      classCounts Ψ (Equiv.refl _) (fun _ _ => 0) x v j else 0)
    (eh := fun x v j => if lab₀ x < (n.natAbs : ℤ) * hi then
      coefficientsInto (secondMap N m G.F.lower (fractionalFamily G.F (G.δ c₀ m 0)) G.F.core
        (twistedPoints G.F G.p) L₂' D₀.secondCorner) wt₀ x
        ((residueCopyEquiv (Gen G.F.lower G.F.core) q m).symm
          (v, ((lab₀ x - q * κ + n : ℤ) : ZMod (q * m)))) j else 0)
    (fun x v j hj => ite_congr rfl (fun _ => hev x v j hj) fun _ => rfl)
    (fun x v j _ => ite_congr rfl (fun _ => by
      rw [hesymm, hns, show lab₀ x + n - q * κ = lab₀ x - q * κ + n by ring]) fun _ => rfl)
  have hc₁ : ∀ p p', ∀ j < (N : ℤ), copiesCoeff c₁ (n.natAbs * k) p p' j =
      copiesCoeff (DiscLevels.count G.F.lower G.F.core G.F.wPoint J₀₃) (n.natAbs * k) p p' j :=
    fun p p' j hj => by simp only [copiesCoeff, c₁, if_pos hj]
  refine ⟨comapCoeff id e.symm km, Hs', S'.congr (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun x y j hj => hmid x y hj) hc₁ (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl), ?_, ?_, ?_⟩
  · exact isHatBijective_of_eq_zero hgm (fun _ _ => rfl)
      (fun x y => hmid x y (by exact_mod_cast hN)) fun _ _ => rfl
  · exact isHatBijective_of_eq_zero hk' (fun _ _ => rfl)
      (fun p p' => hc₁ p p' 0 (by exact_mod_cast hN)) fun _ _ => rfl
  · intro u v j hne
    simp only [comapCoeff, id_eq] at hne
    have hu := hkl u _ j hne
    have hv : v = e (e.symm v) := (e.apply_symm_apply v).symm
    refine ⟨?_, e.symm v, hne, ?_⟩
    · rw [hv, hu, he]
    · exact (congrArg Prod.fst hv).trans (show (e (e.symm v)).1 = _ by rw [he])

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
