/-
The comparisons of one level from its twisted triangle and a target.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.LevelTarget
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.Comparisons
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.LevelLead

/-!
# The comparisons of one level

On the geometry of a surgery the twisted triangle of a level, its labels moved by `q κ` with `κ`
the shift of the Alexander grading over the level of the generators, and a target of its second map
give the data of every residue: the entries below the smaller level go into the two copies seen
within the window, and the parts and the leading entries have one degree.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.isGradedBy_middle`, `isGradedBy_labelled`: the
  gradings of the two differentials.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.hasLevelComparisons_of_target`: the data.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted FloerAnalysis.Diag
  HeegaardFloer HeegaardFloer.CurveFamily FurtherProofs.RationalSurgery.FloerAnalysis.GradedTower
open FloerAnalysis.Degeneration (Gen Disc existsUnique_mult)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

section Gradings

variable {N m : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [Nonempty S] {d : ℕ} {α γ δ β : Fin d → Circle → S} {w : Fin 3 → S}
  {Jαγ Jαδ Jαβ Jγδ Jδβ : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K₁ K₂ K₃ K₄ : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι] [Fintype (Gen α γ)] [Fintype (Gen α δ)]
  [Fintype (Gen α β)] [Fintype (Gen γ δ)] [Fintype (Gen γ β)] [Fintype (Gen δ β)]
  [NeZero m] {θ : κ → Gen γ δ} {θ' : ι → Gen δ β}
  (h : TwistedInputs N m α γ δ β w Jαγ Jαδ Jαβ Jγδ Jδβ K₁ K₂ K₃ K₄ Jr θ θ')

include h

omit [Fintype ι] [DecidableEq ι] [Fintype (Gen α γ)] [Fintype (Gen α δ)] [Fintype (Gen α β)]
  [Fintype (Gen γ δ)] [Fintype (Gen γ β)] [Fintype (Gen δ β)] in
/-- **The grading of the middle differential**: any relative grading at the basepoint. -/
theorem TwistedInputs.isGradedBy_middle {M₂ : Gen α δ → ℤ}
    (g₂ : ∀ x x' (φ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ δ)) x.1 x'.1) (μ k : ℤ),
      IsMaslovIndex (range ∘ α) (range ∘ δ) φ μ →
        IsClassMultiplicity (range ∘ α) (range ∘ δ) (w 0) φ k → M₂ x - M₂ x' = μ - 2 * k) :
    IsGradedBy (coefficientsAt (middleDifferential N m α δ w Jαδ)) M₂ := by
  refine ⟨fun x y j hj => ?_, fun x y j hne => ?_⟩
  · rw [coefficientsAt, twistedCoeff_apply, truncCoeff_of_neg hj]
  · obtain ⟨t, ht⟩ := h.exists_of_middleDifferential (lt_of_twistedCoeff_ne_zero hne) hne
    have := g₂ x y t.1.1 1 j t.1.2 ht
    omega

omit [Fintype (Gen α γ)] [Fintype (Gen α δ)] [Fintype (Gen α β)] [Fintype (Gen γ δ)]
  [Fintype (Gen γ β)] [Fintype (Gen δ β)] [Fintype ι] in
/-- **The grading of the labelled differential**: any relative grading at the basepoint, on every
copy. -/
theorem TwistedInputs.isGradedBy_labelled {Me : Gen α β → ℤ}
    (g₃ : ∀ x x' (φ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ β)) x.1 x'.1) (μ k : ℤ),
      IsMaslovIndex (range ∘ α) (range ∘ β) φ μ →
        IsClassMultiplicity (range ∘ α) (range ∘ β) (w 0) φ k → Me x - Me x' = μ - 2 * k)
    (wt : Gen α β × ι → ZMod m) :
    IsGradedBy (coefficientsBetween (labelledDifferential N m α β w Jαβ (ι := ι)) wt wt)
      fun u => Me u.1.1 := by
  refine ⟨fun u u' j hj => ?_, fun u u' j hne => ?_⟩
  · rw [coefficientsBetween, twistedCoeff_apply, truncCoeff_of_neg hj]
  obtain ⟨⟨v, k⟩, l⟩ := u
  obtain ⟨⟨v', k'⟩, l'⟩ := u'
  have hj := lt_of_twistedCoeff_ne_zero hne
  simp only [coefficientsBetween, labelledDifferential, Matrix.blockDiagonal_apply,
    Matrix.of_apply] at hne
  obtain rfl : k = k' := by
    by_contra hk
    rw [if_neg hk, map_zero] at hne
    exact hne rfl
  rw [if_pos rfl] at hne
  have he := twistedCoeff_finsum_exponentOf (N := N) (m := m) (T := Disc α β Jαβ v v')
    (P := fun t i => IsClassMultiplicity (range ∘ α) (range ∘ β) (w i) t.1.1)
    (fun t i => existsUnique_mult t.1.1 (h.discsQ.off i))
    (fun t i k => h.discsQ.nonneg v v' t i k)
    (finite_support_of_values (fun _ => weight_labelledValue_eq_zero _ (labelStep m))
      (h.discsQ.finite v v')) hj (l' - wt (v', k) - (l - wt (v, k)))
  obtain ⟨t, ht, -⟩ := exists_of_natCard_ne_zero fun e => hne (he.trans e)
  have := g₃ v v' t.1.1 1 j t.1.2 ht
  dsimp only
  omega

end Gradings

section Window

variable {G : Type} {C : KnotComplex G} {q : ℕ} {κ Cb : ℤ} (hq : (0 : ℤ) < q)
  (hκ : ∀ v, |C.alexander v - κ| ≤ Cb)

include hq hκ

/-- From a label on, the levels are less than `N` below the Alexander gradings. -/
private theorem sub_level_lt {N : ℕ} {t t₀ : ℤ} (h₀ : q * (Cb - N + 1) ≤ t₀ - q * κ) (ht : t₀ ≤ t)
    (v : G) : C.alexander v - t / q < N := by
  have h := Int.ediv_le_ediv hq (h₀.trans (sub_le_sub_right ht _))
  rw [Int.mul_ediv_cancel_left _ hq.ne', Int.sub_mul_ediv_left _ _ hq.ne'] at h
  linarith [(abs_le.1 (hκ v)).2]

/-- Below a label, they are less than `N` above them. -/
private theorem level_sub_lt {N : ℕ} {t t₀ : ℤ} (h₀ : t₀ - q * κ ≤ q * (N - Cb)) (ht : t < t₀)
    (v : G) : t / q - C.alexander v < N := by
  have h : (t - q * κ) / (q : ℤ) < N - Cb := Int.ediv_lt_of_lt_mul hq (by linarith)
  rw [Int.sub_mul_ediv_left _ _ hq.ne'] at h
  linarith [(abs_le.1 (hκ v)).1]

/-- The labels of a residue have the window. -/
private theorem isWindow_residue [Nonempty G] {P : ℤ} (hP : 0 ≤ P) {step low high : ℤ}
    (h₁ : low + step ≤ high) (h₂ : low ≤ high)
    (hlow : P * low ≤ q * κ - q * (1 + Cb + |κ|)) (hhigh : q * (Cb + |κ| + 1) + q * κ ≤ P * high)
    {i : ℤ} (hi₀ : 0 ≤ i) (hiP : i < P) : IsWindow C (fun l => (i + P * l) / q) step low high := by
  obtain ⟨v₀⟩ := ‹Nonempty G›
  have hCb : 0 ≤ Cb := (abs_nonneg _).trans (hκ v₀)
  refine ⟨h₁, h₂, fun l hl => ?_, fun l hl => ?_⟩
  · have h := Int.ediv_le_ediv hq ((show q * (Cb + |κ| + 1 + κ) ≤ i + P * l by
      nlinarith [mul_le_mul_of_nonneg_left hl hP]))
    rw [Int.mul_ediv_cancel_left _ hq.ne'] at h
    exact ⟨fun v => by linarith [(abs_le.1 (hκ v)).2, abs_nonneg κ],
      by linarith [neg_abs_le κ]⟩
  · have h : (i + P * l) / (q : ℤ) < κ - (1 + Cb + |κ|) := Int.ediv_lt_of_lt_mul hq (by
      nlinarith [mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt hl) hP])
    exact ⟨fun v => by linarith [(abs_le.1 (hκ v)).1, abs_nonneg κ], by linarith [le_abs_self κ]⟩

end Window

namespace SurgeryGeometry

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {q : ℕ} {n : ℤ} (G : SurgeryGeometry T q n) {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y}

variable {m a k : ℕ} [NeZero m] {c : ℝ}
  (D : IsTwistedSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q n m a G.ε G.b c G.η
    G.φ G.γ (G.δ c m a))
  {Hb H : Fin (G.t + 1) → ℝ → ℝ}
  (hW : IsWindingData (G.F.band G.F.μ) G.F.lower G.F.core G.F.longFamily (G.F.level G.F.μ) G.F.μ
    G.F.s₀ (fun _ => id) G.F.map Hb H)
  {M : Fin (G.t + 1) → ℝ × ℝ → ℝ} (hM : G.F.IsBandLifts Hb M) {R : ℝ × ℝ → ℝ} {Hw Hδ : ℝ → ℝ}
  (hHw : IsFractionalLift G.F G.a₀ G.δ₀ q n G.ε G.b (fun j θ => G.b + turnLevel q n G.ε j θ) G.γ
    (M G.F.μ) R Hw)
  (hHδ : IsFractionalLift G.F G.a₀ G.δ₀ q (n + q * m) G.ε (G.b + c)
    (twistLevel q n m a G.ε (G.b + c)) (G.δ c m a) (M G.F.μ) R Hδ)
  {N : ℕ} {Δ : MultiAnalyticData (D.quadruple G.p (D.base_notMem G.picture G.gap))}
  {J₀₁ J₀₂ J₀₃ J₁₂ J₂₃ Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
    TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x}
  {L₁ L₂ L₃ L₄ : ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
    TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x}
  {Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
    TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x}
  (h : TwistedInputs N m G.F.lower (shiftedFamily G.F G.φ G.γ)
    (fractionalFamily G.F (G.δ c m a)) G.F.core (twistedPoints G.F G.p) J₀₁ J₀₂ J₀₃ J₁₂ J₂₃
    L₁ L₂ L₃ L₄ Jr (fun i : Fin q => D.firstCorner ((i : ℕ) : ℤ)) D.secondCorner)
  {τ₀ : ℝ}
  (hL : IsTriangleFamily
    (range ∘ (D.quadruple G.p (D.base_notMem G.picture G.gap)).curve 0)
    (range ∘ (D.quadruple G.p (D.base_notMem G.picture G.gap)).curve 2)
    (range ∘ (D.quadruple G.p (D.base_notMem G.picture G.gap)).curve 3) Δ.marked Δ.nearDiagonal
    Δ.metric Jab Jbc Jac τ₀ L₂)
  {wt : Gen G.F.lower G.F.core × Fin q → ZMod m}
  (hwt : ∀ v i, wt (v, i) = ((a + G.F.coreGrading Hb v.1 : ℤ) : ZMod m))
  {Ω : Type} [LinearOrder Ω] {tie : Gen G.F.lower (fractionalFamily G.F (G.δ c m a)) → Ω}
  (hT : IsTwistedTriangle {j : ℤ | j < N} (D.generators G.places G.le_half wt)
    (DiscLevels.count G.F.lower (shiftedFamily G.F G.φ G.γ) G.p J₀₁)
    (coefficientsAt (middleDifferential N m G.F.lower (fractionalFamily G.F (G.δ c m a))
      (twistedPoints G.F G.p) J₀₂))
    (coefficientsBetween (labelledDifferential N m G.F.lower G.F.core (twistedPoints G.F G.p)
      J₀₃ (ι := Fin q)) wt wt)
    (coefficientsAt (firstMap N m G.F.lower (shiftedFamily G.F G.φ G.γ)
      (fractionalFamily G.F (G.δ c m a)) (twistedPoints G.F G.p) L₁
      fun i : Fin q => D.firstCorner ((i : ℕ) : ℤ)))
    (coefficientsInto (secondMap N m G.F.lower (fractionalFamily G.F (G.δ c m a)) G.F.core
      (twistedPoints G.F G.p) L₂ D.secondCorner) wt)
    (coefficientsInto (nullHomotopy N m G.F.lower (shiftedFamily G.F G.φ G.γ)
      (fractionalFamily G.F (G.δ c m a)) G.F.core (twistedPoints G.F G.p) Jr
      (fun i : Fin q => D.firstCorner ((i : ℕ) : ℤ)) D.secondCorner) wt) tie)

variable {M₂ : Gen G.F.lower (fractionalFamily G.F (G.δ c m a)) → ℤ}
  {Me : Gen G.F.lower G.F.core → ℤ}
  (g₂ : ∀ x x' (φ : WhitneyClass (torus (range ∘ G.F.lower))
    (torus (range ∘ fractionalFamily G.F (G.δ c m a))) x.1 x'.1) (μ e : ℤ),
    IsMaslovIndex (range ∘ G.F.lower) (range ∘ fractionalFamily G.F (G.δ c m a)) φ μ →
      IsClassMultiplicity (range ∘ G.F.lower) (range ∘ fractionalFamily G.F (G.δ c m a)) G.p
        φ e → M₂ x - M₂ x' = μ - 2 * e)
  (g₃ : ∀ x x' (φ : WhitneyClass (torus (range ∘ G.F.lower))
    (torus (range ∘ G.F.core)) x.1 x'.1) (μ e : ℤ),
    IsMaslovIndex (range ∘ G.F.lower) (range ∘ G.F.core) φ μ →
      IsClassMultiplicity (range ∘ G.F.lower) (range ∘ G.F.core) G.p φ e →
        Me x - Me x' = μ - 2 * e)
  (hband : ∀ (i : Fin (G.t + 1)) (r : ℝ × ℝ), |r.2| ≤ 1 / 2 → G.F.band i r ≠ G.p)
  (hspan : ∀ ℓ : C(Circle, G.S), ∃ i j : Fin (G.t + 1) → ℤ, ∀ f : C(G.S, Circle),
    Circle.degree (f.comp ℓ) =
      ∑ l, i l * Circle.degree (f.comp ⟨G.F.lower l, G.F.isCurveFamily_lower.continuous l⟩) +
        ∑ l, j l * Circle.degree (f.comp ⟨G.F.core l, G.F.isCurveFamily_core.continuous l⟩))
  (hprod : ∀ w v, v = w ∨ v = w - 1 → ∃ Δa Δb Δc,
    HasArcs (shiftedFamily G.F G.φ G.γ) (fractionalFamily G.F (G.δ c m a)) G.F.core G.p
      (D.firstCorner (n * w)).1 (D.secondCorner (D.windowResidue v)).1
      (D.thirdCorner (D.windowResidue v)).1 Δa Δb Δc 0 ∧
    Δb G.F.μ = cornerAngles G.F G.a₀ G.δ₀ q m a c G.φ w G.F.μ -
      secondAngles G.F G.a₀ q v G.F.μ ∧
    Δc G.F.μ = coreAngles G.F q n m a G.ε (G.b + c) v G.F.μ -
      (G.b + slotLevel q G.ε (n * v)) - (m * (w - 1) : ℤ) * (2 * π))
  {B Cb : ℤ} (hB : HasRadiusBound G.F (G.δ c m a) G.p N B) (hright : B + 2 * |n| < m - a - 1)
  (hCb : ∀ v : Gen G.F.lower G.F.core, |G.F.coreGrading Hb v.1| ≤ Cb)
  {A K₀ : ℤ} (hK₁ : A - K₀ * (n + q * m) ≤ -(q * (B + 1 + Cb)))
  (hK₂ : q * (B + |n| * (B + 2) + (m - a - 1) * (B + 1) + Cb + a + 1) ≤ A + K₀ * (n + q * m))
  (hK₃ : |n| * (K₀ + 1) < q * m) (hn : n ≠ 0) (hqm : q * m = n.natAbs * k) {κ : ℤ}

include D hW hM hHw hHδ h hL hwt hT g₂ g₃ hband hspan hprod hB hright hCb hn hqm

/-- **The data of every residue from a target.**  The window `[P aw, P (aw + k + n.sign))` of the
labels moved by `q κ`, the bounds `lo`, `hi` of the target on it, the narrower bounds `lo₀`, `hi₀`
within which the levels of the labels stay less than `N` from the Alexander gradings and the bounds
of the two levels leave room for each other. -/
theorem hasLevelComparisons_of_target {N₁ : ℕ} {n' : ℕ} (hn₁ : N₁ ≤ n') (hn' : 0 < n')
    (hnN : n' ≤ N) (hPm : n.natAbs ∣ m)
    {A₁ : AnalyticData G.knotPair} {A : AnalyticData G.surgeryPair}
    {H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {ι : G.S → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hc₁ : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) (G.t + 1) 1 H₁ H₂
      (fun i : Fin (G.t + 1 + 1 - 1) => ι ∘ G.F.lower i)
      (fun i : Fin (G.t + 1 + 1 - 1) => ι ∘ G.F.core i) (fun _ => ι G.F.wPoint) ι)
    {U₁ U₂ : Set Y} {j : G.S → Y}
    (hc : IsComplexHeegaardDiagram o (G.t + 1) 1 U₁ U₂
      (fun i : Fin (G.t + 1 + 1 - 1) => j ∘ G.F.lower i)
      (fun i : Fin (G.t + 1 + 1 - 1) => j ∘ shiftedFamily G.F G.φ G.γ i) (fun _ => j G.p) j)
    {P : KnotComplex (G.knotDiagram A₁ hc₁).Generator → Prop}
    {C : KnotComplex (G.knotDiagram A₁ hc₁).Generator} {hC : HasFlipEquivalence C} (hPC : P C)
    (hκ : ∀ v, C.alexander v = G.F.coreGrading Hb v.1 + κ)
    {A' : AnalyticData G.surgeryPair} (hreg : FlavourLevels.IsPlusRegular A' J₀₁)
    -- the gradings
    {gr : (G.surgeryDiagram A hc).Generator → ℤ}
    (g₁ : ∀ x x' (φ : WhitneyClass (torus (range ∘ G.F.lower))
      (torus (range ∘ shiftedFamily G.F G.φ G.γ)) x.1 x'.1) (μ e : ℤ),
      IsMaslovIndex (range ∘ G.F.lower) (range ∘ shiftedFamily G.F G.φ G.γ) φ μ →
        IsClassMultiplicity (range ∘ G.F.lower) (range ∘ shiftedFamily G.F G.φ G.γ) G.p φ e →
          gr x - gr x' = μ - 2 * e)
    (hcore : Nonempty (Gen G.F.lower G.F.core))
    {Kj : ℤ}
    (hsrc : ∀ x : Gen G.F.lower (shiftedFamily G.F G.φ G.γ), ∃ e : ℤ, |e| ≤ Kj ∧
      DegreeAt G.F.lower (shiftedFamily G.F G.φ G.γ) (fractionalFamily G.F (G.δ c m a)) G.p G.F.μ
        (fun w => (D.firstCorner (n * w)).1)
        (fun w => cornerAngles G.F G.a₀ G.δ₀ q m a c G.φ w G.F.μ)
        (update (fun l s => M l (s, translateHeight s)) G.F.μ Hδ) q
        (fun w => (n + q * m) * (w - 1)) gr (D.generators G.places G.le_half wt (.inl x)).1 e
        (gr x))
    -- the bounds of the two levels
    {B' : ℤ} (hB' : HasRadiusBound G.F (G.δ c m a) G.p n' B') (hleft : B < a + 1)
    (hright' : B' + 2 * |n| < m - a - 1) (hleft' : B' < a + 1) (hB'₀ : 0 ≤ B')
    -- the window
    {aw lo hi : ℤ}
    (hA : (n.natAbs : ℤ) * aw - q * κ ≤ -(q * (1 + B + Cb)))
    (hA₂ : q * (m + B + 2 * |n| + Cb) ≤ (n.natAbs : ℤ) * aw - q * κ + 2 * (n + q * m))
    (hA' : (n.natAbs : ℤ) * aw - q * κ ≤ -(q * (1 + B' + Cb)))
    (hA₂' : q * (m + B' + 2 * |n| + Cb) ≤ (n.natAbs : ℤ) * aw - q * κ + 2 * (n + q * m))
    {K₀ : ℤ}
    (hK₁ : (n.natAbs : ℤ) * aw - q * κ - K₀ * (n + q * m) ≤ -(q * (B + 1 + Cb)))
    (hK₂ : q * (B + |n| * (B + 2) + (m - a - 1) * (B + 1) + Cb + a + 1) ≤
      (n.natAbs : ℤ) * aw - q * κ + K₀ * (n + q * m))
    (hK₃ : |n| * (K₀ + 1) < q * m)
    (hlo : aw + 1 ≤ lo) (hlohi : lo + 1 ≤ hi) (hhi : hi + 1 ≤ aw + k) (hlk : hi + 1 ≤ lo + k)
    {lo₀ hi₀ : ℤ} (hlo₀ : lo ≤ lo₀) (hhi₀ : hi₀ ≤ hi)
    (hM₁ : (n.natAbs : ℤ) * lo₀ - q * κ ≤ -(q * (1 + B' + Cb + |κ|)))
    (hM₂ : (n.natAbs : ℤ) * lo₀ - q * κ ≤ -Kj)
    (hM₃ : q * (Cb - N + 1) ≤ (n.natAbs : ℤ) * lo₀ - q * κ)
    (hN₁ : q * (B' + 3 * |n| + Cb + |κ| + 1) ≤ (n.natAbs : ℤ) * hi₀ - q * κ)
    (hN₂ : Kj < (n.natAbs : ℤ) * hi₀ - q * κ)
    (hN₃ : (n.natAbs : ℤ) * hi₀ - q * κ ≤ q * (N - Cb))
    -- the target
    (τ : Nonempty (LevelTarget hC (fun l => l / (q : ℤ)) N n' n.natAbs k n.sign aw lo hi
      (coefficientsAt (middleDifferential N m G.F.lower (fractionalFamily G.F (G.δ c m a))
        (twistedPoints G.F G.p) J₀₂))
      (coefficientsBetween (labelledDifferential N m G.F.lower G.F.core (twistedPoints G.F G.p)
        J₀₃ (ι := Fin q)) wt wt)
      (coefficientsInto (secondMap N m G.F.lower (fractionalFamily G.F (G.δ c m a)) G.F.core
        (twistedPoints G.F G.p) L₂ D.secondCorner) wt)
      (fun x => levelLabel q (n + q * m) ((n.natAbs : ℤ) * aw - q * κ)
        (fractionalFamily G.F (G.δ c m a)) (familyLifts G.F M Hδ) x.1 + q * κ)
      (shiftedCopy hqm (q * κ)) M₂ fun u => Me u.1.1)) :
    HasLevelComparisons G M Hw A₁ A hc₁ hc P gr κ N₁ := by
  classical
  obtain ⟨τ⟩ := τ
  have hq : (0 : ℤ) < q := by exact_mod_cast G.q_pos
  have : NeZero n.natAbs := ⟨Int.natAbs_ne_zero.2 hn⟩
  have : NeZero k := ⟨fun e => by
    rw [e, mul_zero] at hqm
    exact NeZero.ne m ((Nat.mul_eq_zero.1 hqm).resolve_left G.q_pos.ne')⟩
  have hN : 0 < N := hn'.trans_le hnN
  have hstep : n.sign = 1 ∨ n.sign = -1 := by
    rcases lt_trichotomy n 0 with h | h | h
    · exact .inr (Int.sign_eq_neg_one_of_neg h)
    · exact absurd h hn
    · exact .inl (Int.sign_eq_one_of_pos h)
  have hns : (n.natAbs : ℤ) * n.sign = n := by rw [mul_comm, Int.sign_mul_natAbs]
  have hqm' : (q : ℤ) * m = n.natAbs * k := by exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hqm
  have hwin : (n.natAbs : ℤ) * (aw + (k + n.sign)) =
      (n.natAbs : ℤ) * aw - q * κ + (n + q * m) + q * κ := by
    linear_combination hns - hqm'
  have hPn : (n.natAbs : ℤ) ∣ n := Int.natAbs_dvd_self
  have hp := D.base_notMem G.picture G.gap
  have hκb : ∀ v, |C.alexander v - κ| ≤ Cb := fun v => by
    rw [hκ v, add_sub_cancel_right]
    exact hCb v
  have hlab : ∀ x : Gen G.F.lower (fractionalFamily G.F (G.δ c m a)),
      levelLabel q (n + q * m) ((n.natAbs : ℤ) * aw - q * κ)
          (fractionalFamily G.F (G.δ c m a)) (familyLifts G.F M Hδ) x.1 + q * κ ∈
        Ico ((n.natAbs : ℤ) * aw) (n.natAbs * (aw + (k + n.sign))) := fun x => by
    obtain ⟨h₁, h₂⟩ := levelLabel_mem (q := q) (c := fractionalFamily G.F (G.δ c m a))
      (H := familyLifts G.F M Hδ) (A := (n.natAbs : ℤ) * aw - q * κ) (x := x.1)
      D.middleSlope_pos
    exact ⟨by linarith, by linarith⟩
  have hdiv : ∀ t : ℤ, (t + q * κ) / (q : ℤ) = t / q + κ := fun t =>
    Int.add_mul_ediv_left t κ hq.ne'
  -- the classes of the leading entries
  obtain ⟨hg₁, hgQ⟩ := D.shiftedCopy_leads hM hHw hHδ h hqm (q * κ) hPn hPm
    (A := (n.natAbs : ℤ) * aw - q * κ) hT.lead_first hT.lead_second fun x u hne => by
      rcases D.copy_of_secondMap hM hHδ hp Δ hL (fun _ => rfl) hB hright h hwt
          (levelLabel_mem D.middleSlope_pos) (levelLabel_cast D.middleSlope_pos) (hCb u.1.1)
          (show (0 : ℤ) < N by exact_mod_cast hN) hleft hA hA₂ le_rfl le_rfl hne
        with ⟨e, -⟩ | ⟨e, -⟩
      · exact Or.inl e
      · exact Or.inr e
  -- one degree for each part
  have hpart : ∀ l t, ∃ e, ∀ x u, ∀ i < (N : ℤ),
      coefficientsInto (secondMap N m G.F.lower (fractionalFamily G.F (G.δ c m a)) G.F.core
        (twistedPoints G.F G.p) L₂ D.secondCorner) wt x u i ≠ 0 →
      levelLabel q (n + q * m) ((n.natAbs : ℤ) * aw - q * κ)
          (fractionalFamily G.F (G.δ c m a)) (familyLifts G.F M Hδ) x.1 + q * κ = l →
      shiftedCopy hqm (q * κ) u = t → Me u.1.1 = M₂ x + 2 * i + e := fun l t => by
    simpa using D.exists_levelPart hM hHw hHδ hp Δ hL h hwt hB hright hCb hn hK₁ hK₂ hK₃ hleft
      hA hA₂ g₂ g₃ hband hspan hprod hqm (q * κ) (fun _ => 0) l t
  -- the two copies seen
  have hlow : ∀ t : ℤ, (n.natAbs : ℤ) * lo₀ ≤ t → ∀ v, C.alexander v - t / q < N := fun t ht =>
    sub_level_lt hq hκb hM₃ ht
  have hup : ∀ t : ℤ, t < (n.natAbs : ℤ) * hi₀ → ∀ v, t / q - C.alexander v < N := fun t ht =>
    level_sub_lt hq hκb hN₃ ht
  have hP₀ := mul_le_mul_of_nonneg_left hlo₀ (Int.natCast_nonneg n.natAbs)
  have hP₁ := mul_le_mul_of_nonneg_left hhi₀ (Int.natCast_nonneg n.natAbs)
  have := C.finite_generator
  have : Nonempty (G.knotDiagram A₁ hc₁).Generator := hcore
  have hfin : ∀ i l : Fin 4, i ≠ l → Finite (Gen
      (IsTwistedSystem.families G.F G.φ G.γ (G.δ c m a) i)
      (IsTwistedSystem.families G.F G.φ G.γ (G.δ c m a) l)) := fun i l hil =>
    (finite_generators (D.isCurveFamily i) (D.isCurveFamily l) (D.crosses i l hil)).to_subtype
  have : Finite (Gen G.F.lower (shiftedFamily G.F G.φ G.γ)) := hfin 0 1 (by decide)
  have : Finite (Gen G.F.lower (fractionalFamily G.F (G.δ c m a))) := hfin 0 2 (by decide)
  have : Finite (Gen G.F.lower G.F.core) := hfin 0 3 (by decide)
  obtain ⟨f₂', gr₀, ρ, ρQ, hgraded, hgr₀, hseen, hall⟩ := τ.exists_residueComparisons hn' hnN hstep
    hT (cls₁ := fun x => -((q : ZMod n.natAbs) * surgeryLabel n.natAbs
      (shiftedFamily G.F G.φ G.γ) (update (fun l s => M l (s, shiftHeight G.φ s)) G.F.μ Hw) x.1) +
        (q * κ : ℤ))
    hg₁ hgQ (fun x y i hne => by rw [D.surgeryLabel_of_count hM hHw hHδ hPn hne])
    (fun x y i hne => by rw [Int.cast_add, D.residue_of_firstMap hM hHw hHδ h hPn hPm hne])
    (h.isGradedBy_middle g₂) (h.isGradedBy_labelled g₃ wt)
    (fun x y i hne =>
      congrArg (· + (q : ℤ) * κ) (D.levelLabel_of_middleDifferential hM hHw hHδ h hne))
    (fun u u' i hne => by
      rw [shiftedCopy, shiftedCopy, D.residueCopy_of_labelledDifferential h hW hwt hne])
    hlo (by linarith) hhi hlk hpart
    (fun x u i hin hne => ⟨hlab x, by
      rcases D.shiftedCopy_of_secondMap hM hHδ h hqm (q * κ) hp Δ hL (fun _ => rfl) hnN hB' hright'
          hleft' hwt hCb hA' hA₂' (M₀ := (n.natAbs : ℤ) * lo₀ - q * κ)
          (N₀ := (n.natAbs : ℤ) * hi₀ - q * κ) (by linarith [mul_nonneg hq.le (abs_nonneg κ)])
          (by linarith [mul_nonneg hq.le (abs_nonneg κ)]) hin hne with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · exact Or.inl ⟨e₁, by linarith, hlow _ (by linarith)⟩
      · refine Or.inr ⟨e₁.trans (congrArg Int.cast ?_), by linarith, hup _ (by linarith)⟩
        linarith⟩)
  -- one degree for each residue
  obtain ⟨d, hd⟩ := D.exists_levelLead hM hHw hHδ hp Δ hL h hwt hB hright hCb hn hK₁ hK₂ hK₃
    g₂ g₃ hband hspan hprod hqm (q * κ) g₁ (σQ := fun _ => 0) (ρ := ρ) (ρQ := ρQ) (Kj := Kj)
    (A := (n.natAbs : ℤ) * aw - q * κ)
    (fun l hl u e he hu => by
      obtain ⟨hl₁, hl₂⟩ := abs_le.1 hl
      refine hseen l ⟨?_, ?_⟩ u e (fun x v i hi hne hlx hc => ?_) ?_
      · linarith [mul_le_mul_of_nonneg_left hlo (Int.natCast_nonneg n.natAbs)]
      · have := mul_le_mul_of_nonneg_left hhi (Int.natCast_nonneg n.natAbs)
        rcases hstep with hs' | hs' <;> rw [hs'] <;> linarith
      · simpa using he x v i hi hne hlx hc
      · rcases hu with rfl | rfl
        · exact Or.inl ⟨rfl, by linarith, hlow _ (by linarith)⟩
        · exact Or.inr ⟨by rw [hns], by linarith, hup _ (by linarith)⟩)
    (by linarith [mul_le_mul_of_nonneg_left hlo (Int.natCast_nonneg n.natAbs)])
    (by
      have := mul_le_mul_of_nonneg_left hhi (Int.natCast_nonneg n.natAbs)
      rcases hstep with hs' | hs' <;>
        linarith [congrArg (fun z : ℤ => (n.natAbs : ℤ) * z) hs', hns])
    rfl hcore (g := fun x => D.generators G.places G.le_half wt (.inl x)) (src := id) hsrc
  refine ⟨n', hn₁, C, hC, hPC, A', J₀₁, hreg, fun i hiP => ?_⟩
  refine hall i (Int.natCast_nonneg i) (Int.ofNat_lt.2 hiP)
    (fun l => ((i : ℤ) + |n| * l) / q)
    (fun l => coneShift (fun l => ((i : ℤ) + n * l) / q) 1 (n.sign * l))
    (fun l => by rw [Int.natCast_natAbs]) ?_ (fun l => ?_) _ gr
    (d ((i : ℤ) : ZMod n.natAbs)) (fun x => ?_) fun x hx => ?_
  · have hB₀ : 0 ≤ (q : ℤ) * B' := mul_nonneg hq.le hB'₀
    have hn₀ : 0 ≤ (q : ℤ) * (3 * |n|) := mul_nonneg hq.le (by positivity)
    refine isWindow_residue (C := C) hq hκb (abs_nonneg n)
      (by rcases hstep with hs' | hs' <;> rw [hs'] <;> omega) (by omega) ?_ ?_
      (Int.natCast_nonneg i) (by rw [← Int.natCast_natAbs]; exact Int.ofNat_lt.2 hiP)
    · rw [Int.natCast_natAbs] at hM₁ hP₀
      linarith
    · rw [Int.natCast_natAbs] at hN₁ hP₁
      linarith
  · have hsgn : n * n.sign = |n| := by rw [mul_comm, Int.sign_mul_self_eq_abs]
    have h₁ : n.sign * n.sign = 1 := by rcases hstep with hs' | hs' <;> rw [hs'] <;> norm_num
    rw [mul_add, h₁, coneShift_succ]
    simp only [← mul_assoc, hsgn]
  · show ((q : ZMod n.natAbs) * _ = _) ↔ -((q : ZMod n.natAbs) * _) + _ = _
    simp only [Int.cast_sub, Int.cast_natCast]
    have key : ∀ Q C₀ r : ZMod n.natAbs, Q = C₀ - r ↔ -Q + C₀ = r := fun Q C₀ r =>
      ⟨fun h => by rw [h]; ring, fun h => by rw [← h]; ring⟩
    exact key _ _ _
  · have hlx : ((levelLabel q (n + q * m) ((n.natAbs : ℤ) * aw - q * κ)
        (fractionalFamily G.F (G.δ c m a)) (familyLifts G.F M Hδ)
        (D.generators G.places G.le_half wt (.inl x)).1 + q * κ : ℤ) : ZMod n.natAbs) =
        ((i : ℤ) : ZMod n.natAbs) := by
      have := hg₁ x
      have hx' : (q : ZMod n.natAbs) * _ = ((q * κ - i : ℤ) : ZMod n.natAbs) := hx
      push_cast at this hx' ⊢
      have key : ∀ L Q C₀ r : ZMod n.natAbs, L + C₀ = -Q + C₀ → Q = C₀ - r → L + C₀ = r :=
        fun L Q C₀ r h h' => by linear_combination h - h'
      exact key _ _ _ _ this hx'
    rw [hgr₀, ← hlx]
    exact hd x

end SurgeryGeometry

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
