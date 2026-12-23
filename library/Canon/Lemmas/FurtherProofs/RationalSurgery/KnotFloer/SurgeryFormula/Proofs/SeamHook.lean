/-
The hook at the bottom of a seam in the labels of a level.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.LevelLabels
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SeamAssembly

/-!
# The hook of the classes below the window

The seam carries the bijection onto the hook to the twisted curve without left turns.  Read with
the labels of a level there, for generic paths near the complex structure and generic families
every map with the counts of its label is bijective on the homology of the hook.

## Main results

* `KnotFloer.SurgeryFormula.chainLabel_zero`: the label at the bottom of a chain.
* `KnotFloer.SurgeryFormula.levelLabel_eq_iff`: the labels of a window.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.IsSeamChain.exists_seamHook`: the hook.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted
  HeegaardFloer KnotFloer Finsupp
open FloerAnalysis.Degeneration (Gen)
open FloerAnalysis.Isotopy (wave)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
@[reducible] private def FU : Type := MvPolynomial (Fin 1) (ZMod 2)

/-- **The label at the bottom of a chain** of translates is `q` times the label. -/
theorem chainLabel_zero {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ}
    (F : WindingFrame S (t + 1)) (q N : ℕ) (M : Fin (t + 1) → ℝ × ℝ → ℝ) {v : ℕ → ℝ × ℝ}
    (γ : ℕ → Circle → S) (Hw : ℕ → ℝ → ℝ) (d : ℕ → ℤ) (hv : v 0 = (1 / 4, 0))
    (x : SymmetricProductSpace S (t + 1)) :
    chainLabel F q N M v γ Hw d 0 x =
      (q : ZMod N) * surgeryLabel N (fractionalFamily F (γ 0)) (familyLifts F M (Hw 0)) x := by
  have e : wave (1 / 4, 0) = translateHeight := funext fun s => by
    simp [wave, translateHeight]
    ring
  rw [chainLabel, hv, waveFamily_translate, e, familyLifts]
  simp

/-- **The labels of a window** are the classes minus their representatives. -/
theorem levelLabel_eq_iff {S : Type*} [TopologicalSpace S] {d q : ℕ} {N A t : ℤ}
    {c : Fin d → Circle → S} {H : Fin d → ℝ → ℝ} {x : SymmetricProductSpace S d} (hN : 0 < N)
    (ht : t ∈ Ico A (A + N)) :
    levelLabel q N A c H x = t ↔
      (q : ZMod N.natAbs) * surgeryLabel N.natAbs c H x = ((-t : ℤ) : ZMod N.natAbs) := by
  refine ⟨fun h => by rw [← h, Int.cast_neg, levelLabel_cast hN, neg_neg], fun h => ?_⟩
  have he : (levelLabel q N A c H x : ZMod N.natAbs) = (t : ZMod N.natAbs) := by
    rw [levelLabel_cast hN, h, Int.cast_neg, neg_neg]
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 he
  rw [Int.natCast_natAbs, abs_of_pos hN] at hd
  have hm := levelLabel_mem (q := q) (A := A) (c := c) (H := H) (x := x) hN
  have := Int.eq_zero_of_abs_lt_dvd hd
    (abs_lt.2 ⟨by linarith [hm.2, ht.1], by linarith [hm.1, ht.2]⟩)
  linarith

namespace SurgeryGeometry.IsSeamChain

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {q : ℕ} {n : ℤ} {G : SurgeryGeometry T q n} {m a : ℕ} {c ξ : ℝ} {r : ℤ} {v : ℕ → ℝ × ℝ}
  {γ : ℕ → Circle → G.S} {b : ℕ → ℝ} {L : ℕ → ℤ → ℝ → ℝ}
  (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
  {B : Set G.S} {V : Set (SymmetricProductSpace G.S (G.t + 1))}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : G.S => TangentSpace 𝓘(ℝ, ℂ) p}

include ho

/-- **The hook below the window.**  On common data of a seam, at generic paths near the complex
structure and generic families, on the class of `-t` of the twisted curve without left turns,
every map with the counts of the level `t / q` is bijective on the homology of the hook. -/
theorem exists_seamHook [Fact (1 ≤ (3 : ℝ≥0∞))] [NeZero m]
    (h : G.IsSeamChain m a c ξ r v γ b L) (hz : T.IsZeroFramed) (hm : |n| < q * m) (ham : a < m)
    (hc₁ : c - (a * q : ℕ) * ξ - ξ < 0) (hc₁' : -(c - (a * q : ℕ) * ξ - ξ) ≤ G.ε / 2)
    {Hb H : Fin (G.t + 1) → ℝ → ℝ} {M : Fin (G.t + 1) → ℝ × ℝ → ℝ} {R : ℝ × ℝ → ℝ}
    (hW : IsWindingData (G.F.band G.F.μ) G.F.lower G.F.core G.F.longFamily (G.F.level G.F.μ)
      G.F.μ G.F.s₀ (fun _ => id) G.F.map Hb H)
    (hM : G.F.IsBandLifts Hb M)
    (hR : IsGapLift T (Diag.level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ G.η (M G.F.μ) R)
    {Hw₀ Hw₁ : ℝ → ℝ}
    (hHw₀ : IsFractionalLift G.F G.a₀ G.δ₀ q (n + q * m) G.ε (G.b + c)
      (twistLevel q n m 0 G.ε (G.b + c)) (G.δ c m 0) (M G.F.μ) R Hw₀)
    (hHw₁ : IsFractionalLift G.F G.a₀ G.δ₀ q (n + q * m) G.ε (G.b + (c - (a * q : ℕ) * ξ - ξ))
      (twistLevel q n m a G.ε (G.b + (c - (a * q : ℕ) * ξ - ξ)))
      (G.δ (c - (a * q : ℕ) * ξ - ξ) m a) (M G.F.μ) R Hw₁)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (G.a₀ + G.δ₀ * (3 / 4)) (G.a₀ + 2 * π - G.δ₀ * (3 / 4)))
    (hcut : ∀ i : ℤ, G.δ (c - (a * q : ℕ) * ξ - ξ) m a (Circle.exp (cutPosition x₀ q i)) ∉
      circleSet G.F.lower)
    {t : ℤ}
    (hrange : ∀ w, generatorStrand G.F q a Hb t w ∈ Ico (max 0 (-n)) (q * m + min 0 n))
    {k : Fin q} (hk : t % q = ((k : ℕ) : ℤ)) (hr : r + (a * q : ℕ) = ((k : ℕ) : ℤ))
    (E : ↥(torus (range ∘ G.F.lower) ∩ torus (range ∘ G.F.core)) ≃
      {y : ↥(torus (range ∘ G.F.lower) ∩
          torus (range ∘ fractionalFamily G.F (G.δ (c - (a * q : ℕ) * ξ - ξ) m a))) //
        (q : ZMod (n + q * m).natAbs) * surgeryLabel (n + q * m).natAbs
            (fractionalFamily G.F (G.δ (c - (a * q : ℕ) * ξ - ξ) m a)) (update H G.F.μ Hw₁) y =
          ((-(q * a + t) : ℤ) : ZMod (n + q * m).natAbs)})
    (hE : ∀ w, torusParam (fractionalFamily G.F (G.δ (c - (a * q : ℕ) * ξ - ξ) m a)) (E w).1.1 =
      largeTuple G.F.μ G.a₀ G.δ₀ q (n + q * m)
        (twistLevel q n m a G.ε (G.b + (c - (a * q : ℕ) * ξ - ξ))) G.F.s₀
        (torusParam G.F.core w.1) (generatorStrand G.F q a Hb t w))
    (htopcut : ∀ p, a * q + 1 ≤ p → v p = v (a * q + 1) ∧ γ p = γ (a * q + 1))
    -- the common data
    (h₁ : ∀ p ≤ a * q + 1, ∃ J, IsNearlySymmetric (range ∘ G.F.lower)
      (range ∘ waveFamily G.F (v p) (γ p)) B V g J)
    (h₂ : ∀ p ≤ a * q + 1, ∃ J, IsNearlySymmetric (range ∘ waveFamily G.F (v p) (γ p))
      (range ∘ G.F.core) B V g J)
    (h₃ : ∃ J, IsNearlySymmetric (range ∘ G.F.lower) (range ∘ G.F.core) B V g J)
    (hΔ : ∀ p (hp : p ≤ a * q), ∃ Δ : MultiAnalyticData ((h.step p hp).quadruple G.F.wPoint
      fun i => (h.points_notMem hp i).1), Δ.marked = B ∧ Δ.nearDiagonal = V ∧ Δ.metric = g)
    (hΔ' : ∀ p (hp : p ≤ a * q), ∃ Δ : MultiAnalyticData ((h.step p hp).symm.quadruple G.F.wPoint
      ((h.step p hp).symm.wPoint_notMem (h.radius_ne p (hp.trans (Nat.le_succ _)))
        (h.radius_ne (p + 1) (Nat.succ_le_succ hp)))),
      Δ.marked = B ∧ Δ.nearDiagonal = V ∧ Δ.metric = g)
    (Δp : MultiAnalyticData ((G.system _ hc₁ hc₁' m a ham hm).quadruple G.p
      ((G.system _ hc₁ hc₁' m a ham hm).base_notMem G.picture G.gap)))
    (hBp : Δp.marked = B) (hVp : Δp.nearDiagonal = V) (hgp : Δp.metric = g)
    {N : ℕ} (hN0 : 0 < N)
    (hN : ∀ w : Gen G.F.lower G.F.core, ((G.F.coreGrading Hb w.1 - t / q).toNat : ℤ) < N)
    -- the moves back
    (hinj : ∀ p ≤ a * q, ∀ h₀₁ : ∃ J, IsNearlySymmetric (range ∘ G.F.lower)
        (range ∘ waveFamily G.F (v p) (γ p)) B V g J,
      ∀ h₁₂ : ∃ J, IsNearlySymmetric (range ∘ waveFamily G.F (v p) (γ p))
        (range ∘ waveFamily G.F (v (p + 1)) (γ (p + 1))) B V g J,
      ∀ h₀₂ : ∃ J, IsNearlySymmetric (range ∘ G.F.lower)
        (range ∘ waveFamily G.F (v (p + 1)) (γ (p + 1))) B V g J,
      ∃ θ : Gen (waveFamily G.F (v p) (γ p)) (waveFamily G.F (v (p + 1)) (γ (p + 1))),
        IsInjectiveTriangle (range ∘ G.F.lower) (range ∘ waveFamily G.F (v p) (γ p))
          (range ∘ waveFamily G.F (v (p + 1)) (γ (p + 1))) (fun _ : Fin 1 => G.F.wPoint) B V g
          h₀₁ h₁₂ h₀₂ θ)
    (h₁₀ : ∃ J, IsNearlySymmetric (range ∘ G.F.lower)
      (range ∘ fractionalFamily G.F (G.δ c m 0)) B V g J)
    (h₂₀ : ∃ J, IsNearlySymmetric (range ∘ fractionalFamily G.F (G.δ c m 0))
      (range ∘ G.F.core) B V g J) :
    ∃ θ₀ : Gen (fractionalFamily G.F (G.δ c m 0)) G.F.core,
      θ₀.1 = moveTuple G.F (1 / 4, 0) 0
        (G.F.band G.F.μ (twistLevel q n m 0 G.ε (G.b + c) r 0, 0)) ∧
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace G.S (G.t + 1))),
      ∃ G₁ G₂ G₃ : ℕ × Fin 3 → _,
      (∀ i, HoldsForGenericPath h₁₀ (G₁ i)) ∧ (∀ i, HoldsForGenericPath h₂₀ (G₂ i)) ∧
      (∀ i, HoldsForGenericPath h₃ (G₃ i)) ∧ ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O,
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₁ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₂ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₃ →
        (∀ i, G₁ i J₁) → (∀ i, G₂ i J₂) → (∀ i, G₃ i J₃) →
        ∃ F : Bool → _,
          (∀ β, HoldsForGenericTriangleFamily (range ∘ G.F.lower)
            (range ∘ fractionalFamily G.F (G.δ c m 0)) (range ∘ G.F.core) B V g J₁ J₂ J₃ (F β)) ∧
          ∀ K', (∀ β, F β K') → ∀ {C : KnotComplex (Gen G.F.lower G.F.core)} {κ : ℤ},
            (∀ w, C.alexander w = G.F.coreGrading Hb w.1 + κ) →
            C.differential = minusDifferential (range ∘ G.F.lower) (range ∘ G.F.core)
              (fun _ : Fin 1 => G.F.wPoint) J₃ →
            ∀ (lab : Gen G.F.lower (fractionalFamily G.F (G.δ c m 0)) → ℤ) (t' : ℤ),
            (∀ x, lab x = t' ↔ (q : ZMod (n + q * m).natAbs) * surgeryLabel (n + q * m).natAbs
              (fractionalFamily G.F (G.δ c m 0)) (familyLifts G.F M Hw₀) x.1 =
                ((-t : ℤ) : ZMod (n + q * m).natAbs)) →
            ∀ {f : ({x // lab x = t'} →₀ FU) →ₗ[FU] (Gen G.F.lower G.F.core →₀ FU)}
              {δU : ({x // lab x = t'} →₀ FU) →ₗ[FU] ({x // lab x = t'} →₀ FU)},
            (∀ x y (j : ℕ), (δU (single x 1) y).coeff (single 0 j) =
              DiscLevels.count G.F.lower (fractionalFamily G.F (G.δ c m 0)) G.F.wPoint J₁
                x.1 y.1 j) →
            ∀ (hlev : HasLevelLE f C.alexander (t / q + κ)) (hfd : f ∘ₗ δU = C.differential ∘ₗ f),
            (∀ x w (j : ℕ), (f (single x 1) w).coeff (single 0 j) =
              (Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ G.F.lower)
                  (range ∘ fractionalFamily G.F (G.δ c m 0)) (range ∘ G.F.core) K'
                  (LevelTriangles.selection (range ∘ G.F.lower)
                    (range ∘ fractionalFamily G.F (G.δ c m 0)) (range ∘ G.F.core) G.F.wPoint
                    G.F.zPoint (G.F.coreGrading Hb) (t / q)) x.1.1 θ₀.1 w.1 //
                IsTriangleMultiplicity G.F.wPoint u.1.1.1 (j : ℤ)} : ZMod 2)) →
            Bijective (homologyMap (hookPart f C.alexander (t / q + κ))
              (hookPart_comm hlev hfd)) := by
  have hN' : 0 < n + q * (m : ℤ) := by
    have := (abs_lt.1 hm).1
    linarith
  obtain ⟨θ₀, hθ₀, key⟩ := h.exists_generic_bijective ho hz hm ham hc₁ hc₁' hW hM hR
    (Hw₀ := Hw₀) (by rw [h.base_zero, h.level_zero, h.curve_zero]; exact hHw₀) hHw₁ hx₀ hcut hrange
    hk hr E hE htopcut h₁ h₂ h₃ hΔ hΔ' Δp hBp hVp hgp hN0 hN hinj
  revert h₁₀ h₂₀
  rw [← h.waveFamily_zero]
  intro h₁₀ h₂₀
  refine ⟨θ₀, by rw [hθ₀, h.wave_zero, h.level_zero], ?_⟩
  obtain ⟨O, hO, G₁, G₂, G₃, g₁, g₂, g₃, hG⟩ := key
  refine ⟨O, hO, G₁, G₂, G₃, g₁, g₂, g₃, fun J₁ o₁ J₂ o₂ J₃ o₃ p₁ p₂ p₃ a₁ a₂ a₃ => ?_⟩
  obtain ⟨F, hF, hK⟩ := hG J₁ o₁ J₂ o₂ J₃ o₃ p₁ p₂ p₃ a₁ a₂ a₃
  refine ⟨F, hF, fun K' hK' C κ hA hC lab t' hlab => ?_⟩
  have hS : (fun x : Gen G.F.lower (waveFamily G.F (v 0) (γ 0)) => lab x = t') =
      fun x => chainLabel G.F q (n + q * m).natAbs M v γ (fun _ => Hw₀) (seamShift q a) 0 x.1 ∈
        ({((-t : ℤ) : ZMod (n + q * m).natAbs)} : Set (ZMod (n + q * m).natAbs)) :=
    funext fun x => propext <| by
      rw [hlab, mem_singleton_iff, chainLabel_zero _ _ _ _ _ _ _ h.wave_zero]
      generalize hy : (x.1 : SymmetricProductSpace G.S (G.t + 1)) = y
      rw [h.waveFamily_zero, h.curve_zero]
  rw [hS]
  intro f δU
  exact hK K' hK' hA hC

end SurgeryGeometry.IsSeamChain

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
