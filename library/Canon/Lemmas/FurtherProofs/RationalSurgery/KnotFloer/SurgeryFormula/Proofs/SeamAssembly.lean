/-
The hook at the bottom of a seam from the steps of its chain.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Plus.Proofs.HasTriangleFacts
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.MoveInputsOfTriangles
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SeamGeometry
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SeamProduct
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SeamGeneric

/-!
# The hook at the bottom of a seam

On data common to the steps of a seam and its twisted curve at the top, the counts of a level at
every family, the moves with unit products and the injective moves back carry the bijection onto
the hook from the spirals of the top down to the twisted curve without left turns: for generic
paths near the complex structure and generic families the class map of every class there is
bijective on the homology of the hook.

## Main results

* `KnotFloer.SurgeryFormula.SurgeryGeometry.IsSeamChain.exists_seamCorners`: the corners.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.IsSeamChain.exists_generic_bijective`: the seam.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted
  FloerAnalysis.FlavourLevels HeegaardFloer KnotFloer HeegaardFloer.CurveFamily Finsupp
open FloerAnalysis.Degeneration (Gen Cls)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
@[reducible] private def FU : Type := MvPolynomial (Fin 1) (ZMod 2)

/-- Data of a quadruple give nearly symmetric structures for every pair. -/
private theorem exists_nearlySymmetric {Q : MultiDiagram 4} (Δ : MultiAnalyticData Q)
    {B : Set Q.Surface} {V : Set (SymmetricProductSpace Q.Surface Q.d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : Q.Surface => TangentSpace 𝓘(ℝ, ℂ) p}
    (hB : Δ.marked = B) (hV : Δ.nearDiagonal = V) (hg : Δ.metric = g) (i j : Fin 4) :
    ∃ J, IsNearlySymmetric (range ∘ Q.curve i) (range ∘ Q.curve j) B V g J := by
  subst hB hV hg
  exact Δ.exists_isNearlySymmetric.imp fun _ hJ => hJ i j

/-- Gradings that differ by a constant have one hook at levels that differ by it. -/
private theorem bijective_hookPart_add {G X : Type*} {C : KnotComplex G} {A : G → ℤ} {s κ : ℤ}
    (hA : ∀ v, C.alexander v = A v + κ) {f : (X →₀ FU) →ₗ[FU] (G →₀ FU)}
    {δ : (X →₀ FU) →ₗ[FU] (X →₀ FU)} (hlev : HasLevelLE f C.alexander (s + κ))
    (hfd : f ∘ₗ δ = C.differential ∘ₗ f)
    (h : ∀ C₀ : KnotComplex G, C₀.differential = C.differential → (∀ v, C₀.alexander v = A v) →
      ∀ (hlev₀ : HasLevelLE f C₀.alexander s) (hfd₀ : f ∘ₗ δ = C₀.differential ∘ₗ f),
        Bijective (homologyMap (hookPart f C₀.alexander s) (hookPart_comm hlev₀ hfd₀))) :
    Bijective (homologyMap (hookPart f C.alexander (s + κ)) (hookPart_comm hlev hfd)) := by
  let C₀ : KnotComplex G := { C with
    alexander := A
    alexander_differential := fun x y μ hμ => by
      have := C.alexander_differential x y μ hμ
      rw [hA, hA] at this
      omega }
  have he : hookExponent C.alexander (s + κ) = hookExponent C₀.alexander s :=
    funext fun v => by simp [hookExponent, hA, C₀]
  have hp : hookPart f C.alexander (s + κ) = hookPart f C₀.alexander s := by
    rw [hookPart_eq_constantPart, hookPart_eq_constantPart, hookFactor, hookFactor, he]
  have hd : constantPart (hookDifferential (s + κ) C) = constantPart (hookDifferential s C₀) := by
    rw [hookDifferential, hookDifferential, hookFactor, hookFactor, hookInclusion, hookInclusion,
      he]
  have hlev₀ : HasLevelLE f C₀.alexander s := fun x v μ hμ => by
    have := hlev x v μ hμ
    rw [hA] at this
    change A v - (μ 0 : ℤ) ≤ s
    omega
  have key : ∀ {P P' : (X →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
      {D D' : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}, P = P' → D = D' →
      ∀ (e : P ∘ₗ constantPart δ = D ∘ₗ P) (e' : P' ∘ₗ constantPart δ = D' ∘ₗ P'),
        Bijective (homologyMap P' e') → Bijective (homologyMap P e) := by
    rintro _ _ _ _ rfl rfl _ _ hb
    exact hb
  exact key hp hd _ _ (h C₀ rfl (fun _ => rfl) hlev₀ hfd)

namespace SurgeryGeometry

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {q : ℕ} {n : ℤ} {G : SurgeryGeometry T q n} {m a : ℕ} {c ξ : ℝ} {r : ℤ} {v : ℕ → ℝ × ℝ}
  {γ : ℕ → Circle → G.S} {b : ℕ → ℝ} {L : ℕ → ℤ → ℝ → ℝ}

namespace IsSeamChain

/-- **The corners of a seam**: the tops with the strand `r + p`, at the top the last one again. -/
theorem exists_seamCorners (h : G.IsSeamChain m a c ξ r v γ b L)
    (htop : ∀ p, a * q + 1 ≤ p → v p = v (a * q + 1) ∧ γ p = γ (a * q + 1)) :
    ∃ θ : ∀ p, Gen (waveFamily G.F (v p) (γ p)) G.F.core, ∀ p ≤ a * q + 1,
      (θ p).1 = moveTuple G.F (v p) 0
        (G.F.band G.F.μ (L p (r + (min p (a * q) : ℕ)) 0, 0)) := by
  have key : ∀ p, p ≤ a * q + 1 → ∃ θ : Gen (waveFamily G.F (v p) (γ p)) G.F.core,
      θ.1 = moveTuple G.F (v p) 0 (G.F.band G.F.μ (L p (r + (min p (a * q) : ℕ)) 0, 0)) := by
    intro p hp
    rcases Nat.lt_or_eq_of_le hp with hlt | rfl
    · have D := h.step p (Nat.lt_succ_iff.1 hlt)
      exact D.lower.exists_seamCorner D.waves.small (fun e => D.waves.det_ne (by simp [e]))
        D.preconnected _
    · have D := h.step (a * q) le_rfl
      exact D.upper.exists_seamCorner D.waves.small' (fun e => D.waves.det_ne (by simp [e]))
        D.preconnected' _
  have : ∀ p, ∃ θ : Gen (waveFamily G.F (v p) (γ p)) G.F.core, p ≤ a * q + 1 →
      θ.1 = moveTuple G.F (v p) 0 (G.F.band G.F.μ (L p (r + (min p (a * q) : ℕ)) 0, 0)) := by
    intro p
    rcases le_or_gt p (a * q + 1) with hp | hp
    · exact (key p hp).imp fun _ e _ => e
    · obtain ⟨θ, -⟩ := key (a * q + 1) le_rfl
      obtain ⟨hv, hγ⟩ := htop p hp.le
      rw [hv, hγ]
      exact ⟨θ, fun hp' => absurd hp' hp.not_ge⟩
  choose θ hθ using this
  exact ⟨θ, hθ⟩

/-- The tops of a corner. -/
private theorem topPoint_mem_moveTuple {u : ℝ × ℝ} {p : G.S}
    {x : SymmetricProductSpace G.S (G.t + 1)} (hx : x = moveTuple G.F u 0 p) (k : Fin (G.t + 1))
    (hk : k ≠ G.F.μ) : Isotopy.topPoint G.F.band u 0 k ∈ SymmetricProductSpace.points x := by
  rw [hx, points_moveTuple]
  exact Multiset.mem_cons_of_mem
    (Multiset.mem_map.2 ⟨k, Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩, rfl⟩)

variable (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))

include ho in
/-- The periodic domains at `z` of the lower family of a step vanish. -/
private theorem periodic_null (hz : T.IsZeroFramed)
    (hm : |n| < q * m) {d : ℤ} {r' : ℤ} {l₁ h₁ l₂ h₂ b' b₀ : ℝ} {L' L₀ : ℤ → ℝ → ℝ}
    {v' v₀ : ℝ × ℝ} {γ' γ₀ : Circle → G.S}
    (D : IsStepSystem T G.φT (Diag.level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q (n + q * m) G.ε b' b₀
      G.η L' L₀ v' v₀ γ' γ₀ d r' l₁ h₁ l₂ h₂)
    (hfree' : ∀ j (x : ℝ), |x| ≤ 1 / 4 → G.F.s₀ ≠ L' j x)
    (hfree : ∀ j (x : ℝ), |x| ≤ 1 / 4 → G.F.s₀ ≠ L₀ j x) (f : G.S → ℤ)
    (hf : IsPeriodicDomain univ (circleSet G.F.lower) (circleSet (waveFamily G.F v₀ γ₀))
      (range fun _ : Fin 1 => G.F.zPoint) f) :
    ∀ u ∉ circleSet G.F.lower ∪ circleSet (waveFamily G.F v₀ γ₀), f u = 0 := by
  obtain ⟨M, _, _, _, oM, hM⟩ := Manifold3.exists_isOrientedDehnSurgery_sphere T ho
    (p := fun _ => n + q * m) (q := fun _ => (q : ℤ)) fun _ => D.lower.strands.coprime.symm
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hn : n + q * (m : ℤ) ≠ 0 := by
    have := neg_abs_le n
    omega
  have := hM.1
  exact D.periodic_null G.isCollar G.isTunnel G.isHandlebody G.oS_eq G.preserves hM hn hz hfree'
    hfree f hf

variable {B : Set G.S} {V : Set (SymmetricProductSpace G.S (G.t + 1))}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : G.S => TangentSpace 𝓘(ℝ, ℂ) p}

include ho in
/-- **The seam.**  On data common to the steps and to the twisted curve at the top, with unit
products of the moves and injective moves back, for generic paths near the complex structure and
generic families every map with the counts of the level from the class `-t` at the bottom is
bijective on the homology of the hook, for every shift `κ` of the Alexander grading. -/
theorem exists_generic_bijective [Fact (1 ≤ (3 : ℝ≥0∞))] [NeZero m]
    (h : G.IsSeamChain m a c ξ r v γ b L) (hz : T.IsZeroFramed) (hm : |n| < q * m) (ham : a < m)
    (hc₁ : c - (a * q : ℕ) * ξ - ξ < 0) (hc₁' : -(c - (a * q : ℕ) * ξ - ξ) ≤ G.ε / 2)
    {Hb H : Fin (G.t + 1) → ℝ → ℝ} {M : Fin (G.t + 1) → ℝ × ℝ → ℝ} {R : ℝ × ℝ → ℝ}
    (hW : IsWindingData (G.F.band G.F.μ) G.F.lower G.F.core G.F.longFamily (G.F.level G.F.μ)
      G.F.μ G.F.s₀ (fun _ => id) G.F.map Hb H)
    (hM : G.F.IsBandLifts Hb M)
    (hR : IsGapLift T (Diag.level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ G.η (M G.F.μ) R)
    {Hw₀ Hw₁ : ℝ → ℝ}
    (hHw₀ : IsFractionalLift G.F G.a₀ G.δ₀ q (n + q * m) G.ε (b 0) (L 0) (γ 0) (M G.F.μ) R Hw₀)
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
          h₀₁ h₁₂ h₀₂ θ) :
    ∃ θ₀ : Gen (waveFamily G.F (v 0) (γ 0)) G.F.core,
      θ₀.1 = moveTuple G.F (v 0) 0 (G.F.band G.F.μ (L 0 r 0, 0)) ∧
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace G.S (G.t + 1))),
      ∃ G₁ G₂ G₃ : ℕ × Fin 3 → _,
      (∀ i, HoldsForGenericPath (h₁ 0 (Nat.zero_le _)) (G₁ i)) ∧
      (∀ i, HoldsForGenericPath (h₂ 0 (Nat.zero_le _)) (G₂ i)) ∧
      (∀ i, HoldsForGenericPath h₃ (G₃ i)) ∧ ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O,
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₁ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₂ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₃ →
        (∀ i, G₁ i J₁) → (∀ i, G₂ i J₂) → (∀ i, G₃ i J₃) →
        ∃ F : Bool → _,
          (∀ β, HoldsForGenericTriangleFamily (range ∘ G.F.lower)
            (range ∘ waveFamily G.F (v 0) (γ 0)) (range ∘ G.F.core) B V g J₁ J₂ J₃ (F β)) ∧
          ∀ K', (∀ β, F β K') → ∀ {C : KnotComplex (Gen G.F.lower G.F.core)} {κ : ℤ},
            (∀ w, C.alexander w = G.F.coreGrading Hb w.1 + κ) →
            C.differential = minusDifferential (range ∘ G.F.lower) (range ∘ G.F.core)
              (fun _ : Fin 1 => G.F.wPoint) J₃ →
            ∀ {f : ({x : Gen G.F.lower (waveFamily G.F (v 0) (γ 0)) //
                chainLabel G.F q (n + q * m).natAbs M v γ (fun _ => Hw₀) (seamShift q a) 0 x.1 ∈
                  ({((-t : ℤ) : ZMod (n + q * m).natAbs)} : Set (ZMod (n + q * m).natAbs))} →₀ FU)
                  →ₗ[FU] (Gen G.F.lower G.F.core →₀ FU)}
              {δU : ({x : Gen G.F.lower (waveFamily G.F (v 0) (γ 0)) //
                chainLabel G.F q (n + q * m).natAbs M v γ (fun _ => Hw₀) (seamShift q a) 0 x.1 ∈
                  ({((-t : ℤ) : ZMod (n + q * m).natAbs)} : Set (ZMod (n + q * m).natAbs))} →₀ FU)
                  →ₗ[FU] ({x : Gen G.F.lower (waveFamily G.F (v 0) (γ 0)) //
                chainLabel G.F q (n + q * m).natAbs M v γ (fun _ => Hw₀) (seamShift q a) 0 x.1 ∈
                  ({((-t : ℤ) : ZMod (n + q * m).natAbs)} : Set (ZMod (n + q * m).natAbs))} →₀ FU)},
            (∀ x y (j : ℕ), (δU (single x 1) y).coeff (single 0 j) =
              DiscLevels.count G.F.lower (waveFamily G.F (v 0) (γ 0)) G.F.wPoint J₁ x.1 y.1 j) →
            ∀ (hlev : HasLevelLE f C.alexander (t / q + κ)) (hfd : f ∘ₗ δU = C.differential ∘ₗ f),
            (∀ x w (j : ℕ), (f (single x 1) w).coeff (single 0 j) =
              (Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ G.F.lower)
                  (range ∘ waveFamily G.F (v 0) (γ 0)) (range ∘ G.F.core) K'
                  (LevelTriangles.selection (range ∘ G.F.lower)
                    (range ∘ waveFamily G.F (v 0) (γ 0)) (range ∘ G.F.core) G.F.wPoint G.F.zPoint
                    (G.F.coreGrading Hb) (t / q)) x.1.1 θ₀.1 w.1 //
                IsTriangleMultiplicity G.F.wPoint u.1.1.1 (j : ℤ)} : ZMod 2)) →
            Bijective (homologyMap (hookPart f C.alexander (t / q + κ))
              (hookPart_comm hlev hfd)) := by
  obtain ⟨hδ, hαδ, hδβ, hδδ⟩ : (∀ p ≤ a * q + 1, IsCurveFamily (waveFamily G.F (v p) (γ p))) ∧
      _ ∧ _ ∧ _ := ⟨fun p hp => h.isCurveFamily hp, h.crosses_families⟩
  obtain ⟨hw, hzf⟩ := h.points_notMem_range
  obtain ⟨θ, hθ⟩ := h.exists_seamCorners htopcut
  have hε := G.width_pos
  -- lifts and labels
  obtain ⟨Hw', hHwP', hHw'⟩ := exists_chainLifts hM hR hε (P := a * q + 1) (Hw₁ := Hw₁)
    (fun p hp => h.system hp.le) (fun p hp => h.near p hp.le)
    (by rw [h.base_top, h.level_top, h.curve_top]; exact hHw₁)
  let Hw : ℕ → ℝ → ℝ := fun p => if p = 0 then Hw₀ else Hw' p
  have hHwP : Hw (a * q + 1) = Hw₁ := hHwP'
  have hHw : ∀ p ≤ a * q + 1, IsFractionalLift G.F G.a₀ G.δ₀ q (n + q * m) G.ε (b p) (L p) (γ p)
      (M G.F.μ) R (Hw p) := fun p hp => by
    rcases p with _ | p
    exacts [hHw₀, hHw' _ hp]
  revert E hE
  rw [← h.curve_top, ← hHwP]
  intro E hE
  obtain ⟨E', hE'⟩ := exists_chainClass (F := G.F) (v := v) (γ := γ) (Hw := Hw)
    (d := seamShift q a) (p := a * q + 1) (N := (n + q * m).natAbs) (t := t) hW hM h.wave_top
    (sum_seamShift q a) (τ := fun w => largeTuple G.F.μ G.a₀ G.δ₀ q (n + q * m)
      (twistLevel q n m a G.ε (G.b + (c - (a * q : ℕ) * ξ - ξ))) G.F.s₀
      (torusParam G.F.core w.1) (generatorStrand G.F q a Hb t w))
    E hE
  have hfacts := Plus.hasPlusTriangleFacts
  have I := MinusParity.systemInputs
  have hι := G.isEmbedding
  refine ⟨θ 0, by simpa using hθ 0 (Nat.zero_le _), ?_⟩
  refine Exists.imp (fun O h' => ⟨h'.1, ?_⟩) (exists_generic_bijective_of_chain
    (α := G.F.lower) (β := G.F.core) (δ := fun p => waveFamily G.F (v p) (γ p))
    (P := a * q + 1) (N := N) (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) (θ := θ)
    (A := G.F.coreGrading Hb) (s := t / q) (l := ((-t : ℤ) : ZMod (n + q * m).natAbs))
    (lab := fun p x => chainLabel G.F q (n + q * m).natAbs M v γ Hw (seamShift q a) p x.1)
    ((h.step 0 (Nat.zero_le _)).isCurveFamily 0) ((h.step 0 (Nat.zero_le _)).isCurveFamily 3)
    ((h.step 0 (Nat.zero_le _)).crosses 0 3 (by decide)) hδ hαδ hδβ hδδ hw hzf (Nat.succ_pos _)
    hN0 hN (fun p hp x y ψ => chainLabel_eq_of_disc hM (hHw p hp) (hδ p hp) ψ)
    (fun p hp x y z ψ => (chainLabel_of_triangle (h.step p (Nat.lt_succ_iff.1 hp)) hM
      (hHw _ hp) (hHw p hp.le) x y z ψ))
    (fun p hp x y z ψ => (chainLabel_of_triangle_symm (h.step p (Nat.lt_succ_iff.1 hp)) hM
      (hHw _ hp) (hHw p hp.le) x y z ψ))
    (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_) ?_)
  · obtain ⟨G₁, G₂, G₃, hG₁, hG₂, hG₃, hres⟩ := h'.2
    refine ⟨G₁, G₂, G₃, hG₁, hG₂, hG₃, fun J₁ o₁ J₂ o₂ J₃ o₃ p₁ p₂ p₃ g₁ g₂ g₃ => ?_⟩
    obtain ⟨F, hF, hK⟩ := hres J₁ o₁ J₂ o₂ J₃ o₃ p₁ p₂ p₃ g₁ g₂ g₃
    refine ⟨F, hF, fun K' hK' C κ hA hC f δU hδU hlev hfd hf => ?_⟩
    exact bijective_hookPart_add hA hlev hfd fun C₀ hd hA₀ hlev₀ hfd₀ =>
      hK K' hK' (C := C₀) hA₀ (hd.trans hC) hδU hlev₀ hfd₀ hf
  · -- counts
    rcases Nat.lt_or_eq_of_le hp with hlt | rfl
    · have hp' := Nat.lt_succ_iff.1 hlt
      obtain ⟨Δ, hB, hV, hg⟩ := hΔ p hp'
      obtain ⟨G₁, G₂, G₃, g₁, g₂, g₃, hG⟩ := (h.step p hp').exists_seamCounts
        (exists_nearlySymmetric Δ hB hV hg) (h.radius_ne _ (Nat.succ_le_succ hp'))
        (h.radius_ne p hp) hε (h.near p hp) hι (h.admissible p hp') Δ hB hV hg
        (periodic_null ho hz hm (h.step p hp') (h.radius_ne _ (Nat.succ_le_succ hp'))
          (h.radius_ne p hp)) (G.periodic_null_cores ho) hW
        (topPoint_mem_moveTuple (hθ p hp)) (t / q)
      exact ⟨G₁, G₂, G₃, g₁, g₂, g₃, fun J₁ J₂ J₃ _ _ _ => hG J₁ J₂ J₃⟩
    · obtain ⟨Δ, hB, hV, hg⟩ := hΔ' (a * q) le_rfl
      obtain ⟨G₁, G₂, G₃, g₁, g₂, g₃, hG⟩ := (h.step _ le_rfl).symm.exists_seamCounts
        (exists_nearlySymmetric Δ hB hV hg) (h.radius_ne _ (Nat.le_succ _))
        (h.radius_ne _ le_rfl) hε (h.near _ le_rfl) hι (h.admissible_symm le_rfl) Δ hB hV hg
        (periodic_null ho hz hm (h.step _ le_rfl).symm (h.radius_ne _ (Nat.le_succ _))
          (h.radius_ne _ le_rfl)) (G.periodic_null_cores ho) hW
        (topPoint_mem_moveTuple (hθ _ le_rfl)) (t / q)
      exact ⟨G₁, G₂, G₃, g₁, g₂, g₃, fun J₁ J₂ J₃ _ _ _ => hG J₁ J₂ J₃⟩
  · -- the move
    have hp' := Nat.lt_succ_iff.1 hp
    obtain ⟨Δ, hB, hV, hg⟩ := hΔ p hp'
    have hns := exists_nearlySymmetric Δ hB hV hg
    have he : r + ((min (p + 1) (a * q) : ℕ) : ℤ) = r + p + seamShift q a p := by
      unfold seamShift
      split_ifs <;> omega
    obtain ⟨μ, hμ⟩ := h.exists_product ho hp' hns Δ hB hV hg I
      (moveInputs_of_triangles fun _ Δ' _ => Δ'.holdsForGenericPaths_triangleFacts)
      (θ' := θ (p + 1)) (θ'' := θ p) (by rw [hθ _ hp, he])
      (by simpa [min_eq_left hp'] using hθ p hp.le)
    exact (h.step p hp').exists_seamForward hns
      ((h.step p hp').radius_notMem G.radius_notMem_level
        (fun x hx j => (h.radius_ne _ hp j x (abs_le.2 hx)).symm)
        fun x hx j => (h.radius_ne p hp.le j x (abs_le.2 hx)).symm)
      (h.admissible p hp') Δ hB hV hg I hfacts (hμ N)
  · -- the move back
    have hp' := Nat.lt_succ_iff.1 hp
    obtain ⟨Δ, hB, hV, hg⟩ := hΔ' p hp'
    have hns := exists_nearlySymmetric Δ hB hV hg
    obtain ⟨μ, hμ⟩ := hinj p hp' (h₁ p hp.le) (hns 1 2) (h₁ (p + 1) hp)
    exact (h.step p hp').symm.exists_seamBack
      ((h.step p hp').symm.radius_notMem G.radius_notMem_level
        (fun x hx j => (h.radius_ne p hp.le j x (abs_le.2 hx)).symm)
        fun x hx j => (h.radius_ne _ hp j x (abs_le.2 hx)).symm)
      (h.admissible_symm hp') Δ hB hV hg I hfacts hN0 hμ
  · -- the top
    refine G.exists_seamEnd ho hc₁ hc₁' ham hm hM hHw₁ hx₀ hcut hrange hk h.waveFamily_top
      (fun x y ψ => chainLabel_eq_of_disc hM (hHw _ le_rfl) (hδ _ le_rfl) ψ) E'
      (fun w => ?_) ?_ Δp hBp hVp hgp (h₁ _ le_rfl) (h₂ _ le_rfl) h₃
    · simpa only [h.curve_top] using hE' w
    · rw [hθ _ le_rfl, min_eq_right (Nat.le_succ _), hr, h.wave_top, h.level_top]
      exact (G.system _ hc₁ hc₁' m a ham hm).moveTuple_eq_spiral k

end IsSeamChain

end SurgeryGeometry

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
