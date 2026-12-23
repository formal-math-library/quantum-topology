/-
The hooks of the labels below the bound of a level.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.LevelNumbers
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SeamHook

/-!
# The hooks of the labels below the bound

For the numbers of a level each label below the upper bound has on its seam, with as many turns as
the left side, a strand at the top away from both ends of the window.  So on common data of one seam
for each residue, for generic paths near the complex structure and generic families, every such
label's maps with the counts of its level are bijective on the homology of the hook.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.moveTuple_eq_secondCorner`: the corner of a residue at
  the bottom of a seam.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_levelHookLow`: the hooks.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Filter Function Metric Manifold Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted
  HeegaardFloer KnotFloer Finsupp
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
@[reducible] private def FU : Type := MvPolynomial (Fin 1) (ZMod 2)

/-- **The corner of a residue at the bottom of a seam**: strands whose indices differ by a multiple
of `q` pass the same point of the core. -/
theorem IsTwistedSystem.moveTuple_eq_secondCorner {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1} {t₀ : ℕ} {T : Knot.Tube K}
    {φT : Fin t₀ → E3 → Y} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {ι : S → Y} {F : WindingFrame S (t₀ + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ}
    {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}
    (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ) (hq : 0 < q) (k : Fin q) (l : ℤ) :
    moveTuple F (1 / 4, 0) 0
        (F.band F.μ (twistLevel q n m a ε (b + c) ((k : ℕ) + l * q) 0, 0)) =
      (D.secondCorner k).1 := by
  refine Eq.trans ?_ (D.moveTuple_eq_spiral k)
  rw [twistLevel_middle ⟨by norm_num, by norm_num⟩, twistLevel_middle ⟨by norm_num, by norm_num⟩,
    slotLevel_add_mul hq, ← F.core_exp, ← F.core_exp]
  congr 2
  rw [Circle.exp_eq_exp]
  exact ⟨l, by ring⟩

namespace SurgeryGeometry

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {q : ℕ} {n : ℤ} (G : SurgeryGeometry T q n)

/-- **The hooks of the labels below the bound**: one lower bound of the room serves all levels. -/
theorem exists_levelHookLow [Fact (1 ≤ (3 : ℝ≥0∞))]
    (ho : T.PreservesOrientation (Manifold.sphereOrientation 3)) (hz : T.IsZeroFramed)
    {Hb H : Fin (G.t + 1) → ℝ → ℝ} {M : Fin (G.t + 1) → ℝ × ℝ → ℝ} {R : ℝ × ℝ → ℝ}
    (hW : IsWindingData (G.F.band G.F.μ) G.F.lower G.F.core G.F.longFamily (G.F.level G.F.μ)
      G.F.μ G.F.s₀ (fun _ => id) G.F.map Hb H)
    (hM : G.F.IsBandLifts Hb M)
    (hR : IsGapLift T (Diag.level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ G.η (M G.F.μ) R) :
    ∃ Bw : ℤ, ∀ {κ Cb Kj W' : ℤ} {Bs : ℕ → ℤ} {N₁ : ℕ} (ν : LevelNumbers q n κ Cb Kj W' Bs N₁)
      [NeZero ν.m], Bw ≤ W' →
    ∀ {c ξ : ℝ} (hc : c < 0) (hc' : -c ≤ G.ε / 2) (hnm : |n| < q * ν.m)
      (hc₁ : c - (ν.a * q : ℕ) * ξ - ξ < 0) (hc₁' : -(c - (ν.a * q : ℕ) * ξ - ξ) ≤ G.ε / 2)
      (ham : ν.a < ν.m)
      {v : Fin q → ℕ → ℝ × ℝ} {γ : Fin q → ℕ → Circle → G.S} {b : Fin q → ℕ → ℝ}
      {L : Fin q → ℕ → ℤ → ℝ → ℝ}
      (h : ∀ k : Fin q, G.IsSeamChain ν.m ν.a c ξ ((k : ℕ) - ((ν.a * q : ℕ) : ℤ)) (v k) (γ k)
        (b k) (L k))
      (_ : ∀ k p, ν.a * q + 1 ≤ p → v k p = v k (ν.a * q + 1) ∧ γ k p = γ k (ν.a * q + 1))
      {B : Set G.S} {V : Set (SymmetricProductSpace G.S (G.t + 1))}
      {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : G.S => TangentSpace 𝓘(ℝ, ℂ) p}
      -- the common data
      (_ : ∀ k, ∀ p ≤ ν.a * q + 1, ∃ J, IsNearlySymmetric (range ∘ G.F.lower)
        (range ∘ waveFamily G.F (v k p) (γ k p)) B V g J)
      (_ : ∀ k, ∀ p ≤ ν.a * q + 1, ∃ J, IsNearlySymmetric (range ∘ waveFamily G.F (v k p) (γ k p))
        (range ∘ G.F.core) B V g J)
      (_ : ∀ k p (hp : p ≤ ν.a * q), ∃ Δ : MultiAnalyticData (((h k).step p hp).quadruple
        G.F.wPoint fun i => ((h k).points_notMem hp i).1),
        Δ.marked = B ∧ Δ.nearDiagonal = V ∧ Δ.metric = g)
      (_ : ∀ k p (hp : p ≤ ν.a * q), ∃ Δ : MultiAnalyticData (((h k).step p hp).symm.quadruple
        G.F.wPoint (((h k).step p hp).symm.wPoint_notMem
          ((h k).radius_ne p (hp.trans (Nat.le_succ _)))
          ((h k).radius_ne (p + 1) (Nat.succ_le_succ hp)))),
        Δ.marked = B ∧ Δ.nearDiagonal = V ∧ Δ.metric = g)
      (Δp : MultiAnalyticData ((G.system _ hc₁ hc₁' ν.m ν.a ham hnm).quadruple G.p
        ((G.system _ hc₁ hc₁' ν.m ν.a ham hnm).base_notMem G.picture G.gap)))
      (_ : Δp.marked = B) (_ : Δp.nearDiagonal = V) (_ : Δp.metric = g)
      -- the moves back
      (_ : ∀ k, ∀ p ≤ ν.a * q, ∀ h₀₁ : ∃ J, IsNearlySymmetric (range ∘ G.F.lower)
          (range ∘ waveFamily G.F (v k p) (γ k p)) B V g J,
        ∀ h₁₂ : ∃ J, IsNearlySymmetric (range ∘ waveFamily G.F (v k p) (γ k p))
          (range ∘ waveFamily G.F (v k (p + 1)) (γ k (p + 1))) B V g J,
        ∀ h₀₂ : ∃ J, IsNearlySymmetric (range ∘ G.F.lower)
          (range ∘ waveFamily G.F (v k (p + 1)) (γ k (p + 1))) B V g J,
        ∃ θ : Gen (waveFamily G.F (v k p) (γ k p)) (waveFamily G.F (v k (p + 1)) (γ k (p + 1))),
          IsInjectiveTriangle (range ∘ G.F.lower) (range ∘ waveFamily G.F (v k p) (γ k p))
            (range ∘ waveFamily G.F (v k (p + 1)) (γ k (p + 1))) (fun _ : Fin 1 => G.F.wPoint) B V g
            h₀₁ h₁₂ h₀₂ θ)
      {H₀ : ℝ → ℝ} (_ : IsFractionalLift G.F G.a₀ G.δ₀ q (n + q * ν.m) G.ε (G.b + c)
        (twistLevel q n ν.m 0 G.ε (G.b + c)) (G.δ c ν.m 0) (M G.F.μ) R H₀)
      (h₁₀ : ∃ J, IsNearlySymmetric (range ∘ G.F.lower)
        (range ∘ fractionalFamily G.F (G.δ c ν.m 0)) B V g J)
      (h₂₀ : ∃ J, IsNearlySymmetric (range ∘ fractionalFamily G.F (G.δ c ν.m 0))
        (range ∘ G.F.core) B V g J)
      (h₃ : ∃ J, IsNearlySymmetric (range ∘ G.F.lower) (range ∘ G.F.core) B V g J),
    let I := {t : ℤ // t ∈ Ico ((n.natAbs : ℤ) * ν.aw) (n.natAbs * (ν.aw + (ν.k + n.sign))) ∧
      t < (n.natAbs : ℤ) * ν.hi}
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace G.S (G.t + 1))),
      ∃ G₁ G₂ G₃ : I × ℕ × Fin 3 → _,
      (∀ i, HoldsForGenericPath h₁₀ (G₁ i)) ∧ (∀ i, HoldsForGenericPath h₂₀ (G₂ i)) ∧
      (∀ i, HoldsForGenericPath h₃ (G₃ i)) ∧ ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O,
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₁ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₂ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₃ →
        (∀ i, G₁ i J₁) → (∀ i, G₂ i J₂) → (∀ i, G₃ i J₃) →
        ∃ F : I × Bool → _,
          (∀ β, HoldsForGenericTriangleFamily (range ∘ G.F.lower)
            (range ∘ fractionalFamily G.F (G.δ c ν.m 0)) (range ∘ G.F.core) B V g J₁ J₂ J₃
            (F β)) ∧
          ∀ K', (∀ β, F β K') → ∀ {C : KnotComplex (Gen G.F.lower G.F.core)},
            (∀ w, C.alexander w = G.F.coreGrading Hb w.1 + κ) →
            C.differential = minusDifferential (range ∘ G.F.lower) (range ∘ G.F.core)
              (fun _ : Fin 1 => G.F.wPoint) J₃ →
            ∀ {lab : Gen G.F.lower (fractionalFamily G.F (G.δ c ν.m 0)) → ℤ},
            (∀ x, lab x = levelLabel q (n + q * ν.m) ((n.natAbs : ℤ) * ν.aw - q * κ)
              (fractionalFamily G.F (G.δ c ν.m 0)) (familyLifts G.F M H₀) x.1 + q * κ) →
            ∀ t ∈ Ico ((n.natAbs : ℤ) * ν.aw) (n.natAbs * (ν.aw + (ν.k + n.sign))),
            t < (n.natAbs : ℤ) * ν.hi →
            ∀ {f : ({x // lab x = t} →₀ FU) →ₗ[FU] (Gen G.F.lower G.F.core →₀ FU)}
              {δU : ({x // lab x = t} →₀ FU) →ₗ[FU] ({x // lab x = t} →₀ FU)},
            (∀ x y (j : ℕ), (δU (single x 1) y).coeff (single 0 j) =
              DiscLevels.count G.F.lower (fractionalFamily G.F (G.δ c ν.m 0)) G.F.wPoint J₁
                x.1 y.1 j) →
            ∀ (hlev : HasLevelLE f C.alexander (t / q)) (hfd : f ∘ₗ δU = C.differential ∘ₗ f),
            (∀ r : Fin q, t % (q : ℤ) = ((r : ℕ) : ℤ) → ∀ x w (j : ℕ),
              (f (single x 1) w).coeff (single 0 j) =
              (Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ G.F.lower)
                  (range ∘ fractionalFamily G.F (G.δ c ν.m 0)) (range ∘ G.F.core) K'
                  (LevelTriangles.selection (range ∘ G.F.lower)
                    (range ∘ fractionalFamily G.F (G.δ c ν.m 0)) (range ∘ G.F.core) G.F.wPoint
                    G.F.zPoint (G.F.coreGrading Hb) (t / q - κ)) x.1.1
                  ((G.system c hc hc' ν.m 0 (Nat.pos_of_neZero ν.m) hnm).secondCorner r).1 w.1 //
                IsTriangleMultiplicity G.F.wPoint u.1.1.1 (j : ℤ)} : ZMod 2)) →
            Bijective (homologyMap (hookPart f C.alexander (t / q))
              (hookPart_comm hlev hfd)) := by
  obtain ⟨Bw, hBw⟩ := G.exists_windowData hW hM hR
  refine ⟨Bw, fun {κ Cb Kj W' Bs N₁} ν _ hBW {c ξ} hc hc' hnm hc₁ hc₁' ham {v γ b L} h htop {B V g}
    h₁ h₂ hΔ hΔ' Δp hBp hVp hgp hinj {H₀} hH₀ h₁₀ h₂₀ h₃ => ?_⟩
  intro I
  have hq : (0 : ℤ) < q := by exact_mod_cast G.q_pos
  obtain ⟨Hw₁, x₀, hHw₁, hx₀, hcut, hwin⟩ := hBw _ hc₁ hc₁' ν.m ν.a ham hnm
  have hN' : 0 < n + q * (ν.m : ℤ) := by linarith [neg_abs_le n]
  have hNc : ((n + q * (ν.m : ℤ)).natAbs : ℤ) = n + q * ν.m := Int.natAbs_of_nonneg hN'.le
  have hend : (n.natAbs : ℤ) * (ν.aw + (ν.k + n.sign)) =
      (n.natAbs : ℤ) * ν.aw + (n + q * ν.m) := by
    have h2 : (n.natAbs : ℤ) * ν.k = q * ν.m := by exact_mod_cast ν.size_eq.symm
    have h3 : (n.natAbs : ℤ) * n.sign = n := by rw [mul_comm, Int.sign_mul_natAbs]
    linear_combination h2 + h3
  have hqW : (q : ℤ) * Bw ≤ q * W' := mul_le_mul_of_nonneg_left hBW hq.le
  have hmem : ∀ o : I, (o.1 - q * κ) ∈ Ico ((n.natAbs : ℤ) * ν.aw - q * κ)
      ((n.natAbs : ℤ) * ν.aw - q * κ + (n + q * ν.m)) := fun o =>
    ⟨by linarith [o.2.1.1], by linarith [o.2.1.2]⟩
  choose hrange E hE using fun o : I => hwin _ (o.1 - q * κ) hNc
    (by linarith [ν.seam_low, o.2.1.1]) (by linarith [ν.seam_high, o.2.2])
  let ks : I → Fin q := fun o => ⟨(o.1 % q).toNat, by
    have := Int.emod_nonneg o.1 hq.ne'
    have := Int.emod_lt_of_pos o.1 hq
    omega⟩
  have hks : ∀ o : I, o.1 % (q : ℤ) = ((ks o : ℕ) : ℤ) := fun o =>
    (Int.toNat_of_nonneg (Int.emod_nonneg _ hq.ne')).symm
  have hfin : Finite (Gen G.F.lower G.F.core) :=
    (finite_generators ((h ⟨0, G.q_pos⟩).step 0 (Nat.zero_le _) |>.isCurveFamily 0)
      ((h ⟨0, G.q_pos⟩).step 0 (Nat.zero_le _) |>.isCurveFamily 3)
      ((h ⟨0, G.q_pos⟩).step 0 (Nat.zero_le _) |>.crosses 0 3 (by decide))).to_subtype
  choose N hN using fun o : I => (finite_range fun w : Gen G.F.lower G.F.core =>
    (G.F.coreGrading Hb w.1 - (o.1 - q * κ) / q).toNat).bddAbove
  choose θ₀ hθ₀ O hO G₁ G₂ G₃ hG₁ hG₂ hG₃ hhook using fun o : I =>
    (h (ks o)).exists_seamHook ho hz hnm ham hc₁ hc₁' hW hM hR hH₀ hHw₁ hx₀ hcut (hrange o)
      (by rw [Int.sub_mul_emod_self_left]; exact hks o) (sub_add_cancel _ _) (E o) (hE o) (htop _)
      (h₁ _) (h₂ _) h₃ (hΔ _) (hΔ' _) Δp hBp hVp hgp (N o).succ_pos
      (fun w => by exact_mod_cast Nat.lt_succ_of_le (hN o (mem_range_self w))) (hinj _) h₁₀ h₂₀
  have : Finite I := ((finite_Ico ((n.natAbs : ℤ) * ν.aw)
    (n.natAbs * (ν.aw + (ν.k + n.sign)))).subset fun t ht => ht.1).to_subtype
  refine ⟨⋂ o, O o, (iInter_mem).2 hO, fun i => G₁ i.1 i.2, fun i => G₂ i.1 i.2,
    fun i => G₃ i.1 i.2, fun i => hG₁ _ _, fun i => hG₂ _ _, fun i => hG₃ _ _,
    fun J₁ o₁ J₂ o₂ J₃ o₃ p₁ p₂ p₃ a₁ a₂ a₃ => ?_⟩
  choose F hF hK using fun o => hhook o J₁ (mem_iInter.1 o₁ o) J₂ (mem_iInter.1 o₂ o) J₃
    (mem_iInter.1 o₃ o) p₁ p₂ p₃ (fun i => a₁ (o, i)) (fun i => a₂ (o, i)) (fun i => a₃ (o, i))
  refine ⟨fun β => F β.1 β.2, fun β => hF _ _,
    fun K' hK' C hA hC lab hlab t ht htN f δU hδU => ?_⟩
  let o : I := ⟨t, ht, htN⟩
  have hl : ∀ x, lab x = t ↔ (q : ZMod (n + q * ν.m).natAbs) *
      surgeryLabel (n + q * ν.m).natAbs (fractionalFamily G.F (G.δ c ν.m 0))
        (familyLifts G.F M H₀) x.1 = ((-(t - q * κ) : ℤ) : ZMod (n + q * ν.m).natAbs) := fun x => by
    rw [hlab, ← eq_sub_iff_add_eq, levelLabel_eq_iff hN' (hmem o)]
  have e : (t - q * κ) / q + κ = t / q := by
    rw [Int.sub_mul_ediv_left _ _ hq.ne', sub_add_cancel]
  intro hlev hfd hf
  have hθ : θ₀ o = (G.system c hc hc' ν.m 0 (Nat.pos_of_neZero ν.m) hnm).secondCorner (ks o) :=
    Subtype.ext <| by
      rw [hθ₀ o, ← (G.system c hc hc' ν.m 0 (Nat.pos_of_neZero ν.m) hnm).moveTuple_eq_secondCorner
        G.q_pos (ks o) (-ν.a)]
      push_cast
      ring_nf
  have := hK o K' (fun β => hK' (o, β)) hA hC lab t hl (f := f) hδU
  revert hlev this
  rw [← e]
  intro hlev this
  refine this hlev hfd fun x w j => ?_
  rw [hf (ks o) (hks o) x w j, eq_sub_of_add_eq e, hθ]

end SurgeryGeometry

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
