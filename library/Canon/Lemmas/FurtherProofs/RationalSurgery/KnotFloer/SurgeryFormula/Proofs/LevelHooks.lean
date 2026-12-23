/-
The hooks of all labels of a level at the bottom of the seams.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.LevelHook
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.LevelHookLow

/-!
# The hooks of a level

For the numbers of a level the labels from the upper bound on lie at the bottom of the seams as
far from both ends of the window as the hook of a label asks, and the labels below it have their
hooks from the seams.  So for generic paths near the complex structure every generic set of
families on the triple without left turns meets those at which all maps of the classes of the
level are bijective on the hook above the bound and on its homology below it.

## Main results

* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_levelHooks`: the hooks.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Filter Function Metric Manifold Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted
  HeegaardFloer KnotFloer Finsupp
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SurgeryGeometry

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
@[reducible] private def FU : Type := MvPolynomial (Fin 1) (ZMod 2)

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {q : ℕ} {n : ℤ} (G : SurgeryGeometry T q n)

/-- **The hooks of a level**: one lower bound of the room serves all levels, and one generic
choice of paths and families all labels. -/
theorem exists_levelHooks [Fact (1 ≤ (3 : ℝ≥0∞))]
    (ho : T.PreservesOrientation (Manifold.sphereOrientation 3)) (hz : T.IsZeroFramed)
    {Hb H : Fin (G.t + 1) → ℝ → ℝ} {M : Fin (G.t + 1) → ℝ × ℝ → ℝ} {R : ℝ × ℝ → ℝ}
    (hW : IsWindingData (G.F.band G.F.μ) G.F.lower G.F.core G.F.longFamily (G.F.level G.F.μ)
      G.F.μ G.F.s₀ (fun _ => id) G.F.map Hb H)
    (hM : G.F.IsBandLifts Hb M)
    (hR : IsGapLift T (Diag.level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ G.η (M G.F.μ) R)
    (hH : ∀ Hw, update H G.F.μ Hw = familyLifts G.F M Hw) :
    ∃ Bw : ℤ, ∀ {κ Cb Kj W' : ℤ} {Bs : ℕ → ℤ} {N₁ : ℕ} (ν : LevelNumbers q n κ Cb Kj W' Bs N₁)
      [NeZero ν.m], Bw ≤ W' → 0 ≤ Cb → 0 ≤ Bs ν.N →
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
      (h₃ : ∃ J, IsNearlySymmetric (range ∘ G.F.lower) (range ∘ G.F.core) B V g J)
      (Δ₀ : MultiAnalyticData ((G.system c hc hc' ν.m 0 (Nat.pos_of_neZero ν.m) hnm).quadruple G.p
        ((G.system c hc hc' ν.m 0 (Nat.pos_of_neZero ν.m) hnm).base_notMem G.picture G.gap)))
      (_ : Δ₀.marked = B) (_ : Δ₀.nearDiagonal = V) (_ : Δ₀.metric = g),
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
        ∀ P, HoldsForGenericTriangleFamily (range ∘ G.F.lower)
          (range ∘ fractionalFamily G.F (G.δ c ν.m 0)) (range ∘ G.F.core) B V g J₁ J₂ J₃ P →
        ∃ K', P K' ∧ ∀ {C : KnotComplex (Gen G.F.lower G.F.core)},
          (∀ w, C.alexander w = G.F.coreGrading Hb w.1 + κ) →
          C.differential = minusDifferential (range ∘ G.F.lower) (range ∘ G.F.core)
            (fun _ : Fin 1 => G.F.wPoint) J₃ →
          ∀ {lab : Gen G.F.lower (fractionalFamily G.F (G.δ c ν.m 0)) → ℤ},
          (∀ x, lab x = levelLabel q (n + q * ν.m) ((n.natAbs : ℤ) * ν.aw - q * κ)
            (fractionalFamily G.F (G.δ c ν.m 0)) (familyLifts G.F M H₀) x.1 + q * κ) →
          ∀ {Ψ : ∀ t, ({x // lab x = t} →₀ FU) →ₗ[FU] (Gen G.F.lower G.F.core →₀ FU)}
            {δU : ∀ t, ({x // lab x = t} →₀ FU) →ₗ[FU] ({x // lab x = t} →₀ FU)},
          (∀ t (x y : {x // lab x = t}) (j : ℕ),
            DiscLevels.count G.F.lower (fractionalFamily G.F (G.δ c ν.m 0)) G.F.wPoint J₁
              x.1 y.1 j = (δU t (single x 1) y).coeff (single 0 j)) →
          (∀ t ∈ Ico ((n.natAbs : ℤ) * ν.aw) (n.natAbs * (ν.aw + (ν.k + n.sign))), ∀ r : Fin q,
            t % (q : ℤ) = ((r : ℕ) : ℤ) →
            LevelTriangles.HasCounts (range ∘ G.F.lower)
              (range ∘ fractionalFamily G.F (G.δ c ν.m 0)) (range ∘ G.F.core) G.F.wPoint G.F.zPoint
              (G.F.coreGrading Hb) (t / q - κ) J₁ J₂ J₃ K'
              ((G.system c hc hc' ν.m 0 (Nat.pos_of_neZero ν.m) hnm).secondCorner r)) →
          (∀ t (r : Fin q), t % (q : ℤ) = ((r : ℕ) : ℤ) → ∀ x w (j : ℕ),
            (Ψ t (single x 1) w).coeff (single 0 j) =
              (Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ G.F.lower)
                  (range ∘ fractionalFamily G.F (G.δ c ν.m 0)) (range ∘ G.F.core) K'
                  (LevelTriangles.selection (range ∘ G.F.lower)
                    (range ∘ fractionalFamily G.F (G.δ c ν.m 0)) (range ∘ G.F.core) G.F.wPoint
                    G.F.zPoint (G.F.coreGrading Hb) (t / q - κ)) x.1.1
                  ((G.system c hc hc' ν.m 0 (Nat.pos_of_neZero ν.m) hnm).secondCorner r).1 w.1 //
                IsTriangleMultiplicity G.F.wPoint u.1.1.1 (j : ℤ)} : ZMod 2)) →
          ∀ (hlev : ∀ t, HasLevelLE (Ψ t) C.alexander (t / q))
            (hfd : ∀ t, Ψ t ∘ₗ δU t = C.differential ∘ₗ Ψ t),
          (∀ t ∈ Ico ((n.natAbs : ℤ) * ν.aw) (n.natAbs * (ν.aw + (ν.k + n.sign))),
            (n.natAbs : ℤ) * ν.hi ≤ t → Bijective (hookPart (Ψ t) C.alexander (t / q))) ∧
          ∀ t ∈ Ico ((n.natAbs : ℤ) * ν.aw) (n.natAbs * (ν.aw + (ν.k + n.sign))),
            t < (n.natAbs : ℤ) * ν.hi → Bijective (homologyMap (hookPart (Ψ t) C.alexander (t / q))
              (hookPart_comm (hlev t) (hfd t))) := by
  obtain ⟨B₁, hlow⟩ := G.exists_levelHookLow ho hz hW hM hR
  obtain ⟨B₂, hhigh⟩ := G.exists_meetsGeneric_levelHook hW hM hR hH ho
  refine ⟨max (max B₁ B₂) 0, fun {κ Cb Kj W' Bs N₁} ν _ hBW hCb hBN {c ξ} hc hc' hnm hc₁ hc₁' ham
    {v γ b L} h htop {B V g} h₁ h₂ hΔ hΔ' Δp hBp hVp hgp hinj {H₀} hH₀ h₁₀ h₂₀ h₃ Δ₀ hB₀ hV₀
    hg₀ => ?_⟩
  intro I
  obtain ⟨O₁, hO₁, G₁, G₂, G₃, hG₁, hG₂, hG₃, hhom⟩ := hlow ν
    ((le_max_left _ _).trans ((le_max_left _ _).trans hBW)) hc hc' hnm hc₁ hc₁' ham h htop h₁ h₂
    hΔ hΔ' Δp hBp hVp hgp hinj hH₀ h₁₀ h₂₀ h₃
  -- only one system of data in what `subst` carries along, else the kernel compares the two
  clear hBp hVp hgp hΔ hΔ' hinj
  subst hB₀ hV₀ hg₀
  have hW' : 0 ≤ W' := (le_max_right _ _).trans hBW
  have hB₂ : B₂ ≤ W' := (le_max_right _ _).trans ((le_max_left _ _).trans hBW)
  have hq : (1 : ℤ) ≤ q := by exact_mod_cast G.q_pos
  have hqW : W' ≤ q * W' := le_mul_of_one_le_left hW' hq
  have hpos : 0 < (q : ℤ) * (Bs ν.N + 3 * |n| + Cb + 1) := by positivity
  have hneg : (0 : ℤ) ≤ q * (1 + Bs ν.N + Cb) := by positivity
  have hN : 0 < n + q * (ν.m : ℤ) := by linarith [neg_abs_le n]
  have hend : (n.natAbs : ℤ) * (ν.aw + (ν.k + n.sign)) =
      (n.natAbs : ℤ) * ν.aw + (n + q * ν.m) := by
    have h2 : (n.natAbs : ℤ) * ν.k = q * ν.m := by exact_mod_cast ν.size_eq.symm
    have h3 : (n.natAbs : ℤ) * n.sign = n := by rw [mul_comm, Int.sign_mul_natAbs]
    linear_combination h2 + h3
  let top : Finset ℤ := (Finset.Ico ((n.natAbs : ℤ) * ν.hi)
    (n.natAbs * (ν.aw + (ν.k + n.sign)))).image (· - q * κ)
  obtain ⟨O₂, hO₂, hmeet⟩ := hhigh c hc hc' ν.m 0 (Nat.pos_of_neZero ν.m) hnm Δ₀ top (fun l hl => by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hl
    rw [Finset.mem_Ico] at ht
    have := ν.wide_high
    have := ν.low_room
    have := ν.wide_low
    push_cast
    constructor <;> linarith [ht.1, ht.2, le_abs_self n, abs_nonneg n]) H₀ hH₀
  refine ⟨O₁ ∩ O₂, inter_mem hO₁ hO₂, G₁, G₂, G₃, hG₁, hG₂, hG₃,
    fun J₁ o₁ J₂ o₂ J₃ o₃ p₁ p₂ p₃ a₁ a₂ a₃ P hP => ?_⟩
  obtain ⟨F, hF, hK⟩ := hhom J₁ o₁.1 J₂ o₂.1 J₃ o₃.1 p₁ p₂ p₃ a₁ a₂ a₃
  have : Finite I := ((finite_Ico ((n.natAbs : ℤ) * ν.aw)
    (n.natAbs * (ν.aw + (ν.k + n.sign)))).subset fun t ht => ht.1).to_subtype
  obtain ⟨J₀, hJ₀⟩ := Δ₀.exists_isNearlySymmetric
  obtain ⟨K', hK', hhook⟩ := hmeet J₁ o₁.2 J₂ o₂.2 J₃ o₃.2 p₁ p₂ p₃ _
    (holdsForGenericTriangleFamily_forall (hJ₀ 0 2).1 (hJ₀ 2 3).1 p₁ p₂ p₃
      (P := fun o : Option (I × Bool) => o.elim P F) (Option.forall.2 ⟨hP, hF⟩))
  refine ⟨K', hK' none, fun {C} hA hC {lab} hlab {Ψ δU} hδ hcnt hΨ hlev hfd => ⟨fun t ht hhi => ?_,
    fun t ht hhi => hK K' (fun β => hK' (some β)) hA hC hlab t ht hhi
      (fun x y j => (hδ t x y j).symm) (hlev t) (hfd t) (hΨ t)⟩⟩
  set r : Fin q := ⟨(t % q).toNat, by
    have := Int.emod_nonneg t (show (q : ℤ) ≠ 0 by omega)
    have := Int.emod_lt_of_pos t (show (0 : ℤ) < q by omega)
    omega⟩
  have hr : t % (q : ℤ) = ((r : ℕ) : ℤ) :=
    (Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))).symm
  have e : (t - q * κ) / q = t / q - κ := Int.sub_mul_ediv_left _ _ (by omega)
  have hl : ∀ x, lab x = t ↔ (q : ZMod (n + q * ν.m).natAbs) *
      surgeryLabel (n + q * ν.m).natAbs (fractionalFamily G.F (G.δ c ν.m 0))
        (familyLifts G.F M H₀) x.1 =
      ((-(q * ((0 : ℕ) : ℤ) + (t - q * κ)) : ℤ) : ZMod (n + q * ν.m).natAbs) := fun x => by
    rw [hlab, ← eq_sub_iff_add_eq, levelLabel_eq_iff hN ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    simp
  have := hhook (t - q * κ)
    (Finset.mem_image.2 ⟨t, Finset.mem_Ico.2 ⟨hhi, ht.2⟩, rfl⟩) r
    (by rw [Int.sub_mul_emod_self_left]; exact hr) J₁ J₂ J₃ (by rw [e]; exact hcnt t ht r hr) lab t
    hl (Ψ t) (fun x w j => by rw [e]; exact hΨ t r hr x w j) κ
  rw [e, sub_add_cancel] at this
  rw [show C.alexander = fun w => G.F.coreGrading Hb w.1 + κ from funext hA]
  exact this

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SurgeryGeometry

end
