/-
The choices of corners, paths and families along a bridge.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.BDC.Proofs.FloerInputs
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Plus.Proofs.HasTriangleFacts
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.BridgeChain
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.BridgeStep
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SeamEnds
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepJoined
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepProductBridge

/-!
# The choices of a bridge

The move of a bridge rises at the first crossing of two neighbours and, at the top, at the second;
the corners at the cores are the tops with the crossings of the residues.  On data common to the
steps, where the moves and some moves back are injective, paths in countably many generic sets
have generic sets of families in which every step has the inputs of its move, bijective on hat
homology, with the labels of the bridge: along the bridge they add up to the number of turns on
every residue.  The corners of the moves have loops of every turn.

Ozsváth and Szabó, *Knot Floer homology and rational surgeries*, Section 4.

## Main definitions

* `KnotFloer.SurgeryFormula.bridgeLabel`: the labels of the products of a bridge.
* `KnotFloer.SurgeryFormula.bridgeZone`: where the corner of a move lies.

## Main results

* `KnotFloer.SurgeryFormula.sum_bridgeLabel`: the labels add up to the number of turns.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.IsBridgeChain.exists_moveCorners`,
  `exists_coreCorners`: the corners.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.IsBridgeChain.exists_generic_moves`: the choices.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.IsBridgeChain.exists_loops`: the loops.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted FloerAnalysis.Diag
  HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis.FlavourLevels (IsHatBijective)
open FloerAnalysis.Degeneration (Gen Cls)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- *The label of the product at position `i` of a bridge*: one where the slots wrap about the
longitude, none at the top. -/
def bridgeLabel (q M i : ℕ) (k : Fin q) : ZMod M :=
  if i ≠ 0 ∧ (q : ℤ) ∣ ((k : ℕ) : ℤ) + i then 1 else 0

/-- *Where the move at position `i` of a bridge has its corner*: the second zone at the top, the
first after it. -/
def bridgeZone (i : ℕ) : Set ℝ :=
  if i = 0 then Ioo (-(5 / 8)) (-(9 / 16)) else Ioo (-(11 / 16)) (-(5 / 8))

/-- **The labels along a bridge add up to the number of turns** on every residue. -/
theorem sum_bridgeLabel (q M a : ℕ) (k : Fin q) :
    ∑ i ∈ Finset.range (a * q + 1), bridgeLabel q M i k = (a : ZMod M) := by
  induction a with
  | zero =>
    rw [zero_mul, zero_add, Finset.sum_range_one, bridgeLabel, if_neg (by simp), Nat.cast_zero]
  | succ a ih =>
    have hk := k.2
    have hblock : ∀ j ∈ Finset.range q,
        bridgeLabel q M (a * q + 1 + j) k = if j = q - 1 - (k : ℕ) then 1 else 0 := fun j hj => by
      rw [Finset.mem_range] at hj
      rw [bridgeLabel]
      refine if_congr (Iff.intro (fun h => ?_) fun h => ⟨by omega, ⟨(a : ℤ) + 1, ?_⟩⟩) rfl rfl
      · obtain ⟨l, hl⟩ : (q : ℤ) ∣ ((k : ℕ) : ℤ) + 1 + j := by
          have := h.2
          rw [show ((k : ℕ) : ℤ) + ((a * q + 1 + j : ℕ) : ℤ) =
            ((k : ℕ) : ℤ) + 1 + j + (q : ℤ) * a by push_cast; ring] at this
          exact (dvd_add_left (dvd_mul_right _ _)).1 this
        have h1 : l = 1 := by
          have hl0 : (q : ℤ) * 0 < q * l := by omega
          have hl2 : (q : ℤ) * l < q * 2 := by omega
          have := Int.lt_of_mul_lt_mul_left hl0 (by omega)
          have := Int.lt_of_mul_lt_mul_left hl2 (by omega)
          omega
        rw [h1, mul_one] at hl
        omega
      · subst h
        push_cast [Nat.cast_sub (show 1 ≤ q by omega),
          Nat.cast_sub (show (k : ℕ) ≤ q - 1 by omega)]
        ring
    rw [show (a + 1) * q + 1 = a * q + 1 + q by ring, Finset.sum_range_add, ih,
      Finset.sum_congr rfl hblock, Finset.sum_ite_eq' (Finset.range q) (q - 1 - (k : ℕ)),
      if_pos (Finset.mem_range.2 (by omega))]
    push_cast
    rfl

namespace SurgeryGeometry.IsBridgeChain

variable {q : ℕ} {n : ℤ} {K₀ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {T : Knot.Tube K₀} {G : SurgeryGeometry T q n} {m a : ℕ} {c ξ : ℝ} {r : ℤ} {v : ℕ → ℝ × ℝ}
  {γ : ℕ → Circle → G.S} {b : ℕ → ℝ} {L : ℕ → ℤ → ℝ → ℝ}
  (h : G.IsBridgeChain m a c ξ r v γ b L)
  {B : Set G.S} {V : Set (SymmetricProductSpace G.S (G.t + 1))}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : G.S => TangentSpace 𝓘(ℝ, ℂ) p}

include h

/-- **The corners at the cores**; after its bottom the families are constant. -/
theorem exists_coreCorners
    (hbot : ∀ i, a * q + 1 ≤ i → v i = v (a * q + 1) ∧ γ i = γ (a * q + 1)) :
    ∃ θ' : ∀ i, Fin q → Gen (waveFamily G.F (v i) (γ i)) G.F.core, ∀ i ≤ a * q + 1, ∀ k,
      (θ' i k).1 = moveTuple G.F (v i) 0 (G.F.band G.F.μ (L i (k : ℕ) 0, 0)) := by
  have key : ∀ i ≤ a * q + 1, ∀ k : Fin q, ∃ x : Gen (waveFamily G.F (v i) (γ i)) G.F.core,
      x.1 = moveTuple G.F (v i) 0 (G.F.band G.F.μ (L i (k : ℕ) 0, 0)) := fun i hi k =>
    (h.system hi).exists_seamCorner (h.wave hi).1 (h.wave hi).2.1 (h.wave hi).2.2 _
  have all : ∀ i, ∃ x : Fin q → Gen (waveFamily G.F (v i) (γ i)) G.F.core, i ≤ a * q + 1 →
      ∀ k, (x k).1 = moveTuple G.F (v i) 0 (G.F.band G.F.μ (L i (k : ℕ) 0, 0)) := fun i => by
    rcases le_or_gt i (a * q + 1) with hi | hi
    · choose x hx using key i hi
      exact ⟨x, fun _ => hx⟩
    · choose x _ using key _ le_rfl
      obtain ⟨ev, eγ⟩ := hbot i hi.le
      rw [ev, eγ]
      exact ⟨x, fun hi' => absurd hi' hi.not_ge⟩
  choose θ' hθ' using all
  exact ⟨θ', hθ'⟩

/-- **The corners of the moves** of a bridge; after its bottom the families are constant. -/
theorem exists_moveCorners
    (hbot : ∀ i, a * q + 1 ≤ i → v i = v (a * q + 1) ∧ γ i = γ (a * q + 1)) :
    ∃ θ : ∀ i, Gen (waveFamily G.F (v i) (γ i)) (waveFamily G.F (v (i + 1)) (γ (i + 1))),
      ∀ i ≤ a * q, ∃ x ∈ bridgeZone i, L i r x = L (i + 1) r x ∧
        (θ i).1 = moveTuple G.F (v i) (v (i + 1)) (G.F.band G.F.μ (L (i + 1) r x, x)) := by
  obtain ⟨θ', -⟩ := h.exists_coreCorners hbot
  have key : ∀ i, ∃ x : Gen (waveFamily G.F (v i) (γ i)) (waveFamily G.F (v (i + 1)) (γ (i + 1))),
      i ≤ a * q → ∃ s ∈ bridgeZone i, L i r s = L (i + 1) r s ∧
        x.1 = moveTuple G.F (v i) (v (i + 1)) (G.F.band G.F.μ (L (i + 1) r s, s)) := fun i => by
    rcases le_or_gt i (a * q) with hi | hi
    · have D := h.step i (Nat.lt_succ_of_le hi)
      obtain ⟨s, hs, hs', he⟩ : ∃ s ∈ bridgeZone i,
          s ∈ Ioo (-(11 / 16) : ℝ) (-(5 / 8)) ∪ Ioo (-(5 / 8) : ℝ) (-(9 / 16)) ∧
            L i r s = L (i + 1) r s := by
        rcases eq_or_ne i 0 with rfl | h0
        · obtain ⟨s, ⟨hs, he⟩, -⟩ := D.pair.existsUnique_second r (by simp)
          exact ⟨s, by rwa [bridgeZone, if_pos rfl], Or.inr hs, by simpa using he⟩
        · obtain ⟨s, ⟨hs, he⟩, -⟩ := D.pair.existsUnique_first r (by simp)
          exact ⟨s, by rwa [bridgeZone, if_neg h0], Or.inl hs, by simpa using he⟩
      obtain ⟨m₁, m₂⟩ := D.band_mem_inter (i := r) hs' (by simpa using he)
      exact ⟨⟨_, D.isMovePair.moveTuple_mem m₁ m₂⟩, fun _ => ⟨s, hs, he, rfl⟩⟩
    · obtain ⟨k⟩ : Nonempty (Fin q) := ⟨⟨0, G.q_pos⟩⟩
      obtain ⟨ev, eγ⟩ := hbot i (by omega)
      obtain ⟨ev', eγ'⟩ := hbot (i + 1) (by omega)
      refine ⟨⟨(θ' i k).1, (θ' i k).2.1, ?_⟩, fun hi' => absurd hi' hi.not_ge⟩
      rw [ev', eγ', ← ev, ← eγ]
      exact (θ' i k).2.1
  choose θ hθ using key
  exact ⟨θ, hθ⟩

variable (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))

include ho

/-- **The loops of the moves**: every corner of a move has loops of every turn that miss the far
basepoint. -/
theorem exists_loops
    (hΔ : ∀ i (hi : i < a * q + 1), ∃ Δ : MultiAnalyticData ((h.step i hi).quadruple G.p
      ((h.step i hi).far_notMem G.picture G.gap G.picture.base_mem)),
      Δ.marked = B ∧ Δ.nearDiagonal = V ∧ Δ.metric = g)
    {θ : ∀ i, Gen (waveFamily G.F (v i) (γ i)) (waveFamily G.F (v (i + 1)) (γ (i + 1)))}
    (hθ : ∀ i ≤ a * q, ∃ x ∈ bridgeZone i, L i r x = L (i + 1) r x ∧
      (θ i).1 = moveTuple G.F (v i) (v (i + 1)) (G.F.band G.F.μ (L (i + 1) r x, x)))
    {i : ℕ} (hi : i < a * q + 1) (j : ℤ) :
    ∃ (d : WhitneyClass (torus (range ∘ waveFamily G.F (v i) (γ i)))
      (torus (range ∘ waveFamily G.F (v (i + 1)) (γ (i + 1)))) (θ i).1 (θ i).1) (f : G.S → ℤ),
    IsDomain (range ∘ waveFamily G.F (v i) (γ i))
      (range ∘ waveFamily G.F (v (i + 1)) (γ (i + 1))) d f ∧
    IsMaslovIndex (range ∘ waveFamily G.F (v i) (γ i))
      (range ∘ waveFamily G.F (v (i + 1)) (γ (i + 1))) d 0 ∧ f G.p = 0 ∧
    ∀ x, (∀ k, waveFamily G.F (v i) (γ i) G.F.μ (Circle.exp x) ∉
        range (waveFamily G.F (v (i + 1)) (γ (i + 1)) k)) →
      HasJump f (waveFamily G.F (v i) (γ i) G.F.μ) x j := by
  obtain ⟨x, hx, hxe, hθx⟩ := hθ i (Nat.lt_succ_iff.1 hi)
  obtain ⟨Δ, -, -, -⟩ := hΔ i hi
  have D := h.step i hi
  have := G.F.isOfType.connectedSpace
  obtain ⟨Ms, _, _, _, oM, hM⟩ := Manifold3.exists_isOrientedDehnSurgery_sphere T ho
    (p := fun _ => n + q * m) (q := fun _ => (q : ℤ)) fun _ => D.lower.strands.coprime.symm
  have := hM.1
  have hoff := D.far_notMem G.picture G.gap G.picture.base_mem
  have hp₀ : G.p ∉ circleSet (waveFamily G.F (v i) (γ i)) ∪
      circleSet (waveFamily G.F (v (i + 1)) (γ (i + 1))) := fun e => e.elim (hoff 1) (hoff 2)
  have hfar : G.p ∈ G.far ∪ G.short := Or.inl (G.picture.far.subset G.picture.base_mem)
  have hadm := (h.step_facts hi).2
  have hhat := D.holdsForGenericPath_hatDifferential_eq_zero G.isCollar G.isTunnel G.isHandlebody
    hM BDC.moveInputs hoff hadm Δ
  obtain ⟨Gl, lo, up, ρ, s₁, s₂, hh, W, hs₁, hsub⟩ : ∃ (Gl : ℝ × ℝ → G.S) (lo up ρ s₁ s₂ : ℝ)
      (hh : ℝ → ℝ), IsLensWindow (D.isMovePair.diagram hp₀) Gl lo up ρ s₁ s₂ hh G.F.μ G.F.μ ∧
        Gl (s₁, 0) = G.F.band G.F.μ (L (i + 1) r x, x) ∧
        Gl '' lensSet s₁ s₂ hh ⊆ G.F.band G.F.μ '' {y | |y.2| ≤ 7 / 8} := by
    have hband : ∀ {θ₁ θ₂ : ℝ}, θ₁ ∈ Ioo (-(11 / 16) : ℝ) (-(5 / 8)) →
        θ₂ ∈ Ioo (-(5 / 8) : ℝ) (-(9 / 16)) →
        G.F.band G.F.μ '' {y | y.2 ∈ Ioo θ₁ θ₂ ∧ y.1 ∈ uIcc (L i r y.2) (L (i + 1) r y.2)} ⊆
          G.F.band G.F.μ '' {y | |y.2| ≤ 7 / 8} := fun h₁ h₂ => image_mono fun y hy =>
      show |y.2| ≤ (7 / 8 : ℝ) from abs_le.2
        ⟨by linarith [hy.1.1, h₁.1], by linarith [hy.1.2, h₂.2]⟩
    rcases eq_or_ne i 0 with rfl | h0
    · rw [bridgeZone, if_pos rfl] at hx
      obtain ⟨θ₁, ⟨hθ₁, e₁⟩, -⟩ := D.pair.existsUnique_first r (by simp)
      rw [add_zero] at e₁
      have hb : b (0 + 1) < b 0 := by
        have h1 : (1 : ℝ) ≤ (a * q : ℕ) := by exact_mod_cast Nat.mul_pos h.turns_pos G.q_pos
        rw [zero_add, h.first_values.1, h.base_top]
        nlinarith [h.pos]
      obtain ⟨Gl, lo, up, ρ, s₁, s₂, hh, W, e, -, -, hsub⟩ :=
        D.exists_bridgeLens_above hb hp₀ hθ₁ hx e₁ hxe
      exact ⟨Gl, lo, up, ρ, s₁, s₂, hh, W, e, hsub.trans (hband hθ₁ hx)⟩
    · rw [bridgeZone, if_neg h0] at hx
      obtain ⟨θ₂, ⟨hθ₂, e₂⟩, -⟩ := D.pair.existsUnique_second r (by simp)
      rw [add_zero] at e₂
      obtain ⟨p, -, -, e, e', -, -⟩ := h.step_values hi h0
      have hb : b i < b (i + 1) := by
        rw [e, e']
        push_cast
        linarith [h.pos]
      obtain ⟨Gl, lo, up, ρ, s₁, s₂, hh, W, e, -, -, hsub⟩ :=
        D.exists_bridgeLens hb hp₀ hx hθ₂ hxe e₂
      exact ⟨Gl, lo, up, ρ, s₁, s₂, hh, W, e, hsub.trans (hband hx hθ₂)⟩
  exact D.exists_loops hp₀ (Δ.pairData 1 2 (by decide)) (hadm.pair (i := 1) (j := 2) (by decide))
    (h.isPreconnected_zero (Nat.succ_le_of_lt hi))
    ⟨hp₀, fun k _ u hu => G.picture.tunnelBand_ne hfar k hu⟩ W
    (fun e => by
      obtain ⟨y, hy, e'⟩ := hsub e
      exact G.picture.strip G.F.μ y hy (e' ▸ hfar))
    hhat (hθx.trans (by rw [hs₁])) j

/-- The product at a step, with the label of the bridge. -/
private theorem exists_product [Fact (1 ≤ (3 : ℝ≥0∞))] {i : ℕ} (hi : i < a * q + 1)
    (Δ : MultiAnalyticData ((h.step i hi).quadruple G.p
      ((h.step i hi).far_notMem G.picture G.gap G.picture.base_mem)))
    (hB : Δ.marked = B) (hV : Δ.nearDiagonal = V) (hg : Δ.metric = g)
    (hns : ∀ j k : Fin 4, ∃ J, IsNearlySymmetric
      (range ∘ stepFamilies G.F (v i) (v (i + 1)) (γ i) (γ (i + 1)) j)
      (range ∘ stepFamilies G.F (v i) (v (i + 1)) (γ i) (γ (i + 1)) k) B V g J)
    {θ : Gen (waveFamily G.F (v i) (γ i)) (waveFamily G.F (v (i + 1)) (γ (i + 1)))}
    (hθ : ∃ x ∈ bridgeZone i, L i r x = L (i + 1) r x ∧
      θ.1 = moveTuple G.F (v i) (v (i + 1)) (G.F.band G.F.μ (L (i + 1) r x, x)))
    {θ' : Fin q → Gen (waveFamily G.F (v i) (γ i)) G.F.core}
    (hθ' : ∀ k, (θ' k).1 = moveTuple G.F (v i) 0 (G.F.band G.F.μ (L i (k : ℕ) 0, 0)))
    {θ'' : Fin q → Gen (waveFamily G.F (v (i + 1)) (γ (i + 1))) G.F.core}
    (hθ'' : ∀ k,
      (θ'' k).1 = moveTuple G.F (v (i + 1)) 0 (G.F.band G.F.μ (L (i + 1) (k : ℕ) 0, 0)))
    (N M : ℕ) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace G.S (G.t + 1))),
      ∃ P₁₂ P₂₃ P₁₃ : (ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
        TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x) →
          Prop,
      HoldsForGenericPath (hns 1 2) P₁₂ ∧ HoldsForGenericPath (hns 2 3) P₂₃ ∧
      HoldsForGenericPath (hns 1 3) P₁₃ ∧
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₁ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₂ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₃ →
        P₁₂ J₁ → P₂₃ J₂ → P₁₃ J₃ →
        (∀ y, discSum (twistedValue N M) (waveFamily G.F (v i) (γ i))
          (waveFamily G.F (v (i + 1)) (γ (i + 1))) ![G.p, G.F.wPoint, G.F.zPoint] J₁ θ y = 0) ∧
        (∀ k y, discSum (twistedValue N M) (waveFamily G.F (v i) (γ i)) G.F.core
          ![G.p, G.F.wPoint, G.F.zPoint] J₃ (θ' k) y = 0) ∧
        (∀ k y, discSum (twistedValue N M) (waveFamily G.F (v (i + 1)) (γ (i + 1))) G.F.core
          ![G.p, G.F.wPoint, G.F.zPoint] J₂ (θ'' k) y = 0) ∧
        ∀ Q, HoldsForGenericTriangleFamily (range ∘ waveFamily G.F (v i) (γ i))
            (range ∘ waveFamily G.F (v (i + 1)) (γ (i + 1))) (range ∘ G.F.core)
            B V g J₁ J₂ J₃ Q →
          ∃ K, Q K ∧ ∀ [DecidableEq (Gen (waveFamily G.F (v i) (γ i)) G.F.core)] k u,
            triangleSum (twistedValue N M) (waveFamily G.F (v i) (γ i))
              (waveFamily G.F (v (i + 1)) (γ (i + 1))) G.F.core ![G.p, G.F.wPoint, G.F.zPoint]
              K θ (θ'' k) u =
              if u = θ' k then AddMonoidAlgebra.single (bridgeLabel q M i k) 1 else 0 := by
  subst hB hV hg
  obtain ⟨x, hx, hxe, hθx⟩ := hθ
  have := G.F.isOfType.connectedSpace
  obtain ⟨Ms, _, _, _, oM, hM⟩ := Manifold3.exists_isOrientedDehnSurgery_sphere T ho
    (p := fun _ => n + q * m) (q := fun _ => (q : ℤ))
    fun _ => (h.step i hi).lower.strands.coprime.symm
  have := hM.1
  have hoff := (h.step i hi).far_notMem G.picture G.gap G.picture.base_mem
  have hadm := (h.step_facts hi).2
  have hhat := (h.step i hi).holdsForGenericPath_hatDifferential_eq_zero G.isCollar G.isTunnel
    G.isHandlebody hM BDC.moveInputs hoff hadm Δ
  have hfar : G.p ∈ G.far ∪ G.short := Or.inl (G.picture.far.subset G.picture.base_mem)
  have ht : ∀ j, j ≠ G.F.μ → ∀ u : ℝ × ℝ, |u.2| < 1 → tunnelBand G.F j u ≠ G.p :=
    fun j _ u hu => G.picture.tunnelBand_ne hfar j hu
  have hK := h.base_notMem_strip hi.le (Nat.succ_le_of_lt hi)
  have hf' := h.radius_ne hi.le
  have hf := h.radius_ne (Nat.succ_le_of_lt hi)
  have hout := h.exists_turn (Nat.succ_le_of_lt hi) hi.le
  obtain ⟨hεq, -, hlo, hhi, -, hπ⟩ := G.bounds m h.slope
  have hξ := h.pos
  have hsmall := h.small
  have hε := G.width_pos
  have hbelow := h.below
  have hhalf := h.half
  have hη := G.gap.pos
  have hpos : 0 ≤ ((a * q : ℕ) : ℝ) * ξ := mul_nonneg (Nat.cast_nonneg _) hξ.le
  rcases eq_or_ne i 0 with rfl | h0
  · obtain ⟨e₁, e₂⟩ := h.first_values
    have eb : b 0 = G.b + c - (a * q : ℕ) * ξ + 3 * ((a * q : ℕ) * ξ) := by
      rw [h.base_top]
      ring
    have eL : L 0 = twistLevel q n m a G.ε
        (G.b + c - (a * q : ℕ) * ξ + 3 * ((a * q : ℕ) * ξ)) := by
      rw [h.level_top, ← eb, h.base_top]
    simp only [zero_add, eb, eL, e₁, e₂] at hxe hθx hθ' hθ'' hK hf' hf hout
    have D : IsStepSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q (n + q * m) G.ε
        (G.b + c - (a * q : ℕ) * ξ + 3 * ((a * q : ℕ) * ξ)) (G.b + c - (a * q : ℕ) * ξ) G.η
        (twistLevel q n m a G.ε (G.b + c - (a * q : ℕ) * ξ + 3 * ((a * q : ℕ) * ξ)))
        (stepLevel q n m G.ε (G.b + c) ξ (fun _ => 2 * ξ) (residueShift q r (4 * ξ) 0) (a * q))
        (v 0) (v 1) (γ 0) (γ 1) 0 r (-(11 / 16)) (-(5 / 8)) (-(5 / 8)) (-(9 / 16)) := by
      rw [← eL, ← eb, ← e₁, ← e₂]
      exact h.step 0 hi
    have h1 : (1 : ℝ) ≤ (a * q : ℕ) := by exact_mod_cast Nat.mul_pos h.turns_pos G.q_pos
    rw [bridgeZone, if_pos rfl] at hx
    obtain ⟨O, hO, P₁, P₂, P₃, g₁, g₂, g₃, hgen⟩ := D.exists_generic_product_bridge_last
      (p := a * q) (ξ := ξ) (ζ := 2 * ξ) rfl (τ := 3 * ((a * q : ℕ) * ξ)) G.isCollar G.isTunnel
      hε hεq hξ.le (by nlinarith) (by nlinarith) (by linarith) (by norm_num) (by nlinarith)
      (by nlinarith [h.shift_neg])
      hout hoff ht hK hf' hf hadm Δ MinusParity.systemInputs hhat hx hxe hθx hθ'' hθ' N M
    refine ⟨O, hO, P₁, P₂, P₃, g₁, g₂, g₃, fun J₁ o₁ J₂ o₂ J₃ o₃ p₁ p₂ p₃ q₁ q₂ q₃ => ?_⟩
    obtain ⟨c₁, c₂, c₃, hfam⟩ := hgen J₁ o₁ J₂ o₂ J₃ o₃ p₁ p₂ p₃ q₁ q₂ q₃
    refine ⟨c₁, c₂, c₃, fun Q hQ => ?_⟩
    obtain ⟨K, hQK, hsum⟩ := hfam Q hQ
    refine ⟨K, hQK, fun {_} k u => (hsum k u).trans ?_⟩
    simp only [bridgeLabel, ne_eq, not_true_eq_false, false_and, if_false]
    congr
  · obtain ⟨p, hp, hip, e₁, e₂, e₃, e₄⟩ := h.step_values hi h0
    simp only [e₁, e₂, e₃, e₄] at hxe hθx hθ' hθ'' hK hf' hf hout
    have D : IsStepSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q (n + q * m) G.ε
        (G.b + c - (p + 1 : ℕ) * ξ) (G.b + c - p * ξ) G.η
        (stepLevel q n m G.ε (G.b + c) ξ (fun _ => 2 * ξ) (residueShift q r (4 * ξ) 0) (p + 1))
        (stepLevel q n m G.ε (G.b + c) ξ (fun _ => 2 * ξ) (residueShift q r (4 * ξ) 0) p)
        (v i) (v (i + 1)) (γ i) (γ (i + 1)) 0 r (-(11 / 16)) (-(5 / 8)) (-(5 / 8))
        (-(9 / 16)) := by
      rw [← e₁, ← e₂, ← e₃, ← e₄]
      exact h.step i hi
    have hp1 : ((p : ℝ) + 1) * ξ ≤ (a * q : ℕ) * ξ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hp) hξ.le
    rw [bridgeZone, if_neg h0] at hx
    obtain ⟨O, hO, P₁, P₂, P₃, g₁, g₂, g₃, hgen⟩ := D.exists_generic_product_bridge
      (ξ := ξ) (ζ := 2 * ξ) G.isCollar G.isTunnel hε hεq hξ (by nlinarith) (by linarith)
      (by norm_num) (by norm_num) (by nlinarith) (by nlinarith [h.shift_neg])
      hout hoff ht hK hf' hf hadm Δ MinusParity.systemInputs hhat hx hxe hθx hθ'' hθ' N M
    refine ⟨O, hO, P₁, P₂, P₃, g₁, g₂, g₃, fun J₁ o₁ J₂ o₂ J₃ o₃ p₁ p₂ p₃ q₁ q₂ q₃ => ?_⟩
    obtain ⟨c₁, c₂, c₃, hfam⟩ := hgen J₁ o₁ J₂ o₂ J₃ o₃ p₁ p₂ p₃ q₁ q₂ q₃
    refine ⟨c₁, c₂, c₃, fun Q hQ => ?_⟩
    obtain ⟨K, hQK, hsum⟩ := hfam Q hQ
    refine ⟨K, hQK, fun {_} k u => (hsum k u).trans ?_⟩
    have hdvd : (q : ℤ) ∣ ((k : ℕ) : ℤ) + i ↔ (q : ℤ) ∣ ((k : ℕ) : ℤ) - p := by
      rw [show ((k : ℕ) : ℤ) + i = ((k : ℕ) : ℤ) - p + (q : ℤ) * a by
        have : (i : ℤ) + p = (a : ℤ) * q := by exact_mod_cast hip
        linarith [mul_comm (a : ℤ) q]]
      exact dvd_add_left (dvd_mul_right _ _)
    simp only [bridgeLabel, Ne, h0, not_false_eq_true, true_and, hdvd]
    congr

/-- One step of a bridge on common data. -/
private theorem exists_move [Fact (1 ≤ (3 : ℝ≥0∞))] {i : ℕ} (hi : i < a * q + 1)
    (h₁ : ∀ i ≤ a * q + 1, ∃ J, IsNearlySymmetric (range ∘ G.F.lower)
      (range ∘ waveFamily G.F (v i) (γ i)) B V g J)
    (h₂ : ∀ i ≤ a * q + 1, ∃ J, IsNearlySymmetric (range ∘ waveFamily G.F (v i) (γ i))
      (range ∘ G.F.core) B V g J)
    (h₃ : ∃ J, IsNearlySymmetric (range ∘ G.F.lower) (range ∘ G.F.core) B V g J)
    {Δ : MultiAnalyticData ((h.step i hi).quadruple G.p
      ((h.step i hi).far_notMem G.picture G.gap G.picture.base_mem))}
    (hB : Δ.marked = B) (hV : Δ.nearDiagonal = V) (hg : Δ.metric = g)
    {Δ' : MultiAnalyticData ((h.step i hi).symm.quadruple G.p
      (IsStepSystem.notMem_symm
        ((h.step i hi).far_notMem G.picture G.gap G.picture.base_mem)))}
    (hB' : Δ'.marked = B) (hV' : Δ'.nearDiagonal = V) (hg' : Δ'.metric = g)
    {θ : ∀ i, Gen (waveFamily G.F (v i) (γ i)) (waveFamily G.F (v (i + 1)) (γ (i + 1)))}
    (hθ : ∀ i ≤ a * q, ∃ x ∈ bridgeZone i, L i r x = L (i + 1) r x ∧
      (θ i).1 = moveTuple G.F (v i) (v (i + 1)) (G.F.band G.F.μ (L (i + 1) r x, x)))
    {θ' : ∀ i, Fin q → Gen (waveFamily G.F (v i) (γ i)) G.F.core}
    (hθ' : ∀ i ≤ a * q + 1, ∀ k,
      (θ' i k).1 = moveTuple G.F (v i) 0 (G.F.band G.F.μ (L i (k : ℕ) 0, 0)))
    (hinj : ∀ i ≤ a * q, ∀ h₀₁ : ∃ J, IsNearlySymmetric (range ∘ G.F.lower)
        (range ∘ waveFamily G.F (v i) (γ i)) B V g J,
      ∀ h₁₂ : ∃ J, IsNearlySymmetric (range ∘ waveFamily G.F (v i) (γ i))
        (range ∘ waveFamily G.F (v (i + 1)) (γ (i + 1))) B V g J,
      ∀ h₀₂ : ∃ J, IsNearlySymmetric (range ∘ G.F.lower)
        (range ∘ waveFamily G.F (v (i + 1)) (γ (i + 1))) B V g J,
      IsInjectiveTriangle (range ∘ G.F.lower) (range ∘ waveFamily G.F (v i) (γ i))
        (range ∘ waveFamily G.F (v (i + 1)) (γ (i + 1))) (fun _ : Fin 1 => G.p) B V g
        h₀₁ h₁₂ h₀₂ (θ i))
    (hinj' : ∀ i ≤ a * q, ∀ h₀₂ : ∃ J, IsNearlySymmetric (range ∘ G.F.lower)
        (range ∘ waveFamily G.F (v (i + 1)) (γ (i + 1))) B V g J,
      ∀ h₂₁ : ∃ J, IsNearlySymmetric (range ∘ waveFamily G.F (v (i + 1)) (γ (i + 1)))
        (range ∘ waveFamily G.F (v i) (γ i)) B V g J,
      ∀ h₀₁ : ∃ J, IsNearlySymmetric (range ∘ G.F.lower)
        (range ∘ waveFamily G.F (v i) (γ i)) B V g J,
      ∃ μ', IsInjectiveTriangle (range ∘ G.F.lower)
        (range ∘ waveFamily G.F (v (i + 1)) (γ (i + 1))) (range ∘ waveFamily G.F (v i) (γ i))
        (fun _ : Fin 1 => G.p) B V g h₀₂ h₂₁ h₀₁ μ')
    (N M : ℕ) (hN : 0 < N) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace G.S (G.t + 1))),
      ∃ A A' C C' E : (ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
        TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x) →
          Prop,
      HoldsForGenericPath (h₁ i hi.le) A ∧ HoldsForGenericPath (h₁ (i + 1) hi) A' ∧
      HoldsForGenericPath (h₂ i hi.le) C ∧ HoldsForGenericPath (h₂ (i + 1) hi) C' ∧
      HoldsForGenericPath h₃ E ∧
      ∀ J₁ ∈ O, ∀ J₁' ∈ O, ∀ J₂ ∈ O, ∀ J₂' ∈ O, ∀ J₃ ∈ O,
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₁ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₁' →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₂ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₂' →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₃ →
        A J₁ → A' J₁' → C J₂ → C' J₂' → E J₃ → ∃ F₁ F₂,
        HoldsForGenericTriangleFamily (range ∘ G.F.lower)
          (range ∘ waveFamily G.F (v i) (γ i)) (range ∘ G.F.core) B V g J₁ J₂ J₃ F₁ ∧
        HoldsForGenericTriangleFamily (range ∘ G.F.lower)
          (range ∘ waveFamily G.F (v (i + 1)) (γ (i + 1))) (range ∘ G.F.core) B V g J₁' J₂' J₃
            F₂ ∧
        ∀ K₄ K₂, F₁ K₄ → F₂ K₂ →
        ∃ (Jm : ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
            TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x)
          (K₁ K₃ : ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
            TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x)
          (Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
            TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x),
          (∀ [Fintype (Gen (waveFamily G.F (v i) (γ i))
              (waveFamily G.F (v (i + 1)) (γ (i + 1))))]
            [Fintype (Gen (waveFamily G.F (v i) (γ i)) G.F.core)]
            [DecidableEq (Gen (waveFamily G.F (v i) (γ i)) G.F.core)],
            MiddleMoveInputs N M G.F.lower (waveFamily G.F (v i) (γ i))
              (waveFamily G.F (v (i + 1)) (γ (i + 1))) G.F.core (twistedPoints G.F G.p) J₁ Jm J₂'
              J₁' J₂ J₃ K₁ K₂ K₃ K₄ Jr (fun _ : Unit => θ i) (θ' i) (θ' (i + 1))
              (bridgeLabel q M i) fun _ _ => 0) ∧
          IsHatBijective
            (coefficientsAt (middleDifferential N M G.F.lower (waveFamily G.F (v i) (γ i))
              (twistedPoints G.F G.p) J₁))
            (coefficientsAt (middleDifferential N M G.F.lower
              (waveFamily G.F (v (i + 1)) (γ (i + 1))) (twistedPoints G.F G.p) J₁'))
            (coefficientsAt (middleMoveMap N M G.F.lower (waveFamily G.F (v i) (γ i))
              (waveFamily G.F (v (i + 1)) (γ (i + 1))) (twistedPoints G.F G.p) K₁
              fun _ : Unit => θ i)) := by
  have hns : ∀ j k : Fin 4, ∃ J, IsNearlySymmetric
      (range ∘ stepFamilies G.F (v i) (v (i + 1)) (γ i) (γ (i + 1)) j)
      (range ∘ stepFamilies G.F (v i) (v (i + 1)) (γ i) (γ (i + 1)) k) B V g J := fun j k => by
    rw [← hB, ← hV, ← hg]
    exact Δ.exists_isNearlySymmetric.imp fun _ hJ => hJ j k
  have hflip : ∃ J, IsNearlySymmetric (range ∘ waveFamily G.F (v (i + 1)) (γ (i + 1)))
      (range ∘ waveFamily G.F (v i) (γ i)) B V g J := by
    rw [← hB', ← hV', ← hg']
    exact Δ'.exists_isNearlySymmetric.imp fun _ hJ => hJ 1 2
  obtain ⟨μ', hμ'⟩ := hinj' i (Nat.lt_succ_iff.1 hi) (hns 0 2) hflip (hns 0 1)
  obtain ⟨O, hO, A, A', C, C', E, hA, hA', hC, hC', hE, hgen⟩ :=
    (h.step i hi).exists_bridgeMove (h.step_facts hi).1 (h.step_facts hi).2 Δ hB hV hg Δ'
      hB' hV' hg' MinusParity.systemInputs Plus.hasPlusTriangleFacts hN hns
      (hinj i (Nat.lt_succ_iff.1 hi) (hns 0 1) (hns 1 2) (hns 0 2)) hμ'
      (h.exists_product ho hi Δ hB hV hg hns (hθ i (Nat.lt_succ_iff.1 hi)) (hθ' i hi.le)
        (hθ' (i + 1) hi) N M)
  exact ⟨O, hO, A, A', C, C', E, hA, hA', hC, hC', hE, hgen⟩

/-- **The choices of a bridge.**  On common data, where the moves and some moves back are
injective at the far basepoint, generic paths near the complex structure leave generic families in
which every step has the inputs of its move, bijective on hat homology, with the labels of the
bridge. -/
theorem exists_generic_moves [Fact (1 ≤ (3 : ℝ≥0∞))]
    (h₁ : ∀ i ≤ a * q + 1, ∃ J, IsNearlySymmetric (range ∘ G.F.lower)
      (range ∘ waveFamily G.F (v i) (γ i)) B V g J)
    (h₂ : ∀ i ≤ a * q + 1, ∃ J, IsNearlySymmetric (range ∘ waveFamily G.F (v i) (γ i))
      (range ∘ G.F.core) B V g J)
    (h₃ : ∃ J, IsNearlySymmetric (range ∘ G.F.lower) (range ∘ G.F.core) B V g J)
    (hΔ : ∀ i (hi : i < a * q + 1), ∃ Δ : MultiAnalyticData ((h.step i hi).quadruple G.p
      ((h.step i hi).far_notMem G.picture G.gap G.picture.base_mem)),
      Δ.marked = B ∧ Δ.nearDiagonal = V ∧ Δ.metric = g)
    (hΔ' : ∀ i (hi : i < a * q + 1), ∃ Δ : MultiAnalyticData ((h.step i hi).symm.quadruple G.p
      (IsStepSystem.notMem_symm
        ((h.step i hi).far_notMem G.picture G.gap G.picture.base_mem))),
      Δ.marked = B ∧ Δ.nearDiagonal = V ∧ Δ.metric = g)
    {θ : ∀ i, Gen (waveFamily G.F (v i) (γ i)) (waveFamily G.F (v (i + 1)) (γ (i + 1)))}
    (hθ : ∀ i ≤ a * q, ∃ x ∈ bridgeZone i, L i r x = L (i + 1) r x ∧
      (θ i).1 = moveTuple G.F (v i) (v (i + 1)) (G.F.band G.F.μ (L (i + 1) r x, x)))
    {θ' : ∀ i, Fin q → Gen (waveFamily G.F (v i) (γ i)) G.F.core}
    (hθ' : ∀ i ≤ a * q + 1, ∀ k,
      (θ' i k).1 = moveTuple G.F (v i) 0 (G.F.band G.F.μ (L i (k : ℕ) 0, 0)))
    (hinj : ∀ i ≤ a * q, ∀ h₀₁ : ∃ J, IsNearlySymmetric (range ∘ G.F.lower)
        (range ∘ waveFamily G.F (v i) (γ i)) B V g J,
      ∀ h₁₂ : ∃ J, IsNearlySymmetric (range ∘ waveFamily G.F (v i) (γ i))
        (range ∘ waveFamily G.F (v (i + 1)) (γ (i + 1))) B V g J,
      ∀ h₀₂ : ∃ J, IsNearlySymmetric (range ∘ G.F.lower)
        (range ∘ waveFamily G.F (v (i + 1)) (γ (i + 1))) B V g J,
      IsInjectiveTriangle (range ∘ G.F.lower) (range ∘ waveFamily G.F (v i) (γ i))
        (range ∘ waveFamily G.F (v (i + 1)) (γ (i + 1))) (fun _ : Fin 1 => G.p) B V g
        h₀₁ h₁₂ h₀₂ (θ i))
    (hinj' : ∀ i ≤ a * q, ∀ h₀₂ : ∃ J, IsNearlySymmetric (range ∘ G.F.lower)
        (range ∘ waveFamily G.F (v (i + 1)) (γ (i + 1))) B V g J,
      ∀ h₂₁ : ∃ J, IsNearlySymmetric (range ∘ waveFamily G.F (v (i + 1)) (γ (i + 1)))
        (range ∘ waveFamily G.F (v i) (γ i)) B V g J,
      ∀ h₀₁ : ∃ J, IsNearlySymmetric (range ∘ G.F.lower)
        (range ∘ waveFamily G.F (v i) (γ i)) B V g J,
      ∃ μ', IsInjectiveTriangle (range ∘ G.F.lower)
        (range ∘ waveFamily G.F (v (i + 1)) (γ (i + 1))) (range ∘ waveFamily G.F (v i) (γ i))
        (fun _ : Fin 1 => G.p) B V g h₀₂ h₂₁ h₀₁ μ')
    (N M : ℕ) (hN : 0 < N) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace G.S (G.t + 1))),
      ∃ G₁ G₂ : ℕ → Bool → (ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
        TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x) →
          Prop,
      ∃ G₃ : ℕ → (ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
        TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x) →
          Prop,
      (∀ i (hi : i ≤ a * q + 1) β,
        HoldsForGenericPath (h₁ i hi) (G₁ i β) ∧ HoldsForGenericPath (h₂ i hi) (G₂ i β)) ∧
      (∀ i ≤ a * q, HoldsForGenericPath h₃ (G₃ i)) ∧
      ∀ (J Jc : ℕ → ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
          TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x),
        ∀ Je ∈ O, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Je →
        (∀ i ≤ a * q, G₃ i Je) →
        (∀ i ≤ a * q + 1, J i ∈ O ∧
          IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (J i) ∧ ∀ β, G₁ i β (J i)) →
        (∀ i ≤ a * q + 1, Jc i ∈ O ∧
          IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (Jc i) ∧ ∀ β, G₂ i β (Jc i)) →
        ∃ F : ℕ → Bool → (ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
          TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x) →
            Prop,
        (∀ i ≤ a * q + 1, ∀ β, HoldsForGenericTriangleFamily (range ∘ G.F.lower)
          (range ∘ waveFamily G.F (v i) (γ i)) (range ∘ G.F.core) B V g (J i) (Jc i) Je
            (F i β)) ∧
        ∀ K : ℕ → ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
          TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x,
        (∀ i ≤ a * q + 1, ∀ β, F i β (K i)) →
        ∃ (Jm : ℕ → ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
            TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x)
          (K₁ K₃ : ℕ → ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
            TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x)
          (Jr : ℕ → ℝ × ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
            TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x),
        (∀ i < a * q + 1,
          ∀ [Fintype (Gen (waveFamily G.F (v i) (γ i)) (waveFamily G.F (v (i + 1)) (γ (i + 1))))]
            [Fintype (Gen (waveFamily G.F (v i) (γ i)) G.F.core)]
            [DecidableEq (Gen (waveFamily G.F (v i) (γ i)) G.F.core)],
          MiddleMoveInputs N M G.F.lower (waveFamily G.F (v i) (γ i))
            (waveFamily G.F (v (i + 1)) (γ (i + 1))) G.F.core (twistedPoints G.F G.p) (J i) (Jm i)
            (Jc (i + 1)) (J (i + 1)) (Jc i) Je (K₁ i) (K (i + 1)) (K₃ i) (K i) (Jr i)
            (fun _ : Unit => θ i) (θ' i) (θ' (i + 1)) (bridgeLabel q M i) fun _ _ => 0) ∧
        ∀ i < a * q + 1, IsHatBijective
          (coefficientsAt (middleDifferential N M G.F.lower (waveFamily G.F (v i) (γ i))
            (twistedPoints G.F G.p) (J i)))
          (coefficientsAt (middleDifferential N M G.F.lower
            (waveFamily G.F (v (i + 1)) (γ (i + 1))) (twistedPoints G.F G.p) (J (i + 1))))
          (coefficientsAt (middleMoveMap N M G.F.lower (waveFamily G.F (v i) (γ i))
            (waveFamily G.F (v (i + 1)) (γ (i + 1))) (twistedPoints G.F G.p) (K₁ i)
            fun _ : Unit => θ i)) := by
  classical
  have := G.F.isOfType.connectedSpace
  -- the steps
  have key : ∀ i, ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace G.S (G.t + 1))),
      ∃ A A' C C' E : (ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
        TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x) →
          Prop, ∀ hi : i < a * q + 1,
      HoldsForGenericPath (h₁ i hi.le) A ∧ HoldsForGenericPath (h₁ (i + 1) hi) A' ∧
      HoldsForGenericPath (h₂ i hi.le) C ∧ HoldsForGenericPath (h₂ (i + 1) hi) C' ∧
      HoldsForGenericPath h₃ E ∧
      ∀ J₁ ∈ O, ∀ J₁' ∈ O, ∀ J₂ ∈ O, ∀ J₂' ∈ O, ∀ J₃ ∈ O,
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₁ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₁' →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₂ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₂' →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₃ →
        A J₁ → A' J₁' → C J₂ → C' J₂' → E J₃ → ∃ F₁ F₂,
        HoldsForGenericTriangleFamily (range ∘ G.F.lower)
          (range ∘ waveFamily G.F (v i) (γ i)) (range ∘ G.F.core) B V g J₁ J₂ J₃ F₁ ∧
        HoldsForGenericTriangleFamily (range ∘ G.F.lower)
          (range ∘ waveFamily G.F (v (i + 1)) (γ (i + 1))) (range ∘ G.F.core) B V g J₁' J₂' J₃
            F₂ ∧
        ∀ K₄ K₂, F₁ K₄ → F₂ K₂ →
        ∃ (Jm : ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
            TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x)
          (K₁ K₃ : ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
            TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x)
          (Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
            TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x),
          (∀ [Fintype (Gen (waveFamily G.F (v i) (γ i))
              (waveFamily G.F (v (i + 1)) (γ (i + 1))))]
            [Fintype (Gen (waveFamily G.F (v i) (γ i)) G.F.core)]
            [DecidableEq (Gen (waveFamily G.F (v i) (γ i)) G.F.core)],
            MiddleMoveInputs N M G.F.lower (waveFamily G.F (v i) (γ i))
              (waveFamily G.F (v (i + 1)) (γ (i + 1))) G.F.core (twistedPoints G.F G.p) J₁ Jm J₂'
              J₁' J₂ J₃ K₁ K₂ K₃ K₄ Jr (fun _ : Unit => θ i) (θ' i) (θ' (i + 1))
              (bridgeLabel q M i) fun _ _ => 0) ∧
          IsHatBijective
            (coefficientsAt (middleDifferential N M G.F.lower (waveFamily G.F (v i) (γ i))
              (twistedPoints G.F G.p) J₁))
            (coefficientsAt (middleDifferential N M G.F.lower
              (waveFamily G.F (v (i + 1)) (γ (i + 1))) (twistedPoints G.F G.p) J₁'))
            (coefficientsAt (middleMoveMap N M G.F.lower (waveFamily G.F (v i) (γ i))
              (waveFamily G.F (v (i + 1)) (γ (i + 1))) (twistedPoints G.F G.p) K₁
              fun _ : Unit => θ i)) := fun i => by
    by_cases hi : i < a * q + 1
    swap
    · exact ⟨univ, univ_mem, fun _ => True, fun _ => True, fun _ => True, fun _ => True,
        fun _ => True, fun hi' => absurd hi' hi⟩
    obtain ⟨Δ, hB, hV, hg⟩ := hΔ i hi
    obtain ⟨Δ', hB', hV', hg'⟩ := hΔ' i hi
    obtain ⟨O, hO, A, A', C, C', E, hE⟩ :=
      h.exists_move ho hi h₁ h₂ h₃ hB hV hg hB' hV' hg' hθ hθ' hinj hinj' N M hN
    exact ⟨O, hO, A, A', C, C', E, fun _ => hE⟩
  choose O hO A A' C C' E hkey using key
  refine ⟨⋂ i : Fin (a * q + 1), O i, Filter.iInter_mem.2 fun i => hO i,
    fun i β => if (β = true ∧ i < a * q + 1) ∨ i = 0 then A i else A' (i - 1),
    fun i β => if (β = true ∧ i < a * q + 1) ∨ i = 0 then C i else C' (i - 1), E,
    fun i hi β => ?_, fun i hi => (hkey i (Nat.lt_succ_of_le hi)).2.2.2.2.1, ?_⟩
  · beta_reduce
    split_ifs with hc
    · have hi' : i < a * q + 1 := hc.elim (fun e => e.2) fun e => e ▸ Nat.succ_pos _
      exact ⟨(hkey i hi').1, (hkey i hi').2.2.1⟩
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by
        have : i ≠ 0 := fun e => hc (Or.inr e)
        omega⟩
      exact ⟨(hkey j hi).2.1, (hkey j hi).2.2.2.1⟩
  intro J Jc Je oe pe hE hJ hJc
  -- the families
  have hfam : ∀ i, ∃ (F₁ F₂ : (ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
      TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x) →
        Prop), i < a * q + 1 →
      HoldsForGenericTriangleFamily (range ∘ G.F.lower) (range ∘ waveFamily G.F (v i) (γ i))
        (range ∘ G.F.core) B V g (J i) (Jc i) Je F₁ ∧
      HoldsForGenericTriangleFamily (range ∘ G.F.lower)
        (range ∘ waveFamily G.F (v (i + 1)) (γ (i + 1))) (range ∘ G.F.core) B V g (J (i + 1))
          (Jc (i + 1)) Je F₂ ∧ _ := fun i => by
    by_cases hi : i < a * q + 1
    swap
    · exact ⟨fun _ => True, fun _ => True, fun hi' => absurd hi' hi⟩
    obtain ⟨o₁, p₁, g₁⟩ := hJ i hi.le
    obtain ⟨o₁', p₁', g₁'⟩ := hJ (i + 1) hi
    obtain ⟨o₂, p₂, g₂⟩ := hJc i hi.le
    obtain ⟨o₂', p₂', g₂'⟩ := hJc (i + 1) hi
    have hO : ∀ {x}, x ∈ ⋂ i : Fin (a * q + 1), O i → x ∈ O i := fun hx =>
      mem_iInter.1 hx ⟨i, hi⟩
    obtain ⟨F₁, F₂, hF₁, hF₂, hin⟩ := (hkey i hi).2.2.2.2.2 _ (hO o₁) _ (hO o₁') _ (hO o₂) _
      (hO o₂') _ (hO oe) p₁ p₁' p₂ p₂' pe
      (by simpa [hi] using g₁ true) (by simpa using g₁' false)
      (by simpa [hi] using g₂ true) (by simpa using g₂' false) (hE i (Nat.lt_succ_iff.1 hi))
    exact ⟨F₁, F₂, fun _ => ⟨hF₁, hF₂, hin⟩⟩
  choose F₁ F₂ hF using hfam
  refine ⟨fun i β => if (β = true ∧ i < a * q + 1) ∨ i = 0 then F₁ i else F₂ (i - 1),
    fun i hi β => ?_, fun K hK => ?_⟩
  · beta_reduce
    split_ifs with hc
    · exact (hF i (hc.elim (fun e => e.2) fun e => e ▸ Nat.succ_pos _)).1
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by
        have : i ≠ 0 := fun e => hc (Or.inr e)
        omega⟩
      exact (hF j hi).2.1
  have hall : ∀ i, ∃ (Jm : ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
      TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x)
      (K₁ K₃ : ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
        TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x)
      (Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
        TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x),
      i < a * q + 1 → _ := fun i => by
    by_cases hi : i < a * q + 1
    swap
    · exact ⟨Je, K i, K i, fun u => K i u.2, fun hi' => absurd hi' hi⟩
    obtain ⟨Jm, K₁, K₃, Jr, hin⟩ := (hF i hi).2.2 (K i) (K (i + 1))
      (by simpa [hi] using hK i hi.le true) (by simpa using hK (i + 1) hi false)
    exact ⟨Jm, K₁, K₃, Jr, fun _ => hin⟩
  choose Jm K₁ K₃ Jr hin using hall
  exact ⟨Jm, K₁, K₃, Jr, fun i hi => (hin i hi).1, fun i hi => (hin i hi).2⟩

end SurgeryGeometry.IsBridgeChain

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
