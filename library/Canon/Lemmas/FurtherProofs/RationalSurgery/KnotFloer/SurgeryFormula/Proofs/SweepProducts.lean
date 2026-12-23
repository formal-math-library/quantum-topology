/-
The products of the three steps of a sweep, by one generic family each.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductThirdCycle
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SweepLastPlaces
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SweepRow

/-!
# The products of a sweep

The regions of the strands of a step are finitely many, one for each residue, so near the complex
structure every generic set of families of the quadruple of the step holds one family with all
products of the step.  At the two points across the first slot of the row of `z` the first two
steps carry the corner of a strand to the corner of the same strand with label zero; the third,
read at `w`, carries the corner of the strand of the window of the finger to that of the next
window, with the label one exactly when that window is the one of the two points.

## Main results

* `KnotFloer.SurgeryFormula.exists_nhds_meetsGeneric_of_regions`: one family for some regions.
* `KnotFloer.SurgeryFormula.exists_nhds_product_of_meetsGeneric`: the same in the names of a move.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_firstProducts`, `exists_secondProducts`,
  `exists_thirdProducts`: the products of the three steps.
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

/-- **One family for the regions of a step**: what non-negative multiplicities and an odd count at
each of finitely many reference regions of the last three families of an admissible quadruple give
is met by every generic set near the complex structure. -/
theorem exists_nhds_meetsGeneric_of_regions {M : MultiDiagram 4}
    {A B C : Fin M.d → Circle → M.Surface} (hA : M.curve 1 = A) (hB : M.curve 2 = B)
    (hC : M.curve 3 = C) {o : Type*} [Finite o] {R : o → MoveRegions A B C} {x : o → Gen A B}
    {θ : o → Gen B C} {z : o → Gen A C} (hR : ∀ k, (R k).IsReference (x k) (θ k) (z k))
    (Δ : MultiAnalyticData M) (hadm : M.IsAdmissible) (hw : ∀ k m j, M.w m ∉ (R k).K j)
    {Q : (ℂ → ∀ p : SymmetricProductSpace M.Surface M.d,
      TangentSpace 𝓘(ℝ, Fin M.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) p) → Prop}
    (hQ : ∀ L, (∀ a b c (s : Triangle A B C L a b c) (p : M.Surface),
        p ∉ circleSet A ∪ circleSet B ∪ circleSet C →
          ∀ n, IsTriangleMultiplicity p s.1.1 n → 0 ≤ n) →
      (∀ k, Odd (Nat.card {s : Triangle A B C L (x k) (θ k) (z k) //
        ∀ p ∈ (R k).testSet, IsTriangleMultiplicity p s.1.1 0})) → Q L) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace M.Surface M.d)),
      Plus.MeetsGeneric Δ O 1 2 3 (by decide) (by decide) (by decide) fun _ _ _
        (L : ℂ → ∀ p : SymmetricProductSpace M.Surface M.d,
          TangentSpace 𝓘(ℝ, Fin M.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) p) => Q L := by
  subst hA hB hC
  obtain ⟨O, hO, h⟩ := MoveRegions.IsReference.exists_nhds_forall_generic hR Δ hadm (by decide)
    (by decide) (by decide) hw
  refine ⟨O, hO, fun J₁ m₁ J₂ m₂ J₃ m₃ p₁ p₂ p₃ P hP => ?_⟩
  obtain ⟨L, hL, hnn, hodd⟩ := h J₁ m₁ J₂ m₂ J₃ m₃ p₁ p₂ p₃ P hP
  exact ⟨L, hL, hQ L hnn hodd⟩

/-- **The product of a move at generic choices**, in the names of its families and of the common
data: a condition that every generic set of the last triple meets is met for all nearly symmetric
paths near the complex structure. -/
theorem exists_nhds_product_of_meetsGeneric {M : MultiDiagram 4}
    {A B C : Fin M.d → Circle → M.Surface} (hA : M.curve 1 = A) (hB : M.curve 2 = B)
    (hC : M.curve 3 = C) {Δ : MultiAnalyticData M} {U : Set M.Surface}
    {V : Set (SymmetricProductSpace M.Surface M.d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : M.Surface => TangentSpace 𝓘(ℝ, ℂ) p}
    (hU : Δ.marked = U) (hV : Δ.nearDiagonal = V) (hg : Δ.metric = g)
    {Q : (ℂ → ∀ p : SymmetricProductSpace M.Surface M.d,
      TangentSpace 𝓘(ℝ, Fin M.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) p) → Prop}
    (h : ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace M.Surface M.d)),
      Plus.MeetsGeneric Δ O 1 2 3 (by decide) (by decide) (by decide) fun _ _ _
        (L : ℂ → ∀ p : SymmetricProductSpace M.Surface M.d,
          TangentSpace 𝓘(ℝ, Fin M.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) p) => Q L) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace M.Surface M.d)),
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₁ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₂ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₃ →
        ∀ P, HoldsForGenericTriangleFamily (range ∘ A) (range ∘ B) (range ∘ C) U V g J₁ J₂ J₃ P →
          ∃ L, P L ∧ Q L := by
  subst hA hB hC hU hV hg
  obtain ⟨O, hO, h⟩ := h
  exact ⟨O, hO, h⟩

/-- The offsets of the strands are those of their residues. -/
theorem exists_strandOffset_residue {q : ℕ} (hq : 0 < q) (ε x s₀ : ℝ) (j : ℤ) :
    ∃ k : Fin q, strandOffset q ε x s₀ ((k : ℕ) : ℤ) = strandOffset q ε x s₀ j := by
  have h0 := Int.emod_nonneg j (b := q) (by omega)
  have h1 := Int.emod_lt_of_pos j (b := q) (by omega)
  refine ⟨⟨(j % q).toNat, by omega⟩, ?_⟩
  rw [strandOffset, strandOffset, Int.toNat_of_nonneg h0, Int.emod_emod]

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [PreconnectedSpace S] {t : ℕ} {F : WindingFrame S (t + 1)} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {ι : S → Y}
  {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ κ ν ρ' : ℝ}
  {γ δ : Circle → S} {i : ℤ} {Z : Set S} {G : ℝ × ℝ → S} {e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S}

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)

include D

variable (hG : IsCurveBand T ι q
    (stackedLevel (n + q * m) a₀ δ₀ (angleStrands σ (twistLevel q n m a ε (b + c)))) ρ' G)
  (P : IsFingerPush F a₀ δ₀ q i κ ν δ Z G e) (hz : F.zPoint ∈ Z)
  (hfree : ∀ j, ∀ y ∈ Icc F.s₀ (F.s₀ + π), y ∉ F.level F.μ j)
  (hκ : 0 ≤ κ) (hν : 0 < ν) (hb8 : b + ε * q ≤ F.s₀ + 1 / 8)

include hG P hz hfree hκ hν hb8

/-- **The products of the first step.**  At the two points across the first slot one generic
family carries the corner of each strand to that of the same strand, with label zero. -/
theorem exists_firstProducts (hκν : κ + ν < 1 / 8)
    (hclear : ∀ s, |dipHeight κ F.s₀ s| ≤ 1 / 4 ∨
      F.band F.μ (s, dipHeight κ F.s₀ s) ∉ circleSet (fractionalFamily F δ)) :
    ∃ (θ : Gen F.core (dipFamily F κ)) (x : ℤ → Gen (fractionalFamily F δ) F.core)
      (x' : ℤ → Gen (fractionalFamily F δ) (dipFamily F κ)) (Z₁ : ℝ),
      Z₁ ∈ Ioo (8 / 5 : ℝ) 2 ∧ dippedHeight κ Z₁ = 0 ∧
      θ.1 = moveTuple F 0 dipWave (F.band F.μ (F.s₀ + π + Z₁, 0)) ∧
      (∀ j, (x j).1 = moveTuple F (1 / 4, 0) 0
        (F.band F.μ (F.s₀ + π + strandOffset q ε (b + c) F.s₀ j, 0))) ∧
      (∀ j, (x' j).1 = moveTuple F (1 / 4, 0) dipWave
        (F.band F.μ (F.s₀ + π + strandOffset q ε (b + c) F.s₀ j,
          dipHeight κ F.s₀ (F.s₀ + π + strandOffset q ε (b + c) F.s₀ j)))) ∧
      ∃ ρ ∈ Ioo (0 : ℝ) (1 / 4), ∀ v ∈ Ioc 0 ρ, ∀ (W : IsWaveQuadruple F ![(1 / 4, 0), 0, dipWave]
          ![δ, F.core F.μ, graphCircle (F.band F.μ) (dipHeight κ F.s₀)])
        (hp : ∀ l, G (windowParam a₀ δ₀ q 0 (1 / 4), v) ∉ circleSet (waveFamilies F
          ![(1 / 4, 0), 0, dipWave]
          ![δ, F.core F.μ, graphCircle (F.band F.μ) (dipHeight κ F.s₀)] l)),
        (W.diagram _ hp).IsAdmissible → ∀ Δ : MultiAnalyticData (W.diagram _ hp),
        ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace (W.diagram _ hp).Surface
            (W.diagram _ hp).d)),
          Plus.MeetsGeneric Δ O 1 2 3 (by decide) (by decide) (by decide) fun _ _ _
            (L : ℂ → ∀ p : SymmetricProductSpace S (t + 1),
              TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p) =>
            ∀ (j : ℤ) (N m' : ℕ) y [Decidable (y = x' j)],
              triangleSum (twistedValue N m') (fractionalFamily F δ) F.core (dipFamily F κ)
                ![G (windowParam a₀ δ₀ q 0 (1 / 4), v), G (windowParam a₀ δ₀ q 0 (1 / 4), -v),
                  G (windowParam a₀ δ₀ q 0 (1 / 4), v)] L (x j) θ y =
                if y = x' j then AddMonoidAlgebra.single 0 1 else 0 := by
  classical
  obtain ⟨θ, Z₁, hZ, hZ0, hθ, h⟩ := D.exists_firstProduct hκ (by linarith) hclear hb8
  choose x x' R hx hx' hR hprod using h
  obtain ⟨ρ, hρ, -, -, hpts⟩ := D.exists_row hG P hz hfree hκ hν hκν
  refine ⟨θ, x, x', Z₁, hZ, hZ0, hθ, hx, hx', ρ, hρ, fun v hv W hp hadm Δ => ?_⟩
  set y₀ := windowParam a₀ δ₀ q 0 (1 / 4)
  set w : Fin 3 → S := ![G (y₀, v), G (y₀, -v), G (y₀, v)] with hw
  have hfit : ∀ k, ∃ u : ℝ, u ≠ 0 ∧ |u| ≤ ρ ∧ w k = G (y₀, u) := fun k => by
    have hv' : |v| ≤ ρ := by rw [abs_of_pos hv.1]; exact hv.2
    fin_cases k
    exacts [⟨v, hv.1.ne', hv', rfl⟩, ⟨-v, neg_ne_zero.2 hv.1.ne', by rwa [abs_neg], rfl⟩,
      ⟨v, hv.1.ne', hv', rfl⟩]
  choose u hu hu' he using hfit
  have hfit := fun k => hpts (u k) (hu k) (hu' k) (w k) (he k)
  have hj := fun j N m' => hprod j N m' w (hfit 0).2.2.2.1 (fun k => (hfit k).2.1)
    fun k _ => (hfit k).2.2.2.2.2.1
  refine exists_nhds_meetsGeneric_of_regions (M := W.diagram _ hp)
    (congrFun (waveFamilies_first κ δ) 1) (congrFun (waveFamilies_first κ δ) 2)
    (congrFun (waveFamilies_first κ δ) 3) (R := fun k : Fin q => R (k : ℕ))
    (fun k => hR _) Δ hadm (fun k _ l => (hj _ 0 0).1 l) fun L hnn hodd j N m' y _ => ?_
  obtain ⟨k, hk⟩ := exists_strandOffset_residue D.second.strands.pos ε (b + c) F.s₀ j
  have e₁ : x j = x (k : ℕ) := Subtype.ext (by rw [hx, hx, hk])
  have e₂ : x' j = x' (k : ℕ) := Subtype.ext (by rw [hx', hx', hk])
  rw [e₁, (hj (k : ℕ) N m').2 L (fun a s p hp n => hnn _ _ a s p hp n) (hodd k) y,
    ← AddMonoidAlgebra.one_def]
  simp only [e₂]

/-- **The products of the second step.**  At the same points one generic family carries the
corner of each strand to that of the same strand, with label zero. -/
theorem exists_secondProducts (hκν : κ + ν < 1 / 16)
    (hclear : ∀ s, |dipHeight κ F.s₀ s| ≤ 1 / 4 ∨
      F.band F.μ (s, dipHeight κ F.s₀ s) ∉ circleSet (fractionalFamily F δ))
    (hclear' : ∀ s, |lowHeight κ ν F.s₀ s| ≤ 1 / 4 ∨
      F.band F.μ (s, lowHeight κ ν F.s₀ s) ∉ circleSet (fractionalFamily F δ))
    (hfix : ∀ p ∈ circleSet (fractionalFamily F δ) ∪
      range (graphCircle (F.band F.μ) (dipHeight κ F.s₀)) ∪ halfBands F ∪
      range (graphCircle (F.band F.μ) fun _ => -(1 / 16)), e p = p) :
    ∃ (θ : Gen (dipFamily F κ) (pushedFamily F κ ν e))
      (x : ℤ → Gen (fractionalFamily F δ) (dipFamily F κ))
      (x' : ℤ → Gen (fractionalFamily F δ) (pushedFamily F κ ν e)) (Z₂ : ℝ),
      Z₂ ∈ Ioo (1 / 2 : ℝ) (3 / 4) ∧ loweredHeight κ ν Z₂ = dippedHeight κ Z₂ ∧
      θ.1 = moveTuple F dipWave lowWave (F.band F.μ (F.s₀ + π + Z₂, -(1 / 8))) ∧
      (∀ j, (x j).1 = moveTuple F (1 / 4, 0) dipWave
        (F.band F.μ (F.s₀ + π + strandOffset q ε (b + c) F.s₀ j,
          dipHeight κ F.s₀ (F.s₀ + π + strandOffset q ε (b + c) F.s₀ j)))) ∧
      (∀ j, (x' j).1 = moveTuple F (1 / 4, 0) lowWave
        (F.band F.μ (F.s₀ + π + strandOffset q ε (b + c) F.s₀ j,
          lowHeight κ ν F.s₀ (F.s₀ + π + strandOffset q ε (b + c) F.s₀ j)))) ∧
      ∃ ρ ∈ Ioo (0 : ℝ) (1 / 4), ∀ v ∈ Ioc 0 ρ, ∀ (W : IsWaveQuadruple F
          ![(1 / 4, 0), dipWave, lowWave] ![δ, graphCircle (F.band F.μ) (dipHeight κ F.s₀),
            ⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)])
        (hp : ∀ l, G (windowParam a₀ δ₀ q 0 (1 / 4), v) ∉ circleSet (waveFamilies F
          ![(1 / 4, 0), dipWave, lowWave] ![δ, graphCircle (F.band F.μ) (dipHeight κ F.s₀),
            ⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)] l)),
        (W.diagram _ hp).IsAdmissible → ∀ Δ : MultiAnalyticData (W.diagram _ hp),
        ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace (W.diagram _ hp).Surface
            (W.diagram _ hp).d)),
          Plus.MeetsGeneric Δ O 1 2 3 (by decide) (by decide) (by decide) fun _ _ _
            (L : ℂ → ∀ p : SymmetricProductSpace S (t + 1),
              TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p) =>
            ∀ (j : ℤ) (N m' : ℕ) y [Decidable (y = x' j)],
              triangleSum (twistedValue N m') (fractionalFamily F δ) (dipFamily F κ)
                (pushedFamily F κ ν e)
                ![G (windowParam a₀ δ₀ q 0 (1 / 4), v), G (windowParam a₀ δ₀ q 0 (1 / 4), -v),
                  G (windowParam a₀ δ₀ q 0 (1 / 4), v)] L (x j) θ y =
                if y = x' j then AddMonoidAlgebra.single 0 1 else 0 := by
  classical
  obtain ⟨θ, Z₂, hZ, hZ0, hθ, h⟩ :=
    D.exists_secondProduct hκ hν hκν hclear hclear' e hfix P.det_pos hb8
  choose x x' R hx hx' hR hprod using h
  obtain ⟨ρ, hρ, -, hseg, hpts⟩ := D.exists_row hG P hz hfree hκ hν (hκν.trans (by norm_num))
  refine ⟨θ, x, x', Z₂, hZ, hZ0, hθ, hx, hx', ρ, hρ, fun v hv W hp hadm Δ => ?_⟩
  set y₀ := windowParam a₀ δ₀ q 0 (1 / 4)
  set w : Fin 3 → S := ![G (y₀, v), G (y₀, -v), G (y₀, v)] with hw
  have hfit : ∀ k, ∃ u : ℝ, u ≠ 0 ∧ |u| ≤ ρ ∧ w k = G (y₀, u) := fun k => by
    have hv' : |v| ≤ ρ := by rw [abs_of_pos hv.1]; exact hv.2
    fin_cases k
    exacts [⟨v, hv.1.ne', hv', rfl⟩, ⟨-v, neg_ne_zero.2 hv.1.ne', by rwa [abs_neg], rfl⟩,
      ⟨v, hv.1.ne', hv', rfl⟩]
  choose u hu hu' he using hfit
  have hfit := fun k => hpts (u k) (hu k) (hu' k) (w k) (he k)
  have hj := fun j N m' => hprod j N m' w (hfit 0).2.2.2.2.1
    (fun k => ⟨he k ▸ (hseg (u k) (hu' k)).1, (hfit k).2.2.1⟩)
    fun k _ => (hfit k).2.2.2.2.2.2.1
  refine exists_nhds_meetsGeneric_of_regions (M := W.diagram _ hp)
    (congrFun (waveFamilies_second κ ν δ e) 1) (congrFun (waveFamilies_second κ ν δ e) 2)
    (congrFun (waveFamilies_second κ ν δ e) 3) (R := fun k : Fin q => R (k : ℕ))
    (fun k => hR _) Δ hadm (fun k _ l => (hj _ 0 0).1 l) fun L hnn hodd j N m' y _ => ?_
  obtain ⟨k, hk⟩ := exists_strandOffset_residue D.second.strands.pos ε (b + c) F.s₀ j
  have e₁ : x j = x (k : ℕ) := Subtype.ext (by rw [hx, hx, hk])
  have e₂ : x' j = x' (k : ℕ) := Subtype.ext (by rw [hx', hx', hk])
  rw [e₁, (hj (k : ℕ) N m').2 L (fun a s p hp n => hnn _ _ a s p hp n) (hodd k) y,
    ← AddMonoidAlgebra.one_def]
  simp only [e₂]

/-- **The product of the third step.**  Read at `w`, one generic family carries the corner of the
strand of the window of the finger to that of the next window, with the label one if `q` divides
`i + 1` and else zero. -/
theorem exists_thirdProducts (hκν : κ + ν < 1 / 8)
    (hclear : ∀ s, |lowHeight κ ν F.s₀ s| ≤ 1 / 4 ∨
      F.band F.μ (s, lowHeight κ ν F.s₀ s) ∉ circleSet (fractionalFamily F δ))
    (hrad : ∀ r : ℝ, |r| ≤ 1 / 4 → F.band F.μ (F.s₀, r) ∈ Z) :
    ∃ (θ : Gen (pushedFamily F κ ν e) F.core)
      (x : Gen (fractionalFamily F δ) (pushedFamily F κ ν e))
      (x' : Gen (fractionalFamily F δ) F.core) (u₁ : ℝ),
      u₁ ∈ Ioo (1 / 4 : ℝ) (1 / 2) ∧
      fingerEdge a₀ δ₀ q i ν u₁ = windowParam a₀ δ₀ q (i + 1) 0 ∧
      θ.1 = moveTuple F lowWave 0 (G (windowParam a₀ δ₀ q (i + 1) 0, u₁)) ∧
      x.1 = moveTuple F (1 / 4, 0) lowWave
        (F.band F.μ (F.s₀ + π + strandOffset q ε (b + c) F.s₀ ((n + q * m) * i),
          lowHeight κ ν F.s₀ (F.s₀ + π + strandOffset q ε (b + c) F.s₀ ((n + q * m) * i)))) ∧
      x'.1 = moveTuple F (1 / 4, 0) 0
        (F.band F.μ (F.s₀ + π + strandOffset q ε (b + c) F.s₀ ((n + q * m) * (i + 1)), 0)) ∧
      ∃ ρ ∈ Ioo (0 : ℝ) (1 / 4), ∀ v ∈ Ioc 0 ρ, ∀ (W : IsWaveQuadruple F ![(1 / 4, 0), lowWave, 0]
          ![δ, ⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀), F.core F.μ])
        (hw : ∀ l, F.wPoint ∉ circleSet (waveFamilies F ![(1 / 4, 0), lowWave, 0]
          ![δ, ⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀), F.core F.μ] l)),
        (W.diagram _ hw).IsAdmissible → ∀ Δ : MultiAnalyticData (W.diagram _ hw),
        ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace (W.diagram _ hw).Surface
            (W.diagram _ hw).d)),
          Plus.MeetsGeneric Δ O 1 2 3 (by decide) (by decide) (by decide) fun _ _ _
            (L : ℂ → ∀ p : SymmetricProductSpace S (t + 1),
              TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p) =>
            ∀ (N m' : ℕ) y [Decidable (y = x')],
              triangleSum (twistedValue N m') (fractionalFamily F δ) (pushedFamily F κ ν e) F.core
                ![F.wPoint, G (windowParam a₀ δ₀ q 0 (1 / 4), -v),
                  G (windowParam a₀ δ₀ q 0 (1 / 4), v)] L x θ y =
                if y = x' then AddMonoidAlgebra.single
                  ((if (q : ℤ) ∣ i + 1 then 1 else 0 : ℤ) : ZMod m') 1 else 0 := by
  classical
  have hq := D.second.strands.pos
  have hν8 : ν < 1 / 8 := by linarith
  have hm := fun s => moveHeight_mem hκ hν.le hκν F.s₀ s
  obtain ⟨u₁, x, θ, x', R, hu₁, hgu, hx, hθ, hx', hR, hprod⟩ :=
    D.exists_thirdProduct P hκ hν hκν hclear
  obtain ⟨ρ, hρ, -, -, hpts⟩ := D.exists_row hG P hz hfree hκ hν hκν
  have hslot : ∀ j : ℤ,
      F.s₀ + π + strandOffset q ε (b + c) F.s₀ j = b + c + π + ε * ((j % q : ℤ) : ℝ) := fun j => by
    rw [strandOffset]; ring
  refine ⟨θ, x, x', u₁, hu₁, hgu, hθ, ?_, ?_, ρ, hρ, fun v hv W hw hadm Δ => ?_⟩
  · obtain ⟨h1, h2⟩ := D.strandOffset_mem ((n + q * m) * i)
    have h := productHeight_of_le (κ := κ) (δ := ν)
      (u := strandOffset q ε (b + c) F.s₀ ((n + q * m) * i)) (by linarith) (by linarith)
    have hd : ∀ o : ℝ, 0 < o → o < 1 / 8 → cosineHump (1 / 4) (3 / 4) o = 0 := fun o ho ho' =>
      cosineHump_eq_zero (by norm_num) (by rw [abs_of_neg (by linarith)]; linarith)
        (by rw [abs_of_neg (by linarith)]; linarith [Real.pi_gt_three])
    have hc := hd _ h1 (by linarith)
    rw [hx, D.apply_windowParam i (abs_le.2 ⟨by linarith, by linarith⟩), lowHeight,
      add_sub_cancel_left, h.2, hc, hslot]
    simp [lowWave]
  · rw [hx', D.apply_windowParam _ (by norm_num), hslot]
  set y₀ := windowParam a₀ δ₀ q 0 (1 / 4)
  set w : Fin 3 → S := ![F.wPoint, G (y₀, -v), G (y₀, v)] with hw'
  have hv' : v ∈ Ioo (0 : ℝ) (1 / 4) := ⟨hv.1, hv.2.trans_lt hρ.2⟩
  have habs : |v| ≤ ρ := by rw [abs_of_pos hv.1]; exact hv.2
  have hout : ∀ k, k ≠ 0 → w k ∈ tripleOutside F (fractionalFamily F δ)
      (waveFamily F (0, 1 / 16) (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀))) F.core := by
    intro k hk
    fin_cases k
    · exact absurd rfl hk
    · exact (hpts (-v) (neg_ne_zero.2 hv.1.ne') (by rwa [abs_neg]) _ rfl).2.2.2.2.2.2.2
    · exact (hpts v hv.1.ne' habs _ rfl).2.2.2.2.2.2.2
  have hlow : lowHeight κ ν F.s₀ F.s₀ = -(1 / 4) - κ - ν := by
    obtain ⟨-, -, hgp⟩ := moveHeight_spec κ ν F.s₀
    rw [lowHeight, show F.s₀ - (F.s₀ + π) = π + ((-1 : ℤ) : ℝ) * (2 * π) by push_cast; ring,
      (productHeight_spec κ ν).2.2.int_mul (-1) π, productHeight_pi.2]
  have hA : ∀ r : ℝ, |r| ≤ 1 / 4 → F.band F.μ (F.s₀, r) ∉ circleSet (fractionalFamily F δ) :=
    fun r hr h => D.segment_notMem hr (Or.inr h)
  have hr₁ : (1 / 8 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) := by norm_num
  have hj := fun N m' => hprod N m' w (1 / 8) (if (q : ℤ) ∣ i + 1 then 1 else 0)
    ⟨-(1 / 4), by norm_num, by norm_num, by rw [hlow]; intro h; linarith, rfl,
      hrad _ (by norm_num), hA _ (by norm_num)⟩
    (D.row_label P hν hν8 hv' rfl rfl hout) hr₁ (hrad _ (by norm_num)) (hA _ (by norm_num))
    (P.hasMeridianClasses_third hq D.second.frame.pos D.second.frame.le_one hν hν8 (by norm_num)
      (by norm_num) (fun s => (hm s).2.1.trans (by norm_num)) (fun s => (hm s).2.2)
      (r := -(1 / 4)) ⟨by rw [hlow]; linarith, by norm_num⟩ ⟨hr₁.1, by norm_num⟩
      (hrad _ (by norm_num)) (hrad _ (by norm_num)) θ)
  refine exists_nhds_meetsGeneric_of_regions (M := W.diagram _ hw)
    (congrFun (waveFamilies_third κ ν δ e) 1) (congrFun (waveFamilies_third κ ν δ e) 2)
    (congrFun (waveFamilies_third κ ν δ e) 3) (R := fun _ : Unit => R)
    (fun _ => hR) Δ hadm (fun _ _ l => (hj 0 0).1 l) fun L hnn hodd N m' y _ => ?_
  exact (hj N m').2 L (fun a s p hp n => hnn _ _ a s p hp n) (hodd ()) y

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
