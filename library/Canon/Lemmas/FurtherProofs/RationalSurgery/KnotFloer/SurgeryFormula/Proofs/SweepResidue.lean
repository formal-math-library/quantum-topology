/-
The sweep of one residue from its three moves at generic choices.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.LevelLabels
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductThird
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SweepGeneric
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SweepLevel
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SweepPurity

/-!
# The sweep of one residue

The finger of the move of a residue starts in its window, and the labels are read across the first
strand of the cluster in the row of `z`, so the label of the last product is one exactly when the
finger ends in that window.  So the three moves at generic choices give, for paths and a family of
the outer triple in generic sets and below every bound, counts between the copies of one degree
that commute with the discs at `z` and at `w`, and the homotopy of every label.

## Main definitions

* `KnotFloer.SurgeryFormula.IsTwistedSystem.HasResidueSweep`: the sweep at given choices.

## Main results

* `KnotFloer.SurgeryFormula.sweepOffset_next`: the windows from the next residue to the cut.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_residueSweep`: the sweep of a residue.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted
  FloerAnalysis.FlavourLevels HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis.Degeneration (Gen Disc exponent existsUnique_mult exponent_apply)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

/-- **The windows from the next residue to the cut before the first window**: one fewer, but `q`
more from the residue whose window ends at that cut. -/
theorem sweepOffset_next {q : ℕ} (hq : 0 < q) {N r r' : ℤ}
    (h : (strandWindow q N r' - strandWindow q N r - 1) % (q : ℤ) = 0) :
    sweepOffset q N (-1) r' + 1 = sweepOffset q N (-1) r +
      q * (if (q : ℤ) ∣ strandWindow q N r + 1 then 1 else 0) := by
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h
  simp only [sweepOffset]
  set W := strandWindow q N r
  rw [show (-1 : ℤ) - strandWindow q N r' = (-1 - W) - 1 + (q : ℤ) * -k by linarith,
    Int.add_mul_emod_self_left]
  have h0 := Int.emod_nonneg (-1 - W) hqz.ne'
  have h1 := Int.emod_lt_of_pos (-1 - W) hqz
  have hdiv : (q : ℤ) ∣ W + 1 ↔ (-1 - W) % (q : ℤ) = 0 := by
    rw [← dvd_neg, show -(W + 1) = -1 - W by ring, Int.dvd_iff_emod_eq_zero]
  set c := (-1 - W) % (q : ℤ) with hc
  have e : (-1 - W - 1) % (q : ℤ) = (c - 1) % q := by rw [hc, Int.emod_sub_emod]
  rw [e]
  split_ifs with hd
  · rw [hdiv] at hd
    rw [hd, zero_sub, show (-1 : ℤ) = q - 1 + (q : ℤ) * -1 by ring, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by omega) (by omega)]
    ring
  · have hne : c ≠ 0 := fun h => hd (hdiv.2 h)
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    ring

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

/-- The counts of the discs at a point at which they have the multiplicities at the first of the
points of some finite weighted sum are the numbers of discs. -/
private theorem count_eq_natCard {d : ℕ} {α β : Fin d → Circle → S} {w : Fin 3 → S} {N : ℕ}
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hα : IsCurveFamily α) (hβ : IsCurveFamily β) (hαβ : Crosses α β) {p : S}
    (hp : p ∈ offCurves (range ∘ α) (range ∘ β))
    (hw : ∀ i, w i ∈ offCurves (range ∘ α) (range ∘ β)) {x y : Gen α β}
    (hfin : (support (discWeight (baseValue N) α β w J (x := x) (y := y))).Finite)
    (hnn : ∀ (t : Disc α β J x y) i k,
      IsClassMultiplicity (range ∘ α) (range ∘ β) (w i) t.1.1 k → 0 ≤ k)
    (hiff : ∀ (t : Disc α β J x y) k, IsClassMultiplicity (range ∘ α) (range ∘ β) p t.1.1 k ↔
      IsClassMultiplicity (range ∘ α) (range ∘ β) (w 0) t.1.1 k) {n : ℤ} (hn : n < N) :
    DiscLevels.count α β p J x y n = (Nat.card {t : Disc α β J x y //
      IsClassMultiplicity (range ∘ α) (range ∘ β) p t.1.1 n} : ZMod 2) := by
  rcases lt_or_ge n 0 with hn0 | hn0
  · rw [DiscLevels.count_of_neg x y hn0, Nat.card_eq_zero.2 (Or.inl ⟨fun t => ?_⟩), Nat.cast_zero]
    have := hnn t.1 0 n ((hiff t.1 n).1 t.2)
    omega
  refine DiscLevels.levelCount_eq_natCard hα hβ hαβ hp hn0 ?_
  refine (((finite_support_of_values (fun _ => weight_labelledValue_eq_zero _ (labelStep 0))
    hfin).subset fun t ht h0 => ?_ : {t : Disc α β J x y |
      IsClassMultiplicity (range ∘ α) (range ∘ β) p t.1.1 n}.Finite)).to_subtype
  have e0 : (exponent α β w t.1.1 0 : ℤ) = n := by
    have hm := (hiff t n).1 ht
    rw [exponent_apply hw hm, Int.toNat_of_nonneg hn0]
  have := twistedCoeff_weight (N := N) (m := 0) (exponent α β w t.1.1) hn
    ((exponent α β w t.1.1 2 : ZMod 0) - (exponent α β w t.1.1 1 : ZMod 0))
  rw [show weight (twistedValue N 0) (exponent α β w t.1.1) = 0 from h0, map_zero,
    if_pos ⟨e0, rfl⟩] at this
  exact zero_ne_one this

variable {t : ℕ} [CompactSpace S] {F : WindingFrame S (t + 1)} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K} {φT : Fin t → E3 → Y}
  {ι : S → Y} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ κ ν : ℝ}
  {γ δ : Circle → S} {Z : Set S} {G : ℝ × ℝ → S} {e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S}
  {B : Set S} {V : Set (SymmetricProductSpace S (t + 1))}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

/-- *The sweep of a residue at given choices*: below every bound and for every grading at the two
basepoints, counts between the copies of one degree that commute with the discs at `z` and at `w`,
with the homotopy of every label from the triangles at the corner of `r` to those at `r'`. -/
def IsTwistedSystem.HasResidueSweep (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)
    (Hb : Fin (t + 1) → ℝ → ℝ) (r r' : Fin q)
    (Ja Jc : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x)
    (L : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x) : Prop :=
  ∀ (N₀ : ℕ) {Mw Mz : Gen F.lower F.core → ℤ},
  (∀ x x' (φ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.core)) x.1 x'.1)
    (μ j : ℤ), IsMaslovIndex (range ∘ F.lower) (range ∘ F.core) φ μ →
      IsClassMultiplicity (range ∘ F.lower) (range ∘ F.core) F.wPoint φ j →
        Mw x - Mw x' = μ - 2 * j) →
  (∀ x x' (φ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.core)) x.1 x'.1)
    (μ j : ℤ), IsMaslovIndex (range ∘ F.lower) (range ∘ F.core) φ μ →
      IsClassMultiplicity (range ∘ F.lower) (range ∘ F.core) F.zPoint φ j →
        Mz x - Mz x' = μ - 2 * j) →
  ∃ kz : Gen F.lower F.core → Gen F.lower F.core → ℤ → ZMod 2,
    (∀ x y j, j < 0 → kz x y j = 0) ∧
    (∃ e₀, ∀ x y, ∀ j < (N₀ : ℤ), kz x y j ≠ 0 → Mw y = Mz x + 2 * j + e₀) ∧
    (∀ x y, ∀ j < (N₀ : ℤ),
      convolve (DiscLevels.count F.lower F.core F.zPoint Jc) kz x y j =
        convolve kz (DiscLevels.count F.lower F.core F.wPoint Jc) x y j) ∧
    ∀ (lab : Gen F.lower (fractionalFamily F δ) → ℤ)
      (fz fh : Gen F.lower (fractionalFamily F δ) → Gen F.lower F.core → ℤ → ZMod 2)
      (t : ℤ),
      (∀ x x', ∀ j < (N₀ : ℤ),
        DiscLevels.count F.lower (fractionalFamily F δ) F.wPoint Ja x x' j ≠ 0 →
          lab x = lab x') →
      (∀ x v, lab x = t → ∀ j < (N₀ : ℤ), fz x v j =
        (Nat.card {u : Weighted.Triangle F.lower (fractionalFamily F δ) F.core L x
            (D.secondCorner r) v //
          IsTriangleMultiplicity F.zPoint u.1.1 j ∧
            ∃ i, IsTriangleMultiplicity F.wPoint u.1.1 i ∧
              q * (j - i + F.coreGrading Hb v.1 + a) + (r : ℕ) = t} : ZMod 2)) →
      (∀ x v, lab x = t → ∀ j < (N₀ : ℤ), fh x v j =
        (Nat.card {u : Weighted.Triangle F.lower (fractionalFamily F δ) F.core L x
            (D.secondCorner r') v //
          IsTriangleMultiplicity F.wPoint u.1.1 j ∧
            ∃ i, IsTriangleMultiplicity F.zPoint u.1.1 i ∧
              q * (i - j + F.coreGrading Hb v.1 + a) + (r' : ℕ) = t + (n + q * m)} :
          ZMod 2)) →
      ∃ Hh : {x // lab x = t} → Gen F.lower F.core → ℤ → ZMod 2,
        (∀ x v j, j < 0 → Hh x v j = 0) ∧
        ∀ (x : {x // lab x = t}) v, ∀ j < (N₀ : ℤ),
          convolve (fun x : {x // lab x = t} => fz x) kz x v j + fh x v j =
            convolve (fun x x' : {x // lab x = t} => DiscLevels.count F.lower
              (fractionalFamily F δ) F.wPoint Ja x.1 x'.1) Hh x v j +
            convolve Hh (DiscLevels.count F.lower F.core F.wPoint Jc) x v j

/-- **The sweep of one residue** from its moves at generic choices, read at the points `p±` beside
the first strand in the row of `z`: at generic choices, below every bound and for every grading,
counts between the copies of one degree that commute, and the homotopy of every label. -/
theorem IsTwistedSystem.exists_residueSweep
    (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)
    {Hb : Fin (t + 1) → ℝ → ℝ} {M : Fin (t + 1) → ℝ × ℝ → ℝ} {R : ℝ × ℝ → ℝ} {H₀ : ℝ → ℝ}
    (hM : F.IsBandLifts Hb M) (hH₀ : IsFractionalLift F a₀ δ₀ q (n + q * m) ε (b + c)
      (twistLevel q n m a ε (b + c)) δ (M F.μ) R H₀)
    {r r' : Fin q} (hwin : (strandWindow q (n + q * m) (r' : ℕ) -
      strandWindow q (n + q * m) (r : ℕ) - 1) % (q : ℤ) = 0)
    (P : IsFingerPush F a₀ δ₀ q (strandWindow q (n + q * m) (r : ℕ)) κ ν δ Z G e)
    (hκ : 0 ≤ κ) (hν : 0 < ν) (hκν : κ + ν < 1 / 8)
    (hrad : ∀ s : ℝ, |s| ≤ 1 / 4 → F.band F.μ (F.s₀, s) ∈ Z)
    (hdip : ∀ u, e (graphCircle (F.band F.μ) (dipHeight κ F.s₀) u) =
      graphCircle (F.band F.μ) (dipHeight κ F.s₀) u)
    (h₁ : IsMovePair F 0 dipWave (F.core F.μ) (graphCircle (F.band F.μ) (dipHeight κ F.s₀)))
    (h₂ : IsMovePair F dipWave lowWave (graphCircle (F.band F.μ) (dipHeight κ F.s₀))
      (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
    (h₃ : IsMovePair F lowWave 0 (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀))
      (F.core F.μ))
    (hspan : ∀ c : C(Circle, S), ∃ i j : Fin (t + 1) → ℤ, ∀ u : C(S, Circle),
      Circle.degree (u.comp c) =
        ∑ k, i k * Circle.degree (u.comp ⟨F.lower k, F.isCurveFamily_lower.continuous k⟩) +
          ∑ k, j k * Circle.degree (u.comp ⟨F.core k, F.isCurveFamily_core.continuous k⟩))
    {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) (1 / 4))
    (hrow : ∃ Q : Set S, IsPreconnected Q ∧ F.zPoint ∈ Q ∧
      G (windowParam a₀ δ₀ q 0 (1 / 4), -v) ∈ Q ∧
      ∀ x ∈ Q, x ∉ circleSet F.lower ∪ circleSet F.core ∪ circleSet (dipFamily F κ) ∪
        circleSet (pushedFamily F κ ν e) ∪ circleSet (fractionalFamily F δ))
    (hseg : ∀ s : ℝ, |s| ≤ v → G (windowParam a₀ δ₀ q 0 (1 / 4), s) ∉
      circleSet F.lower ∪ circleSet F.core ∪ circleSet (dipFamily F κ) ∪
        circleSet (pushedFamily F κ ν e))
    {y₁ : Gen (fractionalFamily F δ) (dipFamily F κ)}
    {y₂ : Gen (fractionalFamily F δ) (pushedFamily F κ ν e)}
    {τ₁ : Gen F.core (dipFamily F κ)} {τ₂ : Gen (dipFamily F κ) (pushedFamily F κ ν e)}
    {τ₃ : Gen (pushedFamily F κ ν e) F.core}
    (hm₁ : HasGenericMove F.lower (fractionalFamily F δ) F.core (dipFamily F κ) B V g
      ![G (windowParam a₀ δ₀ q 0 (1 / 4), v), G (windowParam a₀ δ₀ q 0 (1 / 4), -v),
        G (windowParam a₀ δ₀ q 0 (1 / 4), v)] (D.secondCorner r) y₁ τ₁ 0)
    (hm₂ : HasGenericMove F.lower (fractionalFamily F δ) (dipFamily F κ) (pushedFamily F κ ν e)
      B V g ![G (windowParam a₀ δ₀ q 0 (1 / 4), v), G (windowParam a₀ δ₀ q 0 (1 / 4), -v),
        G (windowParam a₀ δ₀ q 0 (1 / 4), v)] y₁ y₂ τ₂ 0)
    (hm₃ : HasGenericMove F.lower (fractionalFamily F δ) (pushedFamily F κ ν e) F.core B V g
      ![F.wPoint, G (windowParam a₀ δ₀ q 0 (1 / 4), -v), G (windowParam a₀ δ₀ q 0 (1 / 4), v)]
      y₂ (D.secondCorner r') τ₃
      (if (q : ℤ) ∣ strandWindow q (n + q * m) (r : ℕ) + 1 then 1 else 0)) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S (t + 1))),
      ∃ (ha : ∃ J, IsNearlySymmetric (range ∘ F.lower) (range ∘ fractionalFamily F δ) B V g J)
        (h₀ : ∃ J, IsNearlySymmetric (range ∘ fractionalFamily F δ) (range ∘ F.core) B V g J)
        (hc : ∃ J, IsNearlySymmetric (range ∘ F.lower) (range ∘ F.core) B V g J)
        (Sa S₀ Sc : (ℝ → ∀ x : SymmetricProductSpace S (t + 1),
          TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x) →
            Prop),
        (HeegaardFloer.HoldsForGenericPath ha Sa ∧ HeegaardFloer.HoldsForGenericPath h₀ S₀ ∧
          HeegaardFloer.HoldsForGenericPath hc Sc) ∧
        ∀ Ja ∈ O, ∀ J₀ ∈ O, ∀ Jc ∈ O,
          IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Ja →
          IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₀ →
          IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jc → Sa Ja → S₀ J₀ → Sc Jc →
        ∃ Fs : Bool → (ℂ → ∀ x : SymmetricProductSpace S (t + 1),
            TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x) →
              Prop,
          (∀ b, HoldsForGenericTriangleFamily (range ∘ F.lower) (range ∘ fractionalFamily F δ)
            (range ∘ F.core) B V g Ja J₀ Jc (Fs b)) ∧
          ∀ L, (∀ b, Fs b L) → D.HasResidueSweep Hb r r' Ja Jc L := by
  classical
  obtain ⟨O, hO, ha, h₀, hc, Sa, S₀, Sc, hgen, hsw⟩ := exists_generic_sweep hm₁ hm₂ hm₃
  refine ⟨O, hO, ha, h₀, hc, Sa, S₀, Sc, hgen,
    fun Ja oa J₀ o₀ Jc oc pa p₀ pc sa s₀ sc => ?_⟩
  obtain ⟨Fs, hFs, hL⟩ := hsw Ja oa J₀ o₀ Jc oc pa p₀ pc sa s₀ sc
  refine ⟨Fs, hFs, fun L hLs N₀ Mw Mz hMw hMz => ?_⟩
  obtain ⟨Ja₁, Ja₂, J₁, J₂, J₀₁, J₁₂, J₂₃, K₁, K₂, T₁, T₂, T₃, P₁, P₂, P₃, hin⟩ := hL L hLs
  have h := hin N₀
  have hT2 : T2Space S := F.isOfType.t2Space
  have hl := F.isCurveFamily_lower
  have hcore := F.isCurveFamily_core
  have hfam : IsCurveFamily (fractionalFamily F δ) := h.third.familyD
  have hdipF : IsCurveFamily (dipFamily F κ) := (h.first N₀).family'
  have hpush : IsCurveFamily (pushedFamily F κ ν e) := h.third.family
  have hA₀ : Crosses F.lower F.core := h.third.crossesAβ'
  have hfin : ∀ {α β : Fin (t + 1) → Circle → S}, IsCurveFamily α → IsCurveFamily β →
      Crosses α β → Fintype (Gen α β) := fun hα hβ hx =>
    @Fintype.ofFinite _ (finite_generators hα hβ hx).to_subtype
  let _ := hfin hl hfam h.third.crossesA
  let _ := hfin hl hcore hA₀
  let _ := hfin hl hdipF (h.first N₀).crossesAβ'
  let _ := hfin hl hpush h.third.crossesAβ
  let _ := hfin hcore hdipF (h.first N₀).crosses
  let _ := hfin hdipF hpush (h.second N₀).crosses
  let _ := hfin hpush hcore h.third.crosses
  let _ := hfin hfam hcore h.third.crossesDβ'
  let _ := hfin hfam hdipF (h.first N₀).crossesDβ'
  let _ := hfin hfam hpush h.third.crossesDβ
  -- the cut
  set y := windowParam a₀ δ₀ q 0 (1 / 4) with hy
  have hy' : y = cutPosition (a₀ + 2 * π - δ₀ / 4) q (-1) := by
    simp only [hy, windowParam, cutPosition]
    push_cast
    ring
  have hx₀ : a₀ + 2 * π - δ₀ / 4 ∈ Ioo a₀ (a₀ + 2 * π) :=
    ⟨by linarith [D.second.frame.le_one, Real.pi_gt_three], by linarith [D.second.frame.pos]⟩
  have hθ : ∀ s : Fin q, torusParam (fractionalFamily F δ) (D.secondCorner s).1 F.μ =
      strandParam a₀ δ₀ q (n + q * m) (q * a + (s : ℕ)) 0 := fun s => by
    have e : torusParam (fractionalFamily F δ) (D.secondCorner s).1 =
        spiralCorner F.μ a₀ δ₀ q (n + q * m) s :=
      torusParam_mk hfam (spiralCorner F.μ a₀ δ₀ q (n + q * m) s)
    rw [e, spiralCorner, update_self,
      show (q : ℤ) * (a : ℤ) + ((s : ℕ) : ℤ) = ((s : ℕ) : ℤ) + (a : ℤ) * q by ring]
    exact (D.second.strandParam_add_mul _ _ 0).symm
  obtain ⟨Q, hQ, hQz, hQm, hQoff⟩ := hrow
  have hsegc : ∀ s : ℝ, |s| ≤ v → s ≠ 0 → G (y, s) ∉
      circleSet F.lower ∪ circleSet F.core ∪ circleSet (fractionalFamily F δ) := fun s hs hne =>
    fun hm => hm.elim (fun hm => hseg s hs (Or.inl (Or.inl hm))) fun hm =>
      hne ((P.mem_translates_iff (p := (y, s)) (hs.trans_lt (by linarith [hv.2]))).1 hm)
  have hv1 : ∀ {s : ℝ}, |s| ≤ 1 / 4 → |s| < 1 := fun h => h.trans_lt (by norm_num)
  rw [hy'] at h hseg hsegc hQm
  obtain ⟨kz, hneg, hkz, hrest⟩ := D.second.exists_sweep_null D.middleSlope_pos.ne'
    D.isMiddleCluster hx₀ hM hH₀ P.isBand P.apply_zero P.isPositiveAt
    (fun hm => hseg 0 (by simpa using hv.1.le) (Or.inl (Or.inl (Or.inl (by rwa [← P.apply_zero])))))
    hv.1 hsegc
    (fun s hs hm => hseg s hs (hm.elim (fun hm => Or.inl (Or.inr hm)) Or.inr))
    (fun s hs => (P.radius_notMem_pushed hκ hν hκν hs (hrad s hs)).2)
    hQ hQz hQm (fun x hx hm => hQoff x hx (by simp only [mem_union] at hm ⊢; tauto))
    (sweepOffset_next D.second.strands.pos hwin) (hθ r) (hθ r') h
  obtain ⟨e₀, he₀⟩ := P.exists_sweep_degree hκ hν hκν D.second.strands.pos D.second.frame.pos
    D.second.frame.le_one hrad hdip h₁ h₂ h₃ hA₀ (h.first N₀).crossesAβ' h.third.crossesAβ
    hspan hMw hMz τ₁ τ₂ τ₃ hkz
  -- the counts as numbers of discs
  have hoff : ∀ {α β : Fin (t + 1) → Circle → S} {p : S}, p ∉ circleSet α → p ∉ circleSet β →
      p ∈ offCurves (range ∘ α) (range ∘ β) := fun ha hb => by
    simpa [offCurves, curveUnion, circleSet] using And.intro ha hb
  have hrowz : F.zPoint ∉ circleSet F.lower ∧ F.zPoint ∉ circleSet F.core := by
    have := hQoff _ hQz
    simp only [mem_union, not_or] at this
    tauto
  have hw4 : |(-(1 / 4) : ℝ)| ≤ 1 / 4 := by norm_num
  have hwoff : F.wPoint ∉ circleSet F.lower ∧ F.wPoint ∉ circleSet F.core ∧
      F.wPoint ∉ circleSet (fractionalFamily F δ) := by
    have := D.second.point_notMem hw4 (by norm_num)
      fun j => D.isMiddleCluster.radius_ne D.second.strands.pos j hw4
    simp only [mem_union, not_or] at this
    exact ⟨this.1.1, this.2, this.1.2⟩
  have hpts : ∀ s : ℝ, |s| = v → G (cutPosition (a₀ + 2 * π - δ₀ / 4) q (-1), s) ∉
      circleSet F.lower ∪ circleSet F.core ∪ circleSet (fractionalFamily F δ) := fun s hs =>
    hsegc s hs.le (abs_pos.1 (hs ▸ hv.1))
  have hp := hpts v (abs_of_pos hv.1)
  have hm := hpts (-v) (by rw [abs_neg, abs_of_pos hv.1])
  simp only [mem_union, not_or] at hp hm
  have hwwA : ∀ i, ![F.wPoint, G (cutPosition (a₀ + 2 * π - δ₀ / 4) q (-1), -v),
      G (cutPosition (a₀ + 2 * π - δ₀ / 4) q (-1), v)] i ∈
        offCurves (range ∘ F.lower) (range ∘ fractionalFamily F δ) := fun i => by
    fin_cases i
    exacts [hoff hwoff.1 hwoff.2.2, hoff hm.1.1 hm.2, hoff hp.1.1 hp.2]
  have hwwC : ∀ i, ![F.wPoint, G (cutPosition (a₀ + 2 * π - δ₀ / 4) q (-1), -v),
      G (cutPosition (a₀ + 2 * π - δ₀ / 4) q (-1), v)] i ∈
        offCurves (range ∘ F.lower) (range ∘ F.core) := fun i => by
    fin_cases i
    exacts [hoff hwoff.1 hwoff.2.1, hoff hm.1.1 hm.1.2, hoff hp.1.1 hp.1.2]
  have hwzC : ∀ i, ![G (cutPosition (a₀ + 2 * π - δ₀ / 4) q (-1), v),
      G (cutPosition (a₀ + 2 * π - δ₀ / 4) q (-1), -v),
      G (cutPosition (a₀ + 2 * π - δ₀ / 4) q (-1), v)] i ∈
        offCurves (range ∘ F.lower) (range ∘ F.core) := fun i => by
    fin_cases i
    exacts [hoff hp.1.1 hp.1.2, hoff hm.1.1 hm.1.2, hoff hp.1.1 hp.1.2]
  have hW : IsPreconnected (Q ∪ (fun s => G (cutPosition (a₀ + 2 * π - δ₀ / 4) q (-1), s)) ''
      Icc (-v) v) := IsPreconnected.union _ hQm ⟨-v, ⟨le_rfl, by linarith [hv.1]⟩, rfl⟩ hQ
    (isPreconnected_Icc.image _
      (P.isBand.contMDiff.continuous.comp (by fun_prop)).continuousOn)
  have hWoff : Q ∪ (fun s => G (cutPosition (a₀ + 2 * π - δ₀ / 4) q (-1), s)) '' Icc (-v) v ⊆
      (circleSet F.lower ∪ circleSet F.core)ᶜ := by
    refine union_subset (fun x hx hm => hQoff x hx (by simp only [mem_union] at hm ⊢; tauto)) ?_
    rintro _ ⟨s, hs, rfl⟩ hm
    exact hseg s (abs_le.2 hs) (Or.inl (Or.inl hm))
  obtain ⟨hcomm, hnull⟩ := hrest (DiscLevels.count F.lower F.core F.wPoint Jc)
    (DiscLevels.count F.lower F.core F.zPoint Jc)
    (fun x x' j hj => count_eq_natCard hl hcore hA₀ (hoff hwoff.1 hwoff.2.1) hwwC
      (h.third.triangles.finite_ac x x') (fun u i k => h.third.triangles.nonneg_ac x x' u i k)
      (fun _ _ => Iff.rfl) hj)
    (fun x x' j hj => count_eq_natCard hl hcore hA₀ (hoff hrowz.1 hrowz.2) hwzC
      ((h.first N₀).triangles.finite_ab x x')
      (fun u i k => (h.first N₀).triangles.nonneg_ab x x' u i k)
      (fun u k => isClassMultiplicity_iff_of_isPreconnected hl hcore hW hWoff (Or.inl hQz)
        (Or.inr ⟨v, ⟨by linarith [hv.1], le_rfl⟩, rfl⟩) u.1.1 k) hj)
  refine ⟨kz, hneg, ⟨e₀, fun x z j hj hne => by linarith [he₀ x z j hj hne]⟩, hcomm,
    fun lab fz fh s hlab hfz hfh => hnull lab _ fz fh s (fun x x' j hj => ?_) hlab hfz hfh⟩
  exact count_eq_natCard hl hfam h.third.crossesA (hoff hwoff.1 hwoff.2.2) hwwA
    (h.third.rectangles.discs_ab x x').1 (h.third.rectangles.discs_ab x x').2
    (fun _ _ => Iff.rfl) hj

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
