/-
The labels, corners and top of a chain of steps.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SeamLabels
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SeamTop
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepCycle
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepSymm
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.WaveCoreFlat

/-!
# The two ends of a chain of steps

Along a chain of steps each triangle at two consecutive families moves `q` times the label by the
shift of the step, so that `q` times the label plus the shifts below is the same at the two ends:
the class `-t` at the bottom is, after `a q` shifts by one, the class `-(q a + t)` of the twisted
curve at the top, over the generators of the knot's diagram.  The corners are the tops at the
tunnels with the point of a strand on the core of the meridian, at the top the spiral corner.

## Main definitions

* `KnotFloer.SurgeryFormula.chainLabel`: `q` times the label plus the shifts below.

## Main results

* `KnotFloer.SurgeryFormula.chainLabel_eq_of_disc`, `chainLabel_of_triangle`,
  `chainLabel_of_triangle_symm`: discs and triangles keep it.
* `KnotFloer.SurgeryFormula.exists_chainLifts`: lifts along a chain.
* `KnotFloer.SurgeryFormula.chainLabel_translate`: at the translates.
* `KnotFloer.SurgeryFormula.exists_chainClass`: the class at the top.
* `KnotFloer.SurgeryFormula.IsFractionalSystem.exists_seamCorner`: the corners.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_seamEnd`: the top on common data.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer
  KnotFloer
open Finsupp (single)
open FloerAnalysis.Degeneration (Gen Cls)
open FloerAnalysis.Isotopy (wave periodic_wave abs_wave_le topPoint)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

section Labels

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1} {t₀ : ℕ}
  {T : Knot.Tube K} {φT : Fin t₀ → E3 → Y} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t₀ + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ}
  {q : ℕ} {N : ℤ} {ε η : ℝ} {Hb H : Fin (t₀ + 1) → ℝ → ℝ} {M : Fin (t₀ + 1) → ℝ × ℝ → ℝ}
  {R : ℝ × ℝ → ℝ} {v : ℕ → ℝ × ℝ} {γ : ℕ → Circle → S} {b : ℕ → ℝ} {L : ℕ → ℤ → ℝ → ℝ}
  {Hw : ℕ → ℝ → ℝ} {d : ℕ → ℤ} {p : ℕ}

/-- *The label along a chain*: `q` times the label on the family of the step `p`, plus the shifts
of the steps below. -/
def chainLabel (F : WindingFrame S (t₀ + 1)) (q N : ℕ) (M : Fin (t₀ + 1) → ℝ × ℝ → ℝ)
    (v : ℕ → ℝ × ℝ) (γ : ℕ → Circle → S) (Hw : ℕ → ℝ → ℝ) (d : ℕ → ℤ) (p : ℕ)
    (x : SymmetricProductSpace S (t₀ + 1)) : ZMod N :=
  (q : ZMod N) * surgeryLabel N (waveFamily F (v p) (γ p))
      (update (fun j s => M j (s, wave (v p) s)) F.μ (Hw p)) x +
    ((∑ i ∈ Finset.range p, d i : ℤ) : ZMod N)

/-- **Discs keep it.** -/
theorem chainLabel_eq_of_disc (hM : F.IsBandLifts Hb M)
    (hHw : IsFractionalLift F a₀ δ₀ q N ε (b p) (L p) (γ p) (M F.μ) R (Hw p))
    (hfam : CurveFamily.IsCurveFamily (waveFamily F (v p) (γ p)))
    {x y : Gen F.lower (waveFamily F (v p) (γ p))}
    (ψ : Cls F.lower (waveFamily F (v p) (γ p)) x y) :
    chainLabel F q N.natAbs M v γ Hw d p y.1 = chainLabel F q N.natAbs M v γ Hw d p x.1 := by
  rw [chainLabel, chainLabel]
  congr 2
  exact hHw.surgeryLabel_keep (periodic_wave (v p)) (Isotopy.contDiff_wave (v p)).continuous hM
    hfam ψ

variable {r : ℤ} {l₁ h₁ l₂ h₂ : ℝ}
  (D : IsStepSystem T φT ι F a₀ δ₀ σ q N ε (b (p + 1)) (b p) η (L (p + 1)) (L p) (v (p + 1)) (v p)
    (γ (p + 1)) (γ p) (d p) r l₁ h₁ l₂ h₂)
  (hM : F.IsBandLifts Hb M)
  (hHw' : IsFractionalLift F a₀ δ₀ q N ε (b (p + 1)) (L (p + 1)) (γ (p + 1)) (M F.μ) R
    (Hw (p + 1)))
  (hHw : IsFractionalLift F a₀ δ₀ q N ε (b p) (L p) (γ p) (M F.μ) R (Hw p))

include D hM hHw' hHw

/-- **Triangles of a step down keep it.** -/
theorem chainLabel_of_triangle (x : Gen F.lower (waveFamily F (v (p + 1)) (γ (p + 1))))
    (y : Gen (waveFamily F (v (p + 1)) (γ (p + 1))) (waveFamily F (v p) (γ p)))
    (z : Gen F.lower (waveFamily F (v p) (γ p)))
    (ψ : TriangleClass (torus (range ∘ F.lower))
      (torus (range ∘ waveFamily F (v (p + 1)) (γ (p + 1))))
      (torus (range ∘ waveFamily F (v p) (γ p))) x.1 y.1 z.1) :
    chainLabel F q N.natAbs M v γ Hw d p z.1 =
      chainLabel F q N.natAbs M v γ Hw d (p + 1) x.1 := by
  rw [chainLabel, chainLabel, D.surgeryLabel_of_triangle hM hHw' hHw y.2 ψ, Finset.sum_range_succ]
  push_cast
  ring

/-- **Triangles of a step up keep it.** -/
theorem chainLabel_of_triangle_symm (x : Gen F.lower (waveFamily F (v p) (γ p)))
    (y : Gen (waveFamily F (v p) (γ p)) (waveFamily F (v (p + 1)) (γ (p + 1))))
    (z : Gen F.lower (waveFamily F (v (p + 1)) (γ (p + 1))))
    (ψ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ waveFamily F (v p) (γ p)))
      (torus (range ∘ waveFamily F (v (p + 1)) (γ (p + 1)))) x.1 y.1 z.1) :
    chainLabel F q N.natAbs M v γ Hw d (p + 1) z.1 =
      chainLabel F q N.natAbs M v γ Hw d p x.1 := by
  rw [chainLabel, chainLabel, D.symm.surgeryLabel_of_triangle hM hHw hHw' y.2 ψ,
    Finset.sum_range_succ]
  push_cast
  ring

omit [RiemannSurface S] D hHw' hHw in
/-- **Lifts along a chain** with a prescribed one at the top. -/
theorem exists_chainLifts (hR : IsGapLift T ι F a₀ δ₀ σ η (M F.μ) R) (hε : 0 < ε) {P : ℕ}
    (hD : ∀ p < P, IsFractionalSystem T φT ι F a₀ δ₀ σ q N ε (b p) η (L p) (γ p))
    (hb : ∀ p < P, |b p - F.s₀| + ε * q ≤ η / 2) {Hw₁ : ℝ → ℝ}
    (htop : IsFractionalLift F a₀ δ₀ q N ε (b P) (L P) (γ P) (M F.μ) R Hw₁) :
    ∃ Hw : ℕ → ℝ → ℝ, Hw P = Hw₁ ∧
      ∀ p ≤ P, IsFractionalLift F a₀ δ₀ q N ε (b p) (L p) (γ p) (M F.μ) R (Hw p) := by
  have h : ∀ p, ∃ Hw, p < P → IsFractionalLift F a₀ δ₀ q N ε (b p) (L p) (γ p) (M F.μ) R Hw :=
    fun p => by
      by_cases hp : p < P
      · obtain ⟨Hw, hHw⟩ := (hD p hp).exists_isFractionalLift hε (hb p hp) (hM.continuous F.μ)
          (hM.exp_eq F.μ) (fun s u => by simp [hM.add_two_pi, WindingFrame.coreDegree]) hR
        exact ⟨Hw, fun _ => hHw⟩
      · exact ⟨Hw₁, fun hp' => absurd hp' hp⟩
  choose Hw hHw using h
  refine ⟨update Hw P Hw₁, update_self .., fun p hp => ?_⟩
  rcases hp.lt_or_eq with hlt | rfl
  · rw [update_of_ne hlt.ne]
    exact hHw p hlt
  · rwa [update_self]

end Labels

section Ends

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t₀ : ℕ}
  {F : WindingFrame S (t₀ + 1)} {Hb H : Fin (t₀ + 1) → ℝ → ℝ} {M : Fin (t₀ + 1) → ℝ × ℝ → ℝ}
  {v : ℕ → ℝ × ℝ} {γ : ℕ → Circle → S} {Hw : ℕ → ℝ → ℝ} {d : ℕ → ℤ} {p q N : ℕ}

/-- **At the translates** the label is that of the lifts along the longitudes' family. -/
theorem chainLabel_translate
    (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
      (fun _ => id) F.map Hb H)
    (hM : F.IsBandLifts Hb M) (hv : v p = (1 / 4, 0)) {x : SymmetricProductSpace S (t₀ + 1)}
    (hx : x ∈ torus (range ∘ F.lower) ∩ torus (range ∘ fractionalFamily F (γ p))) :
    chainLabel F q N M v γ Hw d p x =
      (q : ZMod N) * surgeryLabel N (fractionalFamily F (γ p)) (update H F.μ (Hw p)) x +
        ((∑ i ∈ Finset.range p, d i : ℤ) : ZMod N) := by
  rw [chainLabel, hv, waveFamily_translate]
  congr 2
  obtain ⟨τ, hτ⟩ := mk_mem_torus_iff.1 (Set.mem_of_eq_of_mem (mk_torusParam hx.2) hx.1)
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases eq_or_ne j F.μ with rfl | hj
  · rw [update_self, update_self]
  rw [update_of_ne hj, update_of_ne hj, turnLabel, turnLabel]
  set u := torusParam (fractionalFamily F (γ p)) x j
  have hu : F.core j u ∈ range (F.lower (τ j)) :=
    (IsFractionalSystem.family_mem_iff hW hj _ _).1 (hτ j)
  have hc := hM.apply_crossing j (τ j) u hu (wave (1 / 4, 0) (Complex.arg (u : ℂ)))
    ((abs_wave_le _ _).trans_lt (by norm_num))
  rw [WindingFrame.coreAngle, if_neg hj] at hc
  have h := (turns_eq (H := fun s => M j (s, wave (1 / 4, 0) s)) hc).trans
    (hW.turns_eq j hj (τ j) u hu).symm
  exact congrArg (fun i : ℤ => (i : ZMod N)) h

/-- **The class at the top.**  The generators of the class `-(q a + t)` of a translated curve are
those of the chain's class `-t` when the shifts below sum to `q a`. -/
theorem exists_chainClass
    (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
      (fun _ => id) F.map Hb H)
    (hM : F.IsBandLifts Hb M) (hv : v p = (1 / 4, 0)) {a : ℕ} {t : ℤ}
    (hd : ∑ i ∈ Finset.range p, d i = q * a)
    {τ : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) → Fin (t₀ + 1) → Circle}
    (E : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) ≃
      {y : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ fractionalFamily F (γ p))) //
        (q : ZMod N) * surgeryLabel N (fractionalFamily F (γ p)) (update H F.μ (Hw p)) y =
          ((-(q * a + t) : ℤ) : ZMod N)})
    (hE : ∀ w, torusParam (fractionalFamily F (γ p)) (E w).1.1 = τ w) :
    ∃ E' : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) ≃
        {y : Gen F.lower (waveFamily F (v p) (γ p)) //
          chainLabel F q N M v γ Hw d p y.1 ∈ ({((-t : ℤ) : ZMod N)} : Set (ZMod N))},
      ∀ w, torusParam (fractionalFamily F (γ p)) (E' w).1.1 = τ w := by
  rw [show waveFamily F (v p) (γ p) = fractionalFamily F (γ p) by rw [hv, waveFamily_translate]]
  refine ⟨E.trans (Equiv.subtypeEquivRight fun y => ?_), fun w => hE w⟩
  rw [mem_singleton_iff, chainLabel_translate hW hM hv y.2, hd, ← eq_sub_iff_add_eq]
  refine Iff.of_eq (congrArg _ ?_)
  push_cast
  ring

end Ends

section Corners

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1} {t₀ : ℕ}
  {T : Knot.Tube K} {φT : Fin t₀ → E3 → Y} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [Nonempty S] {ι : S → Y} {F : WindingFrame S (t₀ + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ}

omit [Nonempty S] in
/-- **The corners**: the tops at the tunnels with the point of a strand at height zero. -/
theorem IsFractionalSystem.exists_seamCorner {q : ℕ} {N : ℤ} {ε b η : ℝ} {L : ℤ → ℝ → ℝ}
    {γ : Circle → S} (D : IsFractionalSystem T φT ι F a₀ δ₀ σ q N ε b η L γ) {v : ℝ × ℝ}
    (hv : |v.1| + |v.2| ≤ 1 / 4) (hv0 : v ≠ 0)
    (hpre : IsPreconnected (circleSet (waveFamily F v γ))ᶜ) (j : ℤ) :
    ∃ θ : Gen (waveFamily F v γ) F.core, θ.1 = moveTuple F v 0 (F.band F.μ (L j 0, 0)) := by
  have h := (D.isMovePair_wave_core hv hv0 hpre).moveTuple_mem
    (p := F.band F.μ (L j 0, 0))
    ((D.curve.band_mem_middle_iff D.strands D.frame D.injective (by norm_num)).2 ⟨j, rfl⟩)
    ⟨Circle.exp (L j 0), F.core_exp _ _⟩
  rw [waveFamily_core] at h
  exact ⟨⟨_, h⟩, rfl⟩

omit [Nonempty S] in
/-- **The corner at the top is the spiral corner.** -/
theorem IsTwistedSystem.moveTuple_eq_spiral {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ}
    {γ δ : Circle → S} (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ) (k : Fin q) :
    moveTuple F (1 / 4, 0) 0 (F.band F.μ (twistLevel q n m a ε (b + c) (k : ℕ) 0, 0)) =
      SymmetricProductSpace.mk fun j => fractionalFamily F δ j
        (spiralCorner F.μ a₀ δ₀ q (n + q * m) k j) := by
  refine Eq.trans (congrArg SymmetricProductSpace.mk ?_) (D.secondCorner_eq k).symm
  funext j
  rcases eq_or_ne j F.μ with rfl | hj
  · rw [update_self, update_self, twistLevel_middle ⟨by norm_num, by norm_num⟩,
      IsMiddleCluster.slotLevel_residue (by positivity) (by exact_mod_cast k.2)]
    simp
  · rw [update_of_ne hj, update_of_ne hj, ← IsMovePair.topPoint_tunnelBand]
    simp [secondWave]
    norm_num

end Corners

namespace SurgeryGeometry

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {q : ℕ} {n : ℤ} (G : SurgeryGeometry T q n)
  (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
  {c : ℝ} (hc : c < 0) (hc' : -c ≤ G.ε / 2) {m a : ℕ} [NeZero m] (ha : a < m)
  (hnm : |n| < q * m)

include ho

/-- **The top on common data.**  On the marked points, open set and metric of the quadruple at the
far point, near the complex structure and for all paths every generic set of families has one at
which the counts of the level make a class with one generator over each of the knot's diagram map
bijectively onto the hook. -/
theorem exists_seamEnd [Fact (1 ≤ (3 : ℝ≥0∞))]
    {Hb : Fin (G.t + 1) → ℝ → ℝ} {M : Fin (G.t + 1) → ℝ × ℝ → ℝ} {R : ℝ × ℝ → ℝ} {Hw : ℝ → ℝ}
    (hM : G.F.IsBandLifts Hb M)
    (hHw : IsFractionalLift G.F G.a₀ G.δ₀ q (n + q * m) G.ε (G.b + c)
      (twistLevel q n m a G.ε (G.b + c)) (G.δ c m a) (M G.F.μ) R Hw)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (G.a₀ + G.δ₀ * (3 / 4)) (G.a₀ + 2 * π - G.δ₀ * (3 / 4)))
    (hcut : ∀ i : ℤ, G.δ c m a (Circle.exp (cutPosition x₀ q i)) ∉ circleSet G.F.lower)
    {t : ℤ}
    (hrange : ∀ w, generatorStrand G.F q a Hb t w ∈ Ico (max 0 (-n)) (q * m + min 0 n))
    {k : Fin q} (hk : t % q = ((k : ℕ) : ℤ))
    {δP : Fin (G.t + 1) → Circle → G.S} (hδP : δP = fractionalFamily G.F (G.δ c m a))
    {L : Type*} {lab : Gen G.F.lower δP → L} {l : L}
    (hdisc : ∀ x y, Cls G.F.lower δP x y → lab y = lab x)
    (E : Gen G.F.lower G.F.core ≃ {x // lab x ∈ ({l} : Set L)})
    (hE : ∀ w, torusParam (fractionalFamily G.F (G.δ c m a)) (E w).1.1 =
      largeTuple G.F.μ G.a₀ G.δ₀ q (n + q * m) (twistLevel q n m a G.ε (G.b + c)) G.F.s₀
        (torusParam G.F.core w.1) (generatorStrand G.F q a Hb t w))
    {θ : Gen δP G.F.core}
    (hθ : θ.1 = SymmetricProductSpace.mk fun j => fractionalFamily G.F (G.δ c m a) j
      (spiralCorner G.F.μ G.a₀ G.δ₀ q (n + q * m) k j))
    (Δ : MultiAnalyticData ((G.system c hc hc' m a ha hnm).quadruple G.p
      ((G.system c hc hc' m a ha hnm).base_notMem G.picture G.gap)))
    {B : Set G.S} {V : Set (SymmetricProductSpace G.S (G.t + 1))}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : G.S => TangentSpace 𝓘(ℝ, ℂ) p}
    (hB : Δ.marked = B) (hV : Δ.nearDiagonal = V) (hg : Δ.metric = g)
    (h₁ : ∃ J, IsNearlySymmetric (range ∘ G.F.lower) (range ∘ δP) B V g J)
    (h₂ : ∃ J, IsNearlySymmetric (range ∘ δP) (range ∘ G.F.core) B V g J)
    (h₃ : ∃ J, IsNearlySymmetric (range ∘ G.F.lower) (range ∘ G.F.core) B V g J) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace G.S (G.t + 1))),
      ∃ G₁ G₂ G₃, HoldsForGenericPath h₁ G₁ ∧ HoldsForGenericPath h₂ G₂ ∧
      HoldsForGenericPath h₃ G₃ ∧ ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O,
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₁ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₂ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₃ →
        G₁ J₁ → G₂ J₂ → G₃ J₃ →
        ∀ Q, HoldsForGenericTriangleFamily (range ∘ G.F.lower) (range ∘ δP) (range ∘ G.F.core)
            B V g J₁ J₂ J₃ Q →
          ∃ J, Q J ∧
          (LevelTriangles.HasCounts (range ∘ G.F.lower) (range ∘ δP) (range ∘ G.F.core) G.F.wPoint
              G.F.zPoint (G.F.coreGrading Hb) (t / q) J₁ J₂ J₃ J θ →
            ∃ f : ({x // lab x ∈ ({l} : Set L)} →₀ MvPolynomial (Fin 1) (ZMod 2))
                →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
              (Gen G.F.lower G.F.core →₀ MvPolynomial (Fin 1) (ZMod 2)),
              (∀ x w (i : ℕ), (f (single x 1) w).coeff (single 0 i) =
                (Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ G.F.lower) (range ∘ δP)
                    (range ∘ G.F.core) J
                    (LevelTriangles.selection (range ∘ G.F.lower) (range ∘ δP) (range ∘ G.F.core)
                      G.F.wPoint G.F.zPoint (G.F.coreGrading Hb) (t / q)) x.1.1 θ.1 w.1 //
                  IsTriangleMultiplicity G.F.wPoint u.1.1.1 (i : ℤ)} : ZMod 2)) ∧
              Bijective (hookPart f (fun w => G.F.coreGrading Hb w.1) (t / q))) := by
  subst hδP hB hV hg
  obtain ⟨O, hO, h⟩ := G.exists_seamTop ho hc hc' ha hnm hθ Δ hrange hk E hE hM hHw hx₀ hcut hdisc
  refine ⟨O, hO, fun _ => True, fun _ => True, fun _ => True,
    HS.holdsForGenericPath_of_forall (Δ.pairData 0 2 (by decide)) fun _ => trivial,
    HS.holdsForGenericPath_of_forall (Δ.pairData 2 3 (by decide)) fun _ => trivial,
    HS.holdsForGenericPath_of_forall (Δ.pairData 0 3 (by decide)) fun _ => trivial,
    fun J₁ o₁ J₂ o₂ J₃ o₃ p₁ p₂ p₃ _ _ _ Q hQ => ?_⟩
  obtain ⟨J, hJ, hf⟩ := h J₁ o₁ J₂ o₂ J₃ o₃ p₁ p₂ p₃ Q hQ
  refine ⟨J, hJ, fun hcnt => ?_⟩
  obtain ⟨f, -, hcoeff, hbij, -⟩ := hf hcnt
  exact ⟨f, hcoeff, hbij⟩

end SurgeryGeometry

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
