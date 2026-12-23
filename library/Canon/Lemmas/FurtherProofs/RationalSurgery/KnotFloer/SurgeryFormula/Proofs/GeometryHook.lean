/-
The classes at the end of the seam on the geometry of a surgery.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFredholmAtComplexStructure
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Plus.Proofs.GenericEnds
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.Geometry
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepHook
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedRigid

/-!
# The hook at the end of the seam on one geometry

On the geometry of a surgery one bound on the turns serves normalised lifts, every shift and
every number of turns: each system has a lift and a cut, and a label away from both ends of the
window has one generator of its class over each generator of the knot.  The geometry supplies the
far points, the admissibility and the rigidity, so at counts of the level the class maps onto
the hook bijectively wherever the triangles at the spirals are oddly many at the far basepoint, as
they eventually are near the complex structure.

## Main results

* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_windowData`: the bound and the classes.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_hookMap`: the map of a class.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_meetsGeneric_hook`: the odd counts.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Filter Function Metric Manifold Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer
  KnotFloer Finsupp

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SurgeryGeometry

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {q : ℕ} {n : ℤ} (G : SurgeryGeometry T q n)

/-- **One bound for all systems.**  With given lifts, for every shift and number of turns there
are a lift and a cut, and the labels `t` with `q a + t` over `q B + |n|` from both ends of
`[0, q m)` have their generators on strands of the window, one over each generator of the knot. -/
theorem exists_windowData {Hb H : Fin (G.t + 1) → ℝ → ℝ} {M : Fin (G.t + 1) → ℝ × ℝ → ℝ}
    {R : ℝ × ℝ → ℝ} (hW : IsWindingData (G.F.band G.F.μ) G.F.lower G.F.core G.F.longFamily
      (G.F.level G.F.μ) G.F.μ G.F.s₀ (fun _ => id) G.F.map Hb H) (hM : G.F.IsBandLifts Hb M)
    (hR : IsGapLift T (Diag.level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ G.η (M G.F.μ) R) :
    ∃ B : ℤ,
      ∀ c : ℝ, c < 0 → -c ≤ G.ε / 2 → ∀ m a : ℕ, a < m → |n| < q * m →
        ∃ (Hw : ℝ → ℝ) (x₀ : ℝ),
          IsFractionalLift G.F G.a₀ G.δ₀ q (n + q * m) G.ε (G.b + c)
            (twistLevel q n m a G.ε (G.b + c)) (G.δ c m a) (M G.F.μ) R Hw ∧
          x₀ ∈ Ioo (G.a₀ + G.δ₀ * (3 / 4)) (G.a₀ + 2 * π - G.δ₀ * (3 / 4)) ∧
          (∀ i : ℤ, G.δ c m a (Circle.exp (cutPosition x₀ q i)) ∉ circleSet G.F.lower) ∧
          ∀ (N : ℕ) (t : ℤ), (N : ℤ) = n + q * m → q * B + |n| < q * a + t →
            q * a + t + (q * B + |n|) < q * m →
            (∀ v, generatorStrand G.F q a Hb t v ∈ Ico (max 0 (-n)) (q * m + min 0 n)) ∧
            ∃ E : ↥(torus (range ∘ G.F.lower) ∩ torus (range ∘ G.F.core)) ≃
                {y : ↥(torus (range ∘ G.F.lower) ∩
                    torus (range ∘ fractionalFamily G.F (G.δ c m a))) //
                  (q : ZMod N) * surgeryLabel N (fractionalFamily G.F (G.δ c m a))
                    (update H G.F.μ Hw) y = ((-(q * a + t) : ℤ) : ZMod N)},
              ∀ v, torusParam (fractionalFamily G.F (G.δ c m a)) (E v).1.1 =
                largeTuple G.F.μ G.a₀ G.δ₀ q (n + q * m) (twistLevel q n m a G.ε (G.b + c)) G.F.s₀
                  (torusParam G.F.core v.1) (generatorStrand G.F q a Hb t v) := by
  obtain ⟨B₁, hB₁⟩ := hR.exists_gapTuple_bound (H := H) fun j => (hW.isLift j).1
  obtain ⟨B₂, hB₂⟩ : ∃ B : ℤ, ∀ ρ, IsCrossingTuple (range ∘ G.F.lower) G.F.core ρ →
      |baseTurns G.F.s₀ G.F.μ Hb ρ| ≤ B := by
    have hfin : Finite ↥(torus (range ∘ G.F.lower) ∩ torus (range ∘ G.F.core)) :=
      (finite_generators ((G.F.tripleW 0 0).isCurveFamily_curve 0)
        ((G.F.tripleW 0 0).isCurveFamily_curve 2)
        ((G.F.tripleW 0 0).transverse 0 2 (by decide))).to_subtype
    have := Fintype.ofFinite ↥(torus (range ∘ G.F.lower) ∩ torus (range ∘ G.F.core))
    refine ⟨∑ v : ↥(torus (range ∘ G.F.lower) ∩ torus (range ∘ G.F.core)),
      |baseTurns G.F.s₀ G.F.μ Hb (torusParam G.F.core v.1)|, fun ρ hρ => ?_⟩
    have hmem := mk_mem_torus_iff.2 hρ
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun v _ => abs_nonneg
      (baseTurns G.F.s₀ G.F.μ Hb (torusParam G.F.core
        (v : ↥(torus (range ∘ G.F.lower) ∩ torus (range ∘ G.F.core))).1)))
      (Finset.mem_univ ⟨SymmetricProductSpace.mk fun i => G.F.core i (ρ i), hmem,
        mk_mem_torus_iff.2 ⟨Equiv.refl _, fun i => mem_range_self _⟩⟩))
    rw [torusParam_mk G.F.isCurveFamily_core]
  refine ⟨max B₁ B₂, fun c hc hc' m a ha hnm => ?_⟩
  have D := G.system c hc hc' m a ha hnm
  have hsmall : |G.b + c - G.F.s₀| + G.ε * q ≤ G.η / 2 := by
    rw [abs_of_pos (by linarith [D.radius_lt])]
    linarith [G.le_half]
  obtain ⟨Hw, hHw⟩ := D.second.exists_isFractionalLift D.width_pos hsmall (hM.continuous G.F.μ)
    (hM.exp_eq G.F.μ) (fun s u => by simp [hM.add_two_pi, WindingFrame.coreDegree]) hR
  obtain ⟨x₀, hx₀, hcut⟩ := D.second.exists_cutBase
  have hδ := G.frame.pos
  refine ⟨Hw, x₀, hHw, ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩, hcut,
    fun N t hN hlo hhi => ?_⟩
  have hq0 : (0 : ℤ) ≤ q := Nat.cast_nonneg q
  refine D.exists_windowClass hW hM hHw hN
    (fun ρ hρ => (hB₂ ρ hρ).trans (le_max_right _ _)) (fun τ i x hx hτ hc' => ?_) hlo hhi
  obtain ⟨k, hk, hqk⟩ := hB₁ G.q_pos D.width_pos hsmall (hN ▸ hHw) τ i x hx hτ hc'
  exact ⟨k, hk.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hq0), hqk⟩

variable {c : ℝ} (hc : c < 0) (hc' : -c ≤ G.ε / 2) {m a : ℕ} [NeZero m] (ha : a < m)
  (hnm : |n| < q * m) {Hb : Fin (G.t + 1) → ℝ → ℝ} {t : ℤ}
  (hrange : ∀ v, generatorStrand G.F q a Hb t v ∈ Ico (max 0 (-n)) (q * m + min 0 n))
  {k : Fin q} (hk : t % q = ((k : ℕ) : ℤ))
  {L : Type*}
  {lab : ↥(torus (range ∘ G.F.lower) ∩ torus (range ∘ fractionalFamily G.F (G.δ c m a))) → L}
  {l : L} (E : ↥(torus (range ∘ G.F.lower) ∩ torus (range ∘ G.F.core)) ≃
    {x // lab x ∈ ({l} : Set L)})
  (hE : ∀ v, torusParam (fractionalFamily G.F (G.δ c m a)) (E v).1.1 =
    largeTuple G.F.μ G.a₀ G.δ₀ q (n + q * m) (twistLevel q n m a G.ε (G.b + c)) G.F.s₀
      (torusParam G.F.core v.1) (generatorStrand G.F q a Hb t v))
  {θ : ↥(torus (range ∘ fractionalFamily G.F (G.δ c m a)) ∩ torus (range ∘ G.F.core))}
  (hθ : θ.1 = SymmetricProductSpace.mk fun j => fractionalFamily G.F (G.δ c m a) j
    (spiralCorner G.F.μ G.a₀ G.δ₀ q (n + q * m) k j))
  (Δ : MultiAnalyticData ((G.system c hc hc' m a ha hnm).quadruple G.p
    ((G.system c hc hc' m a ha hnm).base_notMem G.picture G.gap)))

include hrange hk hE hθ Δ

/-- **The map of a class on the geometry.** -/
theorem exists_hookMap (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
    {M : Fin (G.t + 1) → ℝ × ℝ → ℝ} {R : ℝ × ℝ → ℝ} {Hw : ℝ → ℝ} (hM : G.F.IsBandLifts Hb M)
    (hHw : IsFractionalLift G.F G.a₀ G.δ₀ q (n + q * m) G.ε (G.b + c)
      (twistLevel q n m a G.ε (G.b + c)) (G.δ c m a) (M G.F.μ) R Hw)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (G.a₀ + G.δ₀ * (3 / 4)) (G.a₀ + 2 * π - G.δ₀ * (3 / 4)))
    (hcut : ∀ i : ℤ, G.δ c m a (Circle.exp (cutPosition x₀ q i)) ∉ circleSet G.F.lower)
    {Jab Jbc Jac : ((G.system c hc hc' m a ha hnm).quadruple G.p
      ((G.system c hc hc' m a ha hnm).base_notMem G.picture G.gap)).PathOn} {T₀ : ℝ}
    {J : ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
      TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x}
    (hfam : IsTriangleFamily
      (range ∘ ((G.system c hc hc' m a ha hnm).quadruple G.p
        ((G.system c hc hc' m a ha hnm).base_notMem G.picture G.gap)).curve 0)
      (range ∘ ((G.system c hc hc' m a ha hnm).quadruple G.p
        ((G.system c hc hc' m a ha hnm).base_notMem G.picture G.gap)).curve 2)
      (range ∘ ((G.system c hc hc' m a ha hnm).quadruple G.p
        ((G.system c hc hc' m a ha hnm).base_notMem G.picture G.gap)).curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T₀
      (show ((G.system c hc hc' m a ha hnm).quadruple G.p
        ((G.system c hc hc' m a ha hnm).base_notMem G.picture G.gap)).FamilyOn from J))
    {Kab Kbc Kac : ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
      TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x}
    (hcnt : LevelTriangles.HasCounts (range ∘ G.F.lower)
      (range ∘ fractionalFamily G.F (G.δ c m a)) (range ∘ G.F.core) G.F.wPoint G.F.zPoint
      (fun v => G.F.coreGrading Hb v) (t / q) Kab Kbc Kac J θ)
    (hlab : ∀ x y, minusDifferential (range ∘ G.F.lower)
      (range ∘ fractionalFamily G.F (G.δ c m a)) (fun _ : Fin 1 => G.F.wPoint) Kab
        (single x 1) y ≠ 0 → lab y = lab x)
    (hodd : ∀ v, Odd (rigidTriangles (range ∘ G.F.lower)
      (range ∘ fractionalFamily G.F (G.δ c m a)) (range ∘ G.F.core) (fun _ : Fin 1 => G.p) J
      (E v).1.1 θ.1 v.1).ncard) :
    ∃ f : ({x // lab x ∈ ({l} : Set L)} →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1)
          (ZMod 2)]
        (↥(torus (range ∘ G.F.lower) ∩ torus (range ∘ G.F.core)) →₀
          MvPolynomial (Fin 1) (ZMod 2)),
      HasLevelLE f (fun v => G.F.coreGrading Hb v.1) (t / q) ∧
      Function.Bijective (hookPart f (fun v => G.F.coreGrading Hb v.1) (t / q)) ∧
      (∀ x v (i : ℕ), (f (single x 1) v).coeff (single 0 i) =
        (Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ G.F.lower)
            (range ∘ fractionalFamily G.F (G.δ c m a)) (range ∘ G.F.core) J
            (LevelTriangles.selection (range ∘ G.F.lower)
              (range ∘ fractionalFamily G.F (G.δ c m a)) (range ∘ G.F.core) G.F.wPoint G.F.zPoint
              (fun v => G.F.coreGrading Hb v) (t / q)) x.1.1 θ.1 v.1 //
          IsTriangleMultiplicity G.F.wPoint u.1.1.1 (i : ℤ)} : ZMod 2)) ∧
      f ∘ₗ classPart lab l (minusDifferential (range ∘ G.F.lower)
          (range ∘ fractionalFamily G.F (G.δ c m a)) (fun _ : Fin 1 => G.F.wPoint) Kab) =
        minusDifferential (range ∘ G.F.lower) (range ∘ G.F.core)
          (fun _ : Fin 1 => G.F.wPoint) Kac ∘ₗ f := by
  have D := G.system c hc hc' m a ha hnm
  have hp := D.base_notMem G.picture G.gap
  obtain ⟨Q, K', circ, lo, hi, ch, qd, hfar, hwQ, hzQ, hpQ, hHK⟩ := G.knotFar
  have hadm : ∀ u ∈ Q, IsAdmissibleDiagram univ G.F.lower G.F.core {u} := fun u hu =>
    D.isAdmissibleDiagram_cores G.isCollar ho G.isTunnel G.isHandlebody G.oS_eq G.preserves hp
      (WindingFrame.far_mem_outside hfar hHK hu).1.2
  exact D.exists_hookMap hp (IsTwistedSystem.base_band_ne G.picture) G.places G.le_half hrange hk E
    hE hθ (fun v => D.isRigidOutside G.picture G.gap (D.isCutPosition_spiralHeight
      (isCrossingTuple_torusParam v) _ _)) Δ hx₀ hfar hHK hwQ hzQ hpQ (hp 2) (hadm _ hwQ)
    (hadm _ hzQ) (hadm _ hpQ) hM hHw hcut hfam hcnt hlab hodd

omit hrange hk hE hθ in
/-- **Odd counts on the geometry.**  Near the complex structure every generic set of families
meets those with oddly many rigid triangles at the spirals of all generators of finitely many
classes. -/
theorem exists_meetsGeneric_hook [Fact (1 ≤ (3 : ℝ≥0∞))] {κ : Type*} [Finite κ] {ts : κ → ℤ}
    (hrange : ∀ o v, generatorStrand G.F q a Hb (ts o) v ∈ Ico (max 0 (-n)) (q * m + min 0 n))
    {ks : κ → Fin q} (hk : ∀ o, ts o % q = ((ks o : ℕ) : ℤ)) {ls : κ → L}
    (E : ∀ o, ↥(torus (range ∘ G.F.lower) ∩ torus (range ∘ G.F.core)) ≃
      {x // lab x ∈ ({ls o} : Set L)})
    (hE : ∀ o v, torusParam (fractionalFamily G.F (G.δ c m a)) (E o v).1.1 =
      largeTuple G.F.μ G.a₀ G.δ₀ q (n + q * m) (twistLevel q n m a G.ε (G.b + c)) G.F.s₀
        (torusParam G.F.core v.1) (generatorStrand G.F q a Hb (ts o) v))
    {θs : κ → ↥(torus (range ∘ fractionalFamily G.F (G.δ c m a)) ∩ torus (range ∘ G.F.core))}
    (hθ : ∀ o, (θs o).1 = SymmetricProductSpace.mk fun j => fractionalFamily G.F (G.δ c m a) j
      (spiralCorner G.F.μ G.a₀ G.δ₀ q (n + q * m) (ks o) j)) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace
        ((G.system c hc hc' m a ha hnm).quadruple G.p
          ((G.system c hc hc' m a ha hnm).base_notMem G.picture G.gap)).Surface
        ((G.system c hc hc' m a ha hnm).quadruple G.p
          ((G.system c hc hc' m a ha hnm).base_notMem G.picture G.gap)).d)),
      Plus.MeetsGeneric Δ O 0 2 3 (by decide) (by decide) (by decide) fun J₁ J₂ J₃ L =>
        (∃ T, IsTriangleFamily
          (range ∘ ((G.system c hc hc' m a ha hnm).quadruple G.p
          ((G.system c hc hc' m a ha hnm).base_notMem G.picture G.gap)).curve 0)
          (range ∘ ((G.system c hc hc' m a ha hnm).quadruple G.p
          ((G.system c hc hc' m a ha hnm).base_notMem G.picture G.gap)).curve 2)
          (range ∘ ((G.system c hc hc' m a ha hnm).quadruple G.p
          ((G.system c hc hc' m a ha hnm).base_notMem G.picture G.gap)).curve 3)
          Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ T L) ∧
        ∀ o v, Odd (rigidTriangles
          (range ∘ ((G.system c hc hc' m a ha hnm).quadruple G.p
          ((G.system c hc hc' m a ha hnm).base_notMem G.picture G.gap)).curve 0)
          (range ∘ ((G.system c hc hc' m a ha hnm).quadruple G.p
          ((G.system c hc hc' m a ha hnm).base_notMem G.picture G.gap)).curve 2)
          (range ∘ ((G.system c hc hc' m a ha hnm).quadruple G.p
          ((G.system c hc hc' m a ha hnm).base_notMem G.picture G.gap)).curve 3)
          ((G.system c hc hc' m a ha hnm).quadruple G.p
          ((G.system c hc hc' m a ha hnm).base_notMem G.picture G.gap)).w L (E o v).1.1 (θs o).1
            v.1).ncard := by
  have D := G.system c hc hc' m a ha hnm
  obtain ⟨hfred, hindex⟩ := Δ.hasTriangleFredholm_and_index_complexStructurePath
    (p := (3 : ℝ≥0∞)) (by norm_num) ENNReal.ofNat_ne_top (i := 0) (j := 2) (l := 3)
    (by decide) (by decide) (by decide) 1
  obtain ⟨_, hJ₀⟩ := Δ.exists_isNearlySymmetric
  obtain ⟨O, hO, h⟩ := exists_nhds_forall_generic (hJ₀ 0 2).1 (hJ₀ 2 3).1
    (Q := fun L => ∀ o v, Odd (rigidTriangles
      (range ∘ ((G.system c hc hc' m a ha hnm).quadruple G.p
          ((G.system c hc hc' m a ha hnm).base_notMem G.picture G.gap)).curve 0)
      (range ∘ ((G.system c hc hc' m a ha hnm).quadruple G.p
          ((G.system c hc hc' m a ha hnm).base_notMem G.picture G.gap)).curve 2)
      (range ∘ ((G.system c hc hc' m a ha hnm).quadruple G.p
          ((G.system c hc hc' m a ha hnm).base_notMem G.picture G.gap)).curve 3)
      ((G.system c hc hc' m a ha hnm).quadruple G.p
          ((G.system c hc hc' m a ha hnm).base_notMem G.picture G.gap)).w L (E o v).1.1 (θs o).1
            v.1).ncard)
    fun J hJ hlim L hL hLlim => eventually_all.2 fun o =>
      D.eventually_odd_hook (D.base_notMem G.picture G.gap)
      (IsTwistedSystem.base_band_ne G.picture) G.places G.le_half (hrange o) (hk o) (E o) (hE o)
      (hθ o)
      (fun v => D.isRigidOutside G.picture G.gap (D.isCutPosition_spiralHeight
        (isCrossingTuple_torusParam v) _ _))
      Δ (r := (3 : ℝ≥0∞)) (by norm_num) ENNReal.ofNat_ne_top hfred hindex hJ hlim hL hLlim
  refine ⟨O, hO, fun J₁ m₁ J₂ m₂ J₃ m₃ p₁ p₂ p₃ P hP => ?_⟩
  obtain ⟨L, ⟨hPL, hfam⟩, hL⟩ := h J₁ m₁ J₂ m₂ J₃ m₃ p₁ p₂ p₃
    (fun L => P L ∧ ∃ T, IsTriangleFamily
      (range ∘ ((G.system c hc hc' m a ha hnm).quadruple G.p
          ((G.system c hc hc' m a ha hnm).base_notMem G.picture G.gap)).curve 0)
      (range ∘ ((G.system c hc hc' m a ha hnm).quadruple G.p
          ((G.system c hc hc' m a ha hnm).base_notMem G.picture G.gap)).curve 2)
      (range ∘ ((G.system c hc hc' m a ha hnm).quadruple G.p
          ((G.system c hc hc' m a ha hnm).base_notMem G.picture G.gap)).curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ T L) fun T hT => by
    obtain ⟨hne, G', hG, hGd, hGP⟩ := hP T hT
    exact ⟨hne, G', hG, hGd, fun J hJ => ⟨hGP J hJ, T, J.2⟩⟩
  exact ⟨L, hPL, hfam, hL⟩

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SurgeryGeometry

end
