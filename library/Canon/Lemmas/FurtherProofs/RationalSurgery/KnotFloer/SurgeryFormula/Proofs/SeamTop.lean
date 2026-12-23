/-
The top of the descent of a seam on the geometry of a surgery.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.SeamMaps
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Plus.Proofs.TriangleFacts
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.FractionalCounts
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.GeometryHook
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.LevelTriangle
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedCoreCycle

/-!
# The top of a seam

For a twisted curve, paths of the three pairs of the lower circles, the twisted family and the
cores in generic sets have generic sets of families whose triangles have the counts of a level.
Near the complex structure every generic set of families meets those with oddly many triangles at
the spirals of a class whose label is in the window, and where these have the counts, the class
maps bijectively onto the hook.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.radius_ne`: the strands miss the radius.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_generic_counts`: the counts of a level.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_seamTop`: the map of a class.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Filter Function Metric Manifold Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer KnotFloer Finsupp
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- The strands of the second curve of a twisted system miss the radius of the longitude in the
middle. -/
theorem IsTwistedSystem.radius_ne {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y]
    {K : Knot.Link (𝓡 3) Y 1} {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type}
    [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {ι : S → Y}
    {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ}
    {ε b c η φ : ℝ} {γ δ : Circle → S}
    (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ) (j : ℤ) (r : ℝ)
    (hr : |r| ≤ 1 / 4) : F.s₀ ≠ twistLevel q n m a ε (b + c) j r :=
  D.isMiddleCluster.radius_ne D.second.strands.pos j hr

namespace SurgeryGeometry

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {q : ℕ} {n : ℤ} (G : SurgeryGeometry T q n)
  (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))

include ho

/-- The periodic domains of the diagram of the knot at the basepoint `w` vanish. -/
theorem periodic_null_cores (f : G.S → ℤ)
    (hf : IsPeriodicDomain univ (circleSet G.F.lower) (circleSet G.F.core)
      (range fun _ : Fin 1 => G.F.wPoint) f) :
    ∀ u ∉ circleSet G.F.lower ∪ circleSet G.F.core, f u = 0 := by
  obtain ⟨H₁, H₂, ι, hι, -⟩ := G.frame.isKnotDiagramOf_tripleW G.isCollar ho G.isTunnel
    G.isHandlebody G.oS_eq G.preserves 0 0
  exact PointedDiagram.IsDiagramOf.eq_zero_of_forall_isNull
    (D := (G.F.tripleW 0 0).pair 0 2 (by decide)) ⟨H₁, H₂, ι, hι⟩ rfl Diag.isNull_sphere_three hf

variable {c : ℝ} (hc : c < 0) (hc' : -c ≤ G.ε / 2) {m a : ℕ} [NeZero m] (ha : a < m)
  (hnm : |n| < q * m)

include hc hc' ha hnm in
omit [NeZero m] in
/-- The periodic domains of the twisted diagram at the basepoint `z` vanish. -/
theorem periodic_null_second (hz : T.IsZeroFramed) (f : G.S → ℤ)
    (hf : IsPeriodicDomain univ (circleSet G.F.lower)
      (circleSet (fractionalFamily G.F (G.δ c m a))) (range fun _ : Fin 1 => G.F.zPoint) f) :
    ∀ u ∉ circleSet G.F.lower ∪ circleSet (fractionalFamily G.F (G.δ c m a)), f u = 0 := by
  have D := G.system c hc hc' m a ha hnm
  obtain ⟨M, _, _, _, oM, hM⟩ := Manifold3.exists_isOrientedDehnSurgery_sphere T ho
    (p := fun _ => n + q * m) (q := fun _ => (q : ℤ)) fun _ => D.second.strands.coprime.symm
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hn : n + q * (m : ℤ) ≠ 0 := by
    have := neg_abs_le n
    omega
  have := hM.1
  exact D.second.periodic_null G.isCollar G.isTunnel G.isHandlebody G.oS_eq G.preserves hn hM hz
    (D.second.point_notMem (x := 1 / 4) (by norm_num) (by norm_num)
      fun j => D.radius_ne j _ (by norm_num)) f hf

variable {Hb H : Fin (G.t + 1) → ℝ → ℝ} {k : Fin q}
  {θ : ↥(torus (range ∘ fractionalFamily G.F (G.δ c m a)) ∩ torus (range ∘ G.F.core))}
  (hθ : θ.1 = SymmetricProductSpace.mk fun j => fractionalFamily G.F (G.δ c m a) j
    (spiralCorner G.F.μ G.a₀ G.δ₀ q (n + q * m) k j))
  (Δ : MultiAnalyticData ((G.system c hc hc' m a ha hnm).quadruple G.p
    ((G.system c hc hc' m a ha hnm).base_notMem G.picture G.gap)))

include hθ

omit [NeZero m] in
/-- **The counts of a level.**  With data of the triple about `w` on the marked points, open set
and metric of the quadruple, generic paths of the three pairs have generic families with the
counts of every level. -/
theorem exists_generic_counts [Fact (1 ≤ (3 : ℝ≥0∞))] (hz : T.IsZeroFramed)
    (hW : IsWindingData (G.F.band G.F.μ) G.F.lower G.F.core G.F.longFamily (G.F.level G.F.μ) G.F.μ
      G.F.s₀ (fun _ => id) G.F.map Hb H)
    (Δw : MultiAnalyticData ((G.system c hc hc' m a ha hnm).second.wTriple
      (G.system c hc hc' m a ha hnm).radius_ne))
    (hB : Δw.marked = Δ.marked) (hV : Δw.nearDiagonal = Δ.nearDiagonal)
    (hg : Δw.metric = Δ.metric) (s : ℤ) :
    ∃ S₁ S₂ S₃ : ((G.system c hc hc' m a ha hnm).quadruple G.p
        ((G.system c hc hc' m a ha hnm).base_notMem G.picture G.gap)).PathOn → Prop,
      (Δ.pairData 0 2 (by decide)).HoldsForGenericPath S₁ ∧
      (Δ.pairData 2 3 (by decide)).HoldsForGenericPath S₂ ∧
      (Δ.pairData 0 3 (by decide)).HoldsForGenericPath S₃ ∧
      ∀ (J₁ J₂ J₃ : ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
          TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x),
        S₁ J₁ → S₂ J₂ → S₃ J₃ →
        HoldsForGenericTriangleFamily
          (range ∘ ((G.system c hc hc' m a ha hnm).quadruple G.p
            ((G.system c hc hc' m a ha hnm).base_notMem G.picture G.gap)).curve 0)
          (range ∘ ((G.system c hc hc' m a ha hnm).quadruple G.p
            ((G.system c hc hc' m a ha hnm).base_notMem G.picture G.gap)).curve 2)
          (range ∘ ((G.system c hc hc' m a ha hnm).quadruple G.p
            ((G.system c hc hc' m a ha hnm).base_notMem G.picture G.gap)).curve 3) Δ.marked
              Δ.nearDiagonal
          Δ.metric J₁ J₂ J₃ fun (J : ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
              TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ]
                TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x) =>
            LevelTriangles.HasCounts (range ∘ G.F.lower)
              (range ∘ fractionalFamily G.F (G.δ c m a)) (range ∘ G.F.core) G.F.wPoint G.F.zPoint
              (G.F.coreGrading Hb) s J₁ J₂ J₃ J θ := by
  have D := G.system c hc hc' m a ha hnm
  have hp2 : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp3 : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  -- one marked set, open set and metric
  obtain ⟨B, V, g, hJ, hmeet, hwB, hcl⟩ := Δ
  obtain ⟨B', V', g', hJ', hmeet', hwB', hcl'⟩ := Δw
  dsimp only at hB hV hg
  subst hB hV hg
  let Δ₄ : MultiAnalyticData ((G.system c hc hc' m a ha hnm).quadruple G.p
      ((G.system c hc hc' m a ha hnm).base_notMem G.picture G.gap)) :=
    ⟨B', V', g', hJ, hmeet, hwB, hcl⟩
  let Δ₃ : MultiAnalyticData ((G.system c hc hc' m a ha hnm).second.wTriple
      (G.system c hc hc' m a ha hnm).radius_ne) := ⟨B', V', g', hJ', hmeet', hwB', hcl'⟩
  have hcore := D.minus_cycle_second_core G.picture G.gap G.le_half G.isEmbedding Δ₄
    MinusParity.systemInputs
  let Q₂ : (ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
      TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x) →
      Bool → Prop := fun P b =>
    if b then (∀ y y' : Gen (fractionalFamily G.F (G.δ c m a)) G.F.core,
        Finite (MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk
          (range ∘ fractionalFamily G.F (G.δ c m a)) (range ∘ G.F.core) P y.1 y'.1)) ∧
      minusDifferential (range ∘ fractionalFamily G.F (G.δ c m a)) (range ∘ G.F.core)
        (fun _ : Fin 1 => G.F.wPoint) P (single θ 1) = 0
    else Δ₃.IsRegularPath 3 1 2 h12 P
  have hS₂ := (Δ₄.pairData 2 3 (by decide)).holdsForGenericPath_forall (ι := Bool)
    (P := fun b P => Q₂ P b) fun b => by
    cases b
    · exact Δ₃.holdsForGenericPath_isRegularPath hp2 hp3 h12
    · obtain ⟨U, hU, hd, hP⟩ := hcore
      exact ⟨U, hU, hd, fun P hPU => ⟨(hP P hPU).1, (hP P hPU).2 k θ hθ⟩⟩
  refine ⟨Δ₃.IsRegularPath 3 0 1 h01, _, Δ₃.IsRegularPath 3 0 2 h02,
    Δ₃.holdsForGenericPath_isRegularPath hp2 hp3 h01, hS₂,
    Δ₃.holdsForGenericPath_isRegularPath hp2 hp3 h02, fun J₁ J₂ J₃ r₁ hc₂ r₃ => ?_⟩
  have r₂ : Δ₃.IsRegularPath 3 1 2 h12 J₂ := hc₂ false
  obtain ⟨hfin, hcycle⟩ := hc₂ true
  let J : Fin 3 → Fin 3 → ((G.system c hc hc' m a ha hnm).second.wTriple
      (G.system c hc hc' m a ha hnm).radius_ne).PathOn :=
    ![![J₁, J₁, J₃], ![J₁, J₁, J₂], ![J₃, J₂, J₂]]
  have hfred := fun T' (_ : (1 : ℝ) ≤ T') => Δ₃.hasTriangleFredholm (Jab := J₁) (Jbc := J₂)
    (Jac := J₃) h01 h12 h02 r₁.path r₂.path r₃.path hp2 hp3 T'
  have hindex := fun T' (_ : (1 : ℝ) ≤ T') => Δ₃.hasTriangleFredholmIndex (Jab := J₁) (Jbc := J₂)
    (Jac := J₃) h01 h12 h02 r₁.path r₂.path r₃.path hp2 hp3 T'
  have := G.F.isOfType.compactSpace
  have : CompactSpace (SymmetricProductSpace G.S (G.t + 1)) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨gS⟩ := exists_riemannianMetric (M := SymmetricProductSpace G.S (G.t + 1))
    (E := Fin (G.t + 1) → ℂ)
  obtain ⟨_, e, he⟩ := Δ₃.exists_isStripTarget
  have : Subsingleton (Fin ((G.system c hc hc' m a ha hnm).second.wTriple
      (G.system c hc hc' m a ha hnm).radius_ne).k) := inferInstanceAs (Subsingleton (Fin 1))
  intro T' hT'
  obtain ⟨hne, U, hU, hd, hreg⟩ := Δ₃.holdsForGenericTriangleFamily_isRegularFamily hp2 hp3
    (J := J) h01 h12 h02 r₁ r₂ r₃ hfred T' hT'
  refine ⟨hne, U, hU, hd, fun L' hL' => ?_⟩
  have hK := hreg L' hL'
  exact D.second.hasCounts_of_regular D.radius_ne Δ₃ hp2 hp3 (J := J) r₁ r₂ r₃ hfred hindex hK gS
    he (Δ₃.hasBoundedCharts_of_isRegularFamily (⟨0, one_pos⟩ : Fin 1) h01 h12 h02 hp2 hp3
      (J := J) r₁ r₂ r₃ hindex hK gS he le_rfl)
    (G.periodic_null_second ho hc hc' ha hnm hz) (G.periodic_null_cores ho) hW
    (fun y y' ψ m' k' hm hk' => D.second_core_basepoints G.picture G.gap G.le_half G.isEmbedding
      ψ hm hk') hfin hcycle s

variable {t : ℤ} (hrange : ∀ v, generatorStrand G.F q a Hb t v ∈ Ico (max 0 (-n)) (q * m + min 0 n))
  (hk : t % q = ((k : ℕ) : ℤ))
  {L : Type*}
  {lab : ↥(torus (range ∘ G.F.lower) ∩ torus (range ∘ fractionalFamily G.F (G.δ c m a))) → L}
  {l : L} (E : ↥(torus (range ∘ G.F.lower) ∩ torus (range ∘ G.F.core)) ≃
    {x // lab x ∈ ({l} : Set L)})
  (hE : ∀ v, torusParam (fractionalFamily G.F (G.δ c m a)) (E v).1.1 =
    largeTuple G.F.μ G.a₀ G.δ₀ q (n + q * m) (twistLevel q n m a G.ε (G.b + c)) G.F.s₀
      (torusParam G.F.core v.1) (generatorStrand G.F q a Hb t v))

include hrange hk hE Δ

/-- **The top of a seam.**  If the classes of discs keep the label, near the complex structure
every generic set of families meets those at which the counts of the level give the class a chain
map to the knot's complex with bijective hook and these counts as coefficients. -/
theorem exists_seamTop [Fact (1 ≤ (3 : ℝ≥0∞))]
    {M : Fin (G.t + 1) → ℝ × ℝ → ℝ} {R : ℝ × ℝ → ℝ} {Hw : ℝ → ℝ} (hM : G.F.IsBandLifts Hb M)
    (hHw : IsFractionalLift G.F G.a₀ G.δ₀ q (n + q * m) G.ε (G.b + c)
      (twistLevel q n m a G.ε (G.b + c)) (G.δ c m a) (M G.F.μ) R Hw)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (G.a₀ + G.δ₀ * (3 / 4)) (G.a₀ + 2 * π - G.δ₀ * (3 / 4)))
    (hcut : ∀ i : ℤ, G.δ c m a (Circle.exp (cutPosition x₀ q i)) ∉ circleSet G.F.lower)
    (hdisc : ∀ x y, FloerAnalysis.Degeneration.Cls G.F.lower
      (fractionalFamily G.F (G.δ c m a)) x y → lab y = lab x) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace
        ((G.system c hc hc' m a ha hnm).quadruple G.p
          ((G.system c hc hc' m a ha hnm).base_notMem G.picture G.gap)).Surface
        ((G.system c hc hc' m a ha hnm).quadruple G.p
          ((G.system c hc hc' m a ha hnm).base_notMem G.picture G.gap)).d)),
      Plus.MeetsGeneric Δ O 0 2 3 (by decide) (by decide) (by decide)
        fun (J₁ J₂ J₃ : ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
            TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x)
          (J : ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
            TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ]
              TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x) =>
          LevelTriangles.HasCounts (range ∘ G.F.lower)
              (range ∘ fractionalFamily G.F (G.δ c m a)) (range ∘ G.F.core) G.F.wPoint G.F.zPoint
              (G.F.coreGrading Hb) (t / q) J₁ J₂ J₃ J θ →
            ∃ f : ({x // lab x ∈ ({l} : Set L)} →₀ MvPolynomial (Fin 1) (ZMod 2))
                →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
              (↥(torus (range ∘ G.F.lower) ∩ torus (range ∘ G.F.core)) →₀
                MvPolynomial (Fin 1) (ZMod 2)),
              HasLevelLE f (fun v => G.F.coreGrading Hb v.1) (t / q) ∧
              (∀ x v (i : ℕ), (f (single x 1) v).coeff (single 0 i) =
                (Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ G.F.lower)
                    (range ∘ fractionalFamily G.F (G.δ c m a)) (range ∘ G.F.core) J
                    (LevelTriangles.selection (range ∘ G.F.lower)
                      (range ∘ fractionalFamily G.F (G.δ c m a)) (range ∘ G.F.core) G.F.wPoint
                      G.F.zPoint (fun v => G.F.coreGrading Hb v) (t / q)) x.1.1 θ.1 v.1 //
                  IsTriangleMultiplicity G.F.wPoint u.1.1.1 (i : ℤ)} : ZMod 2)) ∧
              Function.Bijective (hookPart f (fun v => G.F.coreGrading Hb v.1) (t / q)) ∧
              f ∘ₗ classPart lab l (minusDifferential (range ∘ G.F.lower)
                  (range ∘ fractionalFamily G.F (G.δ c m a)) (fun _ : Fin 1 => G.F.wPoint) J₁) =
                minusDifferential (range ∘ G.F.lower) (range ∘ G.F.core)
                  (fun _ : Fin 1 => G.F.wPoint) J₃ ∘ₗ f := by
  have D := G.system c hc hc' m a ha hnm
  obtain ⟨O, hO, hodd⟩ := G.exists_meetsGeneric_hook hc hc' ha hnm Δ (κ := Unit) (lab := lab)
    (fun _ => hrange) (fun _ => hk) (fun _ => E) (fun _ => hE) (fun _ => hθ)
  refine ⟨O, hO, fun J₁ m₁ J₂ m₂ J₃ m₃ p₁ p₂ p₃ P hP => ?_⟩
  obtain ⟨L', hL', ⟨T₀, hfam⟩, hodd'⟩ := hodd J₁ m₁ J₂ m₂ J₃ m₃ p₁ p₂ p₃ P hP
  refine ⟨L', hL', fun hcnt => ?_⟩
  let J₀ : ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
      TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x := J₁
  have hlab : ∀ x y, minusDifferential (range ∘ G.F.lower)
      (range ∘ fractionalFamily G.F (G.δ c m a)) (fun _ : Fin 1 => G.F.wPoint) J₀
        (single x 1) y ≠ 0 → lab y = lab x := fun x y hne => by
    have : Finite (Gen G.F.lower (fractionalFamily G.F (G.δ c m a))) :=
      (finite_generators (D.isCurveFamily 0) (D.isCurveFamily 2)
        (D.crosses 0 2 (by decide))).to_subtype
    obtain ⟨e, he⟩ := MvPolynomial.ne_zero_iff.1 hne
    rw [Finsupp.unique_single e, Fin.default_eq_zero,
      DiscLevels.coeff_minusDifferential (hcnt.finite_discs.1 x y)] at he
    obtain ⟨φ, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero he
    exact hdisc x y φ
  obtain ⟨f, hlev, hbij, hcoeff, hcomm⟩ := G.exists_hookMap hc hc' ha hnm hrange hk E hE hθ Δ ho
    hM hHw hx₀ hcut hfam hcnt hlab (hodd' ())
  exact ⟨f, hlev, hcoeff, hbij, hcomm⟩

end SurgeryGeometry

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
