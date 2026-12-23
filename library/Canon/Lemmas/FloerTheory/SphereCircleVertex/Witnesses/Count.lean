/-
The counts of discs and the hat group at a vertex of the product of the sphere and the circle.
-/
import Canon.Lemmas.FloerTheory.SphereCircleVertex.Witnesses.Bigons
import Canon.Lemmas.FloerTheory.SphereCircleVertex.Witnesses.Witness
import Canon.Lemmas.FloerAnalysis.Grid.NearDiagonalData
import Canon.Lemmas.FloerAnalysis.IND.DiagramIndexFormula
import Canon.Models.FurtherTheory.FloerCount.Energy
import Canon.Models.FurtherTheory.FloerCount.OrbitCount

/-!
# The two bigons cancel

With the basepoint outside the bigons only the classes of the two bigons have discs of index one
and each has an odd number of them for a generic path.  So all counts vanish and the hat group of
all generators is the span of the two.

## Main results

* `FloerTheory.SphereCircleVertex.exists_genericPath_levelCount_eq_zero`: the counts.
* `FloerTheory.SphereCircleVertex.nontrivial_homology_univ`: all generators give a non-zero group.
* `FloerTheory.SphereCircleVertex.exists_vertex_empty_nontrivial`: a vertex whose group differs
  from the group of all generators.
-/

open scoped Manifold ContDiff Topology ENNReal Real Polynomial
open Set Metric HeegaardFloer
open FloerAnalysis (SineBigon.upperGen SineBigon.lowerGen SineBigon.bigonClass)

noncomputable section

namespace FloerTheory.SphereCircleVertex

open HeegaardFloer.SphereCircleModel (Space frameClass radialClass)
open FloerAnalysis

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- The outer basepoint is outside both bigons. -/
theorem torusBasepoint_notMem :
    SphereCircleFinger.torusBasepoint ∉ upperRegion ∧
      SphereCircleFinger.torusBasepoint ∉ lowerRegion := by
  have h : Complex.arg ((SphereCircleFinger.half : Circle) : ℂ) = π :=
    Circle.arg_exp (by linarith [Real.pi_pos]) le_rfl
  constructor <;> intro hm
  · have := hm.2.trans_le (SineBigon.im_circle_mem _).2
    rw [show (SphereCircleFinger.torusBasepoint).2 = SphereCircleFinger.half from rfl, h] at this
    linarith [Real.pi_gt_three]
  · have := hm.2.trans_le (SineBigon.im_circle_mem _).2
    rw [show (SineBigon.reflect SphereCircleFinger.torusBasepoint).2 = SphereCircleFinger.half⁻¹
      from rfl, SphereCircleFinger.half_inv, h] at this
    linarith [Real.pi_gt_three]

/-- A class with a non-negative domain has index one or is trivial. -/
theorem index_one_or_trivial {a b : Fin 1 → Set AngleTorus}
    (ha : a = range ∘ TorusSlopes.flat) (hb : b = range ∘ SineBigon.wave 1)
    {x y : SymmetricProductSpace AngleTorus 1} (hx : x ∈ torus a ∩ torus b)
    (hy : y ∈ torus a ∩ torus b) {ψ : WhitneyClass (torus a) (torus b) x y}
    {g : AngleTorus → ℤ} (hg : IsDomain a b ψ g) (hpos : ∀ q ∈ offCurves a b, 0 ≤ g q) :
    IsMaslovIndex a b ψ 1 ∨ ((∀ q ∈ offCurves a b, g q = 0) ∧ x = y) := by
  classical
  subst ha hb
  obtain ⟨X, rfl⟩ : ∃ X : SineBigon.Gen, X.1 = x := ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨Y, rfl⟩ : ∃ Y : SineBigon.Gen, Y.1 = y := ⟨⟨y, hy⟩, rfl⟩
  by_cases hXY : X = Y
  · subst hXY
    refine Or.inr ⟨?_, rfl⟩
    obtain ⟨m, hm⟩ := domain_loop hg
    obtain ⟨⟨p, hp, hpu⟩, r, hr, hrl⟩ := exists_mem_regions
    have h1 := hpos p hp
    rw [hm p hp, bigonDifference, if_pos hpu] at h1
    have h2 := hpos r hr
    rw [hm r hr, bigonDifference, if_neg (disjoint_right.1 disjoint_regions hrl), if_pos hrl] at h2
    obtain rfl : m = 0 := by omega
    exact fun q hq => (hm q hq).trans (zero_mul _)
  rcases SineBigon.eq_upperGen_or_eq_lowerGen X with rfl | rfl <;>
    rcases SineBigon.eq_upperGen_or_eq_lowerGen Y with rfl | rfl
  · exact absurd rfl hXY
  · exact Or.inl ((SineBigon.isMaslovIndex_iff_height SineBigon.upperGen SineBigon.lowerGen ψ 1).2
      (by rw [SineBigon.crossingHeight_upperGen, SineBigon.crossingHeight_lowerGen]; rfl))
  · exact absurd hpos (not_nonneg_domain_of_lowerGen hg)
  · exact absurd rfl hXY

/-- **The two classes to be counted**, each with an embedded bigon off the basepoint; where the
classes with discs have non-negative domains and both are counted oddly, all counts vanish. -/
theorem exists_two_classes {a b : Fin 1 → Set AngleTorus}
    (ha : a = range ∘ TorusSlopes.flat) (hb : b = range ∘ SineBigon.wave 1) :
    ∃ (_ : SineBigon.upperGen.1 ∈ torus a ∩ torus b) (_ : SineBigon.lowerGen.1 ∈ torus a ∩ torus b)
      (φ : Fin 2 → WhitneyClass (torus a) (torus b) SineBigon.upperGen.1 SineBigon.lowerGen.1),
      (∀ k, IsMaslovIndex a b (φ k) 1 ∧
        ∃ (f : AngleTorus → ℤ)
          (M : NICE.BigonModel a b SineBigon.upperGen.1 SineBigon.lowerGen.1),
          IsDomain a b (φ k) f ∧
          (∀ ψ : WhitneyClass (torus a) (torus b) SineBigon.upperGen.1 SineBigon.lowerGen.1,
            IsDomain a b ψ f → ψ = φ k) ∧
          (∀ q ∈ offCurves a b, 0 ≤ f q) ∧ f SphereCircleFinger.torusBasepoint = 0 ∧
          (∀ q ∈ offCurves a b, q ∈ M.chart.param '' ball 0 1 → f q = 1) ∧
          ∀ q ∈ offCurves a b, q ∉ M.chart.param '' closedBall 0 1 → f q = 0) ∧
      ∀ J : ℝ → ∀ p : SymmetricProductSpace AngleTorus 1,
          TangentSpace 𝓘(ℝ, Fin 1 → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) p,
        (∀ ψ : WhitneyClass (torus a) (torus b) SineBigon.upperGen.1 SineBigon.lowerGen.1,
          (unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) J (torus a) (torus b) SineBigon.upperGen.1
            SineBigon.lowerGen.1 ψ).Nonempty →
          ∃ f, IsDomain a b ψ f ∧ ∀ q ∈ offCurves a b, 0 ≤ f q) →
        (∀ k, Odd (unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) J (torus a) (torus b)
          SineBigon.upperGen.1 SineBigon.lowerGen.1 (φ k)).ncard) →
        ∀ x y, x ∈ torus a ∩ torus b → y ∈ torus a ∩ torus b → ∀ n : ℤ,
          levelCount SymmetricProductSpace.mk a b SphereCircleFinger.torusBasepoint J x y n = 0 := by
  classical
  subst ha hb
  have hz : SphereCircleFinger.torusBasepoint ∈
      offCurves (range ∘ TorusSlopes.flat) (range ∘ SineBigon.wave 1) := by
    have h := SphereCircleFinger.inclusion_torusBasepoint_mem.2
    rintro (h' | h') <;> obtain ⟨k, u, hu⟩ := mem_iUnion.1 h'
    · refine h (Or.inl (mem_iUnion_of_mem k ⟨u * SphereCircleFinger.half, ?_⟩))
      rw [← SphereCircleFinger.inclusion_comp_lowerCurve k]
      exact congrArg SphereCircleFinger.inclusion ((congrArg (TorusSlopes.flat k) (by
        rw [mul_assoc, SphereCircleFinger.half_mul_half, mul_one])).trans hu)
    · refine h (Or.inr (mem_iUnion_of_mem k ⟨u * SphereCircleFinger.half, ?_⟩))
      rw [← SphereCircleFinger.inclusion_comp_upperCurve k]
      exact congrArg SphereCircleFinger.inclusion ((congrArg (SineBigon.wave 1 k) (by
        rw [mul_assoc, SphereCircleFinger.half_mul_half, mul_one])).trans hu)
  obtain ⟨⟨f, M, hf, hfv, hf₁, hf₀⟩, g, N, hg, hgv, hg₁, hg₀⟩ := exists_bigonPair
  have hdom : ∀ {φ ψ : WhitneyClass (torus (range ∘ TorusSlopes.flat))
      (torus (range ∘ SineBigon.wave 1)) SineBigon.upperGen.1 SineBigon.lowerGen.1}
      {h : AngleTorus → ℤ}, IsDomain (range ∘ TorusSlopes.flat) (range ∘ SineBigon.wave 1) φ h →
      IsDomain (range ∘ TorusSlopes.flat) (range ∘ SineBigon.wave 1) ψ h → ψ = φ :=
    fun h1 h2 => eq_of_domain_eq h2 h1 fun _ _ => rfl
  have hout : ∀ {ψ : WhitneyClass (torus (range ∘ TorusSlopes.flat))
      (torus (range ∘ SineBigon.wave 1)) SineBigon.upperGen.1 SineBigon.lowerGen.1}
      {h : AngleTorus → ℤ}, IsDomain (range ∘ TorusSlopes.flat) (range ∘ SineBigon.wave 1) ψ h →
      h SphereCircleFinger.torusBasepoint = 0 := fun h1 => by
    obtain ⟨m, hm⟩ := domain_upperGen h1
    exact (hm _ hz).2.2 torusBasepoint_notMem.1 torusBasepoint_notMem.2
  refine ⟨SineBigon.upperGen.2, SineBigon.lowerGen.2,
    ![SineBigon.bigonClass, SineBigon.reflectClass SineBigon.bigonClass], ?_, ?_⟩
  · intro k
    refine ⟨(SineBigon.isMaslovIndex_iff_height SineBigon.upperGen SineBigon.lowerGen _ 1).2
      (by rw [SineBigon.crossingHeight_upperGen, SineBigon.crossingHeight_lowerGen]; rfl), ?_⟩
    fin_cases k
    · exact ⟨f, M, hf, fun ψ => hdom hf, fun q hq => (hfv q hq).1, hout hf, hf₁, hf₀⟩
    · exact ⟨g, N, hg, fun ψ => hdom hg, fun q hq => (hgv q hq).1, hout hg, hg₁, hg₀⟩
  intro J hpos hodd x y hx hy n
  obtain ⟨X, rfl⟩ : ∃ X : SineBigon.Gen, X.1 = x := ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨Y, rfl⟩ : ∃ Y : SineBigon.Gen, Y.1 = y := ⟨⟨y, hy⟩, rfl⟩
  unfold levelCount
  split_ifs
  · rfl
  unfold diskCount
  by_cases hXY : X = SineBigon.upperGen ∧ Y = SineBigon.lowerGen
  swap
  · refine finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h => hXY ?_
    have h1 := (SineBigon.isMaslovIndex_iff_height X Y φ 1).1 h.1
    rcases SineBigon.eq_upperGen_or_eq_lowerGen X with rfl | rfl <;>
      rcases SineBigon.eq_upperGen_or_eq_lowerGen Y with rfl | rfl <;>
      simp [SineBigon.crossingHeight_upperGen, SineBigon.crossingHeight_lowerGen] at h1 ⊢
  obtain ⟨rfl, rfl⟩ := hXY
  have hmult : ∀ {ψ : WhitneyClass (torus (range ∘ TorusSlopes.flat))
      (torus (range ∘ SineBigon.wave 1)) SineBigon.upperGen.1 SineBigon.lowerGen.1}
      {h : AngleTorus → ℤ}, IsDomain (range ∘ TorusSlopes.flat) (range ∘ SineBigon.wave 1) ψ h →
      ∀ k, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ TorusSlopes.flat)
        (range ∘ SineBigon.wave 1) SphereCircleFinger.torusBasepoint ψ k ↔ k = 0 := fun h1 k => by
    rw [← hout h1]
    exact h1 _ hz k
  have hne : SineBigon.bigonClass ≠ SineBigon.reflectClass SineBigon.bigonClass :=
    (SineBigon.reflectClass_ne _).symm
  refine (finsum_eq_sum_of_support_subset _
    (s := Finset.cons SineBigon.bigonClass {SineBigon.reflectClass SineBigon.bigonClass}
      (fun h => hne (Finset.mem_singleton.1 h))) fun ψ hψ => ?_).trans ?_
  · by_contra hψ'
    simp only [Finset.coe_cons, mem_insert_iff, not_or] at hψ'
    refine hψ ?_
    dsimp only
    split_ifs with h
    · suffices he : unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) J (torus (range ∘ TorusSlopes.flat))
          (torus (range ∘ SineBigon.wave 1)) SineBigon.upperGen.1 SineBigon.lowerGen.1 ψ = ∅ by
        exact (congrArg (fun S => ((Set.ncard S : ℕ) : ZMod 2)) he).trans (by simp)
      rw [← not_nonempty_iff_eq_empty]
      intro hne'
      obtain ⟨h', hd, hp⟩ := hpos ψ hne'
      rcases eq_or_eq_of_nonneg_domain hd hp with e | e
      exacts [hψ'.1 e, hψ'.2 (Finset.mem_coe.2 (Finset.mem_singleton.2 e))]
    · rfl
  rw [Finset.sum_cons]
  erw [Finset.sum_singleton]
  have hone : ∀ k, ((unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) J (torus (range ∘ TorusSlopes.flat))
      (torus (range ∘ SineBigon.wave 1)) SineBigon.upperGen.1 SineBigon.lowerGen.1
      (![SineBigon.bigonClass, SineBigon.reflectClass SineBigon.bigonClass] k)).ncard : ZMod 2) =
        1 := fun k =>
    (ZMod.natCast_mod _ 2).symm.trans
      ((congrArg (fun m : ℕ => (m : ZMod 2)) (Nat.odd_iff.1 (hodd k))).trans Nat.cast_one)
  by_cases hn : n = 0
  · subst hn
    rw [if_pos ⟨(SineBigon.isMaslovIndex_iff_height SineBigon.upperGen SineBigon.lowerGen _ 1).2 (by
        rw [SineBigon.crossingHeight_upperGen, SineBigon.crossingHeight_lowerGen]; rfl),
      fun μ h => ((SineBigon.isMaslovIndex_iff_height SineBigon.upperGen SineBigon.lowerGen _ μ).1 h).trans (by
        rw [SineBigon.crossingHeight_upperGen, SineBigon.crossingHeight_lowerGen]; rfl),
      hmult hf⟩,
      if_pos ⟨(SineBigon.isMaslovIndex_iff_height SineBigon.upperGen SineBigon.lowerGen _ 1).2 (by
        rw [SineBigon.crossingHeight_upperGen, SineBigon.crossingHeight_lowerGen]; rfl),
      fun μ h => ((SineBigon.isMaslovIndex_iff_height SineBigon.upperGen SineBigon.lowerGen _ μ).1 h).trans (by
        rw [SineBigon.crossingHeight_upperGen, SineBigon.crossingHeight_lowerGen]; rfl),
      hmult hg⟩]
    refine (congrArg₂ (· + ·) (hone 0) (hone 1)).trans ?_
    decide
  · rw [if_neg fun h => hn ((hmult hf n).1 ((h.2.2 n).2 rfl)),
      if_neg fun h => hn ((hmult hg n).1 ((h.2.2 n).2 rfl)), add_zero]

/-- The circles of the diagram as sets. -/
theorem circles_eq :
    (range ∘ torusDiagram.lower : Fin 1 → Set AngleTorus) = range ∘ TorusSlopes.flat ∧
      (range ∘ torusDiagram.upper : Fin 1 → Set AngleTorus) = range ∘ SineBigon.wave 1 :=
  ⟨funext fun k =>
      (Equiv.mulRight SphereCircleFinger.half).surjective.range_comp (TorusSlopes.flat k),
    funext fun k =>
      (Equiv.mulRight SphereCircleFinger.half).surjective.range_comp (SineBigon.wave 1 k)⟩

/-- **A generic path without differential**: all counts between all generators vanish. -/
theorem exists_genericPath_levelCount_eq_zero :
    ∃ J ∈ GenericPaths torusDiagram, ∀ (x y : torusDiagram.Generator) (n : ℤ),
      levelCount SymmetricProductSpace.mk (range ∘ torusDiagram.lower)
        (range ∘ torusDiagram.upper) torusDiagram.basepoint J x.1 y.1 n = 0 := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hd : 0 < torusDiagram.genus + 1 - 1 := Nat.one_pos
  let A := AnalyticBridge.data torusDiagram hd
  have hT : A.HoldsForGenericPath (GenericPaths.IsTransverse
      SymmetricProductSpace.mk (range ∘ torusDiagram.lower) (range ∘ torusDiagram.upper)) :=
    FurtherTheory.FloerCount.holdsForGenericPath_regularDiscs A hp hp'
      (TR.hasDiscIndex_of_smooth hp hp' (FurtherTheory.FloerCount.hasSmoothDiscs A))
      fun J hreg => GenusOneExample.isTransverse_of_smoothDiscs
        (FurtherTheory.FloerCount.hasSmoothDiscs A) hp hp' J hreg
  obtain ⟨hu, hl, φ, hφ, hcount⟩ := exists_two_classes circles_eq.1 circles_eq.2
  let u : (AnalyticBridge.pointed torusDiagram hd).Generator := ⟨SineBigon.upperGen.1, hu⟩
  let l : (AnalyticBridge.pointed torusDiagram hd).Generator := ⟨SineBigon.lowerGen.1, hl⟩
  have hflat : ∀ f : AngleTorus → ℤ,
      Cells.HasNoFlatDomainsBelow (AnalyticBridge.pointed torusDiagram hd) f := by
    intro f x y ψ g μ hg _ hpos _ hμ hμ0
    refine ((index_one_or_trivial circles_eq.1 circles_eq.2 x.2 y.2 hg hpos).resolve_left
      fun hi => ?_).imp_right fun h => Subtype.ext h
    have h := hμ.trans ((AnalyticBridge.pointed torusDiagram hd).maslovIndex_eq_measures x y
      hi hg).symm
    have : μ = 1 := by exact_mod_cast h
    omega
  have hO : ∀ k, A.HoldsForGenericPath fun J =>
      Odd (unparametrizedModuli 𝓘(ℝ, Fin (AnalyticBridge.pointed torusDiagram hd).d → ℂ) J
        (torus (range ∘ (AnalyticBridge.pointed torusDiagram hd).lower))
        (torus (range ∘ (AnalyticBridge.pointed torusDiagram hd).upper)) u.1 l.1
        (φ k)).ncard := fun k => by
    obtain ⟨hμ, f, M, hf, huniq, hnn, h0, hM₁, hM₀⟩ := hφ k
    obtain ⟨G, hG, hGd, hGP⟩ := FurtherTheory.FloerCount.holdsForGenericPath_odd_of_bigonModel A
      (x := u) (y := l) hf huniq hnn (fun _ => h0) hμ (hflat f) M hM₁ hM₀
    exact ⟨G, hG, hGd, fun J hJ => (hGP J hJ).2⟩
  have hP : torusDiagram.HoldsForGenericPath fun J =>
      IsNearlySymmetricPathFor SymmetricProductSpace.mk torusDiagram.nearDiagonal
          torusDiagram.metric J ∧
        ∀ r ∈ Icc (0 : ℝ) 1, IsNearlySymmetric (range ∘ torusDiagram.lower)
          (range ∘ torusDiagram.upper) torusDiagram.marked torusDiagram.nearDiagonal
          torusDiagram.metric (J r) :=
    ⟨univ, isOpen_univ, mem_univ _, univ, IsGδ.univ, dense_univ,
      fun J _ => ⟨J.2.1, fun r hr => (J.2.2 r hr).1⟩⟩
  obtain ⟨J, ⟨⟨⟨hJ, hJU⟩, hJT⟩, h1⟩, h2⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (AnalyticBridge.holdsForGenericPath_and_data hd
      (AnalyticBridge.holdsForGenericPath_and_data hd
        (AnalyticBridge.holdsForGenericPath_and_data hd hP hT) (hO 0)) (hO 1))
  refine ⟨J, ⟨hJ, ⟨_, isNeighbourhoodFor, hJU⟩, hJT⟩, fun x y n =>
    hcount J (fun ψ hψ => ?_) (fun k => by fin_cases k; exacts [h1, h2]) _ _ x.2 y.2 n⟩
  obtain ⟨G, hG⟩ := FurtherTheory.FloerCount.exists_metric_forall_domain_nonneg_and_energy_le
    (AnalyticBridge.pointed torusDiagram hd)
  obtain ⟨O, v, hv, -⟩ := hψ
  obtain ⟨g, hg, hg0, -⟩ := (hG A J hJ u l ψ).1 v hv
  exact ⟨g, hg, hg0⟩

/-- With no counts the complex of levels is its own homology. -/
theorem nonempty_addEquiv_levelHomology {G : Type*} {L : Set ℤ}
    {c : G → G → ℤ → ZMod 2} (hc : ∀ x y n, c x y n = 0) :
    Nonempty (levelHomology c L ≃+ (G × L →₀ ZMod 2)) := by
  have hδ : levelDifferential c L = 0 := by
    refine Finsupp.lhom_ext fun p r => ?_
    simp [levelDifferential, hc]
  have htop : stableCycles (lowerLevel (ZMod 2) G L) (levelDifferential c L) = ⊤ :=
    eq_top_iff.2 fun v _ P => by rw [hδ]; rfl
  have hbot : (Submodule.span (ZMod 2)[X]
      (Module.AEval'.of (lowerLevel (ZMod 2) G L) ''
        (LinearMap.range (levelDifferential c L) : Set (G × L →₀ ZMod 2)))).submoduleOf
          (stableCycles (lowerLevel (ZMod 2) G L) (levelDifferential c L)) = ⊥ := by
    simp [hδ, Submodule.submoduleOf]
  refine ⟨(((Submodule.quotEquivOfEqBot _ hbot).trans (LinearEquiv.ofTop _ htop)).toAddEquiv.trans
    (Module.AEval'.of (lowerLevel (ZMod 2) G L)).symm.toAddEquiv)⟩

/-- **All generators together give a group that is not zero.** -/
theorem nontrivial_homology_univ {J : torusDiagram.StructurePath}
    (h : ∀ (x y : torusDiagram.Generator) (n : ℤ),
      levelCount SymmetricProductSpace.mk (range ∘ torusDiagram.lower)
        (range ∘ torusDiagram.upper) torusDiagram.basepoint J x.1 y.1 n = 0) :
    Nontrivial (torusDiagram.homology J Flavour.hat Set.univ) := by
  obtain ⟨e⟩ := nonempty_addEquiv_levelHomology (L := Flavour.hat.levels)
    (c := fun x y : (Set.univ : Set torusDiagram.Generator) =>
      levelCount SymmetricProductSpace.mk (range ∘ torusDiagram.lower)
        (range ∘ torusDiagram.upper) torusDiagram.basepoint J x.1.1 y.1.1)
    fun x y n => h x.1 y.1 n
  obtain ⟨x⟩ := nonempty_generator
  refine ⟨e.symm (Finsupp.single (⟨x, trivial⟩, ⟨0, rfl⟩) 1), e.symm 0, fun he => ?_⟩
  exact Finsupp.single_ne_zero.2 one_ne_zero (e.symm.injective he)

/-- The diagram is admissible for the hat flavour and every class. -/
theorem isAdmissibleFor_hat (s : Manifold.VectorFieldClass (𝓡 3) Space) :
    torusDiagram.IsAdmissibleFor Flavour.hat s := by
  obtain ⟨h1, h2, h3⟩ := torusDiagram_data
  unfold AnalyticDiagram.IsAdmissibleFor
  rw [h1, h2, h3]
  have hat : (-1 : ℤ) ∉ Flavour.hat.levels := by
    change ¬ ((-1 : ℤ) = 0)
    norm_num
  exact ⟨fun h => absurd h hat,
    fun _ _ hφ hne _ => SphereCircleFinger.exists_pos_and_neg hφ hne⟩

/-- The vertex of the hat flavour and a class on the path without differential. -/
def evenVertex (s : based.SpinClass) : FloerVertex based Flavour.hat s where
  diagram := torusDiagram
  path := exists_genericPath_levelCount_eq_zero.choose
  inclusion_basepoint := SphereCircleFinger.inclusion_torusBasepoint
  isAdmissible := isAdmissibleFor_hat s
  mem_generic := exists_genericPath_levelCount_eq_zero.choose_spec.1

/-- The hat group of a class is the span of its generators. -/
theorem nonempty_addEquiv_floerGroup (s : based.SpinClass) :
    Nonempty ((evenVertex s).floerGroup ≃+
      ((evenVertex s).diagram.spinGenerators s × Flavour.hat.levels →₀ ZMod 2)) :=
  nonempty_addEquiv_levelHomology (L := Flavour.hat.levels) fun x y n =>
    exists_genericPath_levelCount_eq_zero.choose_spec.2 x.1 y.1 n

/-- **The group of a class without generators is not that of all generators.** -/
theorem exists_vertex_empty_nontrivial :
    ∃ (s : based.SpinClass) (n : FloerVertex based Flavour.hat s),
      n.diagram.spinGenerators s = ∅ ∧ Subsingleton n.floerGroup ∧
        Nontrivial (n.diagram.homology n.path Flavour.hat Set.univ) := by
  have key : ∀ s, torusDiagram.spinGenerators s = ∅ →
      ∃ (s : based.SpinClass) (n : FloerVertex based Flavour.hat s),
        n.diagram.spinGenerators s = ∅ ∧ Subsingleton n.floerGroup ∧
          Nontrivial (n.diagram.homology n.path Flavour.hat Set.univ) := fun s hs => by
    refine ⟨s, evenVertex s, hs, ?_,
      nontrivial_homology_univ exists_genericPath_levelCount_eq_zero.choose_spec.2⟩
    obtain ⟨e⟩ := nonempty_addEquiv_floerGroup s
    have : IsEmpty ((evenVertex s).diagram.spinGenerators s) :=
      ⟨fun x => (Set.eq_empty_iff_forall_notMem.1 hs) x.1 x.2⟩
    exact e.toEquiv.subsingleton
  rcases spinGenerators_frame_or_radial_eq_empty with h | h
  exacts [key _ h, key _ h]

end FloerTheory.SphereCircleVertex

end
