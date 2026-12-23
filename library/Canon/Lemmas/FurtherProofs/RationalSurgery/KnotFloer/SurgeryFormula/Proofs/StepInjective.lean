/-
The map of a step at a lens is injective on hat homology.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepLensBigons
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TranslateStep

/-!
# The map of a step at a lens

Beside a lens of a step system some small wave about the first family, off any given point off
that family, completes the lower circles and the two families to an admissible quadruple in whose
data the hat map of the first corners, from the lower circles with the first family to those with
the second, commutes with the differentials and reflects boundaries.  The bigons at the lens are
read with turned parameters; this property only sees the sets of points of the circles, so it
passes to the families with their own parameters and to data shared with other diagrams.

## Main definitions

* `KnotFloer.SurgeryFormula.IsInjectiveTriangle`: the property, of three families of sets.
* `KnotFloer.SurgeryFormula.subfamilies`: some of the families of a multi-diagram.

## Main results

* `KnotFloer.SurgeryFormula.IsStepLens.exists_isGenericallyInjective`: it holds at a lens.
-/

noncomputable section

open Set Filter Function Topology Manifold3 Manifold3.TunnelFilling HeegaardFloer Finsupp
  FloerAnalysis FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
  FloerAnalysis.Diag
open scoped Manifold ContDiff Real TensorProduct
open FloerAnalysis.Isotopy (bandCurve IsBandFamily waveGraph wave continuous_wave)

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

section Sets

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d k : ℕ}
  (a b c : Fin d → Set S) (w : Fin k → S) (B : Set S) (V : Set (SymmetricProductSpace S d))
  (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)

/-- The hat map of `θ` from the tori of `a` and `b` to those of `a` and `c` commutes with the
differentials and reflects boundaries, for generic paths near the complex structure and generic
families over the triangle. -/
def IsInjectiveTriangle (hab : ∃ J, IsNearlySymmetric a b B V g J)
    (hbc : ∃ J, IsNearlySymmetric b c B V g J) (hac : ∃ J, IsNearlySymmetric a c B V g J)
    (θ : ↥(torus b ∩ torus c)) : Prop :=
  ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d)),
    ∃ G₁ G G₂ : (ℝ → ∀ x : SymmetricProductSpace S d,
        TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop,
      HoldsForGenericPath hab G₁ ∧ HoldsForGenericPath hbc G ∧ HoldsForGenericPath hac G₂ ∧
      ∀ J₁ ∈ O, ∀ J ∈ O, ∀ J₂ ∈ O,
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₁ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₂ →
        G₁ J₁ → G J → G₂ J₂ →
        HoldsForGenericTriangleFamily a b c B V g J₁ J J₂ fun K =>
          let f := triangleMap a b c w K ∘ₗ (TensorProduct.mk (ZMod 2) _ _).flip (single θ 1)
          f ∘ₗ hatFloerDifferential SymmetricProductSpace.mk a b w w J₁ =
              hatFloerDifferential SymmetricProductSpace.mk a c w w J₂ ∘ₗ f ∧
            ∀ v, hatFloerDifferential SymmetricProductSpace.mk a b w w J₁ v = 0 →
              f v ∈ LinearMap.range (hatFloerDifferential SymmetricProductSpace.mk a c w w J₂) →
              v ∈ LinearMap.range (hatFloerDifferential SymmetricProductSpace.mk a b w w J₁)

end Sets

/-- Generic injectivity in the data of a quadruple only sees the sets of its curves. -/
theorem exists_isInjectiveTriangle_of_sets {Q : MultiDiagram 4}
    {c : Fin 4 → Fin Q.d → Set Q.Surface} (hQ : ∀ k, range ∘ Q.curve k = c k)
    (θ : Q.Generator 1 2) (hinj : ∀ Δ : MultiAnalyticData Q, IsGenericallyInjective Δ θ) :
    ∃ θ' : ↥(torus (c 1) ∩ torus (c 2)), θ'.1 = θ.1 ∧
      ∀ (B : Set Q.Surface) (V : Set (SymmetricProductSpace Q.Surface Q.d))
        (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
          fun p : Q.Surface => TangentSpace 𝓘(ℝ, ℂ) p)
        (hns : ∃ J, ∀ k l, IsNearlySymmetric (c k) (c l) B V g J),
        (∀ i, Q.w i ∈ B) →
        (∀ p ∉ ⋃ k, ⋃ l, c k l, ∃ z ∈ B, z ∈ connectedComponentIn (⋃ k, ⋃ l, c k l)ᶜ p) →
        (∀ k, Disjoint (closure V) (torus (c k))) →
        IsInjectiveTriangle (c 0) (c 1) (c 2) Q.w B V g (hns.imp fun _ hJ => hJ 0 1)
          (hns.imp fun _ hJ => hJ 1 2) (hns.imp fun _ hJ => hJ 0 2) θ' := by
  obtain rfl : c = fun k => range ∘ Q.curve k := funext fun k => (hQ k).symm
  exact ⟨θ, rfl, fun B V g hns hw hmeet hV => hinj
    { marked := B
      nearDiagonal := V
      metric := g
      exists_isNearlySymmetric := hns
      meetsEveryRegion := hmeet
      w_mem := hw
      disjoint_closure := hV }⟩

/-- Points off the cores are off every thin wave. -/
theorem eventually_notMem_bandCurve {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] {n : Type*} [Finite n] {B : Set S} {G : n → ℝ × ℝ → S}
    (hG : IsBandFamily B G) (φ : ℝ) {z : S} (hz : ∀ k s, G k (s, 0) ≠ z) :
    ∀ᶠ A in 𝓝[>] (0 : ℝ), z ∉ circleSet (bandCurve G (A * Real.cos φ, -(A * Real.sin φ))) := by
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ × ℝ), |u.1| + |u.2| < 1 ∧
      ∀ k, ∀ s ∈ Icc (0 : ℝ) (2 * π), G k (s, wave u s) ≠ z :=
    ((continuous_fst.abs.add continuous_snd.abs).continuousAt.eventually_lt continuousAt_const
      (by simp)).and (eventually_all.2 fun k =>
        isCompact_Icc.eventually_forall_of_forall_eventually
          (P := fun u s => G k (s, wave u s) ≠ z) fun s _ =>
            (isOpen_compl_singleton.preimage ((hG.isBand k).contMDiff.continuous.comp
              (continuous_snd.prodMk continuous_wave))).mem_nhds
                (show G k (s, wave 0 s) ≠ z by simpa [wave] using hz k s))
  have htend : Tendsto (fun A : ℝ => (A * Real.cos φ, -(A * Real.sin φ))) (𝓝[>] 0) (𝓝 0) :=
    ((by fun_prop : Continuous fun A : ℝ => (A * Real.cos φ, -(A * Real.sin φ))).tendsto' 0 0
      (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [htend.eventually hev] with A ⟨hu, hne⟩ hmem
  obtain ⟨k, hk⟩ := mem_iUnion.1 hmem
  have hp := (hG.isCircleSystem_waveGraph (v := (A * Real.cos φ, -(A * Real.sin φ))) hu).periodic k
  rw [bandCurve, Manifold.range_circleDescent hp] at hk
  obtain ⟨s, rfl⟩ := hk
  obtain ⟨s', hs', e⟩ := hp.exists_mem_Ico₀ (by positivity) s
  exact hne k s' ⟨hs'.1, hs'.2.le⟩ e.symm

/-- Circles crossing turned circles cross the circles. -/
theorem crosses_of_turnCircle {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {n : ℕ}
    {a : Fin n → ℝ} {r : Fin n → Bool} {e c : Fin n → Circle → S}
    (h : CurveFamily.Crosses (fun m => turnCircle (a m) (r m) (e m)) c) :
    CurveFamily.Crosses e c := by
  intro i j s t hst
  obtain ⟨u, hu⟩ := (turnDiffeo (a i) (r i)).toEquiv.surjective s
  have := h i j u t (show e i (turnParam (a i) (r i) u) = c j t by rw [← hst, ← hu]; rfl)
  rw [velocity_turnCircle, show turnParam (a i) (r i) u = s from hu, Complex.real_smul,
    map_mul, Complex.conj_ofReal, mul_assoc, Complex.im_ofReal_mul] at this
  exact right_ne_zero_of_mul this

/-- **Some of the families** of a multi-diagram, with their own parameters. -/
@[reducible] def subfamilies {n k : ℕ} (D : MultiDiagram n) (hk : 2 ≤ k) {f : Fin k → Fin n}
    (hf : Injective f) : MultiDiagram k where
  two_le := hk
  genus := D.genus
  k := D.k
  d := D.d
  d_add_one := D.d_add_one
  d_pos := D.d_pos
  Surface := D.Surface
  isOfType := D.isOfType
  curve i := D.curve (f i)
  w := D.w
  curve_isSmoothEmbedding i := D.curve_isSmoothEmbedding (f i)
  curve_disjoint i := D.curve_disjoint (f i)
  transverse i j hij := D.transverse (f i) (f j) (hf.ne hij)
  no_triple_point i j l hij hjl hil :=
    D.no_triple_point (f i) (f j) (f l) (hf.ne hij) (hf.ne hjl) (hf.ne hil)
  w_injective := D.w_injective
  w_notMem m i := D.w_notMem m (f i)
  component i := D.component (f i)

section Untwist

variable {n k : ℕ} {D : MultiDiagram n} {hk : 2 ≤ k} {f : Fin k → Fin n} {hf : Injective f}
  {a : Fin k → Fin D.d → ℝ} {r : Fin k → Fin D.d → Bool} {c : Fin D.d → Circle → D.Surface}

/-- A further family of turned families is one of the families. -/
theorem isFurtherFamily_subfamilies (h : (D.reparam hk hf a r).IsFurtherFamily c) :
    (subfamilies D hk hf).IsFurtherFamily c := by
  have e : ∀ i, circleSet ((D.reparam hk hf a r).curve i) = circleSet (D.curve (f i)) := fun i =>
    iUnion_congr fun m => range_turnCircle _ _ _
  exact
    { isSmoothEmbedding := h.isSmoothEmbedding
      disjoint := h.disjoint
      w_notMem := h.w_notMem
      component := h.component
      crosses := fun i => crosses_of_turnCircle (a := a i) (r := r i) (h.crosses i)
      no_triple := fun i j hij => by
        show circleSet (D.curve (f i)) ∩ circleSet (D.curve (f j)) ∩ circleSet c = ∅
        rw [← e i, ← e j]
        exact h.no_triple i j hij }

/-- The circles are the same sets. -/
theorem range_curve_subfamilies (h : (D.reparam hk hf a r).IsFurtherFamily c) (i : Fin (k + 1)) :
    range ∘ ((D.reparam hk hf a r).addFamily h).curve i =
      range ∘ ((subfamilies D hk hf).addFamily (isFurtherFamily_subfamilies h)).curve i := by
  induction i using Fin.lastCases with
  | last => simp
  | cast j => exact funext fun m => by simp [range_turnCircle]

/-- So the one is admissible when the other is. -/
theorem isAdmissible_subfamilies (h : (D.reparam hk hf a r).IsFurtherFamily c)
    (hadm : ((D.reparam hk hf a r).addFamily h).IsAdmissible) :
    ((subfamilies D hk hf).addFamily (isFurtherFamily_subfamilies h)).IsAdmissible := by
  have e : ∀ i, (⋃ m, range (((D.reparam hk hf a r).addFamily h).curve i m)) =
      ⋃ m, range (((subfamilies D hk hf).addFamily (isFurtherFamily_subfamilies h)).curve i m) :=
    fun i => iUnion_congr fun m => congrFun (range_curve_subfamilies h i) m
  intro P hP hne
  unfold MultiDiagram.IsMultiPeriodicDomain at hP
  have := hadm P (fun i => by simpa only [e] using hP i) (by simpa only [e] using hne)
  simpa only [e] using this

end Untwist

/-- Generic injectivity beside turned families is that beside the families. -/
theorem exists_isGenericallyInjective_subfamilies {n : ℕ} {D : MultiDiagram n}
    {f : Fin 3 → Fin n} {hf : Injective f} {a : Fin 3 → Fin D.d → ℝ}
    {r : Fin 3 → Fin D.d → Bool} {c : Fin D.d → Circle → D.Surface} {hk : 2 ≤ 3}
    (h : (D.reparam hk hf a r).IsFurtherFamily c)
    (θ : ((D.reparam hk hf a r).addFamily h).Generator 1 2)
    (hinj : ∀ Δ : MultiAnalyticData ((D.reparam hk hf a r).addFamily h),
      IsGenericallyInjective Δ θ) :
    ∃ θ' : ((subfamilies D hk hf).addFamily (isFurtherFamily_subfamilies h)).Generator 1 2,
      θ'.1 = θ.1 ∧
        ∀ Δ : MultiAnalyticData ((subfamilies D hk hf).addFamily (isFurtherFamily_subfamilies h)),
          IsGenericallyInjective Δ θ' := by
  obtain ⟨θ', hθ', hI⟩ :=
    exists_isInjectiveTriangle_of_sets (range_curve_subfamilies h) θ hinj
  exact ⟨θ', hθ', fun Δ => hI Δ.marked Δ.nearDiagonal Δ.metric Δ.exists_isNearlySymmetric
    Δ.w_mem Δ.meetsEveryRegion Δ.disjoint_closure⟩

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {t : ℕ} {T : Knot.Tube K}
  {φT : Fin t → E3 → Y} {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X}
  {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {N : ℤ} {ε b' b η : ℝ}
  {L' L : ℤ → ℝ → ℝ} {v' v : ℝ × ℝ} {γ' γ : Circle → S} {d r₀ : ℤ} {l₁ h₁ l₂ h₂ : ℝ}
  {γ₀ ρ δ : ℝ} {x : S} {i j : ℤ} {r : Bool} {θlo θ₁ θ₂ θhi : ℝ}

omit [T2Space X] in
/-- **The map of a step at a lens is injective.**  Some small wave `Ω₄` about the first family,
off finitely many given points off that family, completes the three families to an admissible
quadruple in whose data the map of the first corners is generically injective. -/
theorem IsStepLens.exists_isGenericallyInjective [Nonempty S] (h : SurfaceCollar oY T φT oX C)
    (hφ : IsTunnelCharts T.closedTube φT)
    (H : IsStepLens F L' L v' v γ' γ γ₀ δ x i j r θlo θ₁ θ₂ θhi)
    (D : IsStepSystem T φT (level C ∘ Φ) F a₀ δ₀ σ q N ε b' b η L' L v' v γ' γ d r₀ l₁ h₁ l₂ h₂)
    (hW : IsBandWidth σ γ₀ ρ δ)
    (hb : ∀ k, ∃ l : ℤ, |b' + slotLevel q ε k - l * (2 * π) - F.s₀| + 4 * ρ ≤ η)
    (hx : ∀ k, x ∉ circleSet (stepFamilies F v' v γ' γ k))
    (hxt : ∀ k, k ≠ F.μ → ∀ p : ℝ × ℝ, |p.2| ≤ 3 / 4 → x ≠ F.band k p)
    (hxs : ∀ y w, |w| < ρ → (level C ∘ Φ) x ≠
      torusPoint T y (stackedLevel N a₀ δ₀ (angleStrands σ L') y + w))
    (I : BP.MoveInputs) (hadm : (D.quadruple x hx).IsAdmissible)
    (hwaves : IsJoinedToWaves {x} (waveFamily F v' γ') (waveFamily F v γ))
    {Z : Set S} (hZ : Z.Finite) (hz : Disjoint Z (circleSet (waveFamily F v' γ'))) :
    let T₀ := subfamilies (D.quadruple x hx) (by norm_num : 2 ≤ 3) (f := ![0, 1, 2]) (by decide)
    ∃ (Ω₄ : Fin (t + 1) → Circle → S) (hΩ : T₀.IsFurtherFamily Ω₄),
      (T₀.addFamily hΩ).IsAdmissible ∧ Disjoint Z (circleSet Ω₄) ∧
      ∃ θ : (T₀.addFamily hΩ).Generator 1 2,
        θ.1 = SymmetricProductSpace.mk (stepCorner F L' v' v i (cond r θ₁ θ₂)) ∧
        ∀ Δ : MultiAnalyticData (T₀.addFamily hΩ), IsGenericallyInjective Δ θ := by
  intro T₀
  have hρ := hW.pos
  obtain ⟨G₀, hG₀⟩ := hW.exists_isCurveBand h hφ D.upper.frame D.upper.strands
    D.upper.gap.toIsSlotGap H.gaps hb
  obtain ⟨a, rr, G, φ, m, ρ', lo, hi, u, w, g, hB, hzeros, hcorner⟩ :=
    H.exists_isBigonSystem D hW hG₀ (fun k => (hb k).imp fun _ hl => by linarith) hx hxt hxs
  set Q₀ := D.quadruple x hx with hQ₀
  set T' := Q₀.reparam (by norm_num : 2 ≤ 3) (f := ![0, 1, 2]) (by decide) a rr
  have hadm' : T'.IsAdmissible := hadm.reparam _ (by decide) a rr
  have hsys : ∀ k : Fin 3, k ≠ 0 → MOV.IsSystem {x} (T'.curve k) := fun k hk => by
    have e := MOV.isSystem_upper (D := T'.pair 0 k hk.symm) rfl (z := ∅) fun l => disjoint_empty _
    rw [union_empty, show range T'.w = ({x} : Set S) from range_const (ι := Fin 1)] at e
    exact e
  have hsys₀ : ∀ k : Fin 4, k ≠ 0 → MOV.IsSystem {x} (Q₀.curve k) := fun k hk => by
    have e := MOV.isSystem_upper (D := Q₀.pair 0 k hk.symm) rfl (z := ∅) fun l => disjoint_empty _
    rw [union_empty, show range Q₀.w = ({x} : Set S) from range_const (ι := Fin 1)] at e
    exact e
  have hwaves' : IsJoinedToWaves (range T'.w) (T'.curve 1) (T'.curve 2) := by
    rw [show range T'.w = ({x} : Set S) from range_const (ι := Fin 1)]
    exact hwaves.of_range_eq (fun l => range_turnCircle _ _ _) (fun l => range_turnCircle _ _ _)
      (hsys₀ 1 (by decide)) (hsys₀ 2 (by decide)) (hsys 1 (by decide)) (hsys 2 (by decide))
  have hz' : ∀ z ∈ Z, ∀ k s, G k (s, 0) ≠ z := fun z hzZ k s e => disjoint_left.1 hz hzZ <|
    mem_iUnion.2 ⟨k, (range_turnCircle _ _ _).le ⟨Circle.exp s, (hB.core k s).trans e⟩⟩
  obtain ⟨A, ⟨hf, θ, _, _, _, hadmQ, hθ, hP⟩, hAz⟩ :=
    ((hB.eventually_isTranslatePosition I hadm' hwaves' hzeros).and
      ((eventually_all_finite hZ).2 fun z hzZ =>
        eventually_notMem_bandCurve hB.bands φ (hz' z hzZ))).exists
  refine ⟨_, isFurtherFamily_subfamilies hf, isAdmissible_subfamilies hf hadmQ,
    disjoint_left.2 hAz, ?_⟩
  obtain ⟨θ', hθ', hI⟩ := exists_isGenericallyInjective_subfamilies hf θ
    fun Δ => (hP Δ).elim fun O P => exists_generic_injective_of_position P hadmQ
  exact ⟨θ', (hθ'.trans hθ).trans (congrArg SymmetricProductSpace.mk (funext hcorner)), hI⟩

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
