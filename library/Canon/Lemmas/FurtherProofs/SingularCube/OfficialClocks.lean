/-
The official times of the changes between two vertices of a cube are clocks.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.PairGeometry
import Canon.Lemmas.FurtherProofs.SingularCube.PassageFrames

/-!
# The official times are clocks

Let the part between the links of two vertices of a cube of resolutions be the official orbifold for
given times of the changes.  For other times it has another metric and another official time.  Over
the official orbifold this metric is that of the clock of the new time, which grows during each
change by the delay of the piece.

## Main results

* `FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics.contMDiff_time`: the official time
  depends smoothly on the times of the changes.
* `FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics.isClock_time`: **the official
  metrics** are those of the official times.
* `FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics.moves_or_static`: the pieces move
  with the official times.
-/

open scoped ContDiff Quaternion Topology
open Set Manifold Metric SingularInstanton TranslationFamily
open FurtherProofs.InstantonKnot (Slab)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- Functions with parameters are carried along partial homeomorphisms which lift. -/
private theorem contMDiff_comp_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X']
    {j : OpenPartialHomeomorph X' X} (hj : ∀ x, ∃ e, OrbifoldSpace.IsLift (I := I) (I' := I') j x e)
    {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {θ : Λ → X → V}
    (hθ : ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, V) ∞ fun z : Λ × Cover I X => θ z.1 (proj z.2)) :
    ContMDiff (𝓘(ℝ, Λ).prod I') 𝓘(ℝ, V) ∞
      fun z : Λ × Cover I' X' => θ z.1 (j (proj z.2)) := by
  rintro ⟨l, y⟩
  obtain ⟨e, he⟩ := hj (proj y)
  set m := move (base y) with hm
  have h1 : m (lift (proj y)) = y := move_base y
  have h2 : lift (proj y) ∈ m.source := lift_mem_source y
  have h3 : y ∈ m.target := h1 ▸ m.map_source h2
  have h4 : m.symm y = lift (proj y) := by rw [← h1, m.left_inv h2, h1]
  have h5 : ContMDiffAt I' I ∞ (fun z => e (m.symm z)) y :=
    (h4 ▸ he.contMDiffAt he.lift_mem_source : ContMDiffAt I' I ∞ e (m.symm y)).comp y
      ((contMDiffOn_move_symm _).contMDiffAt (m.open_target.mem_nhds h3))
  refine ((hθ.contMDiffAt (x := (l, e (m.symm y)))).comp (l, y)
    (contMDiffAt_fst.prodMk (h5.comp (l, y) contMDiffAt_snd))).congr_of_eventuallyEq ?_
  have h6 : ∀ᶠ z in 𝓝 y, z ∈ m.target ∧ m.symm z ∈ e.source :=
    (m.open_target.eventually_mem h3).and
      ((m.symm.continuousAt h3).eventually (e.open_source.mem_nhds (h4 ▸ he.lift_mem_source)))
  filter_upwards [continuousAt_snd.eventually h6] with z hz
  have h7 : proj (m.symm z.2) = proj z.2 := by
    rw [← proj_move (base y) (m.map_target hz.1)]
    exact congrArg proj (m.right_inv hz.1)
  exact congrArg (θ z.1) ((he.proj_apply hz.2).trans (congrArg j h7)).symm

/-- A smooth function with parameters is smooth for each of them. -/
private theorem isSmoothFunction_of_contMDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {Λ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] {θ : Λ → X → ℝ}
    (hθ : ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ) ∞ fun z : Λ × Cover I X => θ z.1 (proj z.2)) (l : Λ) :
    IsSmoothFunction I (θ l) :=
  hθ.comp ((contMDiff_const (c := l)).prodMk contMDiff_id)

/-- Clocks are carried along a homeomorphism which is an identification off a closed set near which
both times differ by constants. -/
private theorem MetricFrame.IsClock.of_homeomorph {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*} [TopologicalSpace X']
    [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n} {T' : MetricFrame I' X' n} {j : X' ≃ₜ X}
    {C : Set X'} (hC : IsClosed C)
    (hj : T'.IsIdentification T (j.toOpenPartialHomeomorph.restr Cᶜ)) {t θ : X → ℝ}
    {t' θ' : X' → ℝ} (ht : IsSmoothFunction I t) (hθ : IsSmoothFunction I θ)
    (ht' : ∀ x, t (j x) = t' x) (hθ' : ∀ x, θ (j x) = θ' x) {G : T.Stretch} {G' : T'.Stretch}
    (hG : ∀ x, G.toFun (j x) = G'.toFun x) (h : T'.IsClock t' θ' G' univ)
    (h' : ∀ x ∈ C, G'.toFun x = 1 ∧ ∃ c, ∀ᶠ y in 𝓝 x, θ' y = t' y + c) :
    T.IsClock t θ G univ := by
  have key (x : X') : G.toFun (j x) = 1 +
      (∑ i, T.frameDeriv i t (j x) * T.frameDeriv i θ (j x))⁻¹ • Matrix.vecMulVec
        (fun i => T.frameDeriv i t (j x) - T.frameDeriv i θ (j x))
          (fun i => T.frameDeriv i t (j x)) ∧
      ((∀ i, T.frameDeriv i θ (j x) = T.frameDeriv i t (j x)) ∨
        0 < ∑ i, T.frameDeriv i t (j x) * T.frameDeriv i θ (j x)) := by
    by_cases hx : x ∈ C
    · obtain ⟨hGx, c, hc⟩ := h' x hx
      have h1 : ∀ᶠ y in 𝓝 (j x), θ y = t y + c := by
        have h1 := j.symm.continuous.tendsto (j x)
        rw [j.symm_apply_apply] at h1
        filter_upwards [h1.eventually hc] with y hy
        rwa [← ht', ← hθ', j.apply_symm_apply] at hy
      have h2 (i : Fin n) : T.frameDeriv i θ (j x) = T.frameDeriv i t (j x) := by
        rw [T.frameDeriv_congr i h1, T.frameDeriv_fun_add i (ht.isDiffFunctionAt _)
          ((isSmoothFunction_const _).isDiffFunctionAt _), T.frameDeriv_fun_const, add_zero]
      exact ⟨by simp [hG, hGx, h2, ← Pi.zero_def], .inl h2⟩
    · have hx' : x ∈ (j.toOpenPartialHomeomorph.restr Cᶜ).source :=
        ⟨mem_univ x, mem_interior_iff_mem_nhds.2 (hC.isOpen_compl.mem_nhds hx)⟩
      obtain rfl : t ∘ j = t' := funext ht'
      obtain rfl : θ ∘ j = θ' := funext hθ'
      have h1 (i : Fin n) := hj.frameDeriv_comp hx' i (ht.isDiffFunctionAt _)
      have h2 (i : Fin n) := hj.frameDeriv_comp hx' i (hθ.isDiffFunctionAt _)
      have h3 := h.toFun_eq (mem_univ x)
      have h4 := h.eq_or_pos (mem_univ x)
      simp only [OpenPartialHomeomorph.restr_apply,
        Homeomorph.toOpenPartialHomeomorph_apply] at h1 h2
      simp only [h1, h2] at h3 h4
      exact ⟨(hG x).trans h3, h4⟩
  refine ⟨fun {x} _ => ?_, fun {x} _ => ?_⟩
  · rw [← j.apply_symm_apply x]
    exact (key _).1
  · rw [← j.apply_symm_apply x]
    exact (key _).2

end FurtherProofs.Orbifold

namespace FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics

open Orbifold OrbifoldSpace

private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- Shortcuts for the instances of the orbifolds. -/
local instance : IsManifold (𝓡 3) ∞ S3 := inferInstance

local instance : FiniteDimensional ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) := inferInstance

variable {P : Diagram.PD} {o : P.Orientation} {Z : SaddleCube P.numCrossings}

/-- The points at which a piece is changing form a closed set. -/
theorem isClosed_changeSet : IsClosed (changeSet Z) :=
  isClosed_iUnion_of_finite fun i => isClosed_Icc.prod ((isCompact_closedBall 0 1).image
    (Z.isSaddleCube.isLocalDiffeomorph i).contMDiff.continuous).isClosed

variable {R : Z.Realization 5} {X : ResolutionCubeData P o}
  {Ψ : (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3),
    𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {χ : (P.Crossing → Fin 2) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : R.HasMetrics X Ψ χ)
  {c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))}
  {s : Fin P.numCrossings → C^∞⟮𝓡 3, S3; 𝓘(ℝ), ℝ⟯} {hs : Z.AreSteps s} {β : ℝ × S3 → ℝ}
  {G : R.frame.Stretch} (hβ : Z.IsBaseClock β)
  (hG : ∀ p : ℝ × S3, (R.withSteps hs).graph 1 p.2 ≤ p.1 + 3 →
    G.toFun p = 1 + ((deriv (fun t => β (t, p.2)) p.1)⁻¹ - 1) • Matrix.single 0 0 1)
  {r : ℝ} {g : ℝ × ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ} {L : Slab r}
  {K : ∀ v : lastLinks P.numCrossings 5, Wall ((R.bundle.stretch G).remodel c₀)
    (R.slice (pictures v.1)).datum r} (hr : 0 < r) (hf : L.IsNeckClock g f)
  (hK : IsClockCube (M := Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))
    (S := fun v => R.slice (pictures v)) β g ((R.withSteps hs).place r) K)

include hr hK in
/-- The pieces change off the walls. -/
theorem notMem_core_of_mem_changeSet {x : ℝ × S3} (hx : x ∈ changeSet Z)
    (w : lastLinks P.numCrossings 5) : x ∉ (K w).core := by
  obtain ⟨i, hxi, hi⟩ := mem_iUnion.1 hx
  rw [hK.core_eq]
  intro h1
  have h2 : |4 * (r + 4) * (x.1 - (R.withSteps hs).graph w.1 x.2)| ≤ r + 4 + 1 / 20 := h1
  rw [abs_mul, abs_of_pos (by positivity)] at h2
  have h3 := (R.withSteps hs).mem_stillRegion w.1 x (by
    by_contra h3
    nlinarith [not_le.1 h3]) i hi 0
  rcases eq_or_ne (w.1 i) 0 with h4 | h4
  · linarith [h3.1 h4.le, hxi.2]
  · linarith [h3.2 (Fin.one_le_of_ne_zero h4), hxi.1]

variable [MeasurableSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))]
  [BorelSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))]
  {v u : P.Crossing → Fin 2} (huv : u < v) {hv : embed (raise _ v) ∈ lastLinks P.numCrossings 5}
  {hu : embed (raise _ u) ∈ lastLinks P.numCrossings 5} {p : Passage (K ⟨_, hv⟩) (K ⟨_, hu⟩)}
  {τ : parameterSpace (differing v u)}
  -- the family over the passage
  {Q : Family p.bundle (Times (changes (embed (raise _ v)) (embed (raise _ u))))}
  (hQ : ∀ l, p.HasClock (M := Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5))) β
    (cubeClock β f ((R.withSteps hs).place r) _ _ l) (Q.metric l))
  (hQ₁ : ∀ l (x : p.part), (∀ w, ⟨_, hu⟩ < w → w < ⟨_, hv⟩ → x.1 ∉ (K w).core) →
    (Q.metric l).toFun x = 1)
  -- the official orbifold
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {T₁ : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4}
  {j : p.part ≃ₜ ConeManifold D}
  (hj : (p.frame.stretch (Q.metric (pieceTimes huv.le τ))).IsIsometry T₁ j.toOpenPartialHomeomorph)
  (hjC : (p.frame.stretch (Q.metric (pieceTimes huv.le τ))).IsIdentification T₁
    (j.toOpenPartialHomeomorph.restr {x : p.part | x.1 ∈ changeSet Z}ᶜ))
  (hjΨ : ∀ x : p.part, j x = (officialTime Ψ β g f ((R.withSteps hs).place r) r _ _
    (pieceTimes huv.le τ) x.1, (Ψ x.1).2))

include hr hf hK hj in
/-- The official time over the official orbifold depends smoothly on the times of the changes. -/
theorem contMDiff_time : ContMDiff ((𝓘(ℝ, Times (changes (embed (raise _ v))
      (embed (raise _ u))))).prod 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))) 𝓘(ℝ) ∞
    fun z : Times (changes (embed (raise _ v)) (embed (raise _ u))) ×
        Cover 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) =>
      officialTime Ψ β g f ((R.withSteps hs).place r) r _ _ z.1 (j.symm (proj z.2)).1 :=
  contMDiff_comp_lift (j := j.toOpenPartialHomeomorph.symm)
    (θ := fun l (x : p.part) => officialTime Ψ β g f ((R.withSteps hs).place r) r _ _ l x.1)
    (fun x => (hj.isPositive.symm x (mem_univ x)).imp fun _ he => he.1)
    (hK.contMDiff_officialTime p hr.le hf (isSmoothFunction_sub R Ψ c₀))

include h hβ hr hf hK hQ hjΨ

include hQ₁ hj hjC in
/-- **The official metrics** are those of the official times. -/
theorem isClock_time [MeasurableSpace (ConeManifold D)] [BorelSpace (ConeManifold D)]
    {F : QuaternionBundle T₁}
    {Q' : Family F (Times (changes (embed (raise _ v)) (embed (raise _ u))))}
    (hQ' : ∀ l x, (Q'.metric l).toFun (j x) =
      ((Q.rebase (pieceTimes huv.le τ)).metric l).toFun x)
    (l : Times (changes (embed (raise _ v)) (embed (raise _ u)))) :
    T₁.IsClock (fun q : ConeManifold D => (q : ℝ × S3).1)
      (fun q => officialTime Ψ β g f ((R.withSteps hs).place r) r _ _ l (j.symm q).1)
      (Q'.metric l) univ := by
  have h1 (l) := isSmoothFunction_of_contMDiff (θ := fun l (q : ConeManifold D) =>
    officialTime Ψ β g f ((R.withSteps hs).place r) r _ _ l (j.symm q).1)
      (contMDiff_time hr hf hK huv hj) l
  have h2 (q : ConeManifold D) : officialTime Ψ β g f ((R.withSteps hs).place r) r _ _
      (pieceTimes huv.le τ) (j.symm q).1 = (q : ℝ × S3).1 :=
    (congrArg Prod.fst (hjΨ (j.symm q))).symm.trans (congrArg Prod.fst (j.apply_symm_apply q))
  have h3 : IsClosed {x : p.part | x.1 ∈ changeSet Z} :=
    isClosed_changeSet.preimage continuous_subtype_val
  refine MetricFrame.IsClock.of_homeomorph (j := j) h3 hjC
    (funext h2 ▸ h1 (pieceTimes huv.le τ)) (h1 l) (fun x => congrArg Prod.fst (hjΨ x))
    (fun x => congrArg (fun x : p.part => officialTime Ψ β g f ((R.withSteps hs).place r) r
      _ _ l x.1) (j.symm_apply_apply x)) (hQ' l)
    (h.isClock_officialTime hβ hr hf hK huv (hQ _) (hQ l)) fun x hx => ?_
  have h3 (l) : (Q.metric l).toFun x = 1 :=
    hQ₁ l x fun w _ _ => notMem_core_of_mem_changeSet hr hK hx w
  obtain ⟨i, hxi, hi⟩ := mem_iUnion.1 hx
  refine ⟨MetricFrame.Stretch.relative_toFun_eq_one _ _ ((h3 _).trans (h3 _).symm),
    l.1 (i, 0) - (pieceTimes huv.le τ).1 (i, 0), ?_⟩
  have h4 : Continuous fun y : p.part => (y.1 : ℝ × S3) := continuous_subtype_val
  filter_upwards [h4.continuousAt.eventually
    (eventually_officialTime_eq hβ hr hf hK huv hi hxi)] with y hy
  rw [hy, hy]
  ring

include hG in
/-- **The pieces move with the official times**, and elsewhere the metric does not depend on the
time. -/
theorem moves_or_static {φ : P.Crossing → ℍ[ℝ] → ℝ} (hφ : IsPieceFunctions (pieceBall X) φ)
    (hφ' : ∀ i j, ∀ x ∈ pieceBall X j, ∀ᶠ y in 𝓝 x, φ i y = φ i x) (x : ConeManifold D) :
    (∀ᶠ z : parameterSpace (differing v u) × ConeManifold D in 𝓝 (τ, x),
      officialTime Ψ β g f ((R.withSteps hs).place r) r _ _ (pieceTimes huv.le z.1) (j.symm z.2).1 =
        (z.2 : ℝ × S3).1 + displacement φ (z.1 - τ : parameterSpace (differing v u))
          (toQuaternion (z.2 : ℝ × S3).2) ∧
        ∀ i, φ i (toQuaternion (z.2 : ℝ × S3).2) = φ i (toQuaternion (x : ℝ × S3).2)) ∨
      ∃ g : Gram, ∀ᶠ y : ConeManifold D in 𝓝 x,
        toQuaternion (y : ℝ × S3).2 ∈ pairSlices X huv τ (y : ℝ × S3).1 →
          pairMetrics X huv τ (y : ℝ × S3).1 (toQuaternion (y : ℝ × S3).2) =
            productGram (g (toQuaternion (y : ℝ × S3).2)) := by
  obtain ⟨y, rfl⟩ := j.surjective x
  have hy : (j y : ℝ × S3) = (officialTime Ψ β g f ((R.withSteps hs).place r) r _ _
    (pieceTimes huv.le τ) y.1, (Ψ y.1).2) := hjΨ y
  have hball {i} (hi : toQuaternion (j y : ℝ × S3).2 ∈ pieceBall X i) :
      (y.1 : ℝ × S3).2 ∈ Z.ball i '' closedBall 0 1 := by
    rw [hy] at hi
    exact (h.mem_ball_iff _ i).1 (image_mono ball_subset_closedBall (h.isCubeOfData.mem_ball hi))
  by_cases hx : ∃ i, toQuaternion (j y : ℝ × S3).2 ∈ pieceBall X i ∧
      (y.1 : ℝ × S3).1 ∈ Icc (eventTime i (0 : Fin 5)) (eventTime i (0 : Fin 5) + 1)
  · obtain ⟨i, hi, hxi⟩ := hx
    refine .inl ?_
    have h1 : Continuous fun q : ConeManifold D => ((j.symm q).1 : ℝ × S3) :=
      continuous_subtype_val.comp j.symm.continuous
    have h2 := h1.tendsto (j y)
    rw [j.symm_apply_apply] at h2
    have h3 : Continuous fun q : ConeManifold D => toQuaternion (q : ℝ × S3).2 :=
      continuous_toQuaternion.comp (continuous_subtype_val.comp continuous_snd)
    filter_upwards [continuousAt_snd.eventually ((h2.eventually
      (eventually_officialTime_eq hβ hr hf hK huv (hball hi) hxi)).and
        (h3.continuousAt.eventually (Filter.eventually_all.2 fun k => hφ' k i _ hi)))] with z hz
    refine ⟨?_, hz.2⟩
    have h4 := (congrArg Prod.fst (hjΨ (j.symm z.2))).symm.trans
      (congrArg Prod.fst (j.apply_symm_apply z.2))
    have h5 : displacement φ (z.1 - τ : parameterSpace (differing v u))
        (toQuaternion (z.2 : ℝ × S3).2) = z.1.1 i - τ.1 i :=
      (Finset.sum_congr rfl fun k _ => congrArg _ (hz.2 k)).trans (hφ.displacement_eq hi _)
    rw [h5, hz.1, ← (hz.1 _).symm.trans h4]
    change _ - _ + z.1.1 i = _ - _ + τ.1 i + _
    ring
  · refine .inr (exists_pairMetrics_eq X huv τ (q := j y) fun i hi hxi => ?_)
    have h2 := h.officialTime_lt_and_lt hβ hG hr hf hK huv (hQ (pieceTimes huv.le τ)) (hball hxi)
      (by simpa [differing] using hi)
    rw [hy]
    by_contra h3
    rw [not_or, not_lt, not_lt] at h3
    exact hx ⟨i, hxi, not_lt.1 fun h4 => h3.1.not_gt (h2.1 h4), not_lt.1 fun h4 =>
      h3.2.not_gt (h2.2 h4)⟩

end FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics
