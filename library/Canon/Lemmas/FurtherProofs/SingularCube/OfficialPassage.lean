/-
The parts between the vertices of a cube are the official orbifolds of pairs of vertices.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.LateIsometry
import Canon.Lemmas.FurtherProofs.SingularCube.OfficialTimes
import Canon.Lemmas.FurtherProofs.SingularCube.PassageTimes

/-!
# The parts between two vertices of a cube

Let the orbifold of all changes of a cube of links have the metrics of the data of a cube of
resolutions.  Between the walls of two vertices there are the changes in the balls at which both
differ.  For each choice of their times this part has a metric, and it is isometric to the official
orbifold of the pair of vertices, whose pieces are moved to these times.

## Main result

* `FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics.exists_isIsometry`: **the part
  between two vertices is the official orbifold**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Metric SingularInstanton Filter

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace
open InstantonKnot (Slab)

/-- The unit sphere of 4-space. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

section Glue

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y]
  [OrbifoldSpace I Y]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {Y' : Type*}
  [TopologicalSpace Y'] [OrbifoldSpace I' Y'] {n : ℕ}

/-- A bijective map which is an isometry near each point is an isometry. -/
private theorem exists_homeomorph {T : MetricFrame I Y n} {T' : MetricFrame I' Y' n} {φ : Y' → Y}
    (hφ : Function.Bijective φ) (h : ∀ x, ∃ j : OpenPartialHomeomorph Y' Y,
      x ∈ j.source ∧ j =ᶠ[𝓝 x] φ ∧ T'.IsIsometry T j) :
    ∃ e : Y' ≃ₜ Y, T'.IsIsometry T e.toOpenPartialHomeomorph ∧ ⇑e = φ := by
  have h1 : Continuous φ := continuous_iff_continuousAt.2 fun x => by
    obtain ⟨j, hx, hj, -⟩ := h x
    exact (j.continuousAt hx).congr hj
  have h2 : IsOpenMap φ := isOpenMap_iff_nhds_le.2 fun x => by
    obtain ⟨j, hx, hj, -⟩ := h x
    rw [← hj.self_of_nhds, ← j.map_nhds_eq hx, map_congr hj]
  exact ⟨(Equiv.ofBijective φ hφ).toHomeomorphOfContinuousOpen h1 h2,
    .of_forall fun x _ => h x, rfl⟩

end Glue

namespace SaddleCube.Realization.HasMetrics

variable {P : Diagram.PD} {o : P.Orientation} {Z : SaddleCube P.numCrossings} {R : Z.Realization 5}
  {X : ResolutionCubeData P o}
  {Ψ : (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3),
    𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {χ : (P.Crossing → Fin 2) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : R.HasMetrics X Ψ χ)
  {c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))}
  {s : Fin P.numCrossings → C^∞⟮𝓡 3, S3; 𝓘(ℝ), ℝ⟯} {hs : Z.AreSteps s} {β : ℝ × S3 → ℝ}
  {G : R.frame.Stretch} (hβ : Z.IsBaseClock β)
  (hG : ∀ p : ℝ × S3, (R.withSteps hs).graph 1 p.2 ≤ p.1 + 3 →
    G.toFun p = 1 + ((deriv (fun t => β (t, p.2)) p.1)⁻¹ - 1) • Matrix.single 0 0 1)
  [MeasurableSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))]
  [BorelSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))]
  {r : ℝ} {g : ℝ × ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ} {L : Slab r} {K : ∀ v : lastLinks P.numCrossings 5,
    Wall ((R.bundle.stretch G).remodel c₀) (R.slice (pictures v.1)).datum r}
  {v u : P.Crossing → Fin 2} (hr : 0 < r) (hf : L.IsNeckClock g f)
  (hK : IsClockCube (M := Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))
    (S := fun v => R.slice (pictures v)) β g ((R.withSteps hs).place r) K)
  (huv : u < v) {hv : embed (raise _ v) ∈ lastLinks P.numCrossings 5}
  {hu : embed (raise _ u) ∈ lastLinks P.numCrossings 5} {p : Passage (K ⟨_, hv⟩) (K ⟨_, hu⟩)}
  (hKm : ∀ v (p : ℝ × (R.slice (pictures v.1)).Space), (K v).map p =
    ((R.withSteps hs).graph v.1 (R.homeo _ p.2) + 1 / (4 * (r + 4)) * p.1, R.homeo _ p.2))

include hK in
private theorem mem_between_coe (x : p.part) :
    (x.1 : ℝ × S3) ∈ (R.withSteps hs).between r (embed (raise _ v)) (embed (raise _ u)) :=
  (hK.mem_part_iff (v := ⟨_, hv⟩) (u := ⟨_, hu⟩) p).1 x.2

include hr hK in
private theorem mem_lateRegion (x : p.part) : (x.1 : ℝ × S3) ∈ lateRegion 5 Z.ball :=
  fun _ hk => lt_of_mem_between hr.le hk (mem_between_coe hK x) hv

section Isometry

variable {l : Times (changes (embed (raise _ v)) (embed (raise _ u)))} {Q : p.frame.Stretch}
  (hQ : p.HasClock (M := Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5))) β
    (cubeClock β f ((R.withSteps hs).place r) _ _ l) Q)
  {τ : P.Crossing → ℝ} (hl : ∀ i, v i ≠ u i → l.1 (i, 0) = τ i)
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4}
  {F : QuaternionBundle T} {W : ℝ → Set ℍ[ℝ]} {A : PairPath} {B : Gram4}
  (hD : IsStructureOf D (movedSurface (pieceBall X) (differing v u) (pairSurface X huv) τ)
    (pairMetrics X huv τ))
  (hF : IsCobordism W (pairMetrics X huv τ) A B F
    fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
include h hβ hr hf hK hl hD hF

/-- Near a change the part between two vertices is isometric to the official orbifold. -/
private theorem exists_isIsometry_change {x : p.part} {i : P.Crossing}
    (hi : (x.1 : ℝ × S3).2 ∈ Z.ball i '' closedBall 0 1)
    (hx : (x.1 : ℝ × S3).1 ∈ Icc (eventTime i (0 : Fin 5)) (eventTime i (0 : Fin 5) + 1))
    {e : OpenPartialHomeomorph (ConeManifold (R.equations.surface Z.isSaddleCube 5)) p.part}
    (hxe : x ∈ e.target) (he : ∀ y ∈ e.source, (e y).1 = y)
    (hei : R.bundle.toMetricBundle.IsIdentification (p.bundle.stretch Q).toMetricBundle e) :
    ∃ j : OpenPartialHomeomorph p.part (ConeManifold D), x ∈ j.source ∧
      (∀ᶠ y in 𝓝 x, j y = (officialTime Ψ β g f ((R.withSteps hs).place r) r _ _ l y.1,
        (Ψ y.1).2)) ∧ (p.frame.stretch Q).IsIsometry T j := by
  have h1 := eventually_officialTime_eq (Ψ := Ψ) hβ hr hf hK huv (x := x) hi hx
  have h2 := le_and_le_of_mem_between hr.le hi (mem_between_coe hK x) hx
  have h3 : v i ≠ u i := fun h3 => by
    have h4 : (1 : ℕ) ≤ v i := Fin.le_def.1 h2.1
    have h5 : (u i : ℕ) ≤ 0 := Fin.le_def.1 h2.2
    rw [h3] at h4
    omega
  have h5 {k : P.Crossing} (hk : (Ψ x.1).2 ∈ Z.ball k '' closedBall 0 1) : k = i := by
    by_contra hne
    exact disjoint_left.1 (Z.isSaddleCube.disjoint hne)
      (image_mono (closedBall_subset_closedBall one_le_two) ((h.mem_ball_iff _ k).1 hk))
      (image_mono (closedBall_subset_closedBall one_le_two) hi)
  obtain ⟨j, hxj, hj, hjT⟩ := h.exists_isIsometry_late (w := 0) (mem_lateRegion hr hK x) huv hD hF
    (a := τ i - eventTime i (0 : Fin 5)) fun k hk => .inl (by rw [h5 hk]; exact ⟨h3, rfl⟩)
  have h6 {y : p.part} (hy : y ∈ e.target) : e.symm y = y.1 :=
    (he _ (e.map_target hy)).symm.trans (congrArg Subtype.val (e.right_inv hy))
  refine ⟨e.symm.trans j, ?_, ?_, hei.toIsIdentification.symm.isIsometry.trans hjT⟩
  · have h7 : e.symm x ∈ j.source := by rwa [h6 hxe]
    exact ⟨hxe, h7⟩
  · filter_upwards [e.open_target.mem_nhds hxe, continuous_subtype_val.continuousAt.eventually h1]
      with y hy hy1
    show j (e.symm y) = _
    rw [h6 hy]
    refine (hj _).trans (Prod.ext ?_ rfl)
    refine .trans ?_ (hy1 l).symm
    rw [hl i h3]
    ring

include hG hQ

/-- Where nothing changes the part between two vertices is isometric to the official orbifold. -/
private theorem exists_isIsometry_cylinder {x : p.part} {w : P.Crossing → Fin 2} (huw : u ≤ w)
    (hwv : w ≤ v) (hx : (x.1 : ℝ × S3) ∈ stillRegion Z.ball (embed (raise _ w)))
    {e : OpenPartialHomeomorph (ℝ × (R.slice (pictures (embed (raise _ w)))).Space) p.part}
    (hxe : x ∈ e.target) (he : ∀ y ∈ e.target, e.symm y = (passageTime β g f
      ((R.withSteps hs).place r) r (embed (raise _ v)) (embed (raise _ u)) l (y.1 : ℝ × S3),
        (R.homeo _).symm (y.1 : ℝ × S3).2))
    (hei : (R.slice (pictures (embed (raise _ w)))).bundle.cylinder.toMetricBundle.IsIdentification
      (p.bundle.stretch Q).toMetricBundle e) :
    ∃ j : OpenPartialHomeomorph p.part (ConeManifold D), x ∈ j.source ∧
      (∀ᶠ y in 𝓝 x, j y = (officialTime Ψ β g f ((R.withSteps hs).place r) r _ _ l y.1,
        (Ψ y.1).2)) ∧ (p.frame.stretch Q).IsIsometry T j := by
  have h1 := h.exists_isIsometry_still (w := w) (mem_lateRegion hr hK x) huv hD hF hx
    (t := passageTime β g f ((R.withSteps hs).place r) r (embed (raise _ v)) (embed (raise _ u)) l
      x.1) (a := -softMax (changes (embed (raise _ v)) (embed (raise _ u))) (-l.1))
    fun i hi => ⟨fun hvu => ?_, fun hvu => ?_⟩
  · obtain ⟨j, hxj, hj, hjT⟩ := h1
    have h1 : x ∈ (e.symm.trans j).source := ⟨hxe, by
      rw [← he x hxe] at hxj
      exact hxj⟩
    refine ⟨e.symm.trans j, h1, ?_, hei.toIsIdentification.symm.isIsometry.trans hjT⟩
    filter_upwards [(e.symm.trans j).open_source.mem_nhds h1, continuous_subtype_val.continuousAt
      ((isOpen_stillRegion Z.isSaddleCube (embed (raise _ w))).mem_nhds hx)] with y hy hy'
    have h2 : (Ψ y.1).2 = χ w (y.1 : ℝ × S3).2 :=
      (congrArg Prod.snd (h.apply_of_mem_stillRegion w hy')).trans rfl
    have h3 := congrArg Prod.fst (he y hy.1)
    have h4 : R.homeo (pictures (embed (raise _ w))) (e.symm y).2 = (y.1 : ℝ × S3).2 :=
      (R.homeo _).symm_apply_eq.1 (congrArg Prod.snd (he y hy.1)).symm |>.symm
    exact (hj _ hy.2).trans (Prod.ext ((congrArg (· + _) h3).trans (h.officialTime_eq hy' l).symm)
      ((congrArg (χ w) h4).trans h2.symm))
  · exact le_antisymm (hwv i) (hvu ▸ huw i)
  · have h5 := officialTime_lt_and_lt h hβ hG hr hf hK huv hQ hi hvu
    have h6 := hx i hi 0
    have h7 : ((embed (raise _ w) i : Fin 6) : ℕ) = w i := rfl
    rw [hl i hvu, h.officialTime_eq hx l] at h5
    exact ⟨fun hw => (h5.1 (h6.2 (Fin.le_def.2 (by rw [h7, hw]; exact le_rfl)))).le,
      fun hw => (h5.2 (h6.1 (Fin.le_def.2 (by rw [h7, hw]; exact le_rfl)))).le⟩

end Isometry

include h hβ hG hr hf hK hKm in
/-- **The passages are the official orbifolds.** For each translation `τ` of the pieces the part
between the walls of two vertices, with the metric of the clock for these times, is isometric to the
orbifold of the pair of vertices. -/
theorem exists_isIsometry {τ : TranslationFamily.parameterSpace (differing v u)}
    {Q : p.frame.Stretch}
    (hQ : p.HasClock (M := Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5))) β
      (cubeClock β f ((R.withSteps hs).place r) _ _ (pieceTimes huv.le τ)) Q)
    {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4}
    {F : QuaternionBundle T} {A : PairPath} {B : Gram4}
    (hD : IsStructureOf D (movedSurface (pieceBall X) (differing v u) (pairSurface X huv) τ)
      (pairMetrics X huv τ))
    (hF : IsCobordism (pairSlices X huv τ) (pairMetrics X huv τ) A B F
      fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2)) :
    ∃ j : p.part ≃ₜ ConeManifold D,
      (p.frame.stretch Q).IsIsometry T j.toOpenPartialHomeomorph ∧
        ∀ x : p.part, j x = (officialTime Ψ β g f ((R.withSteps hs).place r) r _ _
          (pieceTimes huv.le τ) x.1, (Ψ x.1).2) := by
  have hl (i : P.Crossing) (_ : v i ≠ u i) : (pieceTimes huv.le τ).1 (i, 0) = τ.1 i := by
    show (if (0 : Fin 5) = 0 then τ.1 i else 0) = τ.1 i
    exact if_pos rfl
  have h1 := exists_homeomorph (Y := ConeManifold D) (T := T) (T' := p.frame.stretch Q)
    (bijective_officialTime h hβ hG hr hf hK huv hKm hQ) fun x => ?_
  · obtain ⟨e, he, he'⟩ := h1
    exact ⟨e, he, fun x => congrFun he' x⟩
  · have h3 := exists_change_or_exists_cylinder (v := ⟨_, hv⟩) (u := ⟨_, hu⟩) hβ hG hr hf hK
      (Pi.lt_def.2 (Pi.lt_def.1 huv)) hQ hKm x
    rcases h3 with ⟨i, hi, hx, -, e, hxe, he, hei⟩ | ⟨w, huw, hwv, hx, e, hxe, he, hei⟩
    · exact exists_isIsometry_change h hβ hr hf hK huv hl hD hF hi hx hxe he hei
    · obtain ⟨w', hw'⟩ : ∃ w' : P.Crossing → Fin 2, embed (raise _ w') = w.1 :=
        ⟨fun i => ⟨w.1 i, Nat.lt_succ_of_le (w.2 i)⟩, rfl⟩
      obtain ⟨w, hw⟩ := w
      subst hw'
      exact exists_isIsometry_cylinder h hβ hG hr hf hK huv hQ hl hD hF (w := w')
        (fun i => Fin.le_def.1 (huw i)) (fun i => Fin.le_def.1 (hwv i)) hx hxe he hei

end SaddleCube.Realization.HasMetrics

end FurtherProofs.SingularCube
