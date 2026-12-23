/-
Three changes in one ball of a cube are isomorphisms.
-/
import Canon.Lemmas.FurtherProofs.SkeinTriangle.CarriedFunctions
import Canon.Lemmas.FurtherProofs.SkeinTriangle.ExampleSweeps
import Canon.Lemmas.FurtherProofs.SkeinTriangle.Proofs.CubeExample
import Canon.Lemmas.FurtherProofs.SkeinTriangle.Proofs.OddWalls

/-!
# Sweeps over three changes of a cube

Three successive changes in one ball of a cube lead from one link to the same link.  Walls go round
the first two and round the last two changes.  The sweep from one wall to the other is an
isomorphism of the homology, as it is one in the example.

## Main result

* `FurtherProofs.SkeinTriangle.exists_isIsoSweep_cube`
-/

open Function Manifold Metric Set
open scoped ContDiff Manifold Quaternion Topology
open FurtherProofs.InstantonKnot (Slab)

noncomputable section

namespace FurtherProofs.SkeinTriangle

open SingularCube Orbifold OrbifoldSpace Bordism

/-- The unit sphere of 4-space. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

section Carry

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)}
  {c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))}
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (Remodel c₀ (ConeManifold D)) 4} {F : QuaternionBundle T}
  {M' : Type} [TopologicalSpace M'] [T2Space M'] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M']
  {T' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M' 4} {F' : QuaternionBundle T'} {r : ℝ}
  {N : SliceDatum (𝓡 3)}

/-- The part inside of a wall is compact. -/
private theorem isCompact_setOf {A : Set (Remodel c₀ (ConeManifold D))} {a b : ℝ}
    (hab : ∀ x : ℝ × Y, x ∈ A → x.1 ∈ Icc a b) {w : Wall F N r}
    (hw : ∀ x, x ∈ w.core ∨ w.place x ≤ 0 → x ∈ A) : IsCompact {x | x ∈ w.core ∨ w.place x ≤ 0} :=
  ((isCompact_Icc (a := a) (b := b)).prod (isCompact_univ (X := Y))).of_isClosed_subset
    (w.isCompact_core.isClosed.union (isClosed_le w.continuous_place continuous_const))
    fun x hx => ⟨hab x (hw x hx), trivial⟩

/-- **A wall in the place of some changes** is found in another orbifold, in the same place. -/
private theorem exists_wall {Y' : Type} [TopologicalSpace Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y'] [CompactSpace Y']
    [T2Space Y']
    {D' : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y')}
    {T' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (Remodel c₀ (ConeManifold D')) 4}
    {F' : QuaternionBundle T'}
    {i : OpenPartialHomeomorph (Remodel c₀ (ConeManifold D)) (Remodel c₀ (ConeManifold D'))}
    (hi : F.toMetricBundle.IsIdentification F'.toMetricBundle i) {Z : Type} {O E : Set Z}
    {Ψ : Z → Y} {Ψ' : Z → Y'} {a b a' b' : ℝ}
    (hiΨ : ∀ t ∈ Icc a b, ∀ x ∈ O, (t, Ψ x) ∈ i.source ∧ i (t, Ψ x) = (t, Ψ' x)) (hEO : E ⊆ O)
    {w : Wall F N r} (ha : a ≤ a' - 4) (hb : b' + 5 ≤ b)
    (hw : ∀ x : ℝ × Y, x ∈ w.core ∨ w.place x ≤ 0 → x.1 ∈ Ioo (a' - 4) (b' + 5) ∧ x.2 ∈ Ψ '' O)
    (hwE : ∀ x : ℝ × Y, x.2 ∈ Ψ '' E → x.1 ∈ Icc a' (b' + 1) → x ∉ w.core ∧ w.place x < 0)
    (hr : 0 ≤ r) :
    ∃ w' : Wall F' N r, w'.core = i '' w.core ∧ w.IsReplica w' i ∅ ∧
      w'.LiesIn (i '' {x | x ∈ w.core ∨ w.place x ≤ 0}) ∧
      (∀ x ∈ i.source, w'.metric.toFun (i x) = w.metric.toFun x) ∧
      (∀ x : ℝ × Y', x ∈ w'.core ∨ w'.place x ≤ 0 →
        x.1 ∈ Ioo (a' - 4) (b' + 5) ∧ x.2 ∈ Ψ' '' O) ∧
      ∀ x : ℝ × Y', x.2 ∈ Ψ' '' E → x.1 ∈ Icc a' (b' + 1) → x ∉ w'.core ∧ w'.place x < 0 := by
  have h0 (x) (hx : x ∈ w.core ∨ w.place x ≤ 0) : x ∈ i.source := by
    obtain ⟨⟨h1, h2⟩, y, hy, h3⟩ := hw x hx
    exact (congrArg (fun z => (x.1, z) ∈ i.source) h3).mp
      (hiΨ x.1 ⟨by linarith, by linarith⟩ y hy).1
  obtain ⟨w', h2, h3, h4, h5⟩ := (Wall.LiesIn.of_place_nonpos fun _ hx => hx).exists_isReplica hi
    (isCompact_setOf (a := a' - 4) (b := b' + 5) (A := {x | x ∈ w.core ∨ w.place x ≤ 0})
      (fun x hx => Ioo_subset_Icc_self (hw x hx).1) fun x hx => hx) subset_rfl h0
  refine ⟨w', h2, h4, h3, h5, fun x hx => ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ : x ∈ i '' {x | x ∈ w.core ∨ w.place x ≤ 0} :=
      hx.elim (fun hx => h3.core_subset hx) fun hx => h3.mem (by linarith)
    obtain ⟨h6, y, hy, h7⟩ := hw z hz
    have h8 := (hiΨ z.1 ⟨by linarith [h6.1], by linarith [h6.2]⟩ y hy).2
    rw [h7] at h8
    have h9 : i z = (z.1, Ψ' y) := h8
    rw [h9]
    exact ⟨h6, mem_image_of_mem _ hy⟩
  · rintro ⟨t, _⟩ ⟨y, hy, rfl⟩ ht
    obtain ⟨h6, h7⟩ := hiΨ t ⟨by linarith [ht.1], by linarith [ht.2]⟩ y (hEO hy)
    obtain ⟨h8, h9⟩ := hwE (t, Ψ y) (mem_image_of_mem _ hy) ht
    rw [← h7]
    refine ⟨fun h => h8 ((h4.mem_core_iff h6).1 h), ?_⟩
    have h10 := h4.min_place h6
    rw [min_eq_left (h9.le.trans (by linarith))] at h10
    by_contra! h11
    exact (h10 ▸ h9).not_ge (le_min h11 (by linarith))

end Carry


/-- Walls in corresponding places bound corresponding parts. -/
private theorem isReplica_of_liesIn {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M]
    [BorelSpace M] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M]
    {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {F : QuaternionBundle T} {M' : Type}
    [TopologicalSpace M'] [T2Space M'] [MeasurableSpace M'] [BorelSpace M']
    [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M'] {T' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M' 4}
    {F' : QuaternionBundle T'} {r : ℝ} {N : SliceDatum (𝓡 3)} {w : Wall F N r} {w' : Wall F' N r}
    {i : OpenPartialHomeomorph M M'} (h : w.IsReplica w' i ∅) {A : Set M} (hA : A ⊆ i.source)
    (hw : w.LiesIn A) (hw' : w'.LiesIn (i '' A)) {I : WallPart (fun _ : Unit => w) fun _ => 1}
    {I' : WallPart (fun _ : Unit => w') fun _ => 1} : I.IsReplica I' i ∅ := by
  refine ⟨fun _ => h, fun x => hA (hw.mem ?_), fun y => ?_⟩
  · have h1 := I.isPiece.mem_iff.1 x.2 ()
    linarith
  · obtain ⟨x, hx, h1⟩ := hw'.mem (x := y) (by
      have h1 := I'.isPiece.mem_iff.1 y.2 ()
      linarith)
    exact h1 ▸ i.map_source (hA hx)

variable {N : ℕ} {X : SaddleCube N} {R : X.Realization 5}
  {h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {ι : Type}
  {U : ι → Set (ℂ × EuclideanSpace ℝ (Fin 3))} {f : ι → ℂ × EuclideanSpace ℝ (Fin 3) → ℂ}
  {c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))}
  [MeasurableSpace (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5)))]
  [BorelSpace (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5)))]

set_option maxHeartbeats 1200000 in -- the statement is long
/-- **Three changes in one ball of a cube.**  Each wall round the last two changes bounds data, such
that all sweeps to them from data round the first two changes are isomorphisms. -/
theorem exists_isIsoSweep_cube (hR : IsAngular h U f R.saddles) (k : Fin N) (b : Fin 3) :
    ∃ m₀ ≥ 5, ∀ m ≥ m₀, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ {Ψ : Circle × ℂ → S3}
      {ρ : EuclideanSpace ℝ (Fin 3) → ℝ},
      (∀ v, IsHost (R.slice v).bundle sphereFrame (R.equations.cone v) (R.homeo v) ε m Ψ) →
      IsTongueEnd (X.ball k ∘ Knot.saddleTurn 0) ε m Ψ ρ →
      (∀ l ≠ k, Disjoint (range Ψ) (X.ball l '' closedBall 0 (3 / 2))) →
      -- the walls of the links
      ∀ {s : Fin N → C^∞⟮𝓡 3, S3; 𝓘(ℝ), ℝ⟯} {hs : X.AreSteps s}
        {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3))
          (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5))) 4}
        {F : QuaternionBundle T}
        {V : Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5)) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
        {r : ℝ} {K : ∀ v : Fin N → Fin 6, Wall F (R.slice (pictures v)).datum r}
        {P : Fin N → Set S3} {G : Fin N × Fin 4 → T.Stretch} {C : Fin N × Fin 4 → Set (ℝ × S3)}
        {q : Fin N × Fin 4 → ℝ × S3 → ℝ}, R.AreWalls hs P V K G C q → P k = Ψ '' innerPlace ε →
        23 ≤ r → ∀ {Z : Slab r}, 21 ≤ Z.lower → Z.upper + 21 ≤ 2 * r →
      -- the walls round the last two changes
      ∃ η > 0, ∀ {H' : FloerSlice} {J' : Wall F H'.datum r}, H'.IsEven →
        H'.datum.term.bound ≤ η → J'.metric = G (k, b.castSucc) → J'.core = C (k, b.castSucc) →
        J'.place = q (k, b.castSucc) → ∀ {I' : WallPart (fun _ : Unit => J') fun _ => 1},
          ∃ V' : Family I'.bundle Unit, I'.IsComplete V' 7 ∧ V'.HasDimensionsAlong I'.ends ⊤ 1 ∧
            -- the walls round the first two changes
            ∀ {H : FloerSlice} {J : Wall F H.datum r}, H.IsEven → J.core = C (k, b.succ) →
              J.place = q (k, b.succ) →
              ∀ {I : WallPart (fun _ : Unit => J) fun _ => 1} {V₁ : Family I.bundle Unit},
                I.IsComplete V₁ 7 → V₁.HasDimensionsAlong I.ends ⊤ 1 ∧
                  ∀ {v u : Fin N → Fin 6}, (v k : ℕ) = b + 3 → (u k : ℕ) = b →
                    (∀ l ≠ k, v l = u l) → u ∈ tower 5 k →
                    ∀ {K' : Wall F (R.slice (pictures v)).datum r}, HEq K' (K u) →
                      ∀ (p : Passage (K v) K') (e : p.toWallPart.Inner I)
                        (e' : p.toWallPart.Inner I'), IsIsoSweep e e' Z V₁ V' 19 := by
  obtain ⟨τ, hτ⟩ : ∃ τ : Fin 3 → ℝ, ∀ i, τ i = eventTime k (⟨b + i, by omega⟩ : Fin 5) :=
    ⟨_, fun _ => rfl⟩
  have h12 {a l : Fin 3} (hal : a < l) : τ l + 20 ≤ τ a := by
    rw [hτ, hτ]
    linarith [twenty_le_period 5 k, eventTime_add_period_le (i := k)
      (j := (⟨b + a, by omega⟩ : Fin 5)) (k := (⟨b + l, by omega⟩ : Fin 5))
      (Fin.lt_def.2 (Nat.add_lt_add_left hal _))]
  have h₁ : τ 2 + 20 ≤ τ 1 := h12 (by decide)
  have h₀ : τ 1 + 20 ≤ τ 0 := h12 (by decide)
  have hτ2 : eventTime k b.succ.succ = τ 2 := (hτ 2).symm
  have hτ1 : eventTime k b.castSucc.succ = τ 1 := (hτ 1).symm
  have hτ1' : eventTime k b.succ.castSucc = τ 1 := (hτ 1).symm
  have hτ0 : eventTime k b.castSucc.castSucc = τ 0 := (hτ 0).symm
  obtain ⟨v₀, u₀, hv₀, hu₀, hvu'⟩ : ∃ v₀ u₀ : Fin N → Fin 6, (v₀ k : ℕ) = b + 3 ∧ (u₀ k : ℕ) = b ∧
      ∀ i ≠ k, v₀ i = u₀ i :=
    ⟨update 0 k ⟨b + 3, by omega⟩, update 0 k ⟨b, by omega⟩, by simp, by simp,
      fun i hi => by simp [hi]⟩
  obtain ⟨m₁, hm₁, H⟩ := exists_example (c₀ := c₀) (τ := τ) hR (by omega) hvu' rfl fun i => by
    simp only [hτ, hu₀]
  obtain ⟨m₂, -, H₂⟩ := hR.exists_hasDimensionsAlong_one (-(u₀ k : ℕ) - 1)
  obtain ⟨m₃, -, H₃⟩ := hR.exists_hasDimensionsAlong_one_of_first (-(u₀ k : ℕ) - 1)
  refine ⟨max m₁ (max m₂ m₃), hm₁.trans (le_max_left _ _), fun m hm => ?_⟩
  obtain ⟨hmm₁, hmm₂, hmm₃⟩ : m₁ ≤ m ∧ m₂ ≤ m ∧ m₃ ≤ m := by
    simpa only [ge_iff_le, max_le_iff] using hm
  obtain ⟨ε₁, hε₁, H⟩ := H m hmm₁
  obtain ⟨ε₂, hε₂, H₂⟩ := H₂ m hmm₂
  obtain ⟨ε₃, hε₃, H₃⟩ := H₃ m hmm₃
  refine ⟨min ε₁ (min ε₂ ε₃), by positivity, fun ε hε hεε Ψ ρ hΨ' hρ hd s hs T F V r K P₀ G₀ E₀ q₀
    hK hP₀ hr Z hZ hZ' => ?_⟩
  have hΨ := hΨ' (pictures v₀)
  obtain ⟨H₀, J₀, hJ₀m, hJ₀c, hJ₀p⟩ : ∃ (H₀ : FloerSlice) (J₀ : Wall F H₀.datum r),
      J₀.metric = G₀ (k, b.castSucc) ∧ J₀.core = E₀ (k, b.castSucc) ∧
        J₀.place = q₀ (k, b.castSucc) := by
    obtain ⟨H₀, J₀, -, h1, -⟩ := hK.exists_wall 1 one_pos
    exact ⟨_, J₀ _, h1 _⟩
  have hJ₀ (x : ℝ × S3) (hx : x ∈ J₀.core ∨ J₀.place x ≤ 0) := hK.mem (k, b.castSucc) x
    (by rwa [← hJ₀c, ← hJ₀p])
  have hJ₀B (x : ℝ × S3) (hx : x.2 ∈ X.ball k '' closedBall 0 1) := hK.notMem (k, b.castSucc) x hx
  rw [← hJ₀c, ← hJ₀p] at hJ₀B
  dsimp only at hJ₀ hJ₀B
  rw [hτ1, hτ0, hP₀] at hJ₀
  rw [hτ1, hτ0] at hJ₀B
  obtain ⟨hεε₁, hεε₂, hεε₃⟩ : ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ ε₃ := by simpa only [le_min_iff] using hεε
  obtain ⟨B, S, D, R', G, j, C, Ψ', ρ', hB, hBQ, hS, hG, hC, hΨ', hρ', H⟩ :=
    H ε hε hεε₁ hΨ hρ hd hK hr
  let : MeasurableSpace (Remodel c₀ (ConeManifold D)) := borel _
  have : BorelSpace (Remodel c₀ (ConeManifold D)) := ⟨rfl⟩
  obtain ⟨T', F', V', O, hO, i, hT', hV', hF', hVO, hFO, hab, hi, hiΨ, hCS⟩ := H
  have hr₀ : 0 ≤ r := by linarith
  have hM' : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) (Remodel c₀ (ConeManifold D)) :=
    ConeManifold.isLocallyDouble (D := D)
  have hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3))
      (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5))) :=
    ConeManifold.isLocallyDouble (D := R.equations.surface X.isSaddleCube 5)
  let A : Set (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5))) :=
    Icc (τ 2 - 5) (τ 0 + 6) ×ˢ (Ψ '' innerPlace ε)
  have hAi : A ⊆ i.source := by
    rintro ⟨t, _⟩ ⟨ht, x, hx, rfl⟩
    exact (hiΨ t ht x hx).1
  -- the link between the last two changes
  obtain ⟨w₀, hw₀, hw₀k⟩ : ∃ w₀ ∈ tower 5 k, (w₀ k : ℕ) = b + 1 := by
    refine ⟨fun l => if l < k then 0 else if l = k then ⟨b + 1, by omega⟩ else 2, ?_, by simp⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun l hl => by simp [hl], fun l hl => ?_⟩
    simp [hl.not_gt, hl.ne']
  have hlevel : τ 1 + 10 ≤ innerLevel w₀ k ∧ innerLevel w₀ k + 9 ≤ τ 0 := by
    rw [← hτ1, ← hτ0]
    exact ⟨eventTime_add_ten_le (Fin.le_def.2 (by simp [hw₀k])),
      innerLevel_add_nine_le (Fin.le_def.2 (by simp [hw₀k]))⟩
  have hgr (x) : τ 1 + 10 ≤ (R.withSteps hs).graph w₀ (Ψ x) := by
    rw [← hτ1]
    exact eventTime_add_ten_le_graph R hs (fun l hl h => disjoint_left.1 (hd l hl)
      (mem_range_self x) (image_mono ball_subset_closedBall h)) hw₀ (Fin.le_def.2 (by simp [hw₀k]))
  -- its graph in the example
  have hJ₀A (x) (hx : x ∈ J₀.core ∨ J₀.place x ≤ 0) : x ∈ A := by
    obtain ⟨h1, h2⟩ := hJ₀ x hx
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, h2⟩
  have hAt (x : ℝ × S3) (hx : x ∈ A) : x.1 ∈ Icc (τ 2 - 5) (τ 0 + 6) := hx.1
  let P : Set S3 := Prod.snd '' {x : ℝ × S3 | x ∈ J₀.core ∨ J₀.place x ≤ 0}
  have hP : IsCompact P := (isCompact_setOf hAt hJ₀A).image continuous_snd
  have hPO : P ⊆ Ψ '' innerPlace ε := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hJ₀ x hx).2
  have hZn : Nonempty (Circle × ℂ) := ⟨(1, 0)⟩
  obtain ⟨κ₀, g, hg, hPκ, hκO, hκΨ, hgκ, hgΨ⟩ := exists_contMDiff_of_isLocalDiffeomorph
    hΨ.isLocalDiffeomorph hΨ.injective hΨ'.isLocalDiffeomorph hΨ'.injective
    (isOpen_innerPlace hε.ne') hP hPO ((R.withSteps hs).graph w₀).contMDiff (innerLevel w₀ k)
  have hE := image_tonguePoint_of_isTongueEnd (by linarith : 1 ≤ m) hρ
  have hE' := image_tonguePoint_of_isTongueEnd (by linarith : 1 ≤ m) hρ'
  have hgB (y) (hy : y ∈ B '' closedBall 0 1) : g y = innerLevel w₀ k := by
    rw [← hE'] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have h1 := hgΨ x
    rwa [((R.withSteps hs).eventually_graph_eq_innerLevel w₀ k).self_of_nhdsSet _
      (hE.le (mem_image_of_mem Ψ hx)), uIcc_self] at h1
  have hs₀ {x : ℝ × S3} (hx : x ∈ A) : ∃ w ∈ innerPlace ε, Ψ w = x.2 ∧ i x = (x.1, Ψ' w) := by
    obtain ⟨t, _⟩ := x
    obtain ⟨ht, w, hw, rfl⟩ := hx
    exact ⟨w, hw, rfl, (hiΨ t ht w hw).2⟩
  let O₁ : Set S3 := {y | (R.withSteps hs).graph w₀ y < τ 0 + 23 / 4}
  have hO₁ : IsOpen O₁ :=
    isOpen_lt ((R.withSteps hs).graph w₀).contMDiff.continuous continuous_const
  let κ : OpenPartialHomeomorph (R.slice (pictures w₀)).Space CircleSphere :=
    (R.homeo (pictures w₀)).toOpenPartialHomeomorph.trans (κ₀.restrOpen O₁ hO₁)
  let C₁ : Set CircleSphere := κ₀ '' (P ∩ {y | (R.withSteps hs).graph w₀ y ≤ τ 0 + 21 / 4})
  have hC₁ : IsClosed C₁ := ((hP.inter_right (isClosed_le
    ((R.withSteps hs).graph w₀).contMDiff.continuous continuous_const)).image_of_continuousOn
      (κ₀.continuousOn.mono fun y hy => hPκ hy.1)).isClosed
  have hC₁κ : C₁ ⊆ κ.target := by
    rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩
    have h1 : (R.homeo (pictures w₀)).symm y ∈ κ.source := by
      refine ⟨trivial, ?_⟩
      show R.homeo (pictures w₀) ((R.homeo (pictures w₀)).symm y) ∈ κ₀.source ∩ O₁
      rw [Homeomorph.apply_symm_apply]
      exact ⟨hPκ hy, (mem_ofPred.1 hy').trans_lt (by linarith)⟩
    have h2 := κ.map_source h1
    have h3 : κ ((R.homeo (pictures w₀)).symm y) = κ₀ y :=
      congrArg κ₀ ((R.homeo (pictures w₀)).apply_symm_apply y)
    exact h3 ▸ h2
  have hκ (p) (hp : p ∈ (K w₀).map.source) (hpκ : p.2 ∈ κ.source) : (K w₀).map p ∈ i.source ∧
      i ((K w₀).map p) = (g (κ p.2) + 1 / (4 * (r + 4)) * p.1, κ p.2) := by
    have h1 : R.homeo (pictures w₀) p.2 ∈ κ₀.source := hpκ.2.1
    obtain ⟨x, hx, h3⟩ := hκO h1
    have h4 : (R.withSteps hs).graph w₀ (R.homeo _ p.2) < τ 0 + 23 / 4 := hpκ.2.2
    have h5 : |1 / (4 * (r + 4)) * p.1| < 1 / 4 := by
      rw [(K w₀).source_eq] at hp
      have h5 := abs_lt.2 hp.1
      rw [abs_mul, abs_of_pos (by positivity), one_div_mul_eq_div, div_lt_iff₀ (by positivity)]
      linarith
    have h6 := hgr x
    rw [h3] at h6
    obtain ⟨h7, h8⟩ := hiΨ ((R.withSteps hs).graph w₀ (R.homeo _ p.2) + 1 / (4 * (r + 4)) * p.1)
      ⟨by linarith [(abs_lt.1 h5).1], by linarith [(abs_lt.1 h5).2]⟩ x hx
    have h9 := hκΨ x (h3 ▸ h1)
    rw [h3] at h7 h8 h9
    have h10 : κ p.2 = Ψ' x := h9
    have h11 := hgκ _ h1
    rw [hK.map_eq w₀ p, h10, ← h9]
    exact ⟨h7, h8.trans (by rw [← h9, h11])⟩
  obtain ⟨J₁, hJ₁c, hJ₁r, hJ₁l, hJ₁m, hJ₁, hJ₁B⟩ := exists_wall hi hiΨ
    image_closedBall_subset_innerPlace (by linarith) (by linarith) hJ₀ (hE ▸ hJ₀B) hr₀
  rw [hE'] at hJ₁B
  let A₁ : Set (Remodel c₀ (ConeManifold D)) := {x : ℝ × CircleSphere |
    x.1 ∈ Ioo (τ 2 - 6) (τ 0 + 7) ∧ (1 / 8 ≤ |x.1 - g x.2| ∨ x.2 ∈ C₁)}
  have hA₁ : i '' {x | x ∈ J₀.core ∨ J₀.place x ≤ 0} ⊆ A₁ := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨w, hw, h1, h2⟩ := hs₀ (hJ₀A x hx)
    have h3 := (hJ₀ x hx).1
    rw [h2]
    refine ⟨⟨by linarith [h3.1], by linarith [h3.2]⟩, or_iff_not_imp_left.2 fun h4 => ?_⟩
    have h5 : Ψ w ∈ P := h1 ▸ mem_image_of_mem _ hx
    have h6 := hgκ _ (hPκ h5)
    rw [hκΨ w (hPκ h5)] at h6
    refine ⟨Ψ w, ⟨h5, ?_⟩, hκΨ w (hPκ h5)⟩
    have h7 := (abs_lt.1 (not_le.1 h4)).1
    show (R.withSteps hs).graph w₀ (Ψ w) ≤ _
    rw [← h6]
    linarith [h3.2]
  obtain ⟨a', b', L, L', ha, hb', hL, hLm, hLc, hL', hLm', hLc', ⟨q⟩, η, hη, HX⟩ :=
    hG.exists_isIsoSweep hR hB hBQ hS (by linarith) (by linarith) hT' hV' hF' hO hVO hFO
      (by linarith : τ 2 - 6 ≤ τ 2) (by linarith : τ 0 + 1 ≤ τ 0 + 7) hab (K w₀) hi hg
      (fun y hy => by rw [hgB y hy]; constructor <;> linarith) hκ hC₁ hC₁κ (A := A₁)
      (fun x hx => hx) J₁.isCompact_core (hJ₁l.core_subset.trans hA₁)
      (fun x hx => J₁.metric_eq_one hx)
      (fun x hx hxB => ⟨by linarith [(hJ₁ x (.inl hx)).1.1], fun h => (hJ₁B x hxB h).1 hx⟩) hr hZ
      hZ'
  refine ⟨η, hη, fun {H' J'} hH' hη' hJm hJc hJp I' => ?_⟩
  rw [← hJ₀m] at hJm
  rw [← hJ₀c] at hJc
  rw [← hJ₀p] at hJp
  have hJ' (x : ℝ × S3) (hx : x ∈ J'.core ∨ J'.place x ≤ 0) :
      x.1 ∈ Ioo (τ 1 - 4) (τ 0 + 5) ∧ x.2 ∈ Ψ '' innerPlace ε :=
    hJ₀ x (by rwa [hJc, hJp] at hx)
  obtain ⟨J₁', hJ₁c', hJ₁r', hJ₁l', hJ₁m', hJ₁', hJ₁B'⟩ := exists_wall hi hiΨ
    image_closedBall_subset_innerPlace (w := J') (by linarith) (by linarith) hJ'
      (by rw [hE, hJc, hJp]; exact hJ₀B) hr₀
  rw [hE'] at hJ₁B'
  have hLA {H : FloerSlice} {w : Wall F' H.datum r}
      (hw : ∀ x : ℝ × CircleSphere, x ∈ w.core ∨ w.place x ≤ 0 → x.1 ∈ Ioo (τ 2 - 6) (τ 0 + 7)) :
      w.AreApart L 1 (-1) ∧ w.AreApart L' 1 1 := by
    have h1 : w.LiesIn {x : ℝ × CircleSphere | x.1 ∈ Ioo (τ 2 - 6) (τ 0 + 7)} := .of_place_nonpos hw
    refine ⟨h1.areApart fun x hx => ⟨fun h => (hLc x h).not_gt hx.1, ?_⟩,
      h1.areApart fun x hx => ⟨fun h => (hLc' x h).not_gt hx.2, ?_⟩⟩
    · rw [hL x]
      nlinarith [hx.1]
    · rw [hL' x]
      nlinarith [hx.2]
  have h0 (H : FloerSlice) : Nonempty H.datum.Slice := H.connectedSpace.toNonempty
  have h0' (l) :
      Nonempty (slice (fun _ : Unit => torusFloer) (fun _ : Unit => torusFloer) l).Slice := by
    rcases l with l | l <;> exact h0 torusFloer
  have hLJ' := hLA fun x hx => ⟨by linarith [(hJ₁' x hx).1.1], by linarith [(hJ₁' x hx).1.2]⟩
  obtain ⟨I₁'⟩ := q.toWallPart.nonempty_inside (v := J₁') hr₀
    (Sum.rec (fun _ => hLJ'.1) fun _ => hLJ'.2)
  have hd₁ {b} (V₁ : Family I₁'.bundle Unit) (hV₁ : I₁'.IsComplete V₁ b) :
      V₁.HasDimensionsAlong I₁'.ends ⊤ 1 :=
    H₂ ε hε hεε₂ hG hB hBQ hS (by linarith) (by linarith) hC hΨ' hρ' hT'.symm hV' hF' hr₀ hH' hJ₁'
      hJ₁B' hV₁
  have hJm₁ : J₁'.metric = J₁.metric := by
    refine MetricFrame.Stretch.ext (funext fun x => ?_)
    by_cases hx : x ∈ i '' J₀.core
    · obtain ⟨y, hy, rfl⟩ := hx
      have h1 : y ∈ i.source := hAi (hJ₀A y (.inl hy))
      rw [hJ₁m y h1, hJ₁m' y h1, hJm]
    · rw [J₁.metric_eq_one (hJ₁c ▸ hx), J₁'.metric_eq_one (by rwa [hJ₁c', hJc])]
  obtain ⟨V₁', hV₁', HX⟩ := HX (J' := J₁') hJm₁ (by rw [hJ₁c', hJ₁c, hJc])
    (hJ₁l'.mono (by rw [hJc, hJp]; exact hA₁)) hη' (I' := I₁') fun V₁ hV₁ => hd₁ V₁ hV₁
  -- the data in the cube
  have hFi := QuaternionBundle.isReplica_of_isIdentification hi
  have hJ'A (x) (hx : x ∈ J'.core ∨ J'.place x ≤ 0) : x ∈ A := hJ₀A x (by rwa [hJc, hJp] at hx)
  have hII' : I'.IsReplica I₁' i ∅ := isReplica_of_liesIn hJ₁r' (fun x hx => hAi (hJ'A x hx))
    (.of_place_nonpos fun _ hx => hx) hJ₁l'
  obtain ⟨V₂, hV₂, hV₂c⟩ := hII'.exists_isCopy hFi hM (fun _ => H'.isMorse) hr₀ (fun _ h => h.elim)
    (by norm_num) hV₁'
  refine ⟨V₂, hV₂.mono (by norm_num), hV₂c.hasDimensionsAlong hII' hFi hM (fun _ => H'.isMorse) hr₀
    (fun _ h => h.elim) hV₁' hV₂ (hd₁ V₁' hV₁'), fun {H J} hH hJc' hJp' I V₁ hV₁ => ?_⟩
  have hJ (x : ℝ × S3) (hx : x ∈ J.core ∨ J.place x ≤ 0) := hK.mem (k, b.succ) x
    (by rwa [← hJc', ← hJp'])
  have hJB (x : ℝ × S3) (hx : x.2 ∈ X.ball k '' closedBall 0 1) := hK.notMem (k, b.succ) x hx
  rw [← hJc', ← hJp'] at hJB
  dsimp only at hJ hJB
  rw [hτ1', hτ2, hP₀] at hJ
  rw [hτ1', hτ2] at hJB
  have hJA (x) (hx : x ∈ J.core ∨ J.place x ≤ 0) : x ∈ A := by
    obtain ⟨h1, h2⟩ := hJ x hx
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, h2⟩
  obtain ⟨J₂, hJ₂c, hJ₂r, hJ₂l, hJ₂m, hJ₂, hJ₂B⟩ := exists_wall hi hiΨ
    image_closedBall_subset_innerPlace (w := J) (by linarith) (by linarith) hJ (hE ▸ hJB) hr₀
  rw [hE'] at hJ₂B
  have hLJ := hLA fun x hx => ⟨by linarith [(hJ₂ x hx).1.1], by linarith [(hJ₂ x hx).1.2]⟩
  obtain ⟨I₂⟩ := q.toWallPart.nonempty_inside (v := J₂) hr₀
    (Sum.rec (fun _ => hLJ.1) fun _ => hLJ.2)
  have hII : I.IsReplica I₂ i ∅ := isReplica_of_liesIn hJ₂r (fun x hx => hAi (hJA x hx))
    (.of_place_nonpos fun _ hx => hx) hJ₂l
  obtain ⟨V₃, hV₃, hV₃c, -⟩ := hII.exists_isCopy_symm hFi hM' (fun _ => H.isMorse) hr₀
    (fun _ h => h.elim) (by norm_num) hV₁
  have hV₃d : V₃.HasDimensionsAlong I₂.ends ⊤ 1 := H₃ ε hε hεε₃ hG hB hBQ (by linarith)
    (by linarith) hC hΨ' hρ' hT'.symm hV' hF' hr₀ hH hJ₂ hJ₂B hV₃
  refine ⟨hV₃c.hasDimensionsAlong hII hFi hM (fun _ => H.isMorse) hr₀ (fun _ h => h.elim) hV₃ hV₁
    hV₃d, fun {v u} hv hu hvu₁ hut K' hK' p e e' => ?_⟩
  obtain ⟨b⟩ := q.toWallPart.nonempty_inner I₂ (by linarith)
    (Sum.rec (fun _ => hLJ.1) fun _ => hLJ.2)
  obtain ⟨b'⟩ := q.toWallPart.nonempty_inner I₁' (by linarith)
    (Sum.rec (fun _ => hLJ'.1) fun _ => hLJ'.2)
  have hJ₂A : J₂.LiesIn (A₁ ∩ {x : ℝ × CircleSphere | x.1 ≤ g x.2 - 1 / 8}) := by
    refine .of_place_nonpos fun x hx => ?_
    obtain ⟨h1, w, hw, h2⟩ := hJ₂ x hx
    have h3 : τ 1 + 10 ≤ g x.2 := h2 ▸ (le_min hlevel.1 (hgr w)).trans (hgΨ w).1
    refine ⟨⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, .inl ?_⟩, ?_⟩
    · rw [abs_sub_comm]
      exact le_abs.2 (.inl (by linarith [h1.2]))
    · show x.1 ≤ g x.2 - 1 / 8
      linarith [h1.2]
  obtain ⟨Q, hQ, hQi⟩ := HX hJ₂A hV₃ hV₃d q b b'
  exact hCS ha hb' hL hLm hLc hL' hLm' hLc' (Fin.ext (hv.trans hv₀.symm))
    (Fin.ext (hu.trans hu₀.symm)) hvu₁ hut hK' (.of_place_nonpos hJA)
    (.of_place_nonpos hJ'A) (hJ₂l.mono (image_mono hJA)) (hJ₁l'.mono (image_mono hJ'A)) hJ₂r hJ₁r'
    hV₁ (hV₂.mono (by norm_num)) hV₃ (hV₁'.mono (by norm_num)) hV₃d (hd₁ V₁' hV₁') hV₃c hV₂c hZ hZ'
    ⟨Q, hQ.mono (by norm_num), hQi⟩ e e'

end FurtherProofs.SkeinTriangle
