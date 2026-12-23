/-
Three changes of a cube and the example.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.RemodelledMaps
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.CubeHost
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.TripleWall
import Canon.Lemmas.FurtherProofs.SkeinTriangle.CarriedSweeps
import Canon.Lemmas.FurtherProofs.SkeinTriangle.NeckExample
import Canon.Lemmas.FurtherProofs.SkeinTriangle.Proofs.StillNeck

/-!
# Three changes of a cube and the example

The place of three successive changes in one ball of a cube is also a part of the example.  If a
sweep in this part is an isomorphism in the example, then it is one for the links of the cube before
and after the three changes.

## Main result

* `FurtherProofs.SkeinTriangle.exists_example`
-/

open Function Manifold Metric Set
open scoped ContDiff Manifold Quaternion Topology
open FurtherProofs.InstantonKnot (Slab)

noncomputable section

namespace FurtherProofs.SkeinTriangle

open SingularCube Orbifold OrbifoldSpace Bordism

/-- The unit sphere of 4-space. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {N : ℕ} {X : SaddleCube N} {R : X.Realization 5}
  {h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {ι : Type}
  {U : ι → Set (ℂ × EuclideanSpace ℝ (Fin 3))} {f : ι → ℂ × EuclideanSpace ℝ (Fin 3) → ℂ}
  {c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))}
  [MeasurableSpace (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5)))]
  [BorelSpace (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5)))]

set_option maxHeartbeats 700000 in -- the statement is long
/-- **The example round three changes** of a cube.  The bundle `F` with the walls `K v` along the
links is isomorphic to that of the cube.  Near the place of the changes it is also found in the
example.  Sweeps there are isomorphisms for the links of the cube if they are isomorphisms in the
example. -/
theorem exists_example (hR : IsAngular h U f R.saddles) {v₀ u₀ : Fin N → Fin 6} {k : Fin N}
    (hvu : (v₀ k : ℕ) = u₀ k + 3) (hvu' : ∀ i ≠ k, v₀ i = u₀ i) {p₀ : Fin N → ZMod 3}
    (hp₀ : pictures v₀ = p₀) {τ : Fin 3 → ℝ}
    (hτ : ∀ i, τ i = eventTime k (⟨u₀ k + i, by have := (v₀ k).isLt; omega⟩ : Fin 5)) :
    ∃ m₀ ≥ 5, ∀ m ≥ m₀, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ {Ψ : Circle × ℂ → S3}
      {ρ : EuclideanSpace ℝ (Fin 3) → ℝ}, IsHost (R.slice p₀).bundle sphereFrame
        (R.equations.cone p₀) (R.homeo p₀) ε m Ψ →
      IsTongueEnd (X.ball k ∘ Knot.saddleTurn 0) ε m Ψ ρ →
      (∀ l ≠ k, Disjoint (range Ψ) (X.ball l '' closedBall 0 (3 / 2))) →
      -- the bundle with the walls
      ∀ {s : Fin N → C^∞⟮𝓡 3, S3; 𝓘(ℝ), ℝ⟯} {hs : X.AreSteps s}
        {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3))
          (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5))) 4}
        {F : QuaternionBundle T}
        {V : Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5)) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
        {r : ℝ} {K : ∀ v : Fin N → Fin 6, Wall F (R.slice (pictures v)).datum r}
        {P : Fin N → Set S3} {Q : Fin N × Fin 4 → T.Stretch} {E : Fin N × Fin 4 → Set (ℝ × S3)}
        {l : Fin N × Fin 4 → ℝ × S3 → ℝ}, R.AreWalls hs P V K Q E l → 23 ≤ r →
      -- the example
      ∃ (B : EuclideanSpace ℝ (Fin 3) → CircleSphere)
        (S : InstantonKnot.MetricFrame (𝓡 3) CircleSphere 3)
        (D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × CircleSphere))
        (R' : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4)
        (G : QuaternionBundle R')
        (j : OpenPartialHomeomorph (ℝ × torusSlice.Slice) (ConeManifold D))
        (C : ConeStructure (𝓡 3) CircleSphere) (Ψ' : Circle × ℂ → CircleSphere)
        (ρ' : EuclideanSpace ℝ (Fin 3) → ℝ),
        IsTorusBall B ∧ (∀ q, IsConformalAt (𝓡 3) (torusEquation ∘ B) (R.saddles.still 2) q) ∧
        S.IsOriented torusOrientation ∧ IsTripleStep R.saddles B S τ G j ∧
        (∀ k, ∀ y ∈ C.source k, IsConformalAt (𝓡 3) (C.equation k) torusEquation y) ∧
        IsHost (X := torusSlice.Slice) torusSlice.bundle S C (.refl CircleSphere) ε m Ψ' ∧
        IsTongueEnd (B ∘ Knot.saddleTurn (-(u₀ k : ℕ) - 1)) ε m Ψ' ρ' ∧
        ∀ [MeasurableSpace (Remodel c₀ (ConeManifold D))]
          [BorelSpace (Remodel c₀ (ConeManifold D))],
        ∃ (T' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (Remodel c₀ (ConeManifold D)) 4)
          (F' : QuaternionBundle T') (V' : Remodel c₀ (ConeManifold D) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
          (O : Set (Remodel c₀ (ConeManifold D))) (hO : IsOpen O) (i : OpenPartialHomeomorph
            (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5)))
            (Remodel c₀ (ConeManifold D))),
          T'.IsPositive (R'.remodel c₀) (.refl _) ∧ (∀ x p q, V' x (p * q) = V' x p * V' x q) ∧
          (G.remodel c₀).IsCovered F'.toMetricBundle (.refl _) V' ∧ (∀ x ∈ O, V' x = .refl ℝ ℍ[ℝ]) ∧
          (G.remodel c₀).toMetricBundle.IsIdentification F'.toMetricBundle (.ofSet O hO) ∧
          (∀ x : ℝ × CircleSphere, x.1 ∉ Ioo (τ 2 - 6) (τ 0 + 7) → x ∈ O) ∧
          F.toMetricBundle.IsIdentification F'.toMetricBundle i ∧
          (∀ t ∈ Icc (τ 2 - 5) (τ 0 + 6), ∀ x ∈ innerPlace ε,
            (t, Ψ x) ∈ i.source ∧ i (t, Ψ x) = (t, Ψ' x)) ∧
          -- sweeps between two slices of the example and between two links of the cube
          ∀ {a b : ℝ} {L L' : Wall F' torusFloer.datum r}, a + 1 ≤ τ 2 - 6 → τ 0 + 7 + 1 ≤ b →
            (∀ x : ℝ × CircleSphere, L.place x = 4 * (r + 4) * (x.1 - a)) →
            (∀ x : ℝ × CircleSphere, L.map x = (a + 1 / (4 * (r + 4)) * x.1, x.2)) →
            (∀ x : ℝ × CircleSphere, x ∈ L.core → x.1 < τ 2 - 6) →
            (∀ x : ℝ × CircleSphere, L'.place x = 4 * (r + 4) * (x.1 - b)) →
            (∀ x : ℝ × CircleSphere, L'.map x = (b + 1 / (4 * (r + 4)) * x.1, x.2)) →
            (∀ x : ℝ × CircleSphere, x ∈ L'.core → τ 0 + 7 < x.1) →
            ∀ {v u : Fin N → Fin 6}, v k = v₀ k → u k = u₀ k → (∀ l ≠ k, v l = u l) →
              u ∈ tower 5 k → ∀ {K' : Wall F (R.slice (pictures v)).datum r}, HEq K' (K u) →
                CarriesSweeps i (Icc (τ 2 - 5) (τ 0 + 6) ×ˢ (Ψ '' innerPlace ε)) (K v) K' L L' := by
  have hb : (u₀ k : ℕ) + 2 < 5 := by have := (v₀ k).isLt; omega
  have h12 {a l : Fin 3} (hal : a < l) : τ l + 20 ≤ τ a := by
    rw [hτ, hτ]
    linarith [twenty_le_period 5 k, eventTime_add_period_le (i := k)
      (j := (⟨u₀ k + a, by omega⟩ : Fin 5)) (k := (⟨u₀ k + l, by omega⟩ : Fin 5))
      (Fin.lt_def.2 (Nat.add_lt_add_left hal _))]
  have h₁ : τ 2 + 20 ≤ τ 1 := h12 (by decide)
  have h₀ : τ 1 + 20 ≤ τ 0 := h12 (by decide)
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, t₀ = (τ 2 + τ 0 + 1) / 2 := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (τ 0 + 1 - τ 2) / 2 + 5 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = σ + 1 / 2 := ⟨_, rfl⟩
  obtain ⟨m₀, hm₀, H⟩ := exists_stillNeck hR hvu hvu' hτ hp₀ (t₀ := t₀) (s := σ) (β := β)
    (by linarith) (by linarith) hβ
  refine ⟨m₀, hm₀, fun m hm => ?_⟩
  obtain ⟨ε₀, hε₀, H⟩ := H m hm
  refine ⟨ε₀, hε₀, fun ε hε hεε Ψ ρ hΨ hρ hd s hs T F V r K P₀ Q₀ E₀ l₀ hK hr => ?_⟩
  obtain ⟨B, S, D, R', G, j, C, Ψ', ρ', J, c, n, g, δ, C₀, a, q, e, W, i, V', hB, hBQ, hS, hG, hCt,
    hΨ', hρ', hn, hJ, hC₀, hgC, hCΨ, hgi, hup, htr, he, heΨ, hi, hV', hiV', hi', hiC⟩ :=
    H ε hε hεε hΨ hρ hd
  have hgB (t) (y) (hy : y ∈ X.ball k '' closedBall 0 1) (ht : t + t₀ ∈ Icc (τ 2) (τ 0 + 1)) :
      g (t, (R.homeo p₀).symm y) ≤ -1 := by
    obtain ⟨x, hx, rfl⟩ := (image_tonguePoint_of_isTongueEnd (by linarith) hρ).ge hy
    exact hgi _ (image_closedBall_subset_innerPlace hx) t (abs_le.2
      ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hτ2 : τ 2 = eventTime k (⟨u₀ k + 2, hb⟩ : Fin 5) := hτ 2
  have hτ0 : τ 0 = eventTime k (⟨u₀ k, by omega⟩ : Fin 5) := hτ 0
  have hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3))
      (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5))) :=
    ConeManifold.isLocallyDouble (D := R.equations.surface X.isSaddleCube 5)
  -- the neck in the cube
  obtain ⟨T₁, F₁, V₁, D₁, hD₁, w, G₁, hT₁, hV₁, hF₁, hVc, hgD, hFD, hw, hwc, hwm, hact₁⟩ :=
    hK.exists_neckWall (b := u₀ k) (i := ⟨u₀ k, by omega⟩) (i' := ⟨u₀ k + 2, hb⟩) (t₀ := t₀)
      (by linarith) hvu rfl hvu' hp₀ hn hC₀ hgC hΨ.isLocalDiffeomorph.isOpenMap.isOpen_range hCΨ hd
      hup rfl rfl (by rw [← hτ2]; linarith) (by rw [← hτ0]; linarith)
      (fun t y hy ht => hgB t y hy (hτ2.symm ▸ hτ0.symm ▸ ht)) hM
  obtain ⟨hT, hV, hF, -⟩ := hK
  refine ⟨B, S, D, R', G, j, C, Ψ', ρ', hB, hBQ, hS, hG, hCt, hΨ', hρ', ?_⟩
  intro _ _
  have hM' : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) (Remodel c₀ (ConeManifold D)) :=
    ConeManifold.isLocallyDouble (D := D)
  -- the neck in the example
  have hiR := isPositive_isCovered_remodel c₀ hi hiV'
  have hi₀ : T₁.IsPositive (R'.remodel c₀) i := by
    refine .of_forall fun x hx => ⟨_, ?_, ?_, (hT₁.trans hT.symm).trans hiR.1⟩
    exacts [⟨⟨trivial, trivial⟩, hx⟩, .rfl]
  have hU₀ : F₁.IsCovered (G.remodel c₀).toMetricBundle i
      fun x => ((V₁ x).symm.trans (V x).symm).trans (V' x) := by
    refine .of_forall fun x hx =>
      ⟨_, .rfl, _, ?_, ?_, (hF₁.isCovered.symm.trans hF.symm).trans hiR.2⟩
    exacts [⟨⟨trivial, trivial⟩, hx⟩, .rfl]
  let Φ : ℝ × (R.slice p₀).Space ≃ₜ
      Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5)) :=
    (Homeomorph.addRight t₀).prodCongr (R.homeo p₀)
  have hct {p : ℝ × J.Space} (hp : |p.1| < 1 / 8) :
      (c p).1 ∈ Icc (-β) β ∧ (c p).2 ∈ C₀ ∧ -1 < g (c p) := by
    obtain ⟨h1, h2⟩ := abs_lt.1 hp
    have h3 : p.1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have h4 : g (c p) = p.1 := hn.apply_neck p.1 p.2 h3
    exact ⟨abs_le.1 (hn.abs_fst_neck h3 p.2).le, by_contra fun h5 => (h4.trans_lt h3.2).not_ge
      (hgC _ _ h5), h3.1.trans_eq h4.symm⟩
  have hUc : EqOnRegular (𝓘(ℝ, ℝ).prod (𝓡 3))
      (fun p => ((V₁ (Φ (c p))).symm.trans (V (Φ (c p))).symm).trans (V' (Φ (c p))))
      (fun p => (n p).trans (W (c p).2)) {p | |p.1| < 1 / 8} := fun z hz hp => by
    obtain ⟨h1, h2, h3⟩ := hct hp
    exact congrArg₂ LinearIsometryEquiv.trans (congrArg LinearIsometryEquiv.symm (hVc z hz hp))
      ((hiC _ h1 _ h2).2.2 h3)
  have hin {t} (ht : t ∈ Icc (τ 2 - 5) (τ 0 + 6)) {x} (hx : x ∈ innerPlace ε) :
      t - t₀ ∈ Icc (-β) β ∧ (R.homeo p₀).symm (Ψ x) ∈ C₀ ∧
        g (t - t₀, (R.homeo p₀).symm (Ψ x)) ≤ -1 := by
    have h1 := hgi x hx (t - t₀) (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
      by_contra fun h2 => by linarith [hgC (t - t₀) _ h2], h1⟩
  have hΦ (t x) : Φ (t - t₀, (R.homeo p₀).symm (Ψ x)) = (t, Ψ x) :=
    Prod.ext (sub_add_cancel t t₀) ((R.homeo p₀).apply_symm_apply _)
  have hmul {u : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hu : ∀ p q, u (p * q) = u p * u q) (p q) :
      u.symm (p * q) = u.symm p * u.symm q := u.injective (by simp [hu])
  obtain ⟨T', F', V₂, O, hO, i', w', hT', hV₂, hF', hVO, hFO, hO', hi'F, hi'i, hi's, hww, hw',
    hact⟩ := hG.exists_neckBundle (c₀ := c₀) hn hC₀ hgC he (fun h => hup he h)
      (Φ := Φ) (by linarith : 0 ≤ r) hw hwc hwm hi₀
      (fun x p q => (congrArg (V' x) ((congrArg (V x).symm (hmul (hV₁ x) p q)).trans
        (hmul (hV x) _ _))).trans (hV' x _ _))
      hU₀ (t₀ := t₀) (a := τ 2 - 6) (b := τ 0 + 7)
      (fun t ht z hz => ⟨(hiC t ht z hz).1, (hiC t ht z hz).2.1⟩) hUc (fun t ht y hy => by
        obtain ⟨x, hx, rfl⟩ := (image_tonguePoint_of_isTongueEnd (by linarith) hρ').ge hy
        obtain ⟨-, h1, h2⟩ := hin (t := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
          (image_closedBall_subset_innerPlace hx)
        exact ⟨_, h1, heΨ x h1, h2⟩) hi'
      (by linarith) (by linarith) hM'
  have hinD {t} (ht : t ∈ Icc (τ 2 - 5) (τ 0 + 6)) {x} (hx : x ∈ innerPlace ε) :
      (t, Ψ x) ∈ D₁ ∧ (t, Ψ x) ∈ i'.source := by
    obtain ⟨h1, h2, h3⟩ := hin ht hx
    rw [← hΦ]
    exact ⟨hgD (t - t₀, _) (by rw [abs_of_neg (by linarith)]; linarith), hi's _ h1 _ h2⟩
  refine ⟨T', F', V₂, O, hO, (OpenPartialHomeomorph.ofSet D₁ hD₁).trans i', hT', hV₂, hF', hVO, hFO,
    hO', hFD.trans hi'F, fun t ht x hx => ⟨hinD ht hx, ?_⟩, ?_⟩
  · obtain ⟨h1, h2, -⟩ := hin ht hx
    refine ((hi'i _ (hinD ht hx).2).2).trans ?_
    rw [← hΦ]
    refine ((hiC _ h1 _ h2).2.1).trans (Prod.ext (sub_add_cancel t t₀) (heΨ x h2))
  intro a' b' L L' ha hb' hL hLm hLc hL' hLm' hLc' v u hv hu hvu₁ hut K' hK'
  obtain ⟨K₁, K₁', hK₁, hK₁', hwK, hwK', hact₁⟩ :=
    hact₁ ((congrArg Fin.val hv).trans hvu) (congrArg Fin.val hu) hvu₁ hut hK'
  have hgl {x} (hx : g x < 1) : x.1 ∈ Icc (-β) β ∧ x.2 ∈ C₀ :=
    ⟨abs_le.1 (hn.abs_fst_lt x hx).le, by_contra fun h => hx.not_ge (hgC _ _ h)⟩
  have hwg (p : ℝ × (R.slice p₀).Space) : w.place (Φ p) = 16 * (r + 4) * min (g p) 1 := hw p
  have hwA : w.LiesIn (Φ '' (Icc (-β) β ×ˢ C₀)) := by
    refine .of_place_nonpos fun x hx => ?_
    obtain ⟨p, rfl⟩ := Φ.surjective x
    refine mem_image_of_mem _ (hgl ?_)
    rcases hx with hx | hx
    · linarith [(abs_lt.1 (hwc p hx)).2]
    · by_contra! h1
      rw [hwg, min_eq_right h1] at hx
      linarith
  have hΦA {x : ℝ × CircleSphere} (hx : x ∈ i' '' (Φ '' (Icc (-β) β ×ˢ C₀))) :
      x.1 ∈ Icc (t₀ - β) (t₀ + β) := by
    obtain ⟨_, ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩, rfl⟩ := hx
    have h1 : i' (Φ (t, z)) = (t + t₀, e z) :=
      ((hi'i _ (hi's t ht z hz)).2).trans (hiC t ht z hz).2.1
    rw [h1]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine HasNeckAction.carriesSweeps (hM := hM) (hM' := hM') hF₁ hFD hi'F hJ hww (fun x hx => ?_)
    (fun x hx => ?_) ?_ ?_ hK₁ hK₁' hwK hwK' (hw'.areApart ?_) (hw'.areApart ?_) hact₁
    (hact ha hb' hL hLm hL' hLm') (fun h h' h'' => htr h h' h'') hr
  · obtain ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩ := hwA.mem hx
    exact hi's t ht z hz
  · obtain ⟨_, ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩, rfl⟩ := hw'.mem hx
    exact i'.map_source (hi's t ht z hz)
  · rintro ⟨t, _⟩ ⟨ht, x, hx, rfl⟩
    exact (hinD ht hx).1
  · rintro ⟨t, _⟩ ⟨ht, x, hx, rfl⟩
    have h1 := (hin ht hx).2.2
    rw [← hΦ]
    refine ⟨fun h2 => ?_, ?_⟩
    · linarith [(abs_lt.1 (hwc (t - t₀, (R.homeo p₀).symm (Ψ x)) h2)).1]
    · rw [hwg, min_eq_left (h1.trans (by norm_num))]
      nlinarith
  · intro x hx
    have h1 := hΦA hx
    refine ⟨fun h2 => ?_, ?_⟩
    · linarith [hLc x h2, h1.1]
    · have h3 := hL x
      rw [h3]
      nlinarith [h1.1]
  · intro x hx
    have h1 := hΦA hx
    refine ⟨fun h2 => ?_, ?_⟩
    · linarith [hLc' x h2, h1.2]
    · have h3 := hL' x
      rw [h3]
      nlinarith [h1.2]

end FurtherProofs.SkeinTriangle
