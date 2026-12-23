/-
The path of the circles of latitude for three changes of a crossing.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Distortion
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.LatitudePath
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.NearVertexData
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.InvertibleSweeps
import Canon.Lemmas.FurtherProofs.SkeinTriangle.LatitudeStep

/-!
# The path of the circles of latitude for three changes

The metrics for the circles of latitude of the projective plane join a metric near one vertex to a
metric near another one.  Here they are carried to a four-orbifold whose bundle is equivalent to
that of three changes of a crossing.

## Main result

* `FurtherProofs.SkeinTriangle.IsTripleStep.exists_latitudePath`: on this path there is one
  solution of low energy from each flat connection to its image under a permutation.
-/

open scoped Manifold ContDiff Quaternion Topology
open Function Manifold Metric Set
open Kirby (ProjectivePlane)

noncomputable section

namespace FurtherProofs.SkeinTriangle

open SingularCube Orbifold OrbifoldSpace Bordism

variable {h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {κ : Type}
  {U : κ → Set (ℂ × EuclideanSpace ℝ (Fin 3))} {f : κ → ℂ × EuclideanSpace ℝ (Fin 3) → ℂ}
  {Q : SaddleEquations} {B : EuclideanSpace ℝ (Fin 3) → CircleSphere}
  {S : InstantonKnot.MetricFrame (𝓡 3) CircleSphere 3} {τ : Fin 3 → ℝ}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × CircleSphere)}
  {R : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {G : QuaternionBundle R}
  {j : OpenPartialHomeomorph (ℝ × torusSlice.Slice) (ConeManifold D)}

/-- **The path of the circles of latitude** in a bundle which is equivalent to that of the three
changes.  The metrics at its ends have bounded distortion on the compact sets `C 0` and `C 1`, which
avoid the last two changes and the first two.  Data which are near these metrics on these sets have
no solutions of low energy, even if there are long necks inside of `Z 0` and `Z 1`. -/
theorem IsTripleStep.exists_latitudePath (hG : IsTripleStep Q B S τ G j) (hQ : IsAngular h U f Q)
    (hB : IsTorusBall B) (hBQ : ∀ q, IsConformalAt (𝓡 3) (torusEquation ∘ B) (Q.still 2) q)
    (hS : S.IsOriented torusOrientation) (h₁ : τ 2 + 1 < τ 1) (h₀ : τ 1 + 1 < τ 0) :
    ∃ b₀ : ℝ, ∀ {M : Type} [TopologicalSpace M] [T2Space M]
      [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] [MeasurableSpace M] [BorelSpace M]
      {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {F : QuaternionBundle T}
      {e : OpenPartialHomeomorph M (ConeManifold D)} {V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set M},
      F.IsEquivalence G e V K →
      -- the ends
      ∀ {W : F.Ends (slice (fun _ : Unit => torusFloer) fun _ : Unit => torusFloer)
        (endSign Unit Unit)} {N : Perturbation F}, W.IsLateTerm N 1 →
      (∀ A, F.IsConnection A → ∀ x, N.toFun A x = 0) → (∀ x ∈ K, W.time x ≤ 1 / 2) →
      ∀ b, b₀ ≤ b → (∀ t y, t < -1 / 2 → e ((W.endAt (.inl ())).map (t, y)) = (t - b, y)) →
      (∀ t y, 1 / 2 < t → e ((W.endAt (.inr ())).map (t, y)) = (t + b, y)) →
      -- compact sets, and parts of them where negative charge may be
      ∀ {C Z : Fin 2 → Set M}, (∀ i, IsCompact (C i)) → (∀ i, IsCompact (Z i)) →
      (∀ x ∈ C 0, (e x).2 ∈ B '' closedBall 0 1 → (e x).1 ∉ Icc (τ 1) (τ 0 + 1)) →
      (∀ x ∈ C 1, (e x).2 ∈ B '' closedBall 0 1 → (e x).1 ∉ Icc (τ 2) (τ 1 + 1)) →
      (∀ x ∈ Z 0, (e x).2 ∈ B '' closedBall 0 1 → τ 2 + 1 / 2 < (e x).1) →
      (∀ x ∈ Z 1, (e x).2 ∈ B '' closedBall 0 1 → (e x).1 < τ 0 + 1 / 2) →
      ∃ b, ∀ c, ∃ δ > 0, ∃ s P, W.IsLowestPath N P s C Z b c δ (Real.pi ^ 2 / 4) := by
  let _ : MeasurableSpace ProjectivePlane := borel _
  have : BorelSpace ProjectivePlane := ⟨rfl⟩
  obtain ⟨X₀, _, _, _, _, _, _, s₀, m, q, b₀, hs₀, hm⟩ :=
    hG.exists_latitudeSum hQ hB hBQ hS h₁ h₀
  obtain ⟨s₁, m₁, hs₁, -⟩ := exists_isInvolution_torusSlice
  have : ConnectedSpace (Cover (𝓡 3) torusSlice.Slice) :=
    FlatTorus.proj_surjective.connectedSpace FlatTorus.continuous_proj
  refine ⟨max 1 b₀, fun {M} _ _ _ _ _ T F e V K he W N hN hN0 hK b hb hl hr C Z hC hZ hC₀ hC₁
    hZ₀ hZ₁ => ?_⟩
  obtain ⟨P, L, V₂, K₂, hP, hK₂, hPq, hL, hLT, hLl, hLR, hL0, hL1, hd0, hd1⟩ := hm he.symm
  have h := hP.symm
  set i := ((D.part q isOpen_univ).trans e.symm).symm
  have hi (x : M) : q (i x) = e x := q.apply_symm_apply (e x)
  obtain ⟨hb1, hb0⟩ := max_le_iff.1 hb
  -- the ends
  obtain ⟨W', hW', hW₁⟩ := P.exists_isBelow
  have hP0 (t : ℝ) (y : CircleSphere) (ht : t < 0) (ht' : b₀ ≤ |t - 1|) :
      q ((P.ends.endAt (.inl 0)).map (t, y)) = (t - 1, y) := by
    obtain ⟨z, rfl⟩ : ∃ z, torusFold z = y := surjective_torusFold y
    have h1 := hW'.proj_map (.inl 0) (p := (t, z)) (by simpa using ht)
    have h2 : W'.endAt (.inl 0) = P.coverEnds.endAt (.inl 0) :=
      (eq_of_heq (hW₁.endAt_heq (.inl 0))).symm
    have h3 : (W'.endAt (.inl 0)).map (t, z) = P.sum.outer (t - 1, z) :=
      (congrArg (fun a => a.map (t, z)) h2).trans (P.coverEnds_inl (t, z))
    exact (congrArg q (h1.symm.trans (congrArg proj h3))).trans (hPq _ _ ht')
  have hP1 (t : ℝ) (y : CircleSphere) (ht : 0 < t) (ht' : b₀ ≤ |t + 1|) :
      q ((P.ends.endAt (.inr 0)).map (t, y)) = (t + 1, y) := by
    obtain ⟨z, rfl⟩ : ∃ z, torusFold z = y := surjective_torusFold y
    have h1 := hW'.proj_map (.inr 0) (p := (t, z)) (by simpa using ht)
    have h2 : W'.endAt (.inr 0) = P.coverEnds.endAt (.inr 0) :=
      (eq_of_heq (hW₁.endAt_heq (.inr 0))).symm
    have h3 : (W'.endAt (.inr 0)).map (t, z) = P.sum.outer (t + 1, z) :=
      (congrArg (fun a => a.map (t, z)) h2).trans (P.coverEnds_inr (t, z))
    exact (congrArg q (h1.symm.trans (congrArg proj h3))).trans (hPq _ _ ht')
  let u : Unit ⊕ Unit ≃ Fin 1 ⊕ Fin 1 := (Equiv.ofUnique Unit (Fin 1)).sumCongr (.ofUnique _ _)
  obtain ⟨W₂, hW₂⟩ := P.ends.exists_isReindexed
    (N' := slice (fun _ : Unit => torusFloer) fun _ : Unit => torusFloer) (ε' := endSign Unit Unit)
    u (Sum.rec (fun _ => rfl) fun _ => rfl) (Sum.rec (fun _ => rfl) fun _ => rfl)
  have hiW (k : Unit ⊕ Unit) (t : ℝ) (y) (ht : 1 / 2 < endSign Unit Unit k * t) :
      i ((W.endAt k).map (t, y)) = (W₂.endAt k).map (t + endSign Unit Unit k * (b - 1), y) := by
    refine q.injective ((hi _).trans ?_)
    rcases k with k | k
    · have h2 : t < -1 / 2 := by
        have h2 : 1 / 2 < -1 * t := ht
        linarith
      have h3 : (W₂.endAt (.inl k)).map (t + -1 * (b - 1), y) =
          (P.ends.endAt (.inl 0)).map (t + -1 * (b - 1), y) :=
        congrArg (fun a => a.map (t + -1 * (b - 1), y)) (eq_of_heq (hW₂.endAt_heq (.inl k)))
      refine (hl t y h2).trans (.symm ((congrArg q h3).trans ((hP0 _ y (by linarith) ?_).trans ?_)))
      · rw [abs_of_neg (by linarith)]
        linarith
      · exact congrArg (·, y) (by ring)
    · have h2 : 1 / 2 < t := by
        have h2 : 1 / 2 < 1 * t := ht
        linarith
      have h3 : (W₂.endAt (.inr k)).map (t + 1 * (b - 1), y) =
          (P.ends.endAt (.inr 0)).map (t + 1 * (b - 1), y) :=
        congrArg (fun a => a.map (t + 1 * (b - 1), y)) (eq_of_heq (hW₂.endAt_heq (.inr k)))
      refine (hr t y h2).trans (.symm ((congrArg q h3).trans ((hP1 _ y (by linarith) ?_).trans ?_)))
      · rw [abs_of_pos (by linarith)]
        linarith
      · exact congrArg (·, y) (by ring)
  -- the lines and discs
  have hline (k : Fin 2) : Disjoint (proj ⁻¹' (i '' C k)) (L.line k.castSucc) := by
    refine disjoint_left.2 ?_
    rintro y ⟨x, hx, hxy⟩ hy
    have h1 : q (proj y) = e x := hxy ▸ hi x
    fin_cases k
    · have h2 := hL0 y hy
      rw [h1] at h2
      exact hC₀ x hx h2.2 h2.1
    · have h2 := hL1 y hy
      rw [h1] at h2
      exact hC₁ x hx h2.2 h2.1
  have hdisc (k : Fin 2) : L.HasDiscsOff (L.line k.castSucc ∪ proj ⁻¹' (i '' Z k)) := by
    have h1 := ((hZ k).image h.continuous).isClosed
    fin_cases k
    · refine hd0 _ h1 ?_
      rintro _ ⟨x, hx, rfl⟩ h2
      rw [hi] at h2 ⊢
      exact hZ₀ x hx h2
    · refine hd1 _ h1 ?_
      rintro _ ⟨x, hx, rfl⟩ h2
      rw [hi] at h2 ⊢
      exact hZ₁ x hx h2
  have hk (k : Fin 2) : k.castSucc ≠ 2 := k.castSucc_lt_last.ne
  have hE : Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) = 4 := by simp
  choose a ha using fun k : Fin 2 =>
    h.exists_distortion_comap_le hs₀ L (hk k) (hC k) (hline k)
  refine ⟨max (a 0) (a 1), fun c => ?_⟩
  choose δ hδ hδ' using fun k : Fin 2 => h.exists_eventually_nearData_subset (V := W) hW₂
    (sub_nonneg.2 hb1) hiW hW' hW₁ hs₀ L hE rfl isRegular_onCover_torusSlice
    (fun U hU hne => P.exists_time_pos hs₀ hU hne) hLT (hk k) (hC k) (hline k) (hdisc k) c
  -- where the frames of the bundles are turned
  have hiK {x : M} (hx : x ∈ ((D.part q isOpen_univ).trans e.symm) '' K₂) : i x ∈ K₂ := by
    obtain ⟨y, hy, rfl⟩ := hx
    exact (hP.symm_apply_apply y).symm ▸ hy
  have hK' (x : M) (hx : x ∈ ((D.part q isOpen_univ).trans e.symm) '' K₂) : W.time x ≤ 1 / 2 := by
    rcases hK₂ _ (hiK hx) with h1 | h1
    · by_contra! h2
      obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (half_pos one_pos |>.trans h2)
      replace h2 := h2.trans_eq (W.time_map k (((W.endAt k).mem_source_map p).1 hp))
      rw [hi] at h1
      change |(e ((W.endAt k).map p)).1| ≤ b₀ at h1
      rcases k with k | k
      · have h2 : 1 / 2 < -1 * p.1 := h2
        rw [show e ((W.endAt (.inl k)).map p) = (p.1 - b, p.2) from hl p.1 p.2 (by linarith),
          abs_of_neg (by linarith)] at h1
        linarith
      · have h2 : 1 / 2 < 1 * p.1 := h2
        rw [show e ((W.endAt (.inr k)).map p) = (p.1 + b, p.2) from hr p.1 p.2 (by linarith),
          abs_of_pos (by linarith)] at h1
        linarith
    · obtain ⟨y, hy, h2⟩ := h1
      rw [hi] at h2
      exact he.homeomorph.injective h2 ▸ hK y hy
  have hLd (k : Fin 2) : L.HasDiscs k.castSucc := by
    have h1 : L.HasDiscsOff (L.line k.castSucc ∪ proj ⁻¹' ∅) := by
      fin_cases k
      exacts [hd0 ∅ isClosed_empty fun _ h => h.elim, hd1 ∅ isClosed_empty fun _ h => h.elim]
    rwa [preimage_empty, union_empty] at h1
  obtain ⟨σ, P₁, t, G₀, h1, h2, h3, h4, h5, h6, h7⟩ := ConjugateStep.exists_latitudePath hs₀ hs₁ hL
    hE rfl isRegular_onCover_torusSlice hLT hLd hLl h (fun r hr => by
      obtain ⟨R', Y, hY, hKY, h1⟩ := hLR r hr
      exact ⟨R', Y, hY, fun x hx => disjoint_left.1 hKY (hiK hx), h1⟩) hW₂ (sub_nonneg.2 hb1)
    (q := 1 / 2) (by norm_num) (by norm_num) hiW hK' hN hN0 fun k => (ha k).and (hδ' k)
  have h8 (k : Fin 2) : P₁.metric (2 * (k : ℕ) - 1) = h.comap (G₀ k) ∧
      P₁.term (2 * (k : ℕ) - 1) = N.toFun := by
    fin_cases k
    exacts [h6 _ (by norm_num), h7 _ (by norm_num)]
  refine ⟨min (δ 0) (δ 1), lt_min (hδ 0) (hδ 1), σ, P₁, h2, ?_, fun {t} ht => ?_, fun {t} ht => ?_,
    fun k => (h8 k).2, fun {k x} hx a ha G' hG' => ?_, fun k => ?_⟩
  · convert h3 using 1
    ext x
    refine exists_congr fun t => ⟨fun h9 => ?_, fun h9 => ?_⟩
    · subst h9
      exact hW₂.limits_eq (Sum.rec (fun _ => .rfl) fun _ => .rfl)
    · funext k
      have h10 := hW₂.heq_limits x k
      rw [h9] at h10
      rcases k with k | k
      exacts [eq_of_heq h10, eq_of_heq h10]
  · have h9 := h6 (-1) (by norm_num)
    exact ⟨(h6 t ht).1.trans h9.1.symm, (h6 t ht).2.trans h9.2.symm⟩
  · have h9 := h7 1 (by norm_num)
    exact ⟨(h7 t ht).1.trans h9.1.symm, (h7 t ht).2.trans h9.2.symm⟩
  · rw [(h8 k).1] at hG'
    refine ((h1 k).1 (G₀ k) (h4 k) (h5 k) x hx a ha G' hG').trans ?_
    fin_cases k
    exacts [le_max_left _ _, le_max_right _ _]
  · rw [(h8 k).1]
    refine (QuaternionBundle.nearData_mono subset_rfl ?_).trans ((h1 k).2 (G₀ k) (h4 k) (h5 k))
    fin_cases k
    exacts [min_le_left _ _, min_le_right _ _]

end FurtherProofs.SkeinTriangle
