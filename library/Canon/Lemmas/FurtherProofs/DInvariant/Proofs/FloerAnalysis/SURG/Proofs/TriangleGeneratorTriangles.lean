import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleBandRegions
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleEscape
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleTorusRegions
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Proofs.TriangleSmallRegions

/-!
# The small triangle of a generator

For small `ε` the crossings of the lower circles with the thin families in a window lie next to
the crossing of the window and on the circles with its index.  So the points of a generator and of
its copy in the same windows are joined, index by index, through the points of the top by local
triangles, and these make one small triangle.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.TriangleFrame.exists_window_mem_nhds`: windows
  shrink to their crossings.
* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.TriangleFrame.exists_smallTriangles`: the small
  triangles of both maps. -/

open Set Filter Topology Function Complex HeegaardFloer HeegaardFloer.CurveFamily Manifold

open Manifold3 FloerAnalysis.Isotopy

open scoped Manifold Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.Surgery.TriangleFrame

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery _root_.FloerAnalysis.Surgery.TriangleFrame

open FurtherProofs.DInvariant

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {t : ℕ} {F : TriangleFrame S t} {Q K : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}

omit [CompactSpace S] in
/-- The crossings of the coarse picture are finite in number. -/
theorem finite_lower_coarse (F : TriangleFrame S t) :
    (circleSet F.lower ∩ circleSet F.coarseSystem).Finite := by
  have ha := Diag.isCurveFamily_of_isSmoothEmbedding F.lower_isSmoothEmbedding F.lower_disjoint
  rw [circleSet_coarseSystem, inter_union_distrib_left]
  exact (finite_curves_inter ha F.isCurveFamily_meridianSystem F.crosses_lower_axes.1).union
    (finite_curves_inter ha F.isCurveFamily_coreLongitude F.crosses_lower_axes.2)

omit [CompactSpace S] in
/-- **Windows shrink to their crossings.**  For small `ε` a lower circle meets the thin families
in a window only in a given neighbourhood of its crossing. -/
theorem exists_window_mem_nhds (hfar : HS.IsFarData F.lower F.coarseSystem Q K circ lo hi ch q)
    {N : S → Set S} (hN : ∀ p ∈ circleSet F.lower ∩ circleSet F.coarseSystem, N p ∈ 𝓝 p) :
    ∃ ε₀ > 0, ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ →
      ∀ p ∈ circleSet F.lower ∩ circleSet F.coarseSystem, ∀ θ ∈ Icc (lo p) (hi p),
        F.lower (circ p) (Circle.exp θ) ∈
            circleSet (F.middleSystem hε hε') ∪ circleSet (F.longitudeSystem ε) →
          F.lower (circ p) (Circle.exp θ) ∈ N p := by
  have ha := Diag.isCurveFamily_of_isSmoothEmbedding F.lower_isSmoothEmbedding F.lower_disjoint
  set C : Set S := ⋃ p ∈ circleSet F.lower ∩ circleSet F.coarseSystem,
    (fun θ => F.lower (circ p) (Circle.exp θ)) '' Icc (lo p) (hi p) \ interior (N p) with hCdef
  have hC : IsCompact C := F.finite_lower_coarse.isCompact_biUnion fun p _ =>
    (isCompact_Icc.image (ha.contMDiff _).continuous).diff isOpen_interior
  have hCA : Disjoint C (circleSet F.coarseSystem) := by
    refine disjoint_left.2 fun x hx hA => ?_
    obtain ⟨p, hp, ⟨θ, hθ, rfl⟩, hxN⟩ := mem_iUnion₂.1 hx
    obtain ⟨-, θ₀, hθ₀, h₀⟩ := hfar.window p hp
    obtain rfl := window_only hfar hp (Ioo_subset_Icc_self hθ₀) h₀ hθ hA
    exact hxN (show F.lower (circ p) (Circle.exp θ) ∈ interior (N p) from
      h₀.symm ▸ mem_interior_iff_mem_nhds.2 (hN p hp))
  obtain ⟨δ, hδ, -, -, hdisj⟩ := F.exists_disjoint_thin hC hCA
  refine ⟨δ / 2, half_pos hδ, fun ε hε hε' hlt p hp θ hθ hmem => ?_⟩
  by_contra hn
  refine disjoint_left.1 hdisj
    (mem_iUnion₂.2 ⟨p, hp, ⟨θ, hθ, rfl⟩, fun h => hn (interior_subset h)⟩) ?_
  exact F.thinSet_mono (a := 2 * ε) (b := 2 * ε) (by linarith) (by linarith) (hmem.elim
    (fun h => F.middleSystem_subset hε hε' h) fun h => F.longitudeSystem_subset hε h)

variable [Nonempty S] (F) (hS : _root_.Surface.IsOfType S (t + 1) 0 0)

/-- **The small triangles of both maps.**  For small `ε`, in the quadruple of a small width every
generator of the first and of the last pair is joined with the middle generator of the same
windows and the top by one small triangle. -/
theorem exists_smallTriangles
    (hfar : HS.IsFarData F.lower F.coarseSystem Q K circ lo hi ch q)
    (hcoarse : ∀ φ, IsPeriodicDomain univ (circleSet F.lower) (circleSet F.coarseSystem) {F.base}
      φ → (∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), 0 ≤ φ v) →
      ∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), φ v = 0) :
    ∃ ε₀ > 0, ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ →
      ∀ (h : F.IsSmall Q K circ lo hi ch q hε hε')
        (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)
        (Δ : MultiAnalyticData (F.quadruple h hS hc)),
      HasTranslateCounts (F.quadruple h hS hc) Δ 0 1 2 →
      HasTranslateCounts (F.quadruple h hS hc) Δ 0 2 3 → ∀ z : Finset S, ↑z ⊆ Q →
        (∀ (x : (F.quadruple h hS hc).Generator 0 1) (v : (F.quadruple h hS hc).Generator 0 2)
            (s u : Fin (t + 1) → ℝ),
          SymmetricProductSpace.mk (fun k => F.lower k (Circle.exp (s k))) = x.1 →
          SymmetricProductSpace.mk (fun k => F.lower k (Circle.exp (u k))) = v.1 →
          SameWindows (circleSet F.lower ∩ circleSet F.coarseSystem) circ lo hi s u →
            IsSmallTriangle Δ 0 1 2 x.1 (h.topFirst hS hc).1 v.1 z) ∧
        ∀ (y : (F.quadruple h hS hc).Generator 0 3) (v : (F.quadruple h hS hc).Generator 0 2)
            (s u : Fin (t + 1) → ℝ),
          SymmetricProductSpace.mk (fun k => F.lower k (Circle.exp (s k))) = y.1 →
          SymmetricProductSpace.mk (fun k => F.lower k (Circle.exp (u k))) = v.1 →
          SameWindows (circleSet F.lower ∩ circleSet F.coarseSystem) circ lo hi s u →
            IsSmallTriangle Δ 0 2 3 v.1 (h.topSecond hS hc).1 y.1 z := by
  classical
  have : ConnectedSpace S := hS.connectedSpace
  set Z := circleSet F.lower ∩ circleSet F.coarseSystem with hZ
  set T₁ : ℝ → Fin (t + 1) → S := fun ε => Fin.snoc (α := fun _ => S) (fun i => F.band i (0, 0))
    (F.torus (0, 3 / 10 * ε)) with hT₁
  set T₂ : ℝ → Fin (t + 1) → S := fun ε => Fin.snoc (α := fun _ => S)
    (fun i => F.band i (Real.pi / 2, ε)) (F.torus (3 / 10 * ε, 0)) with hT₂
  -- next to each crossing
  have hlocal : ∀ w : S × Fin (t + 1) × Fin (t + 1), ∃ N ∈ 𝓝 w.1, ∃ ε₀ > 0,
      ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ →
        (w.1 ∈ range (F.lower w.2.1) → w.1 ∈ range (F.meridianSystem w.2.2) →
          ∀ v ∈ N, v ∈ range (F.lower w.2.1) → v ∈ range (F.middleSystem hε hε' w.2.2) →
            F.HasLocalTriangle F.meridianSystem (F.middleSystem hε hε') ε w.2.1 w.2.2 w.1
              (T₁ ε w.2.2) v) ∧
        (w.1 ∈ range (F.lower w.2.1) → w.1 ∈ range (F.coreLongitude w.2.2) →
          ∀ u ∈ N, ∀ v ∈ N, u ∈ range (F.lower w.2.1) →
            u ∈ range (F.middleSystem hε hε' w.2.2) → v ∈ range (F.lower w.2.1) →
            v ∈ range (F.longitudeSystem ε w.2.2) →
            F.HasLocalTriangle (F.middleSystem hε hε') (F.longitudeSystem ε) ε w.2.1 w.2.2 u
              (T₂ ε w.2.2) v) := by
    rintro ⟨p, k, j⟩
    dsimp only
    by_cases hpk : p ∈ range (F.lower k)
    swap
    · exact ⟨univ, univ_mem, 1, one_pos,
        fun ε hε hε' _ => ⟨fun h => absurd h hpk, fun h => absurd h hpk⟩⟩
    induction j using Fin.lastCases with
    | cast i =>
      have hcore : F.coreLongitude i.castSucc = F.meridianSystem i.castSucc := by
        simp [coreLongitude, meridianSystem]
      by_cases hpi : p ∈ range (F.meridianSystem i.castSucc)
      · obtain ⟨N, hN, ε₀, hε₀, hT⟩ := F.exists_bandTriangles i hpk hpi
        exact ⟨N, hN, ε₀, hε₀, fun ε hε hε' hlt =>
          ⟨fun _ _ => by simpa [hT₁] using (hT ε hε hε' hlt).1,
            fun _ _ => by simpa [hT₂] using (hT ε hε hε' hlt).2⟩⟩
      · exact ⟨univ, univ_mem, 1, one_pos, fun ε hε hε' _ =>
          ⟨fun _ h => absurd h hpi, fun _ h => absurd (hcore ▸ h) hpi⟩⟩
    | last =>
      obtain ⟨N, hN, ε₁, hε₁, h1⟩ : ∃ N ∈ 𝓝 p, ∃ ε₀ > 0, ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ →
          p ∈ range (F.meridianSystem (Fin.last t)) → ∀ v ∈ N, v ∈ range (F.lower k) →
            v ∈ range (F.middleSystem hε hε' (Fin.last t)) → F.HasLocalTriangle F.meridianSystem
              (F.middleSystem hε hε') ε k (Fin.last t) p (F.torus (0, 3 / 10 * ε)) v := by
        by_cases hp : p ∈ range (F.meridianSystem (Fin.last t))
        · obtain ⟨N, hN, ε₁, hε₁, h1⟩ := F.exists_meridianTriangle hpk hp
          exact ⟨N, hN, ε₁, hε₁, fun ε hε hε' hlt _ => h1 ε hε hε' hlt⟩
        · exact ⟨univ, univ_mem, 1, one_pos, fun _ _ _ _ h => absurd h hp⟩
      obtain ⟨N', hN', ε₂, hε₂, h2⟩ : ∃ N ∈ 𝓝 p, ∃ ε₀ > 0, ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ →
          p ∈ range (F.coreLongitude (Fin.last t)) → ∀ u ∈ N, ∀ v ∈ N, u ∈ range (F.lower k) →
            u ∈ range (F.middleSystem hε hε' (Fin.last t)) → v ∈ range (F.lower k) →
            v ∈ range (F.longitudeSystem ε (Fin.last t)) →
              F.HasLocalTriangle (F.middleSystem hε hε') (F.longitudeSystem ε) ε k (Fin.last t) u
                (F.torus (3 / 10 * ε, 0)) v := by
        by_cases hp : p ∈ range (F.coreLongitude (Fin.last t))
        · obtain ⟨N, hN, ε₂, hε₂, h2⟩ := F.exists_longitudeTriangle hpk hp
          exact ⟨N, hN, ε₂, hε₂, fun ε hε hε' hlt _ => h2 ε hε hε' hlt⟩
        · exact ⟨univ, univ_mem, 1, one_pos, fun _ _ _ _ h => absurd h hp⟩
      refine ⟨N ∩ N', inter_mem hN hN', min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hε' hlt => ?_⟩
      obtain ⟨hlt₁, hlt₂⟩ := lt_min_iff.1 hlt
      exact ⟨fun _ hp v hv => by simpa [hT₁] using h1 ε hε hε' hlt₁ hp v hv.1,
        fun _ hp u hu v hv => by simpa [hT₂] using h2 ε hε hε' hlt₂ hp u hu.2 v hv.2⟩
  choose N hN εN hεN hT using hlocal
  set M : S → Set S := fun p => ⋂ w : Fin (t + 1) × Fin (t + 1), N (p, w)
  have hM : ∀ p ∈ Z, M p ∈ 𝓝 p := fun p _ => iInter_mem.2 fun w => hN (p, w)
  obtain ⟨εw, hεw, hwin⟩ := exists_window_mem_nhds hfar hM
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ p ∈ Z, ∀ w : Fin (t + 1) × Fin (t + 1), ε < εN (p, w) :=
    (F.finite_lower_coarse.eventually_all).2 fun p _ => eventually_all.2 fun w =>
      gt_mem_nhds (hεN (p, w))
  obtain ⟨εa, hεa, hadm⟩ := F.exists_admissible (hS := hS) hfar hcoarse
  obtain ⟨εe, hεe, hesc⟩ := F.exists_escape
  obtain ⟨G, hG⟩ := exists_cutFamily_of_circles F.lower_isSmoothEmbedding F.lower_disjoint
  obtain ⟨C, hCc, hCd, hpaths⟩ := F.exists_shortPaths hfar hG
  obtain ⟨δ, hδ, -, -, hCδ⟩ := F.exists_disjoint_thin (hCc.union hfar.isCompact)
    (hCd.union_left hfar.disjoint)
  obtain ⟨ρ, hρ, hsmall⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min (min εw εa) (min εe (min (δ / 3) (min (1 / 8) (min (F.radius / 2) ρ)))),
    lt_min (lt_min hεw hεa) (lt_min hεe (lt_min (by linarith) (lt_min (by norm_num)
      (lt_min (half_pos F.radius_pos) hρ)))), fun ε hε hε' hlt h hc Δ hcount₁ hcount₂ z hz => ?_⟩
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨hlw, hla⟩, hle, hlδ, hl8, hlr, hlρ⟩ := hlt
  have hεN' : ∀ p ∈ Z, ∀ w : Fin (t + 1) × Fin (t + 1), ε < εN (p, w) :=
    hsmall (by simpa [abs_of_pos hε] using hlρ)
  have hthin : ∀ {a b : ℝ}, a ≤ 3 * ε → b ≤ 3 * ε → F.thinSet a b ⊆
      (⋃ i, F.band i '' {p | |p.2| ≤ δ}) ∪ F.torus '' cross δ :=
    fun ha hb => F.thinSet_mono (by linarith) (by linarith)
  rw [disjoint_union_left] at hCδ
  have hC : Disjoint (F.upperSet hε hε') C := by
    refine Disjoint.union_left (Disjoint.union_left (hCd.symm.mono_left ?_)
      (hCδ.1.symm.mono_left ((F.middleSystem_subset hε hε').trans
        (hthin (by linarith) (by linarith)))))
      (hCδ.1.symm.mono_left ((F.longitudeSystem_subset hε).trans
        (hthin (by linarith) (by linarith))))
    rw [circleSet_coarseSystem]
    exact subset_union_left
  have hK : Disjoint (F.thinSet (3 * ε) (2 * ε)) K :=
    hCδ.2.symm.mono_left (hthin le_rfl (by linarith))
  have hesc' : ∀ a : Fin 4, a ≠ 0 → ∀ p ∉ circleSet F.lower ∪ circleSet (F.families hε hε' a),
      ¬ connectedComponentIn (circleSet F.lower ∪ circleSet (F.families hε hε' a))ᶜ p ⊆
        F.thinSet (3 * ε) (2 * ε) := fun a ha p hp hsub => by
    obtain ⟨r, hr, hr'⟩ := hesc ε hε hε' hle a ha p hp
    exact hr' (hsub hr)
  have hadm' := (hadm ε hε hε' hla h hc).1
  have hperm : ∀ {B : Fin (t + 1) → Circle → S} {P : Fin (t + 1) → S},
      SymmetricProductSpace.mk P ∈ HeegaardFloer.torus (range ∘ B) →
      ∃ τ : Equiv.Perm (Fin (t + 1)), ∀ k, P k ∈ range (B (τ k)) := fun {B P} hP => by
    obtain ⟨P', hP', he⟩ := hP
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff P' P).1 he
    exact ⟨σ, fun k => by rw [hσ]; exact hP' (σ k)⟩
  -- an angle in the same windows has a turn in the window
  have hturn : ∀ {p : S} {s u : Fin (t + 1) → ℝ} {θ : ℝ}, SameWindows Z circ lo hi s u →
      p ∈ Z → θ ∈ Ioo (lo p) (hi p) → Circle.exp θ = Circle.exp (s (circ p)) →
      ∃ φ ∈ Icc (lo p) (hi p), Circle.exp φ = Circle.exp (u (circ p)) := fun {p s u θ} hw hp hθ he => by
    have h1 : HS.windowCount (lo p) (hi p) (u (circ p)) = 1 := by
      rw [← hw p hp, ← HS.windowCount_eq_of_exp_eq he]
      exact HS.windowCount_eq_one (hfar.window p hp).1 (Ioo_subset_Ico_self hθ)
    obtain ⟨m, hm⟩ := exists_turn_of_windowCount_ne_zero (hθ.1.trans hθ.2).le
      (h1.trans_ne one_ne_zero)
    exact ⟨_, Ico_subset_Icc_self hm, Circle.exp_eq_exp.2 ⟨m, rfl⟩⟩
  refine ⟨fun x v s u hs hu hw => ?_, fun y v s u hs hu hw => ?_⟩
  · obtain ⟨τ, hτ⟩ := hperm (B := F.meridianSystem) (hs ▸ x.2.2)
    refine h.isSmallTriangle_of_localTriangles hS hc hl8 (by linarith) hcoarse hG hpaths hC hK
      (by decide) (by decide) (by decide) (fun a ha => hesc' a (by rcases ha with rfl | rfl <;> decide))
      Δ hadm' hcount₁ hz (τ := τ) (T := T₁ ε) hs.symm rfl hu.symm fun k => ?_
    set p := F.lower k (Circle.exp (s k)) with hpdef
    have hp : p ∈ Z := ⟨mem_iUnion.2 ⟨k, mem_range_self _⟩,
      by rw [circleSet_coarseSystem]; exact Or.inl (mem_iUnion.2 ⟨_, hτ k⟩)⟩
    obtain ⟨-, θ, hθ, hθp⟩ := hfar.window p hp
    have hck : circ p = k := F.eq_of_lower_eq hθp
    rw [hck] at hθp
    obtain ⟨φ, hφ, hφu⟩ := hturn hw hp hθ (by rw [hck]; exact F.exp_eq_of_lower_eq hθp)
    have hmid : F.lower k (Circle.exp (u k)) ∈ circleSet (F.middleSystem hε hε') :=
      HS.mem_iUnion_of_mk_mem (hu ▸ v.2.2) k
    have hN' := hwin ε hε hε' hlw p hp φ hφ (by rw [hφu, hck]; exact Or.inl hmid)
    have hidx := (h.same_index p hp φ hφ (τ k) (Or.inl (hτ k))).1 (by rw [hφu, hck]; exact hmid)
    rw [hφu, hck] at hN' hidx
    exact (hT (p, k, τ k) ε hε hε' (hεN' p hp (k, τ k))).1 (mem_range_self _) (hτ k) _
      (mem_iInter.1 hN' (k, τ k)) (mem_range_self _) hidx
  · obtain ⟨τ, hτ⟩ := hperm (B := F.longitudeSystem ε) (hs ▸ y.2.2)
    refine h.isSmallTriangle_of_localTriangles hS hc hl8 (by linarith) hcoarse hG hpaths hC hK
      (by decide) (by decide) (by decide) (fun a ha => hesc' a (by rcases ha with rfl | rfl <;> decide))
      Δ hadm' hcount₂ hz (τ := τ) (T := T₂ ε) hu.symm rfl hs.symm fun k => ?_
    have hlon : F.lower k (Circle.exp (s k)) ∈ circleSet (F.longitudeSystem ε) :=
      mem_iUnion.2 ⟨_, hτ k⟩
    obtain ⟨p, hp, rfl, θ, hθ, hθs⟩ := h.isThin.outside k (s k) (Or.inr hlon)
    rw [← hθs] at hlon
    have hcore : p ∈ circleSet F.coreLongitude := by
      by_contra hn
      exact h.isThin.longitude_never p hp hn θ (Ioo_subset_Icc_self hθ) hlon
    obtain ⟨j, hj⟩ := mem_iUnion.1 hcore
    have hidx := (h.same_index p hp θ (Ioo_subset_Icc_self hθ) j (Or.inr hj)).2 hlon
    rw [hθs] at hidx
    have hjτ : j = τ (circ p) := by
      by_contra hne
      exact disjoint_left.1 (F.disjoint_longitudeSystem hε h.lt_half hne) hidx (hτ _)
    have hN' := hwin ε hε hε' hlw p hp θ (Ioo_subset_Icc_self hθ) (Or.inr hlon)
    rw [hθs] at hN'
    obtain ⟨φ, hφ, hφu⟩ := hturn hw hp hθ hθs
    have hmid : F.lower (circ p) (Circle.exp (u (circ p))) ∈
        circleSet (F.middleSystem hε hε') := HS.mem_iUnion_of_mk_mem (hu ▸ v.2.2) (circ p)
    have hMu := hwin ε hε hε' hlw p hp φ hφ (by rw [hφu]; exact Or.inl hmid)
    have hidu := (h.same_index p hp φ hφ j (Or.inr hj)).1 (by rw [hφu]; exact hmid)
    rw [hφu] at hMu hidu
    obtain ⟨-, θ₀, -, hθ₀⟩ := hfar.window p hp
    rw [← hjτ]
    exact (hT (p, circ p, j) ε hε hε' (hεN' p hp (circ p, j))).2 ⟨_, hθ₀⟩ hj _
      (mem_iInter.1 hMu (circ p, j)) _ (mem_iInter.1 hN' (circ p, j)) (mem_range_self _) hidu
      (mem_range_self _) hidx

end FurtherProofs.DInvariant.FloerAnalysis.Surgery.TriangleFrame

end
