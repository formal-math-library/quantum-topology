/-
Anchors for finitely many sides.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.AnchorOrbit
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.AtRest
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Consistent

/-!
# Anchors for finitely many sides

Finitely many sides which agree near the basepoint have an anchor in every neighbourhood of the
basepoint.

## Main results

* `FurtherTheory.FloerNaturality.SideFunctor.exists_isAnchor`.
-/

noncomputable section

open CategoryTheory Set Filter Function FloerAnalysis
open scoped Manifold ContDiff Topology

namespace FurtherTheory.FloerNaturality

open Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M] {f g : M → ℝ} {X Y : M → E3}

/-- A change of one ordered function in a set without critical points is made in another one which
agrees with it there. -/
theorem IsOrdered.exists_transplant (hf : IsOrdered f X) (hg : IsOrdered g Y)
    (hlin : ∀ p, IsCriticalPoint (𝓡 3) g p → ∃ i, IsLinearZero Y p i) {W K : Set M} (hW : IsOpen W)
    (hK : IsClosed K) (hKW : K ⊆ W) (hgf : ∀ x ∈ W, x ∉ K → g x = f x)
    (hcrit : ∀ x ∈ W, ¬IsCriticalPoint (𝓡 3) f x) (hsign : ∀ x ∈ W, g x < 0 ↔ f x < 0) {E : Set M}
    (hE : IsClosed E) (hEW : E ⊆ W) :
    ∃ k Z, IsOrdered k Z ∧ (∀ p, IsCriticalPoint (𝓡 3) k p → ∃ i, IsLinearZero Z p i) ∧
      (∀ x ∈ E, k =ᶠ[𝓝 x] g ∧ Z =ᶠ[𝓝 x] Y) ∧ ∀ x, k x < 0 ↔ f x < 0 := by
  classical
  obtain ⟨X', hX', -, hlin'⟩ := exists_field_near hf.morse
    hf.splitting.pseudoGradient.contMDiff_field isClosed_empty fun x hx =>
      absurd hx (notMem_empty x)
  obtain ⟨ρ, hρ0, hρ1, hρI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3)
    (n := (⊤ : ℕ∞)) hW.isClosed_compl (hK.union hE) (disjoint_left.2 fun x hx hx' =>
      hx (union_subset hKW hEW hx'))
  set k := W.piecewise g f
  have hkg : ∀ x ∈ W, k =ᶠ[𝓝 x] g := fun x hx =>
    eventuallyEq_of_mem (hW.mem_nhds hx) fun y hy => piecewise_eq_of_mem _ _ _ hy
  have hkf : ∀ x ∉ K, k =ᶠ[𝓝 x] f := fun x hx =>
    eventuallyEq_of_mem (hK.isOpen_compl.mem_nhds hx) fun y hy => by
      by_cases hyW : y ∈ W
      · exact (piecewise_eq_of_mem _ _ _ hyW).trans (hgf y hyW hy)
      · exact piecewise_eq_of_notMem _ _ _ hyW
  set Z : M → E3 := fun x => (1 - ρ x) • X' x + ρ x • Y x
  have hZY : ∀ x ∈ K ∪ E, Z =ᶠ[𝓝 x] Y := fun x hx =>
    (eventually_nhdsSet_iff_forall.1 hρ1 x hx).mono fun y hy => by simp [Z, hy]
  have hZX : ∀ x ∉ W, Z =ᶠ[𝓝 x] X' := fun x hx =>
    (eventually_nhdsSet_iff_forall.1 hρ0 x hx).mono fun y hy => by simp [Z, hy]
  -- the critical points
  have key : ∀ p, IsCriticalPoint (𝓡 3) k p →
      (IsCriticalPoint (𝓡 3) g p ∧ k =ᶠ[𝓝 p] g ∧ Z =ᶠ[𝓝 p] Y) ∨
        (IsCriticalPoint (𝓡 3) f p ∧ k =ᶠ[𝓝 p] f ∧ Z =ᶠ[𝓝 p] X') := fun p hp => by
    by_cases hpW : p ∈ W
    · have hpK : p ∈ K := by_contra fun h =>
        hcrit p hpW ((isCriticalPoint_iff_of_eventuallyEq (hkf p h)).1 hp)
      exact .inl ⟨(isCriticalPoint_iff_of_eventuallyEq (hkg p hpW)).1 hp, hkg p hpW,
        hZY p (.inl hpK)⟩
    · have h := hkf p fun h => hpW (hKW h)
      exact .inr ⟨(isCriticalPoint_iff_of_eventuallyEq h).1 hp, h, hZX p hpW⟩
  have hlow : ∀ {u : M → ℝ} {U : M → E3} {p : M}, IsOrdered u U → IsCriticalPoint (𝓡 3) u p →
      IsCriticalPoint (𝓡 3) k p → k =ᶠ[𝓝 p] u → k p ≠ 0 ∧ (k p < 0 ↔ IsLowCritical k p) :=
    fun {u U p} hu hc hk he => by
      rw [he.eq_of_nhds, hu.splitting.neg_iff p hc, IsLowCritical, IsLowCritical,
        chartHessian_congr he]
      exact ⟨hu.splitting.cut.ne_zero_of_field_eq_zero (hu.splitting.pseudoGradient.eq_zero p hc),
        by simp [hc, hk]⟩
  have hval : ∀ p, IsCriticalPoint (𝓡 3) k p → k p ≠ 0 ∧ (k p < 0 ↔ IsLowCritical k p) :=
    fun p hp => (key p hp).elim (fun h => hlow hg h.1 hp h.2.1) fun h => hlow hf h.1 hp h.2.1
  have hk : IsMorseFunction (𝓡 3) k := by
    refine ⟨fun x => ?_, fun p hp => (key p hp).elim
      (fun h => (hg.morse.2 p h.1).congr_of_eventuallyEq h.2.1)
      fun h => (hf.morse.2 p h.1).congr_of_eventuallyEq h.2.1⟩
    by_cases hx : x ∈ W
    · exact hg.morse.1.contMDiffAt.congr_of_eventuallyEq (hkg x hx)
    · exact hf.morse.1.contMDiffAt.congr_of_eventuallyEq (hkf x fun h => hx (hKW h))
  have hZ : IsPseudoGradient k Z := by
    refine ⟨((contMDiff_const.sub ρ.contMDiff).smul_section hX'.contMDiff_field).add_section
      (ρ.contMDiff.smul_section hg.splitting.pseudoGradient.contMDiff_field), fun p hp => ?_,
      fun x hx => ?_⟩
    · rcases key p hp with ⟨h1, -, h2⟩ | ⟨h1, -, h2⟩
      · exact h2.eq_of_nhds.trans (hg.splitting.pseudoGradient.eq_zero p h1)
      · exact h2.eq_of_nhds.trans (hX'.eq_zero p h1)
    · have hgx : x ∈ W → 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) k x (Y x) := fun h => by
        rw [differential_congr (hkg x h)]
        exact hg.splitting.pseudoGradient.pos x fun hc =>
          hx ((isCriticalPoint_iff_of_eventuallyEq (hkg x h)).2 hc)
      have hfx : x ∉ K → 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) k x (X' x) := fun h => by
        rw [differential_congr (hkf x h)]
        exact hX'.pos x fun hc => hx ((isCriticalPoint_iff_of_eventuallyEq (hkf x h)).2 hc)
      by_cases hxK : x ∈ K
      · rw [(hZY x (.inl hxK)).eq_of_nhds]
        exact hgx (hKW hxK)
      by_cases hxW : x ∈ W
      · rw [show differential (𝓡 3) 𝓘(ℝ, ℝ) k x (Z x) =
          (1 - ρ x) * differential (𝓡 3) 𝓘(ℝ, ℝ) k x (X' x) +
            ρ x * differential (𝓡 3) 𝓘(ℝ, ℝ) k x (Y x) by
          simp only [Z, map_add, map_smul]
          rfl]
        exact convex_Ioi (0 : ℝ) (hfx hxK) (hgx hxW) (sub_nonneg.2 (hρI x).2) (hρI x).1 (by ring)
      · rw [(hZX x hxW).eq_of_nhds]
        exact hfx hxK
  refine ⟨k, Z, ⟨hk, hZ, ⟨hk.1, fun x hx => hZ.pos x fun hc => (hval x hc).1 hx⟩,
    fun p hp => (hval p hp).2⟩, fun p hp => ?_, fun x hx => ⟨hkg x (hEW hx), hZY x (.inr hx)⟩,
    fun x => ?_⟩
  · rcases key p hp with ⟨h1, -, h2⟩ | ⟨h1, -, h2⟩
    · exact (hlin p h1).imp fun i h => h.congr h2
    · exact (hlin' p h1).imp fun i h => h.congr h2
  · by_cases hx : x ∈ W
    · rw [(hkg x hx).eq_of_nhds, hsign x hx]
    · rw [(hkf x fun h => hx (hKW h)).eq_of_nhds]

omit [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M] in
/-- A line with its two limits is closed. -/
theorem isClosed_line {γ : ℝ → M} (hγ : Continuous γ) {m m' : M} (h : Tendsto γ atBot (𝓝 m))
    (h' : Tendsto γ atTop (𝓝 m')) : IsClosed (insert m (insert m' (range γ))) := by
  have hn : Tendsto (fun t : ℝ => ‖t‖) (cocompact ℝ) atTop := tendsto_norm_cocompact_atTop
  have h1 : IsCompact (insert m (range fun t => γ (-‖t‖))) :=
    (h.comp (tendsto_neg_atTop_atBot.comp hn)).isCompact_insert_range_of_cocompact
      (hγ.comp continuous_norm.neg)
  have h2 : IsCompact (insert m' (range fun t => γ ‖t‖)) :=
    (h'.comp hn).isCompact_insert_range_of_cocompact (hγ.comp continuous_norm)
  convert (h1.union h2).isClosed using 1
  refine Subset.antisymm (insert_subset (.inl (mem_insert _ _)) (insert_subset
    (.inr (mem_insert _ _)) ?_)) (union_subset (insert_subset_insert ?_) ?_)
  · rintro _ ⟨t, rfl⟩
    rcases le_total 0 t with ht | ht
    · exact .inr (.inr ⟨t, by simp only [Real.norm_of_nonneg ht]⟩)
    · exact .inl (.inr ⟨t, by simp only [Real.norm_of_nonpos ht, neg_neg]⟩)
  · rintro _ ⟨t, rfl⟩
    exact .inr ⟨_, rfl⟩
  · rintro _ (rfl | ⟨t, rfl⟩)
    exacts [.inr (mem_insert _ _), .inr (.inr ⟨_, rfl⟩)]

namespace SideFunctor

variable {X : BasedThreeManifold} {U : BasedSide X}

/-- **Anchors for finitely many sides** which agree near the basepoint, in every neighbourhood of
it. -/
theorem exists_isAnchor {T : Set (BasedSide X)} (hT : T.Finite)
    (hU : ∀ V ∈ T, ∀ᶠ x in 𝓝 X.basepoint, (x ∈ V.carrier ↔ x ∈ U.carrier)) {O : Set X.carrier}
    (hO : O ∈ 𝓝 X.basepoint) :
    ∃ (g : X.carrier → ℝ) (Z : X.carrier → E3) (E : Set X.carrier) (m m' : X.carrier),
      IsAnchor g Z E X.basepoint m m' ∧ (∀ x ∈ E, O ∈ 𝓝 x) ∧ ∀ V ∈ T, ∃ p, IsSideOf g Z E p V := by
  obtain ⟨κ, hκ, hκ0, hκd, hκU⟩ := U.exists_function
  obtain ⟨χ, hχ, hwχ, hχ0, hχκ⟩ := exists_centred_chart hκ hκd
  have hside : ∀ V ∈ insert U T, ∃ (f : X.carrier → ℝ) (Z : X.carrier → E3), IsOrdered f Z ∧
      V.carrier = {x | f x < 0} ∧ f =ᶠ[𝓝 X.basepoint] κ := fun V hV => by
    obtain ⟨f₀, hf₀, Z, k, hs, hk⟩ := V.exists_isSplittingSet
    have hVU : ∀ᶠ x in 𝓝 X.basepoint, (x ∈ V.carrier ↔ x ∈ U.carrier) := by
      rcases hV with rfl | hV
      exacts [.of_forall fun _ => .rfl, hU V hV]
    obtain ⟨f, hf, hfk, hfκ⟩ := exists_isOrdered hf₀ hs hκ hκ0 (fun h => hκd h.2) (by
      filter_upwards [hVU] with x hx
      rw [← hκU, ← hx, ← hk]
      rfl)
    exact ⟨f, Z, hf, by rw [← hk]; ext x; exact (hfk x).symm, hfκ⟩
  choose! f Z hf hfV hfκ using hside
  -- a chart in which all functions are the first coordinate
  set N : Set X.carrier := interior (O ∩ {x | ∀ V ∈ insert U T, f V x = κ x})
  have hwN : X.basepoint ∈ N := mem_interior_iff_mem_nhds.2
    (inter_mem hO ((eventually_all_finite (hT.insert U)).2 hfκ))
  have hN : ∀ x ∈ N, x ∈ interior O ∧ ∀ V ∈ insert U T, f V x = κ x := fun x hx =>
    ⟨interior_mono inter_subset_left hx, (interior_subset hx).2⟩
  set χ' := χ.restr N
  have hs : χ'.source = χ.source ∩ N := χ.restr_source' _ isOpen_interior
  have hχ' : χ' ∈ IsManifold.maximalAtlas (𝓡 3) ∞ X.carrier :=
    restr_mem_maximalAtlas _ hχ isOpen_interior
  have hfχ : ∀ V ∈ insert U T, ∀ x ∈ χ'.source, f V x = χ' x 0 := fun V hV x hx => by
    rw [hs] at hx
    rw [(hN x hx.2).2 V hV]
    exact ((hχκ x hx.1).trans (by rw [hκ0, sub_zero])).symm
  obtain ⟨g, Y, φ, m, m', K, hg, hlin, hφ, hgf, hK, hKχ, hgK, hgw, hm, hm', hlim, hlim', hmχ, hm'χ,
    horb⟩ := (hf U (mem_insert _ _)).exists_orbit hχ' (hs ▸ ⟨hwχ, hwN⟩) hχ0 (hfχ U (mem_insert _ _))
  set E : Set X.carrier := insert m (insert m' (range fun t => φ t X.basepoint))
  have hE : IsClosed E :=
    isClosed_line (hφ.continuous.comp (continuous_id.prodMk continuous_const)) hlim hlim'
  have hEχ : E ⊆ χ'.source :=
    insert_subset hmχ (insert_subset hm'χ (range_subset_iff.2 horb))
  refine ⟨g, Y, E, m, m', ⟨hE, hgw, hm, hm', fun {Z' ψ} hψ hZ' hZY => ?_⟩,
    fun x hx => mem_interior_iff_mem_nhds.1 (hN x (hs ▸ hEχ hx).2).1, fun V hV => ?_⟩
  · have h1 : ∀ t, ψ t X.basepoint = φ t X.basepoint := hφ.eq_of_forall_eq hψ hZ' fun t =>
      (hZY _ (.inr (.inr ⟨t, rfl⟩))).eq_of_nhds
    simp only [h1]
    exact ⟨rfl, hlim, hlim'⟩
  · have hV' := mem_insert_of_mem U hV
    have hcrit : ∀ x ∈ χ'.source, ¬IsCriticalPoint (𝓡 3) (f V) x := fun x hx hc => by
      set v := differential (𝓡 3) (𝓡 3) χ'.symm (χ' x) (EuclideanSpace.single 0 1)
      have h1 := MorseDynamics.differential_apply_of_eq_comp hχ' hx
        (g := (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ)) (ContinuousLinearMap.differentiableAt _)
        (hfχ V hV') v
      have h2 : differential (𝓡 3) (𝓡 3) χ' x v = EuclideanSpace.single 0 1 := by
        simpa [χ'.left_inv hx] using MorseDynamics.differential_mfderiv_symm hχ' (χ'.map_source hx)
          (EuclideanSpace.single 0 1)
      rw [h2, ContinuousLinearMap.fderiv, show differential (𝓡 3) 𝓘(ℝ, ℝ) (f V) x v = 0 from
        DFunLike.congr_fun hc.2 v] at h1
      simp at h1
    obtain ⟨k, W, hk, hklin, hkE, hkf⟩ := (hf V hV').exists_transplant hg hlin χ'.open_source hK hKχ
      (fun x hx hxK => by rw [hgK x hxK, hfχ U (mem_insert _ _) x hx, hfχ V hV' x hx]) hcrit
      (fun x hx => by rw [hgf, hfχ U (mem_insert _ _) x hx, hfχ V hV' x hx]) hE hEχ
    exact ⟨(k, W), ⟨hk, hklin, hkE⟩, by rw [hfV V hV']; ext x; exact (hkf x).symm⟩

end SideFunctor

end FurtherTheory.FloerNaturality

end
