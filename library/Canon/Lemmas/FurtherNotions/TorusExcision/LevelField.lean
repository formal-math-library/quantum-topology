/-
Fields across a hypersurface which keep local equations constant.
-/
import Canon.Lemmas.Manifold.EquationCollar

/-!
# Collars along a set with local equations

A closed hypersurface meets a closed set `C` in finitely many points.  Near each of them `C` is
given by a complex equation which is regular together with the equation of the hypersurface.  Then
the hypersurface has a collar whose lines lie in `C` or miss it.

## Main results

* `Manifold.exists_crossingField`: the field.
* `Manifold.exists_straightCollar`: the collar.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] {N : Type*} {j : N → M}
  {u : M → ℝ} {C : Set M} {P : Finset N} {U : N → Set M} {f : N → M → ℂ}

/-- **A field across a hypersurface** that keeps the equations of `C` constant where `C` meets the
hypersurface. -/
theorem exists_crossingField (hj : IsClosed (range j)) (hinj : Injective j)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hu0 : ∀ x, mfderiv I 𝓘(ℝ, ℝ) u (j x) ≠ 0) (hC : IsClosed C)
    (hP : ∀ x, j x ∈ C → x ∈ P) (hU : ∀ p ∈ P, IsOpen (U p)) (hpU : ∀ p ∈ P, j p ∈ U p)
    (hf : ∀ p ∈ P, ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (f p) (U p))
    (hs : ∀ p ∈ P, ∀ (r : ℝ) (c : ℂ), ∃ v : TangentSpace I (j p),
      mfderiv I 𝓘(ℝ, ℝ) u (j p) v = r ∧ mfderiv I 𝓘(ℝ, ℂ) (f p) (j p) v = c) :
    ∃ (W : (q : M) → TangentSpace I q) (O : Set M),
      ContMDiff I I.tangent ∞ (fun q => (⟨q, W q⟩ : TangentBundle I M)) ∧ IsOpen O ∧
        (∀ x, j x ∈ O) ∧ (∀ q ∈ O, mfderiv I 𝓘(ℝ, ℝ) u q (W q) ∈ Ioi (0 : ℝ)) ∧
          ∀ q ∈ O ∩ C, ∃ p ∈ P, ∀ᶠ y in 𝓝 q, y ∈ U p ∧ derivAlong W (f p) y = 0 := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨G, hG, hGd⟩ := (P.finite_toSet.image j).t2_separation
  -- the local fields
  have h1 (p : N) (hp : p ∈ P) : ∃ (B O : Set M) (Y : (q : M) → TangentSpace I q), IsClosed B ∧
      B ∈ 𝓝 (j p) ∧ IsOpen O ∧ B ⊆ O ∧ B ⊆ G (j p) ∧
      ContMDiffOn I I.tangent ∞ (fun q => (⟨q, Y q⟩ : TangentBundle I M)) O ∧
      ∀ q ∈ O, q ∈ U p ∧ mfderiv I 𝓘(ℝ, ℝ) u q (Y q) = 1 ∧ derivAlong Y (f p) q = 0 := by
    obtain ⟨O, hO, Y, hY, hYO⟩ :=
      exists_local_levelField (hU p hp) (hf p hp) hu (hpU p hp) (hs p hp)
    obtain ⟨B, hBn, hBc, hB⟩ := exists_mem_nhds_isClosed_subset
      (inter_mem (interior_mem_nhds.2 hO) ((hG (j p)).2.mem_nhds (hG (j p)).1))
    exact ⟨B, interior O, Y, hBc, hBn, isOpen_interior, fun q hq => (hB hq).1,
      fun q hq => (hB hq).2, hY.mono interior_subset, fun q hq => hYO q (interior_subset hq)⟩
  choose! B O Y hBc hBn hO hBO hBG hY hYO using h1
  have hBd {p p' : N} (hp : p ∈ P) (hp' : p' ∈ P) {q : M} (hq : q ∈ B p) (hq' : q ∈ B p') :
      p = p' := by
    by_contra hne
    exact disjoint_left.1 (hGd ⟨p, hp, rfl⟩ ⟨p', hp', rfl⟩ fun h => hne (hinj h)) (hBG p hp hq)
      (hBG p' hp' hq')
  let A (q : M) : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) u q
  let D (p : N) (q : M) : E →L[ℝ] ℂ := mfderiv I 𝓘(ℝ, ℂ) (f p) q
  let t (q : M) : Set E := {v | (q ∈ range j → 0 < A q v) ∧ ∀ p ∈ P, q ∈ B p → D p q v = 0}
  have ht (q : M) : Convex ℝ (t q) := fun v hv w hw a b ha hb hab => by
    refine ⟨fun hq => ?_, fun p hp hq => ?_⟩
    · rw [map_add, map_smul, map_smul]
      exact (convex_Ioi (0 : ℝ)) (hv.1 hq) (hw.1 hq) ha hb hab
    · rw [map_add, map_smul, map_smul, hv.2 p hp hq, hw.2 p hp hq, smul_zero, smul_zero, add_zero]
  have hloc (q₀ : M) : ∃ V ∈ 𝓝 q₀, ∃ s : (q : M) → TangentSpace I q,
      ContMDiffOn I I.tangent ∞ (fun q => (⟨q, s q⟩ : TangentBundle I M)) V ∧
        ∀ q ∈ V, s q ∈ t q := by
    classical
    by_cases h2 : ∃ p ∈ P, q₀ ∈ B p
    · obtain ⟨p, hp, hq₀⟩ := h2
      refine ⟨O p ∩ (⋃ p' ∈ P.erase p, B p')ᶜ, inter_mem ((hO p hp).mem_nhds (hBO p hp hq₀))
        ((isClosed_biUnion_finset fun p' hp' =>
          hBc p' (Finset.mem_of_mem_erase hp')).isOpen_compl.mem_nhds fun h3 => ?_), Y p,
        (hY p hp).mono inter_subset_left, fun q hq => ⟨fun _ => ?_, fun p' hp' hq' => ?_⟩⟩
      · obtain ⟨p', hp', h3⟩ := mem_iUnion₂.1 h3
        exact Finset.ne_of_mem_erase hp' (hBd (Finset.mem_of_mem_erase hp') hp h3 hq₀)
      · exact lt_of_lt_of_eq (one_pos (α := ℝ)) (hYO p hp q hq.1).2.1.symm
      · obtain rfl : p' = p := by
          by_contra hne
          exact hq.2 (mem_iUnion₂.2 ⟨p', Finset.mem_erase.2 ⟨hne, hp'⟩, hq'⟩)
        exact (hYO p' hp q hq.1).2.2
    · have h3 : (⋃ p ∈ P, B p)ᶜ ∈ 𝓝 q₀ := (isClosed_biUnion_finset fun p hp =>
        hBc p hp).isOpen_compl.mem_nhds fun h3 => h2 (by simpa using h3)
      by_cases h4 : q₀ ∈ range j
      · obtain ⟨x, rfl⟩ := h4
        obtain ⟨O', hO', Y', hY', hYO'⟩ := exists_local_field_mfderiv_eq_one hu (hu0 x)
        exact ⟨O' ∩ (⋃ p ∈ P, B p)ᶜ, inter_mem hO' h3, Y', hY'.mono inter_subset_left, fun q hq =>
          ⟨fun _ => lt_of_lt_of_eq (one_pos (α := ℝ)) (hYO' q hq.1).symm, fun p hp hq' =>
            (hq.2 (mem_iUnion₂.2 ⟨p, hp, hq'⟩)).elim⟩⟩
      · exact ⟨(range j)ᶜ ∩ (⋃ p ∈ P, B p)ᶜ, inter_mem (hj.isOpen_compl.mem_nhds h4) h3, fun q => 0,
          (Bundle.contMDiff_zeroSection ℝ (TangentSpace I)).contMDiffOn, fun q hq =>
          ⟨fun h5 => (hq.1 h5).elim, fun p hp hq' => (hq.2 (mem_iUnion₂.2 ⟨p, hp, hq'⟩)).elim⟩⟩
  obtain ⟨W, hW⟩ := exists_contMDiffSection_forall_mem_convex_of_local I (TangentSpace I) (n := ⊤)
    t ht hloc
  have hWs : ContMDiff I I.tangent ∞ fun q => (⟨q, W q⟩ : TangentBundle I M) := W.contMDiff
  have hB : IsClosed (C \ ⋃ p ∈ P, interior (B p)) :=
    hC.sdiff (isOpen_biUnion fun p _ => isOpen_interior)
  have hA : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun q => A q (W q) :=
    contMDiffOn_univ.1 (contMDiffOn_mfderiv_apply_field hu hWs.contMDiffOn)
  refine ⟨W, {q | 0 < A q (W q)} ∩ (C \ ⋃ p ∈ P, interior (B p))ᶜ, hWs,
    (isOpen_lt continuous_const hA.continuous).inter hB.isOpen_compl, fun x =>
      ⟨(hW (j x)).1 ⟨x, rfl⟩, fun hx => hx.2 (mem_iUnion₂.2 ⟨x, hP x hx.1,
        mem_interior_iff_mem_nhds.2 (hBn x (hP x hx.1))⟩)⟩, fun q hq => hq.1, fun q hq => ?_⟩
  obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 (not_not.1 fun h => hq.1.2 ⟨hq.2, h⟩)
  refine ⟨p, hp, ?_⟩
  filter_upwards [isOpen_interior.mem_nhds hqp] with y hy
  exact ⟨(hYO p hp y (hBO p hp (interior_subset hy))).1, (hW y).2 p hp (interior_subset hy)⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N]
  [ChartedSpace H' N] [CompactSpace N] [I.Boundaryless] [J.Boundaryless] [IsManifold J ∞ N]

/-- **A collar whose lines lie in `C` or miss it.** -/
theorem exists_straightCollar (hj : ContMDiff J I ∞ j) (hinj : Injective j)
    (hjd : ∀ x, Injective (mfderiv J I j x))
    (hd : Module.finrank ℝ E = Module.finrank ℝ E' + 1) (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (hju : ∀ x, u (j x) = 0) (hu0 : ∀ x, mfderiv I 𝓘(ℝ, ℝ) u (j x) ≠ 0) (hC : IsClosed C)
    (hP : ∀ x, j x ∈ C → x ∈ P) (hU : ∀ p ∈ P, IsOpen (U p)) (hpU : ∀ p ∈ P, j p ∈ U p)
    (hf : ∀ p ∈ P, ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (f p) (U p))
    (hfC : ∀ p ∈ P, ∀ y ∈ U p, f p y = 0 ↔ y ∈ C)
    (hs : ∀ p ∈ P, ∀ (r : ℝ) (c : ℂ), ∃ v : TangentSpace I (j p),
      mfderiv I 𝓘(ℝ, ℝ) u (j p) v = r ∧ mfderiv I 𝓘(ℝ, ℂ) (f p) (j p) v = c) {O : Set M}
    (hO : IsOpen O) (hjO : ∀ x, j x ∈ O) :
    ∃ c : ℝ × N → M, (∀ x, c (0, x) = j x) ∧ InjOn c (Ioo (-1) 1 ×ˢ univ) ∧
      ∀ p : ℝ × N, p.1 ∈ Ioo (-1 : ℝ) 1 → c p ∈ O ∧
        IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) I ∞ c p ∧ (c p ∈ C ↔ j p.2 ∈ C) := by
  obtain ⟨W, O', hW, hO', hjO', hWu, hWC⟩ := exists_crossingField
    (isCompact_range hj.continuous).isClosed hinj hu hu0 hC hP hU hpU hf hs
  have h0 : IsEquationSystem I (∅ : Set M) (fun _ : Empty => univ) fun _ _ => 0 :=
    ⟨fun i => i.elim, fun i => i.elim, fun {i} => i.elim, fun {i} => i.elim, fun {i} => i.elim⟩
  obtain ⟨δ, c, hc0, hci, hcW, hc⟩ := (h0.eventually_exists_collar isClosed_empty (empty_subset _)
    hu hj hinj hjd hd hju hW (hO'.inter hO) (fun x => ⟨hjO' x, hjO x⟩) (fun q hq => hWu q hq.1)
    fun _ _ i => i.elim).exists
  refine ⟨c, hc0, hci, fun p hp => ⟨(hc p hp).1.2, (hc p hp).2.1, ?_⟩⟩
  have hγ (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 1) : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun t => c (t, p.2)) s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (δ • W (c (s, p.2)))) :=
    (hcW p.2 s hs).hasMFDerivAt (Ioo_mem_nhds hs.1 hs.2)
  have h1 : ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ᶠ t in 𝓝 s, (c (s, p.2) ∈ C ↔ c (t, p.2) ∈ C) := fun s hs => by
    by_cases h2 : c (s, p.2) ∈ C
    · obtain ⟨k, hk, h3⟩ := hWC _ ⟨(hc (s, p.2) hs).1.1, h2⟩
      obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff_ball.1
        (((hγ s hs).continuousAt.eventually h3).and (Ioo_mem_nhds hs.1 hs.2))
      have h5 (t : ℝ) (ht : t ∈ Metric.ball s ε) : HasDerivAt (fun t => f k (c (t, p.2))) 0 t := by
        let D : E →L[ℝ] ℂ := mfderiv I 𝓘(ℝ, ℂ) (f k) (c (t, p.2))
        have h6 := HasMFDerivAt.comp t (((hf k hk).contMDiffAt ((hU k hk).mem_nhds
          (h4 t ht).1.1)).mdifferentiableAt (by simp)).hasMFDerivAt (hγ t (h4 t ht).2)
        let w : E := W (c (t, p.2))
        have h7 : HasDerivAt (fun t => f k (c (t, p.2))) (D ((1 : ℝ) • δ • w)) t :=
          HasFDerivAt.hasDerivAt (𝕜 := ℝ) (F := ℂ) (hasMFDerivAt_iff_hasFDerivAt.1 h6)
        have h8 : D w = 0 := (h4 t ht).1.2
        rwa [one_smul, map_smul, h8, smul_zero] at h7
      filter_upwards [Metric.ball_mem_nhds s hε] with t ht
      rw [← hfC k hk _ (h4 s (Metric.mem_ball_self hε)).1.1, ← hfC k hk _ (h4 t ht).1.1,
        Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball s ε).isPreconnected
          (fun t ht => (h5 t ht).differentiableAt.differentiableWithinAt)
          (fun t ht => (h5 t ht).deriv) (Metric.mem_ball_self hε) ht]
    · filter_upwards [(hγ s hs).continuousAt.eventually (hC.isOpen_compl.mem_nhds h2)] with t ht
      exact iff_of_false h2 ht
  have h2 := isPreconnected_Ioo.induction₂' (fun s t => c (s, p.2) ∈ C ↔ c (t, p.2) ∈ C)
    (fun s hs => nhdsWithin_le_nhds ((h1 s hs).mono fun t ht => ⟨ht, ht.symm⟩))
    (fun _ _ _ _ _ _ => Iff.trans) hp (y := 0) (by simp)
  rwa [hc0] at h2

end Manifold
