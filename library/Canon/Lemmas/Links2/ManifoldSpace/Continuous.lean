import Canon.Lemmas.Links2.ManifoldSpace.Ambient
import Canon.Lemmas.Links2.ManifoldSpace.Equation
import Canon.Lemmas.Links2.ManifoldSpace.Inclusion

/-!
# Continuous families are the continuous maps to the space of submanifolds

The submanifolds of an open set `U` that are closed in `U` form the space
`HigherBord.SubmanifoldSpace`. The continuous maps to it are exactly the continuous families of
submanifolds with control of all derivatives.

## Main results

* `Published2.ManifoldSpace.continuous_iff_isContinuousFamily`: the agreement.
-/

open Set Filter HigherBord
open scoped ContDiff Topology

namespace Published2.ManifoldSpace

variable {P V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {l : Filter P} {d : ℕ} {U K : Set V}

/-- The submanifolds that coincide near the compact set `K` with the image of `M₀` under an
embedding of the ambient space that is near the identity on `M₀`. -/
def pushNhd (M₀ : ClosedSubmanifold U d) (K : Set V) (k : ℕ) (ε : M₀.1 → ℝ) :
    Set (ClosedSubmanifold U d) :=
  {N | ∃ (Φ : V → V) (O : Set V), IsAmbient U Φ ∧
    (∀ x : M₀.1, ∀ i ≤ k, ‖iteratedFDeriv ℝ i (fun y => Φ y - y) x‖ < ε x) ∧
      IsOpen O ∧ K ⊆ O ∧ N.1 ∩ O = Φ '' M₀.1 ∩ O}

variable {M₀ N : ClosedSubmanifold U d} {k : ℕ} {ε : M₀.1 → ℝ}

theorem pushNhd_subset_basicNhd : pushNhd M₀ K k ε ⊆ M₀.basicNhd K k ε := by
  rintro N ⟨Φ, O, hΦ, hε, -, hKO, hN⟩
  refine ⟨fun x => Φ x, ⟨hΦ.isEmbedding.comp .subtypeVal, ?_, fun x => ⟨Φ, hΦ.contDiff,
    .of_forall fun _ => rfl, fun v _ => hΦ.eq_zero_of_fderiv x v⟩⟩,
    fun x => ⟨_, hΦ.contDiff.sub contDiff_id, .of_forall fun _ => rfl, hε x⟩, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact hΦ.mapsTo (M₀.2.1 x.2)
  · have h1 : range (fun x : M₀.1 => Φ x) = Φ '' M₀.1 := by
      rw [image_eq_range]
    rw [h1, ← inter_eq_right.2 hKO, ← inter_assoc, hN, inter_assoc]

theorem self_mem_pushNhd (hε : ∀ x, 0 < ε x) : M₀ ∈ pushNhd M₀ K k ε := by
  refine ⟨id, univ, isAmbient_id U, fun x i _ => ?_, isOpen_univ, subset_univ K, by rw [image_id]⟩
  have : (fun y : V => id y - y) = fun _ => 0 := funext fun y => sub_self y
  simpa [this, iteratedFDeriv_fun_zero] using hε x

/-- Submanifolds that tend to a member of such a neighbourhood belong to it in the end. -/
theorem eventually_mem_pushNhd [FiniteDimensional ℝ V] (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) (hε : Continuous ε) (hN : N ∈ pushNhd M₀ K k ε) {M : P → ClosedSubmanifold U d}
    (hM : ∀ y ∈ U, TendstoAt l (fun q => (M q).1) N.1 y) : ∀ᶠ q in l, M q ∈ pushNhd M₀ K k ε := by
  have := FiniteDimensional.proper ℝ V
  obtain ⟨Φ, O, hΦ, hΦε, hO, hKO, hNO⟩ := hN
  obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hK (hO.inter hU) (subset_inter hKO hKU)
  obtain ⟨L', hL', hKL', hLL'⟩ := exists_compact_between hK isOpen_interior hKL
  obtain ⟨K₁, Ψ, hK₁, hKU₁, hΨ, hΨM⟩ := exists_push hU N.2.2.2 N.2.2.1 hM hL
    (hLO.trans inter_subset_right)
  have h1 : ∀ᶠ q in l, ∀ y ∈ K₁ \ interior L, Ψ q y ∉ L' :=
    eventually_forall_of_isCompact (p := fun z => Ψ z.1 z.2 ∉ L') (hK₁.diff isOpen_interior)
      fun y hy => (hΨ.tendstoJets y).tendsto_apply.eventually
        (hL'.isClosed.isOpen_compl.mem_nhds fun h => hy.2 (hLL' h))
  have h2 : ∀ᶠ q in l, ∀ x : M₀.1, ∀ i ≤ k,
      ‖iteratedFDeriv ℝ i (fun y => (Ψ q ∘ Φ) y - y) x‖ < ε x := by
    obtain ⟨K₀, hK₀, hKU₀, hΦ₀⟩ := hΦ.exists_isCompact
    have hC : IsCompact {x : M₀.1 | (x : V) ∈ K₀ ∪ K₁} := by
      rw [Subtype.isCompact_iff]
      convert (hK₀.union hK₁).inter_left (isClosed_closure (s := M₀.1)) using 1
      ext y
      refine ⟨?_, fun hy => ⟨⟨y, M₀.2.2.1 ⟨hy.1, union_subset hKU₀ hKU₁ hy.2⟩⟩, hy.2, rfl⟩⟩
      rintro ⟨x, hx, rfl⟩
      exact ⟨subset_closure x.2, hx⟩
    have h2 : ∀ᶠ q in l, ∀ x ∈ {x : M₀.1 | (x : V) ∈ K₀ ∪ K₁}, ∀ i ≤ k,
        ‖iteratedFDeriv ℝ i (fun y => (Ψ q ∘ Φ) y - y) x‖ < ε x := by
      refine eventually_forall_of_isCompact (p := fun z : P × M₀.1 => ∀ i ≤ k,
        ‖iteratedFDeriv ℝ i (fun y => (Ψ z.1 ∘ Φ) y - y) z.2‖ < ε z.2) hC fun x _ =>
        (eventually_all_finite (Set.finite_le_nat k)).2 fun i hi => ?_
      have h3 : TendstoJets ⊤ l (fun q y => (Ψ q ∘ Φ) y - y) (fun y => Φ y - y) x :=
        TendstoJets.comp (f' := fun _ w => w.1 - w.2) (g' := fun w : V × V => w.1 - w.2)
          (.const (by fun_prop) _) ((TendstoJets.comp (hΨ.tendstoJets (Φ x))
            (.const hΦ.contDiff x)).prodMk (.const contDiff_id (x : V)))
      exact ((h3.tendsto i le_top).norm.comp (tendsto_fst.prodMk
        (continuous_subtype_val.continuousAt.tendsto.comp tendsto_snd))).eventually_lt
        (hε.continuousAt.tendsto.comp tendsto_snd) (hΦε x i hi)
    filter_upwards [h2] with q hq x i hi
    by_cases hx : (x : V) ∈ K₀ ∪ K₁
    · exact hq x hx i hi
    · have hxK : Φ x ∉ K₁ := by
        rw [hΦ₀ x fun h => hx (.inl h)]
        exact fun h => hx (.inr h)
      have : (fun y => (Ψ q ∘ Φ) y - y) =ᶠ[𝓝 (x : V)] fun y => Φ y - y := by
        filter_upwards [hΦ.contDiff.continuous.continuousAt.preimage_mem_nhds
          (hK₁.isClosed.isOpen_compl.mem_nhds hxK)] with y hy
        rw [Function.comp_apply, hΨ.apply_eq q _ hy]
      rw [(this.iteratedFDeriv ℝ i).eq_of_nhds]
      exact hΦε x i hi
  filter_upwards [hΨM, h1, h2, hΨ.eventually_isAmbient hU hK₁ hKU₁] with q hq h1 h2 hΨq
  refine ⟨Ψ q ∘ Φ, interior L', hΨq.comp hΦ, h2, isOpen_interior, hKL', ?_⟩
  have hyO (y : V) (hy : Ψ q y ∈ interior L') : y ∈ O := by
    refine (hLO (interior_subset ?_)).1
    by_contra hyL
    by_cases hyK : y ∈ K₁
    · exact h1 y ⟨hyK, hyL⟩ (interior_subset hy)
    · rw [hΨ.apply_eq q y hyK] at hy
      exact hyL (hLL' (interior_subset hy))
  ext y
  constructor
  · rintro ⟨hy, hyL⟩
    obtain ⟨⟨n, hn, rfl⟩, -⟩ := hq.le ⟨hy, interior_subset (hLL' (interior_subset hyL))⟩
    obtain ⟨⟨m, hm, rfl⟩, -⟩ := hNO.le ⟨hn, hyO n hyL⟩
    exact ⟨⟨m, hm, rfl⟩, hyL⟩
  · rintro ⟨⟨m, hm, rfl⟩, hyL⟩
    refine ⟨(hq.ge ⟨⟨Φ m, (hNO.ge ⟨⟨m, hm, rfl⟩, hyO _ hyL⟩).1, rfl⟩,
      interior_subset (hLL' (interior_subset hyL))⟩).1, hyL⟩

/-- These neighbourhoods are open in the space of submanifolds. -/
theorem isOpen_pushNhd [FiniteDimensional ℝ V] (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hε : Continuous ε) : IsOpen (X := SubmanifoldSpace U d) (pushNhd M₀ K k ε) := by
  intro N hN
  let I := {i : Set V × ℕ × ℝ // IsCompact i.1 ∧ i.1 ⊆ U ∧ 0 < i.2.2}
  have : Nonempty I := ⟨⟨(∅, 0, 1), isCompact_empty, empty_subset U, one_pos⟩⟩
  let S (i : I) : Set (ClosedSubmanifold U d) := N.basicNhd i.1.1 i.1.2.1 fun _ => i.1.2.2
  have hS : Directed (· ≥ ·) S := fun i j =>
    ⟨⟨(i.1.1 ∪ j.1.1, max i.1.2.1 j.1.2.1, min i.1.2.2 j.1.2.2), i.2.1.union j.2.1,
      union_subset i.2.2.1 j.2.2.1, lt_min i.2.2.2 j.2.2.2⟩,
      ClosedSubmanifold.basicNhd_mono subset_union_left (le_max_left _ _)
        fun _ => min_le_left _ _,
      ClosedSubmanifold.basicNhd_mono subset_union_right (le_max_right _ _)
        fun _ => min_le_right _ _⟩
  have hl : ∀ᶠ N' in ⨅ i, 𝓟 (S i), N' ∈ pushNhd M₀ K k ε :=
    eventually_mem_pushNhd (M := id) hU hK hKU hε hN fun y hy =>
      tendstoAt_of_basicNhd hU (fun K' k' δ hK' hKU' hδ =>
        mem_iInf_of_mem (⟨(K', k', δ), hK', hKU', hδ⟩ : I) (mem_principal_self _)) hy
  obtain ⟨i, -, hi⟩ := (hasBasis_iInf_principal hS).mem_iff.1 hl
  exact ⟨i.1.1, i.1.2.1, fun _ => i.1.2.2, i.2.1, i.2.2.1, continuous_const, fun _ => i.2.2.2, hi⟩

/-- **The continuous maps to the space of submanifolds** of an open set `U` of a finite-dimensional
space are the continuous families of submanifolds with control of all derivatives. -/
theorem continuous_iff_isContinuousFamily [TopologicalSpace P] [FiniteDimensional ℝ V]
    (hU : IsOpen U) {F : P → SubmanifoldSpace U d} :
    Continuous F ↔ IsContinuousFamily ⊤ d U fun p => (F p).1 := by
  refine ⟨fun h => isContinuousFamily_of_tendstoAt (fun p => (F p).2) fun p x hx =>
    tendstoAt_of_basicNhd hU (fun K k δ hK hKU hδ => ?_) hx, fun h => ⟨fun s hs => ?_⟩⟩
  · filter_upwards [((isOpen_pushNhd hU hK hKU continuous_const).preimage h).mem_nhds
      (self_mem_pushNhd (M₀ := F p) (k := k) fun _ => hδ)] with q hq
    exact pushNhd_subset_basicNhd hq
  · refine isOpen_iff_mem_nhds.2 fun p hp => ?_
    obtain ⟨K, k, ε, hK, hKU, hε, hpos, hsub⟩ := hs _ hp
    filter_upwards [eventually_mem_pushNhd hU hK hKU hε (self_mem_pushNhd (k := k) hpos)
      fun y hy => h.tendstoAt p hy] with q hq
    exact hsub (pushNhd_subset_basicNhd hq)

end Published2.ManifoldSpace
