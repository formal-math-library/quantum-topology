/-
Carrying the heights of a link from one system of curves to another one.
-/
import Canon.Lemmas.FurtherTheory.RogerYang.CurveLift
import Canon.Lemmas.FurtherTheory.RogerYang.Flip

/-!
# Curves that agree outside a set

Two systems of curves on a surface agree outside a closed set `D` if each runs along the other
there.  The heights of a link over one of them then are heights over the other one outside `D`.

## Main definitions and results

* `FurtherTheory.RogerYang.RunsAlong D K K'`: off `D` the curves `K` run along the curves `K'`.
* `FurtherTheory.RogerYang.AgreeOff D K K'`: off `D` each runs along the other one.
* `FurtherTheory.RogerYang.heightsOver K H x`: the heights of the strands over a point.
* `FurtherTheory.RogerYang.IsLift.exists_transport`: heights carried from `K'` to `K`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein Skein.KRel Skein.RogerYang

noncomputable section

namespace FurtherTheory.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar} {n m n' m' n'' m'' : ℕ} {K : Fin n ⊕ Fin m → ℝ → Sbar}
  {K' : Fin n' ⊕ Fin m' → ℝ → Sbar} {K'' : Fin n'' ⊕ Fin m'' → ℝ → Sbar}
  {H' : Fin n' ⊕ Fin m' → ℝ → ℝ} {D : Set Sbar} {r : ℝ}

/-- An immersed curve leaves every finite set of points. -/
theorem IsShadow.frequently_notMem [T1Space Sbar] (hK : IsShadow V K) {F : Set Sbar}
    (hF : F.Finite) {κ : Fin n ⊕ Fin m} {t : ℝ} (ht : t ∈ coreDom (n := n) (m := m) κ) :
    ∃ᶠ s in 𝓝[coreDom (n := n) (m := m) κ] t, K κ s ∉ F := by
  intro h
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 h
  have hJ : IsPreconnected (Metric.ball t ε ∩ coreDom (n := n) (m := m) κ) :=
    ((convex_ball t ε).inter (convex_coreDom κ)).isPreconnected
  obtain ⟨y, -, hy⟩ := hJ.eqOn_const_of_mapsTo hF.isDiscrete
    ((hK.contMDiffOn κ).continuousOn.mono inter_subset_right) (fun s hs => not_not.1 (hb hs))
    ⟨K κ t, not_not.1 (hb ⟨Metric.mem_ball_self hε, ht⟩)⟩
  have hc : K κ =ᶠ[𝓝[coreDom (n := n) (m := m) κ] t] fun _ => y :=
    Filter.mem_of_superset (Metric.mem_nhdsWithin_iff.2 ⟨ε, hε, fun s hs => hs⟩) fun s hs => hy hs
  exact hK.mfderivWithin_ne ht ((hc.mfderivWithin_eq_of_mem (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2) ht).trans
    mfderivWithin_const)

/-- Being parameters of one point is a closed condition. -/
theorem sameParam_of_frequently {κ₁ κ₂ : Fin n ⊕ Fin m} {l : Filter ℝ} {τ₁ τ₂ : ℝ → ℝ} {t₁ t₂ : ℝ}
    (h₁ : Tendsto τ₁ l (𝓝 t₁)) (h₂ : Tendsto τ₂ l (𝓝 t₂))
    (h : ∃ᶠ s in l, SameParam κ₁ κ₂ (τ₁ s) (τ₂ s)) : SameParam κ₁ κ₂ t₁ t₂ := by
  obtain ⟨s, rfl, -⟩ := h.exists
  have h3 : Tendsto (fun s => τ₂ s - τ₁ s) l (𝓝 (t₂ - t₁)) := h₂.sub h₁
  by_cases hl : κ₁.isLeft
  · have hc : IsClosed (range ((↑) : ℤ → ℝ)) := Int.isClosedEmbedding_coe_real.isClosed_range
    obtain ⟨z, hz⟩ := hc.mem_of_frequently_of_tendsto (h.mono fun s hs => by
      obtain ⟨-, h4 | ⟨-, z, hz⟩⟩ := hs
      · exact ⟨0, by simp [h4]⟩
      · exact ⟨z, by rw [hz]; ring⟩) h3
    exact ⟨rfl, .inr ⟨hl, z, by rw [hz]; ring⟩⟩
  · have h4 : t₂ - t₁ ∈ ({0} : Set ℝ) := isClosed_singleton.mem_of_frequently_of_tendsto
      (h.mono fun s hs => by
        obtain ⟨-, h4 | ⟨h4, -⟩⟩ := hs
        · exact sub_eq_zero.2 h4.symm
        · exact absurd h4 hl) h3
    exact ⟨rfl, .inl (sub_eq_zero.1 h4).symm⟩

/-- Near the parameter `t` the curve `κ` of `K` is the curve `κ'` of `K'` after the smooth change
`τ` of the parameter. -/
def IsPiece (K : Fin n ⊕ Fin m → ℝ → Sbar) (K' : Fin n' ⊕ Fin m' → ℝ → Sbar) (κ : Fin n ⊕ Fin m)
    (t : ℝ) (κ' : Fin n' ⊕ Fin m') (τ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ τ ∧ ∀ᶠ s in 𝓝[coreDom (n := n) (m := m) κ] t,
    τ s ∈ coreDom (n := n') (m := m') κ' ∧ K κ s = K' κ' (τ s)

/-- Off `D` the curves `K` run along the curves `K'`: near every parameter they are curves of `K'`
after a smooth change of the parameter. -/
def RunsAlong (D : Set Sbar) (K : Fin n ⊕ Fin m → ℝ → Sbar) (K' : Fin n' ⊕ Fin m' → ℝ → Sbar) :
    Prop :=
  ∀ κ, ∀ t ∈ coreDom (n := n) (m := m) κ, K κ t ∉ D → ∃ κ' τ, IsPiece K K' κ t κ' τ

/-- Outside `D` the curves `K` and `K'` are the same up to changes of the parameters. -/
def AgreeOff (D : Set Sbar) (K : Fin n ⊕ Fin m → ℝ → Sbar) (K' : Fin n' ⊕ Fin m' → ℝ → Sbar) :
    Prop :=
  RunsAlong D K K' ∧ RunsAlong D K' K

/-- The heights of the strands over the point `x`. -/
def heightsOver (K : Fin n ⊕ Fin m → ℝ → Sbar) (H : Fin n ⊕ Fin m → ℝ → ℝ) (x : Sbar) : Set ℝ :=
  {z | ∃ κ, ∃ t ∈ coreDom (n := n) (m := m) κ, K κ t = x ∧ H κ t = z}

section Piece

variable {κ : Fin n ⊕ Fin m} {t : ℝ} {κ' κ₁ κ₂ : Fin n' ⊕ Fin m'} {κ'' : Fin n'' ⊕ Fin m''}
  {σ τ τ₁ τ₂ : ℝ → ℝ}

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
theorem isPiece_id (K : Fin n ⊕ Fin m → ℝ → Sbar) (κ : Fin n ⊕ Fin m) (t : ℝ) :
    IsPiece K K κ t κ id :=
  ⟨contDiff_id, eventually_mem_nhdsWithin.mono fun _ hs => ⟨hs, rfl⟩⟩

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
theorem IsPiece.eventually (h : IsPiece K K' κ t κ' τ) :
    ∀ᶠ s in 𝓝[coreDom (n := n) (m := m) κ] t, IsPiece K K' κ s κ' τ :=
  (eventually_eventually_nhdsWithin.2 h.2).mono fun _ hs => ⟨h.1, hs⟩

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
theorem IsPiece.apply (h : IsPiece K K' κ t κ' τ) (ht : t ∈ coreDom (n := n) (m := m) κ) :
    τ t ∈ coreDom (n := n') (m := m') κ' ∧ K κ t = K' κ' (τ t) :=
  h.2.self_of_nhdsWithin ht

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
theorem IsPiece.comp (h : IsPiece K K' κ t κ' τ) (h' : IsPiece K' K'' κ' (τ t) κ'' σ) :
    IsPiece K K'' κ t κ'' (σ ∘ τ) := by
  have h1 : Tendsto τ (𝓝[coreDom (n := n) (m := m) κ] t)
      (𝓝[coreDom (n := n') (m := m') κ'] (τ t)) :=
    tendsto_nhdsWithin_iff.2 ⟨h.1.continuous.continuousWithinAt, h.2.mono fun _ hs => hs.1⟩
  exact ⟨h'.1.comp h.1, (h.2.and (h1.eventually h'.2)).mono fun s hs =>
    ⟨hs.2.1, hs.1.2.trans hs.2.2⟩⟩

/-- A piece seen from another parameter of the same point of the curve. -/
theorem IsPiece.exists_of_sameParam (hK : IsShadow V K) (h : IsPiece K K' κ t κ' τ)
    {κ₀ : Fin n ⊕ Fin m} {t₀ : ℝ} (hs : SameParam κ κ₀ t t₀) :
    ∃ σ, IsPiece K K' κ₀ t₀ κ' σ ∧ σ t₀ = τ t := by
  obtain ⟨rfl, rfl | ⟨hl, z, rfl⟩⟩ := hs
  · exact ⟨τ, h, rfl⟩
  · obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 hl
    have h1 : Tendsto (fun s : ℝ => s - z) (𝓝 (t + z)) (𝓝 t) := by
      simpa using (tendsto_id (α := ℝ) (x := 𝓝 (t + z))).sub_const (z : ℝ)
    refine ⟨fun s => τ (s - z), ⟨h.1.comp (contDiff_id.sub contDiff_const), ?_⟩, by simp⟩
    have h2 := h.2
    simp only [coreDom_inl, nhdsWithin_univ] at h2 ⊢
    filter_upwards [h1.eventually h2] with s hs
    have h3 := (hK.periodic i).int_mul z (s - z)
    rw [mul_one, sub_add_cancel] at h3
    exact ⟨hs.1, h3.trans hs.2⟩

/-- A curve that is a piece of `K'` in two ways is one at the same parameters. -/
theorem IsPiece.sameParam [T1Space Sbar] (hK : IsShadow V K) (hK' : (multiplePoints K').Finite)
    (ht : t ∈ coreDom (n := n) (m := m) κ) (h₁ : IsPiece K K' κ t κ₁ τ₁)
    (h₂ : IsPiece K K' κ t κ₂ τ₂) : SameParam κ₁ κ₂ (τ₁ t) (τ₂ t) :=
  sameParam_of_frequently h₁.1.continuous.continuousWithinAt h₂.1.continuous.continuousWithinAt
    (((hK.frequently_notMem hK' ht).and_eventually (h₁.2.and h₂.2)).mono
      fun _ ⟨h, a, b⟩ => by_contra fun hs => h ⟨κ₁, κ₂, _, a.1, _, b.1, a.2.symm, b.2.symm, hs⟩)

end Piece

open Classical in
/-- The heights `H'` over the curves `K'` as heights over the curves `K` that run along them. -/
def alongHeights (H' : Fin n' ⊕ Fin m' → ℝ → ℝ) (h : RunsAlong D K K') (κ : Fin n ⊕ Fin m)
    (t : ℝ) : ℝ :=
  if hs : t ∈ coreDom (n := n) (m := m) κ ∧ K κ t ∉ D then
    H' (h κ t hs.1 hs.2).choose ((h κ t hs.1 hs.2).choose_spec.choose t)
  else 0

/-- The heights along `K'` are the heights over `K'`. -/
theorem IsPiece.alongHeights_eq [T1Space Sbar] (hK : IsShadow V K)
    (hK' : (multiplePoints K').Finite) (h' : IsLift K' H' r) (h : RunsAlong D K K')
    {κ : Fin n ⊕ Fin m} {t : ℝ} (ht : t ∈ coreDom (n := n) (m := m) κ) (htD : K κ t ∉ D)
    {κ₁ : Fin n' ⊕ Fin m'} {τ₁ : ℝ → ℝ} (h₁ : IsPiece K K' κ t κ₁ τ₁) :
    alongHeights H' h κ t = H' κ₁ (τ₁ t) := by
  rw [alongHeights, dif_pos ⟨ht, htD⟩]
  exact h'.eq_of_sameParam ((h κ t ht htD).choose_spec.choose_spec.sameParam hK hK' ht h₁)

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
theorem IsLift.contDiffOn_coreDom (h' : IsLift K' H' r) (κ' : Fin n' ⊕ Fin m') :
    ContDiffOn ℝ ∞ (H' κ') (coreDom (n := n') (m := m') κ') := by
  cases κ'
  · exact (h'.contDiff _).contDiffOn
  · exact h'.contDiffOn _

/-- **Heights carried along curves.**  The curves `K` and `K'` agree off the closed set `D`.  Then
the heights of a lift of `K'`, together with fitting heights `P` in `D`, are a lift of `K`. -/
theorem IsLift.exists_transport [T1Space Sbar] (h' : IsLift K' H' r) (hK : IsShadow V K)
    (hK' : IsShadow V K') (hf : (multiplePoints K).Finite) (hf' : (multiplePoints K').Finite)
    (hD : IsClosed D) (h : RunsAlong D K K') (hr : RunsAlong D K' K) {P : Fin n ⊕ Fin m → ℝ → ℝ}
    (hP : ∀ κ, ∀ t ∈ coreDom (n := n) (m := m) κ, K κ t ∈ D →
      ContDiffWithinAt ℝ ∞ (P κ) (coreDom (n := n) (m := m) κ) t ∧
      ∀ᶠ s in 𝓝[coreDom (n := n) (m := m) κ] t, K κ s ∉ D →
        ∀ z ∈ heightsOver K' H' (K κ s), z = P κ s)
    (hper : ∀ i t, P (.inl i) (t + 1) = P (.inl i) t)
    (hsep : ∀ κ κ₂, ∀ t ∈ coreDom (n := n) (m := m) κ, ∀ t₂ ∈ coreDom (n := n) (m := m) κ₂,
      K κ t = K κ₂ t₂ → ¬SameParam κ κ₂ t t₂ → K κ t ∈ D → 2 * r < |P κ t - P κ₂ t₂|) :
    ∃ H, IsLift K H r ∧ (∀ κ t, K κ t ∈ D → H κ t = P κ t) ∧
      ∀ x ∉ D, heightsOver K H x = heightsOver K' H' x := by
  classical
  let H : Fin n ⊕ Fin m → ℝ → ℝ := fun κ t => if K κ t ∈ D then P κ t else alongHeights H' h κ t
  have hHD : ∀ κ t, K κ t ∈ D → H κ t = P κ t := fun κ t ht => if_pos ht
  have hH : ∀ {κ t}, t ∈ coreDom (n := n) (m := m) κ → K κ t ∉ D → ∀ {κ' τ},
      IsPiece K K' κ t κ' τ → H κ t = H' κ' (τ t) := fun ht htD _ _ hp =>
    (if_neg htD).trans (hp.alongHeights_eq hK hf' h' h ht htD)
  have hsm : ∀ κ, ContDiffOn ℝ ∞ (H κ) (coreDom (n := n) (m := m) κ) := by
    intro κ t ht
    by_cases htD : K κ t ∈ D
    · obtain ⟨h1, h2⟩ := hP κ t ht htD
      refine h1.congr_of_eventuallyEq ?_ (hHD κ t htD)
      filter_upwards [h2, self_mem_nhdsWithin] with s hs hsd
      by_cases hsD : K κ s ∈ D
      · exact hHD κ s hsD
      · obtain ⟨κ', τ, hp⟩ := h κ s hsd hsD
        rw [hH hsd hsD hp]
        exact hs hsD _ ⟨κ', τ s, (hp.apply hsd).1, (hp.apply hsd).2.symm, rfl⟩
    · obtain ⟨κ', τ, hp⟩ := h κ t ht htD
      have h1 : ContDiffWithinAt ℝ ∞ (H' κ' ∘ τ) (coreDom (n := n) (m := m) κ) t :=
        (h'.contDiffOn_coreDom κ' _ (hp.apply ht).1).comp_of_preimage_mem_nhdsWithin t
          hp.1.contDiffAt.contDiffWithinAt (hp.2.mono fun _ hs => hs.1)
      refine h1.congr_of_eventuallyEq ?_ (hH ht htD hp)
      filter_upwards [hp.eventually, self_mem_nhdsWithin,
        ((hK.contMDiffOn κ).continuousOn t ht).eventually (hD.isOpen_compl.mem_nhds htD)]
        with s hs hsd hsD
      exact hH hsd hsD hs
  refine ⟨H, ⟨h'.pos, fun i => contDiffOn_univ.1 (hsm (.inl i)), fun i t => ?_,
    fun j => hsm (.inr j), fun κ κ₂ t ht t₂ ht₂ e hs => ?_⟩, hHD, fun x hx => ?_⟩
  · by_cases htD : K (.inl i) t ∈ D
    · rw [hHD _ _ htD, hHD _ _ (by rwa [hK.periodic i t]), hper]
    · have hu : ∀ s, s ∈ coreDom (n := n) (m := m) (.inl i) := fun s => mem_univ s
      obtain ⟨κ', τ, hp⟩ := h (.inl i) t (hu t) htD
      obtain ⟨σ, hq, e⟩ := hp.exists_of_sameParam hK
        (κ₀ := .inl i) (t₀ := t + 1) ⟨rfl, .inr ⟨rfl, 1, by simp⟩⟩
      rw [hH (hu t) htD hp, hH (hu (t + 1)) (by rwa [hK.periodic i t]) hq, e]
  · by_cases htD : K κ t ∈ D
    · rw [hHD _ _ htD, hHD _ _ (e ▸ htD)]
      exact hsep κ κ₂ t ht t₂ ht₂ e hs htD
    · obtain ⟨κ', τ, a⟩ := h κ t ht htD
      obtain ⟨κ₂', τ₂, b⟩ := h κ₂ t₂ ht₂ (e ▸ htD)
      rw [hH ht htD a, hH ht₂ (e ▸ htD) b]
      refine h'.separated _ _ _ (a.apply ht).1 _ (b.apply ht₂).1
        ((a.apply ht).2.symm.trans (e.trans (b.apply ht₂).2)) fun hss => hs ?_
      obtain ⟨κ₃, σ, c⟩ := hr κ' (τ t) (a.apply ht).1 ((a.apply ht).2 ▸ htD)
      obtain ⟨σ₂, c₂, e₂⟩ := c.exists_of_sameParam hK' hss
      have h1 := (isPiece_id K κ t).sameParam hK hf ht (a.comp c)
      have h2 := (isPiece_id K κ₂ t₂).sameParam hK hf ht₂ (b.comp c₂)
      rw [Function.comp_apply, e₂] at h2
      exact h1.trans h2.symm
  · ext z
    constructor
    · rintro ⟨κ, t, ht, rfl, rfl⟩
      obtain ⟨κ', τ, a⟩ := h κ t ht hx
      exact ⟨κ', τ t, (a.apply ht).1, (a.apply ht).2.symm, (hH ht hx a).symm⟩
    · rintro ⟨κ', t, ht, rfl, rfl⟩
      obtain ⟨κ, σ, a⟩ := hr κ' t ht hx
      obtain ⟨κ'', τ, b⟩ := h κ (σ t) (a.apply ht).1 ((a.apply ht).2 ▸ hx)
      refine ⟨κ, σ t, (a.apply ht).1, (a.apply ht).2.symm, ?_⟩
      rw [hH (a.apply ht).1 ((a.apply ht).2 ▸ hx) b]
      exact (h'.eq_of_sameParam ((isPiece_id K' κ' t).sameParam hK' hf' ht (a.comp b))).symm

end FurtherTheory.RogerYang
