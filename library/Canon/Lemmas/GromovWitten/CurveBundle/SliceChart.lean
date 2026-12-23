/-
The orbifold chart of a slice in a model family, with the classes of isomorphisms.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.GermChart
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Slice

/-!
# Charts of slices, with the classes of isomorphisms

The chart of `exists_orbifoldChart_of_slice` with its group: an isomorphism between two curves of
the slice moves the first point to the second by its class, every class occurs at every point, and
isomorphisms of one class are equal.

## Main results

* `StableMappingClass.Moduli.exists_sliceChart_cls`.
-/

open Set Filter Topology Function

noncomputable section

namespace StableMappingClass.Moduli

variable {g n d m : ℕ}

/-- **The chart of a slice.**  Besides the chart, centred at the class of `D 0` and with the
automorphism groups as stabilisers, there are the map `σ` of its domain into the base of the
family, which lifts the chart, and a holomorphic lift of the family near `0` into the chart. -/
theorem exists_sliceChart_cls [T2Space (StableNodalCurve.Moduli g n)] {G : Type}
    [Group G] [Finite G] {D : (Fin m → ℂ) → StableNodalCurve g n} {U : Set (Fin m → ℂ)}
    (hU : IsOpen U) (h0U : 0 ∈ U)
    (hcont : ContinuousOn (fun w => StableNodalCurve.Moduli.mk (D w)) U)
    (hnhds : ∀ V ∈ 𝓝 (0 : Fin m → ℂ),
      (fun w => StableNodalCurve.Moduli.mk (D w)) '' V ∈ 𝓝 (StableNodalCurve.Moduli.mk (D 0)))
    (cls : ∀ {w w' : Fin m → ℂ}, RiemannSurface.Biholomorph (D w).carrier (D w').carrier → G)
    (hcls : ∀ w ∈ U, ∀ w' ∈ U, ∀ w'' ∈ U, ∀ e e', IsNodalIso (D w) (D w') e →
      IsNodalIso (D w') (D w'') e' → cls (biholTrans e e') = cls e' * cls e)
    (ι : (Fin d → ℂ) →L[ℂ] (Fin m → ℂ))
    (hrigid : ∀ s s', ι s ∈ U → ι s' ∈ U → ∀ e, IsNodalIso (D (ι s)) (D (ι s')) e → cls e = 1 →
      s = s')
    (hfree : ∀ s, ι s ∈ U → ∀ e, IsNodalIso (D (ι s)) (D (ι s)) e → cls e = 1 →
      e.toEquiv = Equiv.refl _)
    {π : (Fin m → ℂ) → Fin d → ℂ} (hπd : DifferentiableOn ℂ π U) (hπ0 : π 0 = 0)
    (hπ : ∀ w ∈ U, ι (π w) ∈ U → ∃ e, IsNodalIso (D w) (D (ι (π w))) e ∧ cls e = 1)
    (hπι : ∀ s, ι s ∈ U → π (ι s) = s)
    {T : G → (Fin d → ℂ) → Fin m → ℂ} (hTd : ∀ γ, DifferentiableOn ℂ (T γ) (ι ⁻¹' U))
    (hT0 : ∀ γ, T γ 0 = 0)
    (hT : ∀ γ s, ι s ∈ U → T γ s ∈ U → ∃ e, IsNodalIso (D (ι s)) (D (T γ s)) e ∧ cls e = γ) :
    ∃ (c : OrbifoldChart d (StableNodalCurve.Moduli g n)) (σ : (Fin d → ℂ) → Fin m → ℂ)
      (O : Set (Fin m → ℂ)) (lift : (Fin m → ℂ) → Fin d → ℂ),
      c.toFun 0 = StableNodalCurve.Moduli.mk (D 0) ∧
      (∀ v ∈ c.source, ∀ C', StableNodalCurve.Moduli.mk C' = c.toFun v →
        Nat.card (automorphisms C') = c.stabilizerCard v) ∧
      (σ 0 = 0 ∧ DifferentiableOn ℂ σ c.source ∧ MapsTo σ c.source U ∧
        (∀ v ∈ c.source, c.toFun v = StableNodalCurve.Moduli.mk (D (σ v)))) ∧
      (∃ e : OpenPartialHomeomorph (Fin d → ℂ) (Fin d → ℂ),
        c.source ⊆ e.target ∧ σ = ι ∘ e.symm) ∧
      (IsOpen O ∧ 0 ∈ O ∧ O ⊆ U ∧ lift 0 = 0 ∧ DifferentiableOn ℂ lift O ∧
        MapsTo lift O c.source ∧
        (∀ w ∈ O, c.toFun (lift w) = StableNodalCurve.Moduli.mk (D w)) ∧
        (∀ w ∈ O, σ (lift w) = ι (π w)) ∧
        ∀ v ∈ c.source, σ v ∈ O ∧ lift (σ v) = v) ∧
      ∃ ρ : c.G ≃* G,
        (∀ v ∈ c.source, ∀ v' ∈ c.source, ∀ e, IsNodalIso (D (σ v)) (D (σ v')) e →
          c.act (ρ.symm (cls e)) v = v') ∧
        (∀ γ, ∀ v ∈ c.source, ∃ e, IsNodalIso (D (σ v)) (D (σ (c.act γ v))) e ∧ cls e = ρ γ) ∧
        ∀ v ∈ c.source, ∀ v' ∈ c.source, ∀ e e', IsNodalIso (D (σ v)) (D (σ v')) e →
          IsNodalIso (D (σ v)) (D (σ v')) e' → cls e = cls e' → e = e' := by
  classical
  -- classes of identities and inverses
  have hcls1 : ∀ w ∈ U, cls (biholRefl (D w).carrier) = 1 := fun w hw => by
    have h := hcls w hw w hw w hw _ _ (isNodalIso_refl (D w)) (isNodalIso_refl (D w))
    rwa [show biholTrans (biholRefl (D w).carrier) (biholRefl (D w).carrier) = biholRefl _ from
      biholomorph_toEquiv_injective rfl, left_eq_mul] at h
  have hclsSymm : ∀ w ∈ U, ∀ w' ∈ U, ∀ e, IsNodalIso (D w) (D w') e →
      cls (biholSymm e) = (cls e)⁻¹ := fun w hw w' hw' e he => by
    have h := hcls w hw w' hw' w hw _ _ he he.symm
    rw [show biholTrans e (biholSymm e) = biholRefl _ from
      biholomorph_toEquiv_injective e.toEquiv.self_trans_symm, hcls1 w hw] at h
    exact eq_inv_of_mul_eq_one_left h.symm
  -- two isomorphisms of one class between points of the slice have the same source or target
  have huniq : ∀ s s', ι s ∈ U → ι s' ∈ U → ∀ w ∈ U, ∀ e e', IsNodalIso (D w) (D (ι s)) e →
      IsNodalIso (D w) (D (ι s')) e' → cls e = cls e' → s = s' := by
    intro s s' hs hs' w hw e e' he he' h
    refine hrigid s s' hs hs' _ (he.symm.trans he') ?_
    rw [hcls _ hs w hw _ hs' _ _ he.symm he', hclsSymm w hw _ hs e he, h, mul_inv_cancel]
  -- the range on which all maps stay in `U`
  obtain ⟨α, hα⟩ : ∃ α : G → (Fin d → ℂ) → Fin d → ℂ, α = fun γ s => π (T γ s) := ⟨_, rfl⟩
  obtain ⟨V, hVdef⟩ : ∃ V : Set (Fin d → ℂ),
      V = {s | ι s ∈ U ∧ ∀ γ, T γ s ∈ U ∧ ι (π (T γ s)) ∈ U} := ⟨_, rfl⟩
  have hιU : IsOpen (ι ⁻¹' U) := hU.preimage ι.continuous
  have hVo : IsOpen V := by
    have hpre : ∀ γ, IsOpen (ι ⁻¹' U ∩ T γ ⁻¹' (U ∩ π ⁻¹' (ι ⁻¹' U))) := fun γ =>
      (hTd γ).continuousOn.isOpen_inter_preimage hιU
        (hπd.continuousOn.isOpen_inter_preimage hU hιU)
    have : V = ι ⁻¹' U ∩ ⋂ γ, (ι ⁻¹' U ∩ T γ ⁻¹' (U ∩ π ⁻¹' (ι ⁻¹' U))) := by
      ext s
      simp only [hVdef, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter]
      exact ⟨fun h => ⟨h.1, fun γ => ⟨h.1, h.2 γ⟩⟩, fun h => ⟨h.1, fun γ => (h.2 γ).2⟩⟩
    rw [this]
    exact hιU.inter (isOpen_iInter_of_finite hpre)
  have hV : ∀ s ∈ V, ι s ∈ U ∧ ∀ γ, T γ s ∈ U ∧ ι (α γ s) ∈ U := fun s hs => by
    simpa [hVdef, hα] using hs
  have h0V : (0 : Fin d → ℂ) ∈ V := by simp [hVdef, hT0, hπ0, h0U]
  have hiso : ∀ γ, ∀ s ∈ V, ∃ e, IsNodalIso (D (ι s)) (D (ι (α γ s))) e ∧ cls e = γ := by
    intro γ s hs
    obtain ⟨hsU, hs'⟩ := hV s hs
    obtain ⟨e, he, hec⟩ := hT γ s hsU (hs' γ).1
    obtain ⟨e', he', hec'⟩ := hπ _ (hs' γ).1 (by simpa [hα] using (hs' γ).2)
    subst hα
    refine ⟨biholTrans e e', he.trans he', ?_⟩
    rw [hcls _ hsU _ (hs' γ).1 _ (hs' γ).2 _ _ he he', hec, hec', one_mul]
  have hαd : ∀ γ, DifferentiableOn ℂ (α γ) V := fun γ => hα ▸
    hπd.comp ((hTd γ).mono fun s hs => (hV s hs).1) fun s hs => ((hV s hs).2 γ).1
  have hα0 : ∀ γ, α γ 0 = 0 := fun γ => by simp [hα, hT0, hπ0]
  have hα1 : ∀ s ∈ V, α 1 s = s := fun s hs => by
    obtain ⟨e, he, hec⟩ := hiso 1 s hs
    exact (hrigid s _ (hV s hs).1 ((hV s hs).2 1).2 e he hec).symm
  have hmul : ∀ γ δ, ∀ᶠ s in 𝓝 0, α (γ * δ) s = α γ (α δ s) := by
    intro γ δ
    have h : ∀ᶠ s in 𝓝 (0 : Fin d → ℂ), s ∈ V ∧ α δ s ∈ V := by
      refine (hVo.eventually_mem h0V).and ?_
      have hc := ((hαd δ).continuousOn.continuousAt (hVo.mem_nhds h0V)).tendsto
      rw [hα0] at hc
      exact hc.eventually (hVo.eventually_mem h0V)
    filter_upwards [h] with s ⟨hs, hs'⟩
    obtain ⟨e, he, hec⟩ := hiso δ s hs
    obtain ⟨e', he', hec'⟩ := hiso γ _ hs'
    obtain ⟨e'', he'', hec''⟩ := hiso (γ * δ) s hs
    refine huniq _ _ ((hV s hs).2 _).2 ((hV _ hs').2 _).2 _ (hV s hs).1 _ _ he'' (he.trans he') ?_
    rw [hcls _ (hV s hs).1 _ ((hV s hs).2 δ).2 _ ((hV _ hs').2 γ).2 _ _ he he', hec, hec', hec'']
  obtain ⟨q, hq⟩ : ∃ q : (Fin d → ℂ) → StableNodalCurve.Moduli g n,
      q = fun s => StableNodalCurve.Moduli.mk (D (ι s)) := ⟨_, rfl⟩
  have hqc : ContinuousOn q V := hq ▸
    hcont.comp ι.continuous.continuousOn fun s hs => (hV s hs).1
  have hfib : ∀ s ∈ V, ∀ s' ∈ V, q s = q s' ↔ ∃ γ, α γ s = s' := by
    intro s hs s' hs'
    simp only [hq, mk_eq_mk_iff]
    constructor
    · rintro ⟨e, he⟩
      obtain ⟨e', he', hec'⟩ := hiso (cls e) s hs
      exact ⟨cls e, huniq _ _ ((hV s hs).2 _).2 (hV s' hs').1 _ (hV s hs).1 e' e he' he hec'⟩
    · rintro ⟨γ, rfl⟩
      obtain ⟨e, he, -⟩ := hiso γ s hs
      exact ⟨e, he⟩
  have hnhds' : ∀ W ∈ 𝓝 (0 : Fin d → ℂ), q '' W ∈ 𝓝 (q 0) := by
    intro W hW
    have hpre : U ∩ π ⁻¹' (W ∩ ι ⁻¹' U) ∈ 𝓝 (0 : Fin m → ℂ) := by
      refine inter_mem (hU.mem_nhds h0U)
        ((hπd.continuousOn.continuousAt (hU.mem_nhds h0U)).preimage_mem_nhds ?_)
      rw [hπ0]
      exact inter_mem hW (hιU.mem_nhds (by simpa using h0U))
    simp only [hq, map_zero]
    refine mem_of_superset (hnhds _ hpre) ?_
    rintro _ ⟨w, ⟨hwU, hwW, hwι⟩, rfl⟩
    obtain ⟨e, he, -⟩ := hπ w hwU hwι
    exact ⟨π w, hwW, (mk_eq_mk_iff.2 ⟨e, he⟩).symm⟩
  obtain ⟨c, e, hct, hcV, he0, he0s, hcq, hed, ⟨N, hNo, h0N, hNd, hcN⟩, ρ, hρ⟩ :=
    exists_germChart hVo h0V hα0 hαd hα1 hmul hqc hfib hnhds'
  have he0' : e.symm 0 = 0 := by
    have := e.left_inv he0s
    rwa [he0] at this
  have hmemV : ∀ v ∈ c.source, e.symm v ∈ V := fun v hv => hcV (mem_image_of_mem _ hv)
  have hρ' : ∀ γ, ∀ v ∈ c.source, c.act γ v = v ↔ α (ρ γ) (e.symm v) = e.symm v := fun γ v hv =>
    ⟨fun h => by rw [← hρ γ v hv, h], fun h =>
      e.symm.injOn (hct (c.act_mem γ v hv)) (hct hv) ((hρ γ v hv).trans h)⟩
  refine ⟨c, ι ∘ e.symm, (U ∩ π ⁻¹' (ι ⁻¹' U ∩ (N ∩ e.source ∩ e ⁻¹' c.source))),
    e ∘ π, by simp [hcq, hq, he0'], ?_,
    ⟨by simp [he0'], ι.differentiable.comp_differentiableOn hed,
      fun v hv => (hV _ (hmemV v hv)).1, fun v _ => by simp [hcq, hq]⟩,
    ⟨e, hct, rfl⟩, ⟨?_, ?_, inter_subset_left, by simp [hπ0, he0], ?_, ?_, ?_, ?_, ?_⟩, ρ, ?_, ?_,
    ?_⟩
  · intro v hv C' hC'
    obtain ⟨hsU, -⟩ := hV _ (hmemV v hv)
    simp only [hcq, hq, comp_apply, mk_eq_mk_iff] at hC'
    obtain ⟨f, hf⟩ := hC'
    rw [show c.stabilizerCard v = Nat.card {γ : G // α γ (e.symm v) = e.symm v} from
      Nat.card_congr (ρ.toEquiv.subtypeEquiv fun γ => hρ' γ v hv)]
    refine Eq.trans ?_ (Nat.card_congr ?_ : Nat.card (automorphisms (D (ι (e.symm v)))) = _)
    · refine Nat.card_congr (Equiv.subtypeEquiv f.toEquiv.permCongr fun σ => ⟨?_, ?_⟩)
      · rintro ⟨a, ha, rfl⟩
        exact ⟨_, hf.symm.trans (ha.trans hf), rfl⟩
      · rintro ⟨a, ha, hσ⟩
        refine ⟨_, hf.trans (ha.trans hf.symm), ?_⟩
        ext x
        simp [biholTrans, biholSymm, hσ, Equiv.permCongr_apply]
    · set s := e.symm v with hs
      have hmem : ∀ a, IsNodalIso (D (ι s)) (D (ι s)) a → α (cls a) s = s := fun a ha => by
        obtain ⟨e', he', hec'⟩ := hiso (cls a) s (hmemV v hv)
        exact huniq _ _ ((hV _ (hmemV v hv)).2 _).2 hsU _ hsU e' a he' ha hec'
      refine Equiv.ofBijective
        (fun a => ⟨cls a.2.choose, hmem _ a.2.choose_spec.1⟩) ⟨fun a b hab => ?_, ?_⟩
      · obtain ⟨ha, ha'⟩ := a.2.choose_spec
        obtain ⟨hb, hb'⟩ := b.2.choose_spec
        have hid := hfree s hsU _ (ha.trans hb.symm) (by
          rw [hcls _ hsU _ hsU _ hsU _ _ ha hb.symm, hclsSymm _ hsU _ hsU _ hb,
            show cls a.2.choose = cls b.2.choose from congrArg Subtype.val hab, inv_mul_cancel])
        apply Subtype.ext
        rw [← ha', ← hb']
        ext x
        have := Equiv.ext_iff.1 hid x
        exact (b.2.choose.toEquiv.symm_apply_eq).1 this
      · rintro ⟨γ, hγ⟩
        have h := hiso γ s (hmemV v hv)
        rw [hγ] at h
        obtain ⟨a, ha, hac⟩ := h
        refine ⟨⟨_, a, ha, rfl⟩, Subtype.ext ?_⟩
        set b : automorphisms (D (ι s)) := ⟨_, a, ha, rfl⟩
        obtain ⟨hb, hb'⟩ := b.2.choose_spec
        show cls b.2.choose = γ
        rw [biholomorph_toEquiv_injective hb']
        exact hac
  · exact hπd.continuousOn.isOpen_inter_preimage hU (hιU.inter
      ((e.continuousOn.mono inter_subset_right).isOpen_inter_preimage
        (hNo.inter e.open_source) c.isOpen_source))
  · refine ⟨h0U, ?_⟩
    rw [mem_preimage, hπ0]
    exact ⟨by simpa using h0U, ⟨h0N, he0s⟩, by
      rw [mem_preimage, he0]; exact c.zero_mem⟩
  · exact hNd.comp (hπd.mono inter_subset_left) fun w hw => hw.2.2.1.1
  · exact fun w hw => hw.2.2.2
  · rintro w ⟨hwU, hwι, ⟨-, hws⟩, -⟩
    obtain ⟨f, hf, -⟩ := hπ w hwU hwι
    simp only [hcq, comp_apply, e.left_inv hws, hq]
    exact (mk_eq_mk_iff.2 ⟨f, hf⟩).symm
  · rintro w ⟨-, -, ⟨-, hws⟩, -⟩
    simp only [comp_apply, e.left_inv hws]
  · intro v hv
    obtain ⟨hsU, -⟩ := hV _ (hmemV v hv)
    have hvt := hct hv
    simp only [comp_apply, mem_inter_iff, mem_preimage, hπι _ hsU, e.right_inv hvt]
    exact ⟨⟨hsU, hsU, ⟨hcN (mem_image_of_mem _ hv), e.map_target hvt⟩, hv⟩, trivial⟩
  · intro v hv v' hv' a ha
    obtain ⟨a', ha', hac⟩ := hiso (cls a) _ (hmemV v hv)
    have h := huniq _ _ ((hV _ (hmemV v hv)).2 _).2 (hV _ (hmemV v' hv')).1 _ (hV _ (hmemV v hv)).1
      a' a ha' ha hac
    refine e.symm.injOn (hct (c.act_mem _ v hv)) (hct hv') ?_
    rw [hρ _ v hv, ρ.apply_symm_apply, h]
  · intro γ v hv
    have h := hiso (ρ γ) _ (hmemV v hv)
    rwa [← hρ γ v hv] at h
  · intro v hv v' hv' a a' ha ha' h
    have hv₁ := (hV _ (hmemV v hv)).1
    have hv₂ := (hV _ (hmemV v' hv')).1
    have hid := hfree _ hv₁ _ (ha.trans ha'.symm) (by
      rw [hcls _ hv₁ _ hv₂ _ hv₁ _ _ ha ha'.symm, hclsSymm _ hv₁ _ hv₂ _ ha', h, inv_mul_cancel])
    refine biholomorph_toEquiv_injective (Equiv.ext fun x => ?_)
    exact (a'.toEquiv.symm_apply_eq).1 (Equiv.ext_iff.1 hid x)

end StableMappingClass.Moduli
