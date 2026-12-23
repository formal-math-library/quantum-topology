import Canon.Lemmas.HandleCalculus.Proofs.Morse.GeneralPosition.FamilyFlow
import Canon.Lemmas.HandleCalculus.Proofs.Morse.GeneralPosition.OrbitValues
import Canon.Lemmas.HandleCalculus.Proofs.Morse.GeneralPosition.Push
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Limits

/-!
# Removing the connections of small dimension from a family of pseudo-gradients

For a family of pseudo-gradients of one Morse function, parametrised by a bounded set of a space
`P` and linear in common charts at the critical points, one field supported in these charts can be
added so that no member has an orbit from a critical point of index `i` to one of index `j`
whenever `dim P + (n - i) ≤ n - j`.  The stable sets are pushed by rising critical value: the
pushes for one value lie above all the orbits that the lower ones need.  The pushes are small, so
members which increase other given functions keep doing so.

## Main results

* `exists_offset`: a small offset off finitely many small sets;
* `exists_add_forall_not_connected_of_flows`: the added field, where the changed members have
  flows;
* `exists_add_forall_not_connected`: the added field on a closed manifold.
-/

noncomputable section

open Set Filter Metric Function Module Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.GeneralPosition

/-- Off finitely many sets, each empty or of dimension below that of the space, there are
arbitrarily small vectors. -/
theorem exists_offset {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    {ι : Type*} [Finite ι] {B : ι → Set U}
    (hB : ∀ a, (B a).Nonempty → dimH (B a) < finrank ℝ U) {η : ℝ} (hη : 0 < η) :
    ∃ β : U, ‖β‖ < η ∧ ∀ a, β ∉ B a := by
  cases nonempty_fintype ι
  rcases Nat.eq_zero_or_pos (finrank ℝ U) with h0 | hpos
  · refine ⟨0, by simpa using hη, fun a ha => ?_⟩
    have := hB a ⟨0, ha⟩
    rw [h0, Nat.cast_zero] at this
    exact not_lt_zero this
  have hd : Dense (⋃ a ∈ (Finset.univ : Finset ι), B a)ᶜ := dense_compl_of_dimH_lt_finrank <| by
    have hlt : ∀ a, dimH (B a) < finrank ℝ U := fun a => by
      rcases (B a).eq_empty_or_nonempty with he | hne
      · rw [he, dimH_empty]
        exact_mod_cast hpos
      · exact hB a hne
    rw [← Finset.set_biUnion_coe, dimH_bUnion (Finset.countable_toSet _)]
    simp only [Finset.mem_coe, ← Finset.sup_eq_iSup]
    exact (Finset.sup_lt_iff (by rw [bot_eq_zero]; exact_mod_cast hpos)).2 fun a _ => hlt a
  obtain ⟨β, hβ, hβB⟩ := hd.inter_open_nonempty (ball 0 η) isOpen_ball ⟨0, mem_ball_self hη⟩
  exact ⟨β, mem_ball_zero_iff.1 hβ, fun a ha => hβB (mem_biUnion (Finset.mem_univ a) ha)⟩

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {f : M → ℝ}

/-- The points of a small sphere of the stable disc lie below the zero, by a margin. -/
theorem eventually_sphere_lt (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    {X : M → EuclideanSpace ℝ (Fin n)} (hX : IsPseudoGradient f X) {φ : ℝ → M → M}
    (hφ : IsFlowOf φ X) {b : M} {j : ℕ}
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} (hc : IsLinearChart X b j e)
    {r : ℝ} (hr : 0 < r) (hrt : coordBox r ⊆ e.target) :
    ∀ᶠ m in 𝓝[<] f b, ∀ y, unstablePart j y = 0 → ‖y‖ = r / 4 → f (e.symm y) < m := by
  set E := EuclideanSpace ℝ (Fin n)
  set S : Set E := {y | unstablePart j y = 0 ∧ ‖y‖ = r / 4}
  have hSr : ∀ y ∈ S, y ∈ coordBox r := fun y hy l =>
    (PiLp.norm_apply_le y l).trans (by rw [hy.2]; linarith)
  have hlt : ∀ y ∈ S, f (e.symm y) < f b := fun y hy => by
    have hyt := hrt (hSr y hy)
    have hne : ¬IsCriticalPoint (𝓡 n) f (e.symm y) := fun hh => by
      have h1 := (hc.eq_zero_iff (e.map_target hyt)).1 (hX.eq_zero _ hh)
      have h2 := congrArg e h1
      rw [e.right_inv hyt, hc.map_center] at h2
      have := hy.2
      rw [h2, norm_zero] at this
      linarith
    have hlim : Tendsto (fun t => φ t (e.symm y)) atTop (𝓝 b) := by
      refine (hc.tendsto_atTop_iff hφ hX.contMDiff_field hr hrt).2 ⟨0, ?_⟩
      rw [hφ.map_zero, e.right_inv hyt]
      refine ⟨e.map_target hyt, hSr y hy, fun l hl => ?_⟩
      have h := congrArg (fun z => z l) hy.1
      by_cases hlj : (l : ℕ) < j
      · simp [morseSign, hlj] at hl
        norm_num at hl
      · simpa [hlj] using h
    have h1 : f (φ 0 (e.symm y)) < f (φ 1 (e.symm y)) := hX.strictMono_height hφ hf hne one_pos
    rw [hφ.map_zero] at h1
    exact h1.trans_le
      ((hX.monotone_height hφ hf _).ge_of_tendsto ((hf.continuous.tendsto _).comp hlim) 1)
  have hSc : IsCompact S := (isCompact_sphere (0 : E) (r / 4)).of_isClosed_subset
    ((isClosed_eq (unstablePart j).continuous continuous_const).inter
      (isClosed_eq continuous_norm continuous_const))
    fun y hy => mem_sphere_zero_iff_norm.2 hy.2
  have h : ∀ᶠ m in 𝓝 (f b), ∀ y ∈ S, f (e.symm y) < m :=
    hSc.eventually_forall_of_forall_eventually (P := fun m y => f (e.symm y) < m) fun y hy => by
      have hcont : ContinuousAt (fun q : ℝ × E => f (e.symm q.2)) (f b, y) :=
        (hf.continuous.continuousAt).comp ((e.continuousAt_symm (hrt (hSr y hy))).comp
          continuous_snd.continuousAt)
      obtain ⟨μ, hμ1, hμ2⟩ := exists_between (hlt y hy)
      filter_upwards [hcont.eventually (gt_mem_nhds hμ1),
        (continuous_fst.continuousAt (x := (f b, y))).eventually (lt_mem_nhds hμ2)] with q h1 h2
      exact h1.trans h2
  exact (h.filter_mono nhdsWithin_le_nhds).mono fun m hm y h1 h2 => hm y ⟨h1, h2⟩

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- One field, supported in the charts, added to all members of a family after which no orbit of
a member joins critical points whose indices leave too little room for it, if there are finitely
many critical points and the families changed in the charts have flows.  Members which are
pseudo-gradients of given functions stay so. -/
theorem exists_add_forall_not_connected_of_flows (hf : IsMorseFunction (𝓡 n) f)
    (hfin : {p | IsCriticalPoint (𝓡 n) f p}.Finite)
    {κ : Type*} [Finite κ] {G : κ → M → ℝ} (hG : ∀ l, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (G l))
    {i : {p // IsCriticalPoint (𝓡 n) f p} → ℕ}
    {e : {p // IsCriticalPoint (𝓡 n) f p} → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    {V : P → M → EuclideanSpace ℝ (Fin n)} {U₀ : Set P} (hV : IsSmoothFieldFamily V)
    (hne : U₀.Nonempty) (hpg : ∀ u ∈ U₀, IsPseudoGradient f (V u))
    (hc : ∀ u ∈ U₀, ∀ q, IsLinearChart (V u) q.1 (i q) (e q))
    (hdis : ∀ q q', q ≠ q' → Disjoint (e q).source (e q').source)
    (hflow : ∀ R : M → EuclideanSpace ℝ (Fin n),
      ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, R x⟩ : TangentBundle (𝓡 n) M)) →
      (∀ x, (∀ q, x ∉ (e q).source) → R x = 0) → ∃ Φ : P → ℝ → M → M,
        ContMDiff (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ).prod (𝓡 n))) (𝓡 n) ∞
          (fun q : P × ℝ × M => Φ q.1 q.2.1 q.2.2) ∧
        ∀ u ∈ U₀, IsFlowOf (Φ u) fun x => V u x + R x) :
    ∃ (R : M → EuclideanSpace ℝ (Fin n))
      (e' : {p // IsCriticalPoint (𝓡 n) f p} → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))),
      ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, R x⟩ : TangentBundle (𝓡 n) M)) ∧
      (∀ x, (∀ q, x ∉ (e q).source) → R x = 0) ∧ (∀ q, (e' q).source ⊆ (e q).source) ∧
      (∀ q : {p // IsCriticalPoint (𝓡 n) f p}, ∀ᶠ x in 𝓝 q.1, R x = 0) ∧
      (∀ u ∈ U₀, IsPseudoGradient f fun x => V u x + R x) ∧
      (∀ l, ∀ u ∈ U₀, IsPseudoGradient (G l) (V u) →
        IsPseudoGradient (G l) fun x => V u x + R x) ∧
      (∀ u ∈ U₀, ∀ q, IsLinearChart (fun x => V u x + R x) q.1 (i q) (e' q)) ∧
      ∀ u ∈ U₀, ∀ φ : ℝ → M → M, IsFlowOf φ (fun x => V u x + R x) →
        ∀ x (a b : {p // IsCriticalPoint (𝓡 n) f p}),
          finrank ℝ P + (n - i a) ≤ n - i b → Tendsto (fun t => φ t x) atBot (𝓝 a.1) →
          Tendsto (fun t => φ t x) atTop (𝓝 b.1) → x = b.1 := by
  classical
  have : Finite {p // IsCriticalPoint (𝓡 n) f p} := hfin.to_subtype
  have := Fintype.ofFinite {p // IsCriticalPoint (𝓡 n) f p}
  suffices H : ∀ S : Finset ℝ,
      ∃ (R : M → EuclideanSpace ℝ (Fin n))
      (e' : {p // IsCriticalPoint (𝓡 n) f p} → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))),
      ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, R x⟩ : TangentBundle (𝓡 n) M)) ∧
      (∀ x, (∀ q, x ∉ (e q).source) → R x = 0) ∧ (∀ q, (e' q).source ⊆ (e q).source) ∧
      (∀ q : {p // IsCriticalPoint (𝓡 n) f p}, ∀ᶠ x in 𝓝 q.1, R x = 0) ∧
      (∀ u ∈ U₀, IsPseudoGradient f fun x => V u x + R x) ∧
      (∀ l, ∀ u ∈ U₀, IsPseudoGradient (G l) (V u) →
        IsPseudoGradient (G l) fun x => V u x + R x) ∧
      (∀ u ∈ U₀, ∀ q, IsLinearChart (fun x => V u x + R x) q.1 (i q) (e' q)) ∧
      ∀ u ∈ U₀, ∀ φ : ℝ → M → M, IsFlowOf φ (fun x => V u x + R x) →
        ∀ x (a b : {p // IsCriticalPoint (𝓡 n) f p}), f b.1 ∈ S →
          finrank ℝ P + (n - i a) ≤ n - i b → Tendsto (fun t => φ t x) atBot (𝓝 a.1) →
          Tendsto (fun t => φ t x) atTop (𝓝 b.1) → x = b.1 by
    obtain ⟨R, e', h1, h2, h3, h3', h4, h4', h5, h6⟩ :=
      H (Finset.univ.image fun q : {p // IsCriticalPoint (𝓡 n) f p} => f q.1)
    exact ⟨R, e', h1, h2, h3, h3', h4, h4', h5, fun u hu φ hφ x a b =>
      h6 u hu φ hφ x a b (Finset.mem_image_of_mem _ (Finset.mem_univ b))⟩
  intro S
  induction S using Finset.induction_on_max with
  | empty =>
    refine ⟨fun _ => 0, e, Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 n) : M → Type _),
      fun _ _ => rfl, fun _ => Subset.rfl, fun _ => Eventually.of_forall fun _ => rfl, ?_,
      fun l u _ h => by simpa using h, ?_, by simp⟩
    · simpa using hpg
    · simpa using hc
  | insert v s hvs ih =>
    obtain ⟨R, e', hRs, hR0, hsub, hRn, hpg', hpgG, hc', hno⟩ := ih
    let G' : Option {l // ∃ u ∈ U₀, IsPseudoGradient (G l) fun x => V u x + R x} → M → ℝ :=
      Option.elim' f fun l => G l.1
    obtain ⟨Φ, hsm, hΦ⟩ := hflow R hRs hR0
    obtain ⟨u₀, hu₀⟩ := hne
    have hWs : ∀ u, ContMDiff (𝓡 n) (𝓡 n).tangent ∞
        fun x => (⟨x, V u x + R x⟩ : TangentBundle (𝓡 n) M) :=
      fun u => (hV.add_const hRs).contMDiff_field u
    choose r hr hrt using fun q => exists_coordBox_subset ((e' q).open_target.mem_nhds
      ((hc' u₀ hu₀ q).map_center ▸ (e' q).map_source (hc' u₀ hu₀ q).mem_source))
    let C := {q : {p // IsCriticalPoint (𝓡 n) f p} // f q.1 = v}
    obtain ⟨m, hmv, hms, hmS⟩ : ∃ m < v, (∀ t ∈ s, t < m) ∧
        ∀ q : C, ∀ y, unstablePart (i q.1) y = 0 → ‖y‖ = r q.1 / 4 →
          f ((e' q.1).symm y) < m := by
      have h1 : ∀ᶠ m in 𝓝[<] v, ∀ t ∈ s, t < m := (s.eventually_all).2 fun t ht =>
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (hvs t ht))
      have h2 : ∀ᶠ m in 𝓝[<] v, ∀ q : C, ∀ y, unstablePart (i q.1) y = 0 → ‖y‖ = r q.1 / 4 →
          f ((e' q.1).symm y) < m := eventually_all.2 fun q => by
        have := eventually_sphere_lt hf.1 (hpg' u₀ hu₀) (hΦ u₀ hu₀) (hc' u₀ hu₀ q.1) (hr q.1)
          (hrt q.1)
        rwa [q.2] at this
      exact (eventually_mem_nhdsWithin.and (h1.and h2)).exists
    choose η hη K hKc hKsub hbK hKm Qβ hQβs hQβ0 hpush using fun q : C =>
      exists_stableSet_push hf.1 (hc' u₀ hu₀ q.1) (hr q.1) (hrt q.1) (m := m)
        (hmS q) (by rw [q.2]; exact hmv) (G := G')
        (fun o => Option.casesOn o hf.1 fun l => hG l.1)
        fun o => Option.casesOn o ⟨_, hpg' u₀ hu₀, hc' u₀ hu₀ q.1⟩ fun l =>
          let ⟨u, hu, h⟩ := l.2
          ⟨_, h, hc' u hu q.1⟩
    have hbad : ∀ (q : C)
        (a : {a : {p // IsCriticalPoint (𝓡 n) f p} // finrank ℝ P + (n - i a) ≤ n - i q.1}),
        ∃ B : Set (EuclideanSpace ℝ {l : Fin n // i q.1 ≤ (l : ℕ)}),
          (B.Nonempty → dimH B < finrank ℝ (EuclideanSpace ℝ {l : Fin n // i q.1 ≤ (l : ℕ)})) ∧
          ∀ u ∈ U₀, ∀ y ∈ coordBox (r q.1 / 2), stablePart (i q.1) y ≠ 0 →
            (e' q.1).symm y ≠ a.1.1 →
            Tendsto (fun t => Φ u t ((e' q.1).symm y)) atBot (𝓝 a.1.1) →
            coordProj _ (tubeInvariant (i q.1) y) ∈ B := fun q a =>
      exists_dimH_lt_orbitValues
        (fun τ => hsm.comp (contMDiff_fst.prodMk (contMDiff_const.prodMk contMDiff_snd)))
        hΦ (fun u _ => hWs u) (hc' u₀ hu₀ a.1).mem_atlas
        (fun u hu => hc' u hu a.1) (hc' u₀ hu₀ q.1).mem_atlas (fun u hu => hc' u hu q.1)
        (hr a.1) (hrt a.1) (hrt q.1) a.2
    choose B hBd hB using hbad
    choose β hβη hβB using fun q : C => exists_offset (B := B q) (hBd q) (hη q)
    let Q : C → M → EuclideanSpace ℝ (Fin n) := fun q => Qβ q (β q)
    have hQs := fun q : C => hQβs q (β q)
    have hQ0 : ∀ q : C, ∀ x ∉ K q, Q q x = 0 := fun q => hQβ0 q (β q)
    have hQpg := fun q : C => (hpush q (β q) (hβη q)).1
    have hQpush := fun q : C => (hpush q (β q) (hβη q)).2.1
    let Qs : M → EuclideanSpace ℝ (Fin n) := fun x => ∑ q, Q q x
    have hQss : ContMDiff (𝓡 n) (𝓡 n).tangent ∞
        fun x => (⟨x, Qs x⟩ : TangentBundle (𝓡 n) M) :=
      ContMDiff.sum_section fun q _ => hQs q
    have hone : ∀ (q : C), ∀ x ∈ (e' q.1).source, Qs x = Q q x := fun q x hx =>
      Finset.sum_eq_single q (fun q' _ hne => hQ0 q' x fun hK => (hdis q'.1 q.1
        fun h => hne (Subtype.ext h)).notMem_of_mem_left (hsub _ (hKsub q' hK)) (hsub _ hx))
        (fun h => absurd (Finset.mem_univ q) h)
    set U : Set M := (⋃ q, K q)ᶜ
    have hU : IsOpen U := (isClosed_iUnion_of_finite fun q => (hKc q).isClosed).isOpen_compl
    have hQU : ∀ x ∈ U, Qs x = 0 := fun x hx =>
      Finset.sum_eq_zero fun q _ => hQ0 q x fun h => hx (mem_iUnion.2 ⟨q, h⟩)
    have hcU : ∀ p, IsCriticalPoint (𝓡 n) f p → p ∈ U := fun p hp h => by
      obtain ⟨q, hq⟩ := mem_iUnion.1 h
      have e₁ := ((hc' u₀ hu₀ q.1).eq_zero_iff (hKsub q hq)).1 ((hpg' u₀ hu₀).eq_zero p hp)
      rw [e₁] at hq
      exact hbK q hq
    have hmU : ∀ x, f x ≤ m → x ∈ U := fun x hx h => by
      obtain ⟨q, hq⟩ := mem_iUnion.1 h
      linarith [hKm q x hq]
    have hpgG' : ∀ o, ∀ u ∈ U₀, IsPseudoGradient (G' o) (fun x => V u x + R x) →
        IsPseudoGradient (G' o) fun x => V u x + (R x + Qs x) := fun o u hu hZ => by
      refine ⟨?_, fun p hp => ?_, fun x hx => ?_⟩
      · refine (hZ.contMDiff_field.add_section hQss).congr fun x => ?_
        congr 1
        exact (add_assoc _ _ _).symm
      · rw [hQU p (hcU p ((hpg' u hu).eq_zero_iff.1 (hZ.eq_zero p hp))), add_zero,
          hZ.eq_zero p hp]
      · rw [← add_assoc]
        by_cases h : x ∈ U
        · simpa [hQU x h] using hZ.pos x hx
        · obtain ⟨q, hq⟩ := mem_iUnion.1 (not_not.1 h)
          simpa [hone q x (hKsub q hq)] using (hQpg q o _ hZ (hc' u hu q.1)).pos x hx
    have hpgQ : ∀ u ∈ U₀, IsPseudoGradient f fun x => V u x + (R x + Qs x) := fun u hu =>
      hpgG' none u hu (hpg' u hu)
    refine ⟨fun x => R x + Qs x, fun q => (e' q).restr U, hRs.add_section hQss, fun x hx => ?_,
      fun q => ?_, fun q => ?_, hpgQ,
      fun l u hu h => hpgG' (some ⟨l, u, hu, hpgG l u hu h⟩) u hu (hpgG l u hu h),
      fun u hu q => ?_,
      fun u hu ψ hψ x a b hbv hdim hta htb => ?_⟩
    · beta_reduce
      rw [hR0 x hx, zero_add]
      exact Finset.sum_eq_zero fun q _ => hQ0 q x fun h => hx _ (hsub _ (hKsub q h))
    · rw [(e' q).restr_source' U hU]
      exact inter_subset_left.trans (hsub q)
    · filter_upwards [hRn q, hU.mem_nhds (hcU _ q.2)] with x h1 h2
      rw [h1, hQU x h2, add_zero]
    · exact (hc' u hu q).congr hU (hcU _ q.2) fun x hx => by simp [hQU x hx]
    -- the changed member has none of the connections
    set Z : M → EuclideanSpace ℝ (Fin n) := fun x => V u x + R x
    have hW := hpgQ u hu
    have hWZ : ∀ z, V u z + (R z + Qs z) = Z z + Qs z := fun z => (add_assoc _ _ _).symm
    rcases Finset.mem_insert.1 hbv with hbv | hbs
    · by_contra hxb
      obtain ⟨T, y, hy, hyn, hyβ, hyT, hym⟩ := hQpush ⟨b, hbv⟩ Z _ ψ (hc' u hu b)
        hW.contMDiff_field hψ (fun z hz => by rw [hWZ, hone ⟨b, hbv⟩ z hz]) x hxb htb
      have hy0 : stablePart (i b) y ≠ 0 := norm_ne_zero_iff.1 (by rw [hyn]; linarith [hr b])
      have hya : (e' b).symm y ≠ a.1 := fun h => by
        have hyt : y ∈ (e' b).target := hrt b fun l =>
          (hy l).trans (by linarith [hr b])
        have hs := (e' b).map_target hyt
        rw [h] at hs
        by_cases hab : a = b
        · subst hab
          refine hy0 ?_
          rw [← (e' a).right_inv hyt, h, (hc' u hu a).map_center, map_zero]
        · exact (hdis a b hab).notMem_of_mem_left (hsub a (hc' u hu a).mem_source) (hsub b hs)
      have hpm : f (ψ T x) < m := by
        rw [hyT]
        exact hym
      obtain ⟨ε, hε0, hε⟩ : ∃ ε, 0 < ε ∧ f (ψ ε (ψ T x)) < m := by
        have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f (ψ ε (ψ T x)) < m :=
          ((hf.1.continuous.comp (hψ.continuous.comp (continuous_id.prodMk
            continuous_const))).tendsto' 0 _ (by simp [hψ.map_zero])).mono_left
            nhdsWithin_le_nhds (eventually_lt_nhds hpm)
        obtain ⟨ε, h0, h1⟩ := (eventually_mem_nhdsWithin.and h).exists
        exact ⟨ε, h0, h1⟩
      have hlim : Tendsto (fun t => Φ u t (ψ T x)) atBot (𝓝 a.1) := by
        have h : Tendsto (fun t => ψ t (ψ T x)) atBot (𝓝 a.1) :=
          (hta.comp (tendsto_atBot_add_const_right _ T tendsto_id)).congr fun t =>
            hψ.map_add t T x
        refine h.congr' ?_
        filter_upwards [eventually_le_atBot 0] with t ht
        refine (hψ.eqOn_of_forall_eq (hΦ u hu) (hWs u) (a := t - 1) (b := ε)
          ⟨by linarith, hε0⟩ (fun w hw => ?_) ⟨by linarith, by linarith⟩).symm
        have hlow := hW.monotone_height hψ hf.1 (ψ T x) hw.2.le
        show Z _ = V u _ + (R _ + Qs _)
        rw [hWZ, hQU _ (hmU _ (hlow.trans hε.le)), add_zero]
      refine hβB ⟨b, hbv⟩ ⟨a, hdim⟩ ?_
      rw [← hyβ]
      exact hB ⟨b, hbv⟩ ⟨a, hdim⟩ u hu y hy hy0 hya (by rwa [← hyT])
    · have hlow : ∀ t, ψ t x ∈ U := fun t => hmU _ <| ((hW.monotone_height hψ hf.1 x).ge_of_tendsto
        ((hf.1.continuous.tendsto _).comp htb) t).trans (hms _ hbs).le
      have heq : ∀ t, Φ u t x = ψ t x := hψ.eq_of_forall_eq (hΦ u hu) (hWs u) fun t => by
        show Z _ = V u _ + (R _ + Qs _)
        rw [hWZ, hQU _ (hlow t), add_zero]
      exact hno u hu (Φ u) (hΦ u hu) x a b hbs hdim (hta.congr fun t => (heq t).symm)
        (htb.congr fun t => (heq t).symm)

variable [CompactSpace M]

/-- On a closed manifold one field, supported in the charts, is added to all members of a family
after which no orbit of a member joins critical points whose indices leave too little room for it.
Members which are pseudo-gradients of given functions stay so. -/
theorem exists_add_forall_not_connected (hf : IsMorseFunction (𝓡 n) f)
    {κ : Type*} [Finite κ] {G : κ → M → ℝ} (hG : ∀ l, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (G l))
    {i : {p // IsCriticalPoint (𝓡 n) f p} → ℕ}
    {e : {p // IsCriticalPoint (𝓡 n) f p} → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    {V : P → M → EuclideanSpace ℝ (Fin n)} {U₀ : Set P} (hV : IsSmoothFieldFamily V)
    (hU₀ : Bornology.IsBounded U₀) (hne : U₀.Nonempty)
    (hpg : ∀ u ∈ U₀, IsPseudoGradient f (V u))
    (hc : ∀ u ∈ U₀, ∀ q, IsLinearChart (V u) q.1 (i q) (e q))
    (hdis : ∀ q q', q ≠ q' → Disjoint (e q).source (e q').source) :
    ∃ (R : M → EuclideanSpace ℝ (Fin n))
      (e' : {p // IsCriticalPoint (𝓡 n) f p} → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))),
      ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, R x⟩ : TangentBundle (𝓡 n) M)) ∧
      (∀ x, (∀ q, x ∉ (e q).source) → R x = 0) ∧ (∀ q, (e' q).source ⊆ (e q).source) ∧
      (∀ q : {p // IsCriticalPoint (𝓡 n) f p}, ∀ᶠ x in 𝓝 q.1, R x = 0) ∧
      (∀ u ∈ U₀, IsPseudoGradient f fun x => V u x + R x) ∧
      (∀ l, ∀ u ∈ U₀, IsPseudoGradient (G l) (V u) →
        IsPseudoGradient (G l) fun x => V u x + R x) ∧
      (∀ u ∈ U₀, ∀ q, IsLinearChart (fun x => V u x + R x) q.1 (i q) (e' q)) ∧
      ∀ u ∈ U₀, ∀ φ : ℝ → M → M, IsFlowOf φ (fun x => V u x + R x) →
        ∀ x (a b : {p // IsCriticalPoint (𝓡 n) f p}),
          finrank ℝ P + (n - i a) ≤ n - i b → Tendsto (fun t => φ t x) atBot (𝓝 a.1) →
          Tendsto (fun t => φ t x) atTop (𝓝 b.1) → x = b.1 :=
  exists_add_forall_not_connected_of_flows hf hf.finite_setOf_isCriticalPoint hG hV hne hpg hc hdis
    fun _ hR _ => (hV.add_const hR).exists_flow hU₀

end HandleCalculus.GeneralPosition

end
