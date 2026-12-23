/-
Strata of negative dimension become empty by small changes of the equations and conditions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.StrataTransverse

/-!
# Strata of negative dimension

In an adjustable class of families of equations, the strata of the lowest dimension become empty by
small changes if this dimension is negative.  So all strata of negative dimension become empty.

## Main results

* `FurtherProofs.PropertyP.exists_finset_frequently`: finitely many generic properties.
* `FurtherProofs.PropertyP.IsAdjustable.exists_leDim_zero`: the strata of negative dimension
  become empty.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold Function Module

noncomputable section

namespace FurtherProofs.PropertyP

/-- **Finitely many generic properties** of small coefficients hold together for arbitrarily small
coefficients of finitely many terms. -/
theorem exists_finset_frequently {α X : Type*} {S : Set X} {V : Finset X → Type*}
    [∀ R, TopologicalSpace (V R)] [∀ R, BaireSpace (V R)] [∀ R, Zero (V R)]
    {p : α → ∀ R, V R → Prop} (s : Finset α)
    (h : ∀ a ∈ s, ∃ R₀ : Finset X, ↑R₀ ⊆ S ∧ ∀ R, R₀ ⊆ R → ↑R ⊆ S →
      ∃ U : Set (V R), IsGδ U ∧ Dense U ∧ ∀ᶠ r in 𝓝 0, r ∈ U → p a R r) :
    ∃ R : Finset X, ↑R ⊆ S ∧ ∃ᶠ r in 𝓝 (0 : V R), ∀ a ∈ s, p a R r := by
  classical
  choose! R₀ hR₀ h using h
  have hR : ↑(s.biUnion R₀) ⊆ S := by
    rw [Finset.coe_biUnion]
    exact iUnion₂_subset hR₀
  choose! U hU hUd hU' using fun a ha => h a ha _ (Finset.subset_biUnion_of_mem R₀ ha) hR
  refine ⟨_, hR, ?_⟩
  have h1 := dense_biInter_of_Gδ hU s.countable_toSet hUd
  have h2 : ∃ᶠ r in 𝓝 (0 : V (s.biUnion R₀)), r ∈ ⋂ a ∈ s, U a :=
    mem_closure_iff_frequently.1 (h1 0)
  exact (h2.and_eventually ((Finset.eventually_all s).2 hU')).mono fun r hr a ha =>
    hr.2 a ha (mem_iInter₂.1 hr.1 a ha)

section Restrict

variable {ι ι' ν : Type*} [Fintype ν] [Fintype ι] [Fintype ι'] (f : ι' ↪ ι)

/-- The coefficients for the conditions `f j`. -/
def restrictCoefficients (ν : Type*) [Fintype ν] :
    (ι → ν → ℝ) × (ι → ℂ) →L[ℝ] (ι' → ν → ℝ) × (ι' → ℂ) :=
  (ContinuousLinearMap.pi fun j => .proj (f j)).prodMap (.pi fun j => .proj (f j))

theorem isOpenMap_restrictCoefficients : IsOpenMap (restrictCoefficients f ν) :=
  ContinuousLinearMap.isOpenMap _ fun p => ⟨(extend f p.1 0, extend f p.2 0),
    Prod.ext (funext fun _ => f.injective.extend_apply _ _ _)
      (funext fun _ => f.injective.extend_apply _ _ _)⟩

end Restrict

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₄ H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E₄ ∞ e univ}
  {G : Type*} [Group G] [Fintype G] [MulAction G M] {q : G → ℍ[ℝ]}
  {ι ι' κ ν T : Type*} [Fintype κ] [Fintype ν] [Fintype ι] [Fintype ι']
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  {hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N} {C₁ : ℝ≥0} [ht : Fact (IsTwist e q)]
  {hC₁ : IsEmbedded he q C₁} {hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)}
  {C : Insertions e G ι κ ℂ} {L : Adjustment C ν} {F : ι → κ → Set M} {W : T → ι → κ → M → ℝ}
  {φ : T → ι → M → ℂ} {ρ : T → ℝ} {K : Set T} {S : Set (FiniteTerm I e q)}
  {dim : (Fin 4 → M → ℍ[ℝ]) → ℤ} {𝒜 : Set (T → Perturbation (I := I) e q)}

namespace IsAdjustable

variable (h : IsAdjustable hN hC₁ hd L F W φ ρ K S dim 𝒜) {P : T → Perturbation (I := I) e q}
  (hP : P ∈ 𝒜) {ζ : ℕ → M → ℝ} (hζ : IsSlowCutoff e G ζ) {τ : M → ℝ} (hτ : IsExhaustion e τ)
  {p₀ : (ι → ν → ℝ) × (ι → ℂ)}
  (hp₀ : ∀ t ∈ K, ∀ i, ∀ x ∈ C.domain i, Insertions.addShifts φ L.cutoff ρ (p₀, t) i x = 0 →
    ∀ᶠ y in 𝓝 x, L.cutoff i y = 1) {n : ℤ}
  (hn : ∀ t ∈ K, (L.insertions W φ ρ (p₀, t)).LeDim he (P t) dim n) (hnT : n + finrank ℝ T < 0)

include h hP hζ hτ hp₀ hn hnT in
/-- **Strata of negative dimension** contain no solutions in the class of `A₀` after generic small
changes. -/
private theorem exists_isGδ_forall_not (f : ι' ↪ ι) {A₀ : Fin 4 → M → ℍ[ℝ]}
    (hb : ∃ b, ∀ i x, ‖A₀ i x‖ ≤ b) (hdim : dim A₀ = n + 2 * Fintype.card ι') {t₀ : T}
    (ht₀ : t₀ ∈ K) (hA₀ : IsSolution he (P t₀) A₀) : ∃ R₀ : Finset (FiniteTerm I e q), ↑R₀ ⊆ S ∧
    ∀ R : Finset (FiniteTerm I e q), R₀ ⊆ R → ↑R ⊆ S →
    ∃ U : Set ((R → ℝ) × ((ι → ν → ℝ) × (ι → ℂ))), IsGδ U ∧ Dense U ∧ ∀ᶠ r in 𝓝 0, r ∈ U →
      ∀ t ∈ K, ∀ A, IsSolution he (termFamily P (fun m : R => m.1.1) ρ (r.1, t)) A →
        InClass e q A₀ A → ∀ x,
          ¬(L.insertions W φ ρ (p₀ + r.2, t)).Holds q A (Finset.univ.map f) x := by
  obtain ⟨m, Q, c, hPQ, hc, hF⟩ := h.exists_isFredholmFamily hP
  have hA₀' : A₀ ∈ boundedSolutions he 𝒜 K := ⟨hb, P, hP, t₀, ht₀, hA₀⟩
  have hn0 : n < 0 := by omega
  obtain ⟨R₀, hR₀, h1⟩ := h.exists_isGδ_isTransverse hP hn f hb hA₀' hdim hPQ hc (hF hb ht₀ hA₀) hζ
    hτ hp₀ hn0.le (by omega) fun z x hz hx h0 => by
      have h1 : (fun j => extend f x C.base (f j)) = x := funext fun j =>
        f.injective.extend_apply _ _ _
      rw [← h1] at hx
      have h2 := h.leDim_zero hP hz h0 z.isSolution (z.exists_norm_form_le hb) (Finset.univ.map f)
        (extend f x C.base) fun i hi => by
          obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
          exact ⟨hx.1 j, (congrFun (Insertions.value_addPaths_of_eq_zero z.form _ (.inl h0))
            (f j)).symm.trans (congrFun hx.2 j)⟩
      rw [h.dim_eq ⟨z.exists_norm_form_le hb, P, hP, _, hz, z.isSolution⟩ hA₀'
        (.of_isNear z.isNear), hdim, Finset.card_map, Finset.card_univ] at h2
      omega
  refine ⟨R₀, hR₀, fun R hRR hR => ?_⟩
  obtain ⟨U, hU, hUd, h2⟩ := h1 R hRR hR
  have hcont : Continuous (Prod.map id (restrictCoefficients f ν) :
      (R → ℝ) × ((ι → ν → ℝ) × (ι → ℂ)) → _) := by fun_prop
  refine ⟨_, hU.preimage hcont, hUd.preimage (IsOpenMap.id.prodMap
    (isOpenMap_restrictCoefficients f)), ?_⟩
  have h3 := hcont.tendsto 0
  rw [Prod.map_apply', Prod.fst_zero, Prod.snd_zero, map_zero, id_eq, Prod.mk_zero_zero] at h3
  filter_upwards [h3.eventually h2] with r hr hrU t ht' A hA ⟨u, hu, hnear⟩ x hx
  have hfam := (L.again f).isFamily (h.isFamily_select f p₀) h.contDiff
  have hmem := fun j => hx (f j) (Finset.mem_map_of_mem f (Finset.mem_univ j))
  have hval := hfam.value_gaugeTransform_eq_zero ht.out he hA.isConnection hu
    (z := (restrictCoefficients f ν r.2, t)) (funext fun j =>
      (L.value_insertions f (fun j => rfl) (fun j => rfl) t A x j).trans (hmem j).2)
  have h4 := hr hrU ⟨t, gaugeTransform e u A, hA.gaugeTransform hu ht.out, hnear⟩ (fun j => x (f j))
    ht' ⟨fun j => (hmem j).1, hval⟩
  have h5 := ((hF hb ht₀ hA₀ R hR).comp (contDiff_const.prodMk contDiff_id)).card_mul_finrank_le
    (Sum.rec hc fun k => h.contDiff.mul contDiff_const) (hfam.comp
      (contDiff_const.prodMk contDiff_id : ContDiff ℝ (2 : ℕ) fun t : T => (_, t)))
    (fun j => .of_forall fun t => h.disjoint_support_termFamily hP hR (f j) _ t)
    (fun j => h.domain_subset _ (hmem j).1) h4
  rw [hdim, Complex.finrank_real_complex] at h5
  push_cast at h5
  omega

omit [FiniteDimensional ℝ T] in
include h in
/-- For small shifts the cutoffs are one near the zeros of the shifted places. -/
theorem eventually_cutoff_eq_one : ∀ᶠ p : (ι → ν → ℝ) × (ι → ℂ) in 𝓝 0, ∀ t ∈ K, ∀ i,
    ∀ x ∈ C.domain i, Insertions.addShifts φ L.cutoff ρ (p, t) i x = 0 →
      ∀ᶠ y in 𝓝 x, L.cutoff i y = 1 := by
  have h1 : ∀ i, ∀ᶠ p : (ι → ν → ℝ) × (ι → ℂ) in 𝓝 0,
      ∀ y ∈ K ×ˢ (tsupport (L.cutoff i) \ {x | ∀ᶠ y in 𝓝 x, L.cutoff i y = 1}),
        Insertions.addShifts φ L.cutoff ρ (p, y.1) i y.2 ≠ 0 := fun i => by
    refine (h.isCompact.prod ((L.hasCompactSupport_cutoff i).diff
      isOpen_setOfPred_eventually_nhds)).eventually_forall_of_forall_eventually fun y hy => ?_
    have h2 : Continuous fun z : ((ι → ν → ℝ) × (ι → ℂ)) × (T × M) =>
        Insertions.addShifts φ L.cutoff ρ (z.1, z.2.1) i z.2.2 :=
      ((L.isFamily h.isFamily h.contDiff).contMDiff_place i).continuous.comp
          (f := fun z : ((ι → ν → ℝ) × (ι → ℂ)) × (T × M) => ((z.1, z.2.1), z.2.2)) (by fun_prop)
    refine h2.continuousAt.eventually_ne fun h0 => hy.2.2 (h.cutoff_eq_one i hy.1
      (L.tsupport_cutoff_subset i hy.2.1) ?_)
    simpa [Insertions.addShifts] using h0
  filter_upwards [eventually_all.2 h1] with p hp t ht i x hx h0
  by_contra hn
  exact hp i (t, x) ⟨ht, Insertions.mem_tsupport_of_addShifts_eq_zero
    (fun h1 => (h.cutoff_eq_one i ht hx h1).self_of_nhds) h0, hn⟩ h0

include h hP hζ hτ hp₀ hn hnT in
/-- **The strata of lowest dimension become empty** by small changes, if this dimension is
negative. -/
private theorem exists_leDim_add_one {U : Set ((ι → ν → ℝ) × (ι → ℂ))} (hU : U ∈ 𝓝 p₀) :
    ∃ P' ∈ 𝒜, ∃ p ∈ U, ∀ t ∈ K, (L.insertions W φ ρ (p, t)).LeDim he (P' t) dim (n + 1) := by
  classical
  choose s hs hs' using h.exists_finset_inClass hP hn
  obtain ⟨R, hR, h1⟩ := exists_finset_frequently (S := S)
    (V := fun R : Finset (FiniteTerm I e q) => (R → ℝ) × ((ι → ν → ℝ) × (ι → ℂ)))
    (p := fun (a : Σ _ : Finset ι, Fin 4 → M → ℍ[ℝ]) R r => ∀ t ∈ K, ∀ A,
      IsSolution he (termFamily P (fun m : R => m.1.1) ρ (r.1, t)) A → InClass e q a.2 A → ∀ x,
        ¬(L.insertions W φ ρ (p₀ + r.2, t)).Holds q A a.1 x) (Finset.univ.sigma s) (by
      rintro ⟨J, B⟩ ha
      obtain ⟨hb, hdim, t₀, ht₀, hB⟩ := hs J B (Finset.mem_sigma.1 ha).2
      have h2 := h.exists_isGδ_forall_not hP hζ hτ hp₀ hn hnT (.subtype (· ∈ J)) hb
        (by rw [hdim, Fintype.card_coe]) ht₀ hB
      rwa [Finset.univ_eq_attach, Finset.attach_map_val] at h2)
  have hp : Tendsto (fun r : (R → ℝ) × ((ι → ν → ℝ) × (ι → ℂ)) => p₀ + r.2) (𝓝 0) (𝓝 p₀) :=
    (Continuous.tendsto (by fun_prop) 0).trans_eq (by simp)
  obtain ⟨r, hr, hr1, hr2, hrU⟩ := (h1.and_eventually
    (((continuous_fst.tendsto 0).prodMk_nhds hp |>.eventually (h.eventually_leDim hP hn hR
      (Z := fun J A => ∃ B ∈ s J, InClass e q B A)
      (fun J A _ B _ hAB ⟨B', hB', hB⟩ => ⟨B', hB', hAB.trans hB⟩)
      fun t ht A hA hb J x hx hdim => hs' J t ht A hA hb x hx hdim)).and
        (((continuous_fst.tendsto 0).eventually (h.termFamily_mem hP hR)).and (hp hU)))).exists
  refine ⟨_, hr2, _, hrU, fun t ht A hA hb J x hx => ?_⟩
  obtain ⟨h2, h3⟩ := hr1 t ht A hA hb J x hx
  by_contra! h4
  obtain ⟨B, hB, hAB⟩ := h3 (by omega)
  exact hr ⟨J, B⟩ (Finset.mem_sigma.2 ⟨Finset.mem_univ J, hB⟩) t ht A hA hAB x hx

include h hP hζ hτ in
/-- **The strata of negative dimension become empty** by small changes of a family with at most one
parameter. -/
theorem exists_leDim_zero (hT : finrank ℝ T ≤ 1) {U : Set ((ι → ν → ℝ) × (ι → ℂ))} (hU : U ∈ 𝓝 0) :
    ∃ P' ∈ 𝒜, ∃ p ∈ U, ∀ t ∈ K, (L.insertions W φ ρ (p, t)).LeDim he (P' t) dim 0 := by
  obtain ⟨V, hVU, hV, hV0⟩ := mem_nhds_iff.1 (inter_mem hU h.eventually_cutoff_eq_one)
  obtain ⟨m, hm⟩ := h.exists_le_dim hP
  have key : ∀ (k : ℕ), ∀ P ∈ 𝒜, ∀ p ∈ V, (∀ t ∈ K, (L.insertions W φ ρ (p, t)).LeDim he (P t) dim
      (-finrank ℝ T - k)) → ∃ P' ∈ 𝒜, ∃ p ∈ V, ∀ t ∈ K,
        (L.insertions W φ ρ (p, t)).LeDim he (P' t) dim (-finrank ℝ T) := fun k => by
    induction k with
    | zero => exact fun P hP p hp hn => ⟨P, hP, p, hp, by simpa using hn⟩
    | succ k ih =>
      intro P hP p hp hn
      obtain ⟨P', hP', p', hp', hn'⟩ := h.exists_leDim_add_one hP hζ hτ (hVU hp).2 hn (by
        push_cast
        omega) (hV.mem_nhds hp)
      refine ih P' hP' p' hp' ?_
      convert hn' using 4
      push_cast
      ring
  obtain ⟨P', hP', p, hp, hn⟩ := key (2 * Fintype.card ι - m - finrank ℝ T).toNat P hP 0 hV0
    fun t ht A hA hb J x _ => by
      have h1 := hm A ⟨hb, P, rfl, t, ht, hA⟩
      have h2 := J.card_le_univ
      omega
  refine ⟨P', hP', p, (hVU hp).1, fun t ht A hA hb J x hx => ?_⟩
  have h1 := hn t ht hA hb J x hx
  rcases subsingleton_or_nontrivial T with hT' | hT'
  · rwa [finrank_zero_of_subsingleton, Nat.cast_zero, neg_zero] at h1
  · obtain ⟨d, hd⟩ := h.even_dim hT' ⟨hb, P', hP', t, ht, hA⟩
    omega

end IsAdjustable

end FurtherProofs.PropertyP
