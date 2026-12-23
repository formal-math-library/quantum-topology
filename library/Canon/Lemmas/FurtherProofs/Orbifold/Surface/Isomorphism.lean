/-
Isomorphisms of bundles which are made of functions and forms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Pasted
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.TiltedNeck

/-!
# Isomorphisms along diffeomorphisms

Let two four-orbifolds have bundles which are made of functions and self-dual forms off closed sets.
Then a diffeomorphism which keeps the orientation gives an isomorphism of the bundles, if it does so
near the closed sets.  Along necks which are carried to necks, and where the diffeomorphism is an
isometry, the isomorphism may be taken to be the identity.

## Main result

* `FurtherProofs.Orbifold.exists_isCovered_of_isTiltedNeck`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (polarTurn polarTurn_eq_refl polarTurn_mul)
open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {T : MetricFrame I X 4} {T' : MetricFrame I' X' 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph X' X}

/-- A function of the time which vanishes near zero and is one far from it. -/
private theorem exists_cutoff : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t, ψ t ∈ Icc (0 : ℝ) 1) ∧
    (∀ t, |t| ≤ 1 / 2 → ψ t = 0) ∧ ∀ t, 3 / 4 ≤ |t| → ψ t = 1 := by
  refine ⟨fun t => Real.smoothTransition ((t ^ 2 - 1 / 4) * (16 / 5)),
    Real.smoothTransition.contDiff.comp (by fun_prop),
    fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun t ht => ?_,
    fun t ht => ?_⟩
  · refine Real.smoothTransition.zero_of_nonpos ?_
    have h1 := pow_le_pow_left₀ (abs_nonneg t) ht 2
    rw [sq_abs] at h1
    linarith
  · refine Real.smoothTransition.one_of_one_le ?_
    have h1 := pow_le_pow_left₀ (by norm_num) ht 2
    rw [sq_abs] at h1
    linarith

/-- **Isomorphisms along a diffeomorphism** of bundles which are made of functions and self-dual
forms off the closed sets `C'` and `C`. -/
theorem exists_isCovered_of_isTiltedNeck [I'.Boundaryless] [T2Space X'] (hj : T'.IsPositive T j)
    {C' : Set X'} {C : Set X} (hC' : IsClosed C') (hC : IsClosed C)
    (hF' : F'.AgreesAlong T'.selfDualAlgebra.toMetricBundle (.ofSet C'ᶜ hC'.isOpen_compl))
    (hF : F.AgreesAlong T.selfDualAlgebra.toMetricBundle (.ofSet Cᶜ hC.isOpen_compl))
    (hjC : ∀ x ∈ j.source, j x ∈ C → x ∈ C')
    (hcore : ∀ x ∈ j.source, x ∈ C' → ∃ i : OpenPartialHomeomorph X' X,
      F'.AgreesAlong F.toMetricBundle i ∧ x ∈ i.source ∧ i =ᶠ[𝓝 x] j ∧
        ∀ᶠ y in 𝓝 x, lift y ∈ (regular : Set (Cover I' X')) → ∃ e, OrbifoldSpace.IsLift j y e ∧
          (T'.cover.derivMatrix T.cover e (lift y)).PosDef)
    {Q : Type} [Finite Q] {N : Q → SliceDatum (𝓡 3)}
    {c : ∀ q, OpenPartialHomeomorph (ℝ × (N q).Slice) X'}
    {d : ∀ q, OpenPartialHomeomorph (ℝ × (N q).Slice) X}
    (hc : ∀ q, F'.IsTiltedNeck (N q).bundle (c q)) (hd : ∀ q, F.IsTiltedNeck (N q).bundle (d q))
    (hdisj : Pairwise (onFun Disjoint fun q => (c q).target))
    (hcd : ∀ q, ∀ p ∈ (c q).source, c q p ∈ j.source → j (c q p) = d q p) {O : Set X'}
    (hO : ∀ x ∈ O, x ∈ j.source → ∃ e, OrbifoldSpace.IsLift j x e ∧
      (T'.cover.derivMatrix T.cover e (lift x)).PosDef) (hOc : ∀ q, Disjoint O (c q).target) :
    ∃ V : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ x p q, V x (p * q) = V x p * V x q) ∧
      F'.IsCovered F.toMetricBundle j V ∧ (∀ q, ∀ p ∈ (c q).source, |p.1| ≤ 1 / 2 →
        c q p ∈ j.source → V (c q p) = .refl ℝ ℍ[ℝ]) ∧
          ∀ x ∈ O, x ∈ j.source → V x = .refl ℝ ℍ[ℝ] := by
  classical
  obtain ⟨ψ, hψ, h01, h0, h1⟩ := exists_cutoff
  -- the time of the necks
  let χ (x : X') : ℝ := if h : ∃ q, x ∈ (c q).target then ψ ((c h.choose).symm x).1 else 1
  have hχ {q : Q} {p : ℝ × (N q).Slice} (hp : p ∈ (c q).source) : χ (c q p) = ψ p.1 := by
    have h2 : ∃ q', c q p ∈ (c q').target := ⟨q, (c q).map_source hp⟩
    have h3 (q' : Q) (h4 : q' = q) : ψ ((c q').symm (c q p)).1 = ψ p.1 := by
      subst h4
      rw [(c q').left_inv hp]
    refine (dif_pos h2).trans (h3 _ ?_)
    by_contra h4
    exact disjoint_left.1 (hdisj h4) h2.choose_spec ((c q).map_source hp)
  have hχ01 (x : X') : χ x ∈ Icc (0 : ℝ) 1 := by
    simp only [χ]
    split_ifs
    exacts [h01 _, right_mem_Icc.2 zero_le_one]
  -- the derivative
  have hJ (x : X') : ∃ A : Matrix (Fin 4) (Fin 4) ℝ, x ∈ j.source →
      (∃ e, OrbifoldSpace.IsLift j x e ∧ T'.cover.derivMatrix T.cover e (lift x) = A) ∧
        (x ∈ O → A.PosDef) := by
    by_cases hx : x ∈ j.source
    · by_cases hxO : x ∈ O
      · obtain ⟨e, he, h2⟩ := hO x hxO hx
        exact ⟨_, fun _ => ⟨⟨e, he, rfl⟩, fun _ => h2⟩⟩
      · obtain ⟨e, he, -⟩ := hj x hx
        exact ⟨_, fun _ => ⟨⟨e, he, rfl⟩, fun h2 => absurd h2 hxO⟩⟩
    · exact ⟨1, fun h2 => absurd h2 hx⟩
  choose A hA' using hJ
  have hA (x : X') (hx : x ∈ j.source) := (hA' x hx).1
  have hAr {x : X'} (hr : lift x ∈ (regular : Set (Cover I' X')))
      {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)} (he : OrbifoldSpace.IsLift j x e) :
      T'.cover.derivMatrix T.cover e (lift x) = A x := by
    obtain ⟨e', he', h2⟩ := hA x he.mem_source
    rw [← h2]
    have h3 := he.derivMatrix_eq T' T he.lift_mem_source hr (e₁ := e') (by rwa [proj_lift])
    rwa [proj_lift] at h3
  let V (x : X') : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
    polarTurn ((1 - χ x) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + χ x • A x)
  let P (x : X') (W : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop := (∀ p q, W (p * q) = W p * W q) ∧
    (∀ q, ∀ p ∈ (c q).source, |p.1| ≤ 1 / 2 → c q p = x → x ∈ j.source → W = .refl ℝ ℍ[ℝ]) ∧
      (x ∈ O → x ∈ j.source → W = .refl ℝ ℍ[ℝ])
  -- off the closed sets the bundles are made of functions and forms
  have hoff {x : X'} (hx : x ∈ j.source) (hxC : x ∉ C') {i : OpenPartialHomeomorph X' X}
      {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
      (hU : T'.selfDualAlgebra.IsCovered T.selfDualAlgebra.toMetricBundle i U) (hxi : x ∈ i.source)
      (hi : i =ᶠ[𝓝 x] j) : ∃ i : OpenPartialHomeomorph X' X,
        F'.IsCovered F.toMetricBundle i U ∧ x ∈ i.source ∧ i =ᶠ[𝓝 x] j := by
    refine ⟨_, hF'.isCovered.trans (hU.trans hF.symm.isCovered), ⟨hxC, hxi, ?_⟩, hi⟩
    exact fun h2 => hxC (hjC x hx (hi.eq_of_nhds ▸ h2))
  suffices h2 : ∀ x ∈ j.source, ∃ (i : OpenPartialHomeomorph X' X) (U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      F'.IsCovered F.toMetricBundle i U ∧ x ∈ i.source ∧ i =ᶠ[𝓝 x] j ∧ P x (U x) ∧
        ∀ᶠ y in 𝓝 x, lift y ∈ (regular : Set (Cover I' X')) → U y = V y by
    obtain ⟨V', hV', hP⟩ := MetricBundle.exists_isCovered_of_regular
      (fun x hx => ⟨polarTurn_mul _, fun _ _ _ _ _ h2 => absurd h2 hx, fun _ h2 => absurd h2 hx⟩) h2
    exact ⟨V', fun x => (hP x).1, hV', fun q p hp h2 h3 => (hP _).2.1 q p hp h2 rfl h3,
      fun x => (hP x).2.2⟩
  intro x hx
  by_cases hxC : x ∈ C'
  · obtain ⟨i, hi, hxi, hij, h2⟩ := hcore x hx hxC
    refine ⟨i, _, hi.isCovered, hxi, hij,
      ⟨fun _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩, ?_⟩
    filter_upwards [h2] with y hy hr
    obtain ⟨e, he, h3⟩ := hy hr
    rw [hAr hr he] at h3
    exact (polarTurn_eq_refl (InstantonKnot.convex_posDef 4 .one h3 (sub_nonneg.2 (hχ01 y).2)
      (hχ01 y).1 (sub_add_cancel 1 _))).symm
  by_cases hxc : ∃ q, x ∈ (c q).target
  · obtain ⟨q, hq⟩ := hxc
    obtain ⟨p, hp, rfl⟩ := (c q).image_source_eq_target.ge hq
    obtain ⟨i, U, hUm, hU, hxi, hij, h2⟩ := (hd q).exists_isCovered (hc q) hψ h01 hp (by
      filter_upwards [(c q).open_source.mem_nhds hp,
        ((c q).continuousAt hp).eventually (j.open_source.mem_nhds hx)] with y hy hy'
        using hcd q y hy hy')
    obtain ⟨i', hi', hxi', hij'⟩ := hoff hx hxC hU hxi hij
    refine ⟨i', U, hi', hxi', hij', ⟨hUm _, fun q' p' hp' ht hpp _ => ?_,
      fun h3 => absurd hq (disjoint_left.1 (hOc q) h3)⟩, ?_⟩
    · obtain rfl : q' = q := by
        by_contra h4
        exact disjoint_left.1 (hdisj h4) (hpp ▸ (c q').map_source hp') hq
      obtain rfl := (c q').injOn hp' hp hpp
      exact h2.self_of_nhds.1 (h0 _ ht)
    · rw [← (c q).map_nhds_eq hp]
      refine Filter.eventually_map.2 ?_
      filter_upwards [h2, (c q).open_source.mem_nhds hp,
        ((c q).continuousAt hp).eventually (j.open_source.mem_nhds hx)] with y hy hyc hyj hr
      obtain ⟨e, he, h3⟩ := hA _ hyj
      rw [hy.2 hr e he, h3, ← hχ hyc]
  · obtain ⟨i, hi, hxi, hij⟩ := hoff hx hxC (hj.isCovered_polarTurn hA) hx .rfl
    refine ⟨i, _, hi, hxi, hij, ⟨polarTurn_mul _, fun q p hp _ h2 _ =>
      absurd ⟨q, h2 ▸ (c q).map_source hp⟩ hxc, fun h2 _ => polarTurn_eq_refl ((hA' x hx).2 h2)⟩,
      ?_⟩
    have hmem {q : Q} {p : ℝ × (N q).Slice} (hp : p ∈ Icc (-(3 / 4) : ℝ) (3 / 4) ×ˢ univ) :
        p ∈ (c q).source :=
      (hc q).source_eq ▸ ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, trivial⟩
    have h2 (q : Q) : IsClosed (c q '' (Icc (-(3 / 4)) (3 / 4) ×ˢ univ)) :=
      ((isCompact_Icc.prod isCompact_univ).image_of_continuousOn
        ((c q).continuousOn.mono fun p => hmem)).isClosed
    have h3 : x ∈ (⋃ q, c q '' (Icc (-(3 / 4)) (3 / 4) ×ˢ univ))ᶜ := fun h3 => by
      obtain ⟨q, p, hp, rfl⟩ := mem_iUnion.1 h3
      exact hxc ⟨q, (c q).map_source (hmem hp)⟩
    filter_upwards [(isClosed_iUnion_of_finite h2).isOpen_compl.mem_nhds h3] with y hy _
    have h4 : χ y = 1 := by
      by_cases h4 : ∃ q, y ∈ (c q).target
      · obtain ⟨q, hq⟩ := h4
        obtain ⟨p, hp, rfl⟩ := (c q).image_source_eq_target.ge hq
        refine (hχ hp).trans (h1 _ (le_of_not_gt fun h5 => hy (mem_iUnion.2 ⟨q, p, ?_, rfl⟩)))
        exact ⟨abs_le.1 h5.le, trivial⟩
      · exact dif_neg h4
    show _ = polarTurn _
    rw [h4, sub_self, zero_smul, zero_add, one_smul]

end FurtherProofs.Orbifold
