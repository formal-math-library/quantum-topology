/-
Isotopies that keep the sides of a level of a function.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LocalIsotopy
import Canon.Lemmas.FurtherTheory.FloerNaturality.Position.SideGerm
import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.SubmersionChart

/-!
# Isotopies that keep the sides of a level

Let `k` be a smooth function with a regular zero `p` on a closed manifold.  In a chart in which
`k` is the last coordinate, germs and translations along the level extend to isotopies which keep
the sign of `k`.  So a diffeomorphism which fixes `p`, keeps the sides near `p` and preserves the
orientation there agrees near `p` with the end of such an isotopy, supported near `p`; and on a
connected regular level any point is carried to any other one.

## Main results

* `FurtherTheory.FloerNaturality.exists_isLevelIsotopy_eventuallyEq`: extension of a germ;
* `FurtherTheory.FloerNaturality.exists_isLevelIsotopy_apply_eq`: transitivity on a connected level.
-/

open Function Set Filter Metric Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- A family of diffeomorphisms of a vector space with support in the target of a smooth chart
acts on the manifold. -/
theorem exists_isIsotopyOn_of_supportedFamily {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : OpenPartialHomeomorph M V} (he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ e.symm e.target) {Θ : ℝ → V → V}
    (hΘ : IsSupportedFamily e.target Θ) :
    ∃ Φ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M, IsIsotopyOn e.source ∅ Φ ∧
      ∀ t, ∀ x ∈ e.source, Φ t x = e.symm (Θ t (e x)) := by
  have hq : ∀ z ∈ e.target, IsLocalDiffeomorphAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ e.symm z := fun z hz =>
    ⟨{ toPartialEquiv := e.symm.toPartialEquiv
       open_source := e.open_target
       open_target := e.open_source
       contMDiffOn_toFun := he'
       contMDiffOn_invFun := he }, hz, fun _ _ => rfl⟩
  have hinj : InjOn e.symm e.target := e.symm.injOn
  have himg : e.symm '' e.target = e.source := e.symm.image_source_eq_target
  have hsm : ∀ {Θ : ℝ → V → V}, IsSupportedFamily e.target Θ →
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
        fun p : ℝ × M => implantOn e.symm e.target (Θ p.1) p.2 := fun {Θ} h => by
    obtain ⟨h1, -, -, C, hC, hCO, hid⟩ := id h
    exact contMDiff_implantOn e.open_target hq hinj hC hCO h1 hid fun t z hz => h.mapsTo t hz
  have hval : ∀ (h : V → V), ∀ x ∈ e.source,
      implantOn e.symm e.target h x = e.symm (h (e x)) := fun h x hx => by
    conv_lhs => rw [← e.left_inv hx]
    exact implantOn_apply hinj h (e.map_source hx)
  have hinv : ∀ {A B : ℝ → V → V} (t : ℝ), IsSupportedFamily e.target B →
      (∀ z, A t (B t z) = z) →
      ∀ y, implantOn e.symm e.target (A t) (implantOn e.symm e.target (B t) y) = y := by
    intro A B t hB hAB y
    by_cases hy : y ∈ e.source
    · have hz := hB.mapsTo t (e.map_source hy)
      rw [hval _ _ hy, hval _ _ (e.map_target hz), e.right_inv hz, hAB, e.left_inv hy]
    · rw [← himg] at hy
      rw [implantOn_of_notMem _ hy, implantOn_of_notMem _ hy]
  obtain ⟨Θ', hΘ', hb⟩ := hΘ.exists_inverse
  refine ⟨fun t =>
    { toFun := implantOn e.symm e.target (Θ t)
      invFun := implantOn e.symm e.target (Θ' t)
      left_inv := hinv t hΘ fun z => (hb t z).1
      right_inv := hinv t hΘ' fun z => (hb t z).2
      contMDiff_toFun := (hsm hΘ).comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := (hsm hΘ').comp (contMDiff_const.prodMk contMDiff_id) },
    ⟨hsm hΘ, fun x => ?_, fun t x hx => implantOn_of_notMem _ (himg ▸ hx),
      fun _ _ hx => hx.elim⟩, fun t x hx => hval _ x hx⟩
  show implantOn e.symm e.target (Θ 0) x = x
  rw [show Θ 0 = fun z => z from funext hΘ.2.1]
  exact implantOn_id hinj x

variable {k : M → ℝ}

variable (E) in
/-- Coordinates in which a hyperplane is the level zero of the last one. -/
abbrev SideSpace : Type := EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ)) × ℝ

/-- The function `k` is the last coordinate of the smooth chart `e`, centred at `p` and with domain
in `O`. -/
structure IsSideChart (k : M → ℝ) (p : M) (O : Set M) (e : OpenPartialHomeomorph M (SideSpace E)) :
    Prop where
  mem_source : p ∈ e.source
  source_subset : e.source ⊆ O
  apply_eq_zero : e p = 0
  snd_eq : ∀ y ∈ e.source, (e y).2 = k y
  contMDiffOn : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, SideSpace E) ∞ e e.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, SideSpace E) 𝓘(ℝ, E) ∞ e.symm e.target

omit [T2Space M] in
/-- About a regular zero a function is the last coordinate of a smooth chart. -/
theorem exists_isSideChart (hk : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ k) {p : M} (hp : k p = 0)
    (hreg : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k p ≠ 0) {O : Set M} (hO : O ∈ 𝓝 p) :
    ∃ e : OpenPartialHomeomorph M (SideSpace E), IsSideChart k p O e := by
  have hsurj : Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k p) := by
    let L : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k p
    obtain ⟨v, hv⟩ : ∃ v, L v ≠ 0 := DFunLike.ne_iff.1 hreg
    have hL : Surjective L := fun r => ⟨(r / L v) • v, by simp [hv]⟩
    exact hL
  obtain ⟨P, e, hpe, -, -, he, hs, hs'⟩ := exists_submersionChart hk hsurj
  have he2 : ∀ y ∈ e.source, (e y).2 = k y := fun y hy => by
    rw [he y hy, extChartAt_model_space_eq_id]
    rfl
  set q := e p
  have hq : q.2 = 0 := (he2 p hpe).trans hp
  let T : SideSpace E ≃ₜ SideSpace E := Homeomorph.addRight (-q)
  let e₁ := (e.transHomeomorph T).restrOpen (interior O) isOpen_interior
  have hsrc : e₁.source ⊆ e.source := inter_subset_left
  have h1 : ∀ y, e₁ y = e y + -q := fun y => rfl
  have h2 : ∀ z, e₁.symm z = e.symm (z + q) := fun z => by
    show e.symm (z + - -q) = _
    rw [neg_neg]
  have ht : ∀ z ∈ e₁.target, z + q ∈ e.target := fun z hz => by
    have h3 : e (e₁.symm z) + -q = z := (h1 _).symm.trans (e₁.right_inv hz)
    rw [← h3, neg_add_cancel_right]
    exact e.map_source (hsrc (e₁.map_target hz))
  refine ⟨e₁, ⟨hpe, mem_interior_iff_mem_nhds.2 hO⟩, inter_subset_right.trans interior_subset,
    ?_, fun y hy => ?_, ?_, ?_⟩
  · rw [h1, add_neg_cancel]
  · rw [h1, Prod.snd_add, Prod.snd_neg, hq, neg_zero, add_zero, he2 y (hsrc hy)]
  · exact (contMDiff_id.add contMDiff_const).comp_contMDiffOn (hs.mono hsrc)
  · refine (hs'.comp (contMDiff_id.add contMDiff_const).contMDiffOn ht).congr fun z _ => h2 z

/-- The isotopy `Φ`, supported in `K`, keeps the sign of the function `k`. -/
structure IsLevelIsotopy (k : M → ℝ) (K : Set M) (Φ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) : Prop
    extends IsIsotopyOn K ∅ Φ where
  sign_eq : ∀ t x, SignType.sign (k (Φ t x)) = SignType.sign (k x)

namespace IsLevelIsotopy

variable {K : Set M} {Φ Φ' : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] in
/-- Such isotopies compose. -/
theorem trans (h : IsLevelIsotopy k K Φ) (h' : IsLevelIsotopy k K Φ') :
    IsLevelIsotopy k K fun t => (Φ t).trans (Φ' t) where
  contMDiff := h'.contMDiff.comp (contMDiff_fst.prodMk h.contMDiff)
  apply_zero x := (congrArg (Φ' 0) (h.apply_zero x)).trans (h'.apply_zero x)
  eq_of_notMem t x hx :=
    (congrArg (Φ' t) (h.eq_of_notMem t x hx)).trans (h'.eq_of_notMem t x hx)
  eq_of_mem _ _ hx := hx.elim
  sign_eq t x := (h'.sign_eq t _).trans (h.sign_eq t x)

/-- Such isotopies are reversed. -/
theorem symm (h : IsLevelIsotopy k K Φ) : IsLevelIsotopy k K fun t => (Φ t).symm where
  contMDiff p := contMDiffAt_symm_family (t := p.1) (y := p.2) h.contMDiff
    BoundarylessManifold.isInteriorPoint
  apply_zero x := (Φ 0).injective (((Φ 0).apply_symm_apply x).trans (h.apply_zero x).symm)
  eq_of_notMem t x hx := (Φ t).injective
    (((Φ t).apply_symm_apply x).trans (h.eq_of_notMem t x hx).symm)
  eq_of_mem _ _ hx := hx.elim
  sign_eq t x := by rw [← h.sign_eq t ((Φ t).symm x), (Φ t).apply_symm_apply]

end IsLevelIsotopy

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- A family keeping the two half-spaces gives an isotopy keeping the sides of the level. -/
theorem IsSideChart.exists_isotopy {p : M} {O : Set M} {e : OpenPartialHomeomorph M (SideSpace E)}
    (h : IsSideChart k p O e) {Θ : ℝ → SideSpace E → SideSpace E}
    (hΘ : IsSupportedFamily e.target Θ)
    (hside : ∀ t z, SignType.sign (Θ t z).2 = SignType.sign z.2) :
    ∃ Φ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M, IsLevelIsotopy k O Φ ∧
      ∀ t, ∀ x ∈ e.source, Φ t x = e.symm (Θ t (e x)) := by
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_isIsotopyOn_of_supportedFamily h.contMDiffOn h.contMDiffOn_symm hΘ
  refine ⟨Φ, ⟨⟨hΦ.contMDiff, hΦ.apply_zero, fun t x hx => hΦ.eq_of_notMem t x fun hx' =>
    hx (h.source_subset hx'), hΦ.eq_of_mem⟩, fun t x => ?_⟩, hΦe⟩
  by_cases hx : x ∈ e.source
  · have hz := hΘ.mapsTo t (e.map_source hx)
    rw [hΦe t x hx, ← h.snd_eq _ (e.map_target hz), e.right_inv hz, hside, h.snd_eq x hx]
  · rw [hΦ.eq_of_notMem t x hx]

/-- A point of the level is carried to the nearby ones by isotopies keeping its sides. -/
theorem eventually_exists_isLevelIsotopy (hk : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ k) {p : M}
    (hp : k p = 0) (hreg : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k p ≠ 0) :
    ∀ᶠ q in 𝓝 p, k q = 0 → ∃ Φ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M,
      IsLevelIsotopy k univ Φ ∧ Φ 1 p = q := by
  obtain ⟨e, he⟩ := exists_isSideChart hk hp hreg univ_mem
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 e.open_target 0
    (he.apply_eq_zero ▸ e.map_source he.mem_source)
  filter_upwards [e.open_source.mem_nhds he.mem_source, (e.continuousAt he.mem_source).eventually
    (ball_mem_nhds (e p) hr)] with q hq hqr hkq
  rw [he.apply_eq_zero, dist_zero_right] at hqr
  have hq2 : (e q).2 = 0 := (he.snd_eq q hq).trans hkq
  obtain ⟨Θ, τ, hΘ, hkeep, -, -, hτ1, -, hev⟩ :=
    exists_supportedFamily_extending (K := {(0 : SideSpace E)}) (V := ∅) (O := ball 0 r)
      (f := fun s z => z + s • e q) isCompact_singleton isOpen_univ (subset_univ _)
      (by fun_prop) (fun y _ => by simp) isOpen_ball isOpen_empty (fun s y hy => hy.1.elim)
      (fun s _ => injOn_singleton _ _)
      (fun s _ y _ => by
        rw [fderiv_add_const, fderiv_fun_id]
        exact bijective_id)
      fun s hs y hy => Or.inl (by
        rw [mem_singleton_iff.1 hy, zero_add, mem_ball_zero_iff, norm_smul,
          Real.norm_of_nonneg hs.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt hqr)
  have hside : ∀ t z, SignType.sign (Θ t z).2 = SignType.sign z.2 := fun t z => by
    simpa using hkeep (ContinuousLinearMap.snd ℝ _ ℝ) 0 (0, 1) rfl norm_snd_mul_norm_le
      (fun r _ y _ => by simp [hq2]) t z
  obtain ⟨Φ, hΦ, hΦe⟩ := he.exists_isotopy (hΘ.mono hball) hside
  refine ⟨Φ, hΦ, ?_⟩
  rw [nhdsSet_singleton] at hev
  rw [hΦe 1 p he.mem_source, he.apply_eq_zero, hev.self_of_nhds, hτ1, one_smul, zero_add,
    e.left_inv hq]

/-- **Transitivity on a level.**  On a connected regular level every point is carried to every
other one by an isotopy which keeps the sides. -/
theorem exists_isLevelIsotopy_apply_eq (hk : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ k)
    (hreg : ∀ x, k x = 0 → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k x ≠ 0)
    (hconn : IsPreconnected {x | k x = 0}) {p q : M} (hp : k p = 0) (hq : k q = 0) :
    ∃ Φ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M, IsLevelIsotopy k univ Φ ∧ Φ 1 p = q := by
  refine hconn.induction₂' (fun p q => ∃ Φ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M,
    IsLevelIsotopy k univ Φ ∧ Φ 1 p = q) (fun x hx => ?_) ?_ hp hq
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_exists_isLevelIsotopy hk hx
      (hreg x hx)), self_mem_nhdsWithin] with y hy hky
    obtain ⟨Φ, hΦ, hxy⟩ := hy hky
    exact ⟨⟨Φ, hΦ, hxy⟩, _, hΦ.symm, hxy ▸ (Φ 1).symm_apply_apply x⟩
  · rintro x y z - - - ⟨Φ, hΦ, rfl⟩ ⟨Φ', hΦ', rfl⟩
    exact ⟨_, hΦ.trans hΦ', rfl⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] in
/-- The chain rule at a point that is only known to be the image. -/
theorem hasMFDerivAt_comp_of_eq {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {N P : Type*} [TopologicalSpace N] [ChartedSpace V N]
    [TopologicalSpace P] [ChartedSpace W P] {f : M → N} {g : N → P} {x : M} {y : N}
    {f' : E →L[ℝ] V} {g' : V →L[ℝ] W} (hg : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, W) g y g')
    (hf : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, V) f x f') (h : f x = y) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, W) (g ∘ f) x (g'.comp f') := by
  subst h
  exact hg.comp x hf

/-- **Extension of a germ keeping the sides.**  A diffeomorphism which fixes the regular zero `p`,
keeps the sign of `k` near it and has positive determinant there agrees near `p` with the end of an
isotopy which keeps the sign of `k` and is supported near `p`. -/
theorem exists_isLevelIsotopy_eventuallyEq (hk : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ k) {p : M}
    (hp : k p = 0) (hreg : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k p ≠ 0) {Ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}
    (hΨp : Ψ p = p) (hside : ∀ᶠ x in 𝓝 p, SignType.sign (k (Ψ x)) = SignType.sign (k x))
    (hdet : 0 < ContinuousLinearMap.det (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ p))
    {O : Set M} (hO : O ∈ 𝓝 p) :
    ∃ Φ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M, IsLevelIsotopy k O Φ ∧ Φ 1 =ᶠ[𝓝 p] Ψ := by
  obtain ⟨e, he⟩ := exists_isSideChart hk hp hreg hO
  have hpe := he.mem_source
  have he0 : e.symm 0 = p := by rw [← he.apply_eq_zero, e.left_inv hpe]
  have h0t : (0 : SideSpace E) ∈ e.target := he.apply_eq_zero ▸ e.map_source hpe
  let G : SideSpace E → SideSpace E := fun z => e (Ψ (e.symm z))
  -- an open set on which all is defined
  obtain ⟨N, hN, hNo, hpN⟩ := eventually_nhds_iff.1 hside
  let U : Set (SideSpace E) := e.target ∩ e.symm ⁻¹' (Ψ ⁻¹' e.source ∩ N)
  have hU : IsOpen U := e.symm.isOpen_inter_preimage
    ((e.open_source.preimage Ψ.continuous).inter hNo)
  have h0U : (0 : SideSpace E) ∈ U := ⟨h0t, by
    show Ψ (e.symm 0) ∈ e.source ∧ e.symm 0 ∈ N
    rw [he0, hΨp]
    exact ⟨hpe, hpN⟩⟩
  have hGs : ContMDiffOn 𝓘(ℝ, SideSpace E) 𝓘(ℝ, SideSpace E) ∞ G U :=
    he.contMDiffOn.comp (Ψ.contMDiff.comp_contMDiffOn (he.contMDiffOn_symm.mono inter_subset_left))
      fun z hz => hz.2.1
  have hG0 : G 0 = 0 := by
    show e (Ψ (e.symm 0)) = 0
    rw [he0, hΨp, he.apply_eq_zero]
  have hsign : ∀ z ∈ U, SignType.sign (G z).2 = SignType.sign z.2 := fun z hz => by
    show SignType.sign (e (Ψ (e.symm z))).2 = _
    rw [he.snd_eq _ hz.2.1, hN _ hz.2.2, ← he.snd_eq _ (e.map_target hz.1), e.right_inv hz.1]
  -- the determinant does not depend on the chart
  let A : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ p
  let L : E →L[ℝ] SideSpace E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, SideSpace E) e p
  let L' : SideSpace E →L[ℝ] E := mfderiv 𝓘(ℝ, SideSpace E) 𝓘(ℝ, E) e.symm 0
  have hA : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ p A :=
    (Ψ.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  have hL : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, SideSpace E) e p L :=
    ((he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hpe)).mdifferentiableAt
      (by simp)).hasMFDerivAt
  have hL' : HasMFDerivAt 𝓘(ℝ, SideSpace E) 𝓘(ℝ, E) e.symm 0 L' :=
    ((he.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds h0t)).mdifferentiableAt
      (by simp)).hasMFDerivAt
  have h1 : L.comp L' = ContinuousLinearMap.id ℝ (SideSpace E) := by
    refine hasMFDerivAt_unique ((hasMFDerivAt_comp_of_eq hL hL' he0).congr_of_eventuallyEq ?_)
      (hasMFDerivAt_id _)
    filter_upwards [e.open_target.mem_nhds h0t] with z hz using (e.right_inv hz).symm
  have h2 : L'.comp L = ContinuousLinearMap.id ℝ E := by
    refine hasMFDerivAt_unique ((hasMFDerivAt_comp_of_eq hL' hL
      he.apply_eq_zero).congr_of_eventuallyEq ?_) (hasMFDerivAt_id _)
    filter_upwards [e.open_source.mem_nhds hpe] with z hz using (e.left_inv hz).symm
  have h3 : HasMFDerivAt 𝓘(ℝ, SideSpace E) 𝓘(ℝ, SideSpace E) G 0 (L.comp (A.comp L')) :=
    hasMFDerivAt_comp_of_eq hL (hasMFDerivAt_comp_of_eq hA hL' he0)
      ((congrArg Ψ he0).trans hΨp)
  have h4 : HasFDerivAt G (L.comp (A.comp L')) 0 := hasMFDerivAt_iff_hasFDerivAt.1 h3
  have hdetG : 0 < (fderiv ℝ G 0).det := by
    let B : E ≃ₗ[ℝ] SideSpace E := LinearEquiv.ofLinearMap (L : E →ₗ[ℝ] SideSpace E)
      (L' : SideSpace E →ₗ[ℝ] E) (congrArg ContinuousLinearMap.toLinearMap h1)
      (congrArg ContinuousLinearMap.toLinearMap h2)
    rw [h4.fderiv]
    exact hdet.trans_eq (LinearMap.det_conj (A : E →ₗ[ℝ] E) B).symm
  obtain ⟨Θ, hΘ, hΘs, hΘG⟩ := exists_supportedFamily_sideGerm e.open_target h0t hU h0U
    hGs.contDiffOn hG0 hsign hdetG
  obtain ⟨Φ, hΦ, hΦe⟩ := he.exists_isotopy hΘ hΘs
  refine ⟨Φ, hΦ, ?_⟩
  have hc : Tendsto e (𝓝 p) (𝓝 0) := he.apply_eq_zero ▸ e.continuousAt hpe
  filter_upwards [e.open_source.mem_nhds hpe, hc.eventually hΘG,
    hc.eventually (hU.mem_nhds h0U)] with x hx hx' hxU
  have h4 : Ψ (e.symm (e x)) ∈ e.source := hxU.2.1
  rw [hΦe 1 x hx, hx']
  show e.symm (e (Ψ (e.symm (e x)))) = Ψ x
  rw [e.left_inv h4, e.left_inv hx]

end FurtherTheory.FloerNaturality
