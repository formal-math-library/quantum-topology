import Canon.Bridge.Proofs.Hyperbolic.Filling.Slopes
import Canon.Bridge.Proofs.Hyperbolic.MarkedTruncation
import Canon.Bridge.Proofs.SmithConjecture.Parabolic
import Canon.Lemmas.FundamentalGroup.InteriorPush
import Canon.Lemmas.Hyperbolic.ConjugateModel
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.FillingKernel
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.LimitSymmetries
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.FillingHolonomy

/-!
# Symmetries of long fillings

The fillings of a hyperbolic manifold with cusps along long slopes have groups that converge to its
group. If infinitely many of them have a symmetry that is no deck transformation, the symmetries
converge to a symmetry of the manifold with cusps, which acts on its group as they act on the groups
of the fillings.

## Main results

* `FurtherProofs.HaydenSundberg.exists_tendsto_conj`: the groups of long fillings converge.
* `FurtherProofs.HaydenSundberg.exists_symmetry_of_fillings`: the symmetry of the manifold.
-/

noncomputable section

open Set Topology Filter Metric
open scoped MatrixGroups Manifold ContDiff

namespace FurtherProofs.HaydenSundberg

open Hyperbolic
open Canon.UpperHalfSpace3 (hyperbolicMeasure toIsometryEquiv)

section Conjugate

variable {G : Type*} [Group G] {Γ : Subgroup G} {c f : G}

/-- Conjugations compose. -/
theorem map_conj_map_conj (Γ : Subgroup G) (c f : G) :
    (Γ.map (MulAut.conj f).toMonoidHom).map (MulAut.conj c).toMonoidHom =
      Γ.map (MulAut.conj (c * f)).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  ext g
  simp

/-- The conjugate of an element that normalises a group normalises the conjugate of the group. -/
theorem map_conj_conj_eq (h : Γ.map (MulAut.conj f).toMonoidHom = Γ) :
    (Γ.map (MulAut.conj c).toMonoidHom).map (MulAut.conj (c * f * c⁻¹)).toMonoidHom =
      Γ.map (MulAut.conj c).toMonoidHom := by
  rw [map_conj_map_conj, inv_mul_cancel_right, ← map_conj_map_conj, h]

/-- An element lies in a group when its conjugate lies in the conjugate of the group. -/
theorem conj_mem_map_conj_iff : c * f * c⁻¹ ∈ Γ.map (MulAut.conj c).toMonoidHom ↔ f ∈ Γ :=
  Subgroup.mem_map_iff_mem (f := (MulAut.conj c).toMonoidHom) (MulAut.conj c).injective

end Conjugate

/-- An injective homomorphism after a homomorphism does not change the slopes that it kills. -/
theorem isFillingMap_comp_iff {ι G G' G'' : Type*} [Group G] [Group G'] [Group G'']
    {m l : ι → G} {J : Set ι} {d : ι → ℤ × ℤ} {ρ : G →* G'} {f : G' →* G''}
    (hf : Function.Injective f) : IsFillingMap m l J d (f.comp ρ) ↔ IsFillingMap m l J d ρ := by
  have h1 : ∀ γ, f.comp ρ γ = 1 ↔ ρ γ = 1 := fun γ => map_eq_one_iff f hf
  have h2 : (f.comp ρ).ker = ρ.ker := Subgroup.ext h1
  exact ⟨fun ⟨h, h', h''⟩ => ⟨h2 ▸ h, fun i hi x y => (h1 _).symm.trans (h' i hi x y),
      fun i hi x y => (h1 _).symm.trans (h'' i hi x y)⟩,
    fun ⟨h, h', h''⟩ => ⟨h2 ▸ h, fun i hi x y => (h1 _).trans (h' i hi x y),
      fun i hi x y => (h1 _).trans (h'' i hi x y)⟩⟩

/-- The slopes of a filling map that is composed with an isomorphism. -/
theorem IsFillingMap.comp_mulEquiv {ι G G' G'' : Type*} [Group G] [Group G'] [Group G'']
    {m l : ι → G} {J : Set ι} {d : ι → ℤ × ℤ} {ρ : G' →* G''} (f : G ≃* G')
    (h : IsFillingMap (fun i => f (m i)) (fun i => f (l i)) J d ρ) :
    IsFillingMap m l J d (ρ.comp f.toMonoidHom) where
  ker_eq := by
    refine (congrArg (Subgroup.comap f.toMonoidHom) h.ker_eq).trans
      ((Subgroup.comap_normalClosure _ f).symm.trans (congrArg _ (Set.ext fun γ => ?_)))
    simp [← map_zpow, ← map_mul]
  eq_one_iff_of_notMem i hi x y := by simpa using h.eq_one_iff_of_notMem i hi x y
  eq_one_iff_of_mem i hi x y := by simpa using h.eq_one_iff_of_mem i hi x y

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {ι M : Type} [Finite ι]
  [TopologicalSpace M] {g : ι → SL(2, ℂ)} {h : ι → ℝ} {a b : ι → ℂ}
  {j : M → MulAction.orbitRel.Quotient (otherGroup S.Γ) Canon.UpperHalfSpace3}
  {e : ι → Canon.Torus → M} {m l : ι → S.Γ}

/-- **The groups of long fillings.** Fillings of a truncation along slopes that leave every finite
set have structures whose groups, suitably conjugated, converge geometrically to the group of the
truncation. Surjections that kill the slopes kill nothing else, and they converge, conjugated in
the same way, to the inclusion. -/
theorem exists_tendsto_conj [Group.FG S.Γ]
    (H : Canon.IsHoroballTruncationBy (otherGroup S.Γ) g h a b j e)
    (hlift : ∀ γ : otherGroup S.Γ, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1)
    (hm : ∀ i, otherGroupEquiv S.Γ (m i) = H.translation i 0 1)
    (hl : ∀ i, otherGroupEquiv S.Γ (l i) = H.translation i 1 0)
    {d : ℕ → ι → Canon.PrimitiveSurgeryCoefficient}
    (hd : ∀ E : ι → Finset (ℤ × ℤ), ∀ᶠ n in atTop, ∀ i pq, d n i = some pq → pq.1 ∉ E i)
    (N : ℕ → Type) [∀ n, TopologicalSpace (N n)]
    (hN : ∀ n, Canon.IsDehnFillingWithPrimitiveCoefficients e (d n) (N n))
    {Y : ℕ → Type*} [∀ n, TopologicalSpace (Y n)]
    (φ : ∀ n, Y n ≃ₜ Canon.manifoldInterior 3 (N n)) (S' : ∀ n, CompleteStructure (Y n))
    {J : ℕ → Set ι} {s : ℕ → ι → ℤ × ℤ} (hJ : ∀ n, ∀ i ∈ J n, ∃ pq, d n i = some pq)
    (hs : ∀ n i pq, d n i = some pq → i ∈ J n ∧ pq.1 = s n i)
    {π : ∀ n, S.Γ →* (S' n).Γ} (hπ : ∀ n, Function.Surjective (π n))
    (hπs : ∀ n, ∀ i ∈ J n, π n (m i ^ (s n i).1 * l i ^ (s n i).2) = 1) :
    ∃ (n₀ : ℕ) (c : ℕ → UpperHalfSpace ≃ᵢ UpperHalfSpace),
      IsGeometricLimit (fun n => ((S' (n₀ + n)).conjugate (c n)).Γ) S.Γ ∧
        (∀ γ p, Tendsto (fun n => (c n * π (n₀ + n) γ * (c n)⁻¹) p) atTop (𝓝 (γ.1 p))) ∧
        ∀ n, IsFillingMap m l (J (n₀ + n)) (s (n₀ + n)) (π (n₀ + n)) := by
  have := Fintype.ofFinite ι
  obtain ⟨-, D, -, hDf, hDfin, -, -⟩ := H.exists_interior_volume hlift
  obtain ⟨ψ, hψ⟩ := H.exists_interior_homeomorph
  have hD := H.isCuspData (h' := fun i => h i / ‖b i‖) fun i =>
    (mul_div_cancel₀ _ (norm_ne_zero_iff.2 (H.meridian_ne_zero i))).ge
  obtain ⟨H₀, U, F, k, T, u, hF, hu, hev⟩ := exists_tendsto_parameter H hd
  obtain ⟨_, _, _, _, _, _, hor⟩ := H.exists_deformationFamily_fillings hlift
  obtain ⟨E, hE⟩ := hor univ univ_mem
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((hd E).and (hev.and
    (hu.eventually (hF.eventually_measure_near hD hDf hDfin one_pos))))
  -- the structure with the holonomy group, and the surjection as a conjugate of the holonomy
  have key : ∀ n, n₀ ≤ n → Canon.DeformedEnd.IsDevelopedEnds H.meridianFrame
      (fun i => a i / b i) H₀ (F (u n)) (k (u n)) (T (u n)) (u n) ∧
      IsFillingMap m l (J n) (s n) (π n) ∧ ∃ c : UpperHalfSpace ≃ᵢ UpperHalfSpace,
        otherGroup ((S' n).conjugate c).Γ = (F (u n)).holonomy.range ∧
        ∀ γ, isometryGroupEquiv (c * π n γ * c⁻¹) =
          (F (u n)).holonomy (otherGroupEquiv S.Γ γ) := fun n hn => by
    obtain ⟨hdE, ⟨huU, hcoeff, hmoe⟩, hvol⟩ := hn₀ n hn
    obtain ⟨h1, h2, h3⟩ := hF.isDevelopedEnds_of_toReal huU hcoeff
    obtain ⟨R, hR⟩ := CompleteStructure.exists_otherGroup_eq
      ((h1.isUniformizingGroup_filling H ψ hψ h2 h3 (hN n)).congr (φ n).symm)
    have hRor : Canon.IsOrientableManifold 3 (Y n) := by
      obtain ⟨_, -, -, -, ho⟩ := hE _ hdE _ (hN n)
      exact ho.of_homeomorph (φ n).symm
    obtain ⟨D', -, hD'⟩ := R.isUniformizingGroup.exists_isFundamentalDomain
    have hRvol : R.volume < ⊤ := by
      rw [R.volume_eq_hyperbolicMeasure hD']
      exact (hvol h1 D' (hR ▸ hD')).1.lt_top
    have hRmoe : R.Γ ≤ orientationPreserving := fun f hf => by
      obtain ⟨γ, hγ⟩ : isometryGroupEquiv f ∈ (F (u n)).holonomy.range :=
        hR ▸ Subgroup.mem_map_of_mem _ hf
      obtain ⟨A, hA⟩ := hmoe γ
      obtain ⟨B, hB⟩ := hlift γ
      refine ⟨A * B, isometryGroupEquiv.injective ((isometryGroupEquiv_moebius _).trans
        (IsometryEquiv.ext fun q => ?_))⟩
      rw [← hγ, hA, map_mul, hB]
      rfl
    have hmem : ∀ γ, isometryGroupEquiv.symm ((F (u n)).holonomy (otherGroupEquiv S.Γ γ)) ∈ R.Γ :=
      fun γ => by
        obtain ⟨f, hf, hfγ⟩ : (F (u n)).holonomy (otherGroupEquiv S.Γ γ) ∈ otherGroup R.Γ :=
          hR ▸ ⟨_, rfl⟩
        rw [← hfγ]
        exact (isometryGroupEquiv.symm_apply_apply f).symm ▸ hf
    set ρ := (isometryGroupEquiv.symm.toMonoidHom.comp
      ((F (u n)).holonomy.comp (otherGroupEquiv S.Γ).toMonoidHom)).codRestrict R.Γ hmem
    have hρ : ∀ γ, isometryGroupEquiv (ρ γ).1 = (F (u n)).holonomy (otherGroupEquiv S.Γ γ) :=
      fun γ => isometryGroupEquiv.apply_symm_apply _
    have hρs : Function.Surjective ρ := fun f => by
      obtain ⟨δ, hδ⟩ : isometryGroupEquiv f.1 ∈ (F (u n)).holonomy.range :=
        hR ▸ Subgroup.mem_map_of_mem _ f.2
      obtain ⟨γ, rfl⟩ := (otherGroupEquiv S.Γ).surjective δ
      exact ⟨γ, Subtype.ext (isometryGroupEquiv.injective ((hρ γ).trans hδ))⟩
    have hfill : IsFillingMap m l (J n) (s n) ρ := by
      refine (isFillingMap_comp_iff (f := isometryGroupEquiv.toMonoidHom.comp R.Γ.subtype)
        (isometryGroupEquiv.injective.comp Subtype.val_injective)).1 ?_
      rw [show (isometryGroupEquiv.toMonoidHom.comp R.Γ.subtype).comp ρ =
        (F (u n)).holonomy.comp (otherGroupEquiv S.Γ).toMonoidHom from MonoidHom.ext hρ]
      refine IsFillingMap.comp_mulEquiv _ ?_
      simp only [hm, hl]
      refine isFillingMap_holonomy hD h1 (fun i hi => h2 i ?_) fun i hi => ?_
      · exact Option.eq_none_iff_forall_ne_some.2 fun pq hpq => hi (hs n i pq hpq).1
      · obtain ⟨pq, hpq⟩ := hJ n i hi
        have := h3 i (by rw [hpq]; rfl)
        simpa only [hpq, Option.get_some, (hs n i pq hpq).2] using this
    obtain ⟨c, hc⟩ := VolumeConjecture.Expansion.exists_conj_of_ker_le (S' n) R
      (R.volume_lt_top_of_isOrientableManifold (S' n) hRor hRvol).ne hRvol.ne hRmoe (π n) (hπ n)
      ρ hρs (hfill.ker_eq ▸ Subgroup.normalClosure_le_normal (by
        rintro _ ⟨i, hi, rfl⟩
        exact hπs n i hi))
    have hcρ : ∀ γ, c⁻¹ * π n γ * c⁻¹⁻¹ = ρ γ := fun γ => by
      rw [hc γ]
      group
    refine ⟨h1, ?_, c⁻¹, ?_, fun γ => (congrArg _ (hcρ γ)).trans (hρ γ)⟩
    · refine (isFillingMap_comp_iff (f := (MulAut.conj c⁻¹).toMonoidHom.comp (S' n).Γ.subtype)
        ((MulAut.conj c⁻¹).injective.comp Subtype.val_injective)).1 ?_
      rw [show ((MulAut.conj c⁻¹).toMonoidHom.comp (S' n).Γ.subtype).comp (π n) =
        R.Γ.subtype.comp ρ from MonoidHom.ext hcρ]
      exact (isFillingMap_comp_iff Subtype.val_injective).2 hfill
    · refine Eq.trans (congrArg otherGroup (Subgroup.ext fun f => ⟨?_, fun hf => ?_⟩)) hR
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨γ, hγ⟩ := hπ n ⟨x, hx⟩
        have hx' : c⁻¹ * x * c⁻¹⁻¹ = ρ γ := by rw [← hcρ, hγ]
        exact (congrArg (· ∈ R.Γ) hx').mpr (ρ γ).2
      · obtain ⟨γ, hγ⟩ := hρs ⟨f, hf⟩
        exact ⟨π n γ, (π n γ).2, (hcρ γ).trans (congrArg Subtype.val hγ)⟩
  choose hE' hfill c hc hcπ using fun n => key (n₀ + n) (Nat.le_add_right n₀ n)
  have hv : Tendsto (fun n => u (n₀ + n)) atTop (𝓝 0) :=
    hu.comp (tendsto_atTop_mono (fun n => Nat.le_add_left n n₀) tendsto_id)
  refine ⟨n₀, c, CompleteStructure.isGeometricLimit_holonomy hF hD hv hE' hc, fun γ p => ?_, hfill⟩
  have hlim := (UpperHalfSpace.toOther.symm.continuous.tendsto _).comp
    (hF.tendsto_holonomy hv (otherGroupEquiv S.Γ γ) (UpperHalfSpace.toOther p))
  rw [show (otherGroupEquiv S.Γ γ).1 = isometryGroupEquiv γ from rfl, isometryGroupEquiv_apply,
    IsometryEquiv.symm_apply_apply] at hlim
  refine hlim.congr fun n => ?_
  rw [Function.comp_apply, ← hcπ, isometryGroupEquiv_apply, IsometryEquiv.symm_apply_apply]

/-- **Symmetries of long fillings of a truncation.** Let fillings of a truncation along slopes that
leave every finite set have symmetries for infinitely many indices: isometries `f n` outside their
groups that normalise these. Then one isometry outside the group of the truncation normalises it
and corresponds, for infinitely many indices, to an isometry of the coset of `f n` under the
surjections of the groups. -/
theorem exists_symmetry_of_truncation [Group.FG S.Γ] (hvol : S.volume < ⊤)
    (H : Canon.IsHoroballTruncationBy (otherGroup S.Γ) g h a b j e)
    (hlift : ∀ γ : otherGroup S.Γ, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1)
    (hm : ∀ i, otherGroupEquiv S.Γ (m i) = H.translation i 0 1)
    (hl : ∀ i, otherGroupEquiv S.Γ (l i) = H.translation i 1 0)
    {d : ℕ → ι → Canon.PrimitiveSurgeryCoefficient}
    (hd : ∀ E : ι → Finset (ℤ × ℤ), ∀ᶠ n in atTop, ∀ i pq, d n i = some pq → pq.1 ∉ E i)
    (N : ℕ → Type) [∀ n, TopologicalSpace (N n)]
    (hN : ∀ n, Canon.IsDehnFillingWithPrimitiveCoefficients e (d n) (N n))
    {Y : ℕ → Type*} [∀ n, TopologicalSpace (Y n)]
    (φ : ∀ n, Y n ≃ₜ Canon.manifoldInterior 3 (N n)) (S' : ∀ n, CompleteStructure (Y n))
    {J : ℕ → Set ι} {s : ℕ → ι → ℤ × ℤ} (hJ : ∀ n, ∀ i ∈ J n, ∃ pq, d n i = some pq)
    (hs : ∀ n i pq, d n i = some pq → i ∈ J n ∧ pq.1 = s n i)
    {π : ∀ n, S.Γ →* (S' n).Γ} (hπ : ∀ n, Function.Surjective (π n))
    (hπs : ∀ n, ∀ i ∈ J n, π n (m i ^ (s n i).1 * l i ^ (s n i).2) = 1)
    {f : ℕ → UpperHalfSpace ≃ᵢ UpperHalfSpace} {P : ℕ → Prop} (hP : ∃ᶠ n in atTop, P n)
    (hf : ∀ n, P n → (S' n).Γ.map (MulAut.conj (f n)).toMonoidHom = (S' n).Γ ∧ f n ∉ (S' n).Γ) :
    ∃ (c : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ : S.Γ ≃* S.Γ), c ∉ S.Γ ∧
      (∀ γ, (ψ γ).1 = c * γ * c⁻¹) ∧
      ∃ᶠ n in atTop, P n ∧ IsFillingMap m l (J n) (s n) (π n) ∧
        ∃ δ : (S' n).Γ, ∀ γ, δ * f n * π n γ * (δ * f n)⁻¹ = π n (ψ γ) := by
  obtain ⟨n₀, c', hlim, hρ, hker⟩ :=
    exists_tendsto_conj H hlift hm hl hd N hN φ S' hJ hs hπ hπs
  have hP' : ∃ᶠ n in atTop, P (n₀ + n) := frequently_atTop.2 fun a => by
    obtain ⟨b, hb, hPb⟩ := frequently_atTop.1 hP (n₀ + a)
    exact ⟨b - n₀, by omega, by rwa [Nat.add_sub_cancel' (by omega)]⟩
  have := frequently_iff_neBot.1 hP'
  set 𝒰 := Ultrafilter.of (atTop ⊓ 𝓟 {n | P (n₀ + n)})
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop ⊓ 𝓟 {n | P (n₀ + n)} := Ultrafilter.of_le _
  have hP𝒰 : ∀ᶠ n in 𝒰, P (n₀ + n) := le_principal_iff.1 (h𝒰.trans inf_le_right)
  have h𝒰' := h𝒰.trans inf_le_left
  obtain ⟨c, ψ, hc, hψ, hev⟩ := exists_symmetry_of_tendsto
    (ρ := fun n => (MulAut.conj (c' n)).toMonoidHom.comp
      ((S' (n₀ + n)).Γ.subtype.comp (π (n₀ + n))))
    (isLimitGroup_of_isGeometricLimit hlim h𝒰') hvol (.of_forall fun n => by
      rw [MonoidHom.range_comp, MonoidHom.range_comp, MonoidHom.range_eq_top.2 (hπ _),
        ← MonoidHom.range_eq_map, Subgroup.range_subtype]
      rfl)
    (fun γ p => (hρ γ p).mono_left h𝒰')
    (hP𝒰.mono fun n hn => map_conj_conj_eq (c := c' n) (hf _ hn).1)
    (hP𝒰.mono fun n hn => fun hmem => (hf _ hn).2 (conj_mem_map_conj_iff.1 hmem))
  refine ⟨c, ψ, hc, hψ, (tendsto_atTop_mono (fun n => Nat.le_add_left n n₀) tendsto_id).frequently
    (Frequently.filter_mono (Eventually.frequently ?_) h𝒰')⟩
  filter_upwards [hP𝒰, hev] with n h1 ⟨γ, hγ, h2⟩
  obtain ⟨δ, hδ, rfl⟩ := hγ
  refine ⟨h1, hker n, ⟨δ, hδ⟩, fun γ => (MulAut.conj (c' n)).injective ?_⟩
  simpa [mul_assoc] using h2 γ

/-- The group of a complete structure on the interior of a compact manifold is finitely
generated. -/
theorem fg_group_of_interior {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (S : CompleteStructure ((𝓡∂ 3).interior M)) : Group.FG S.Γ := by
  obtain ⟨y, ⟨e⟩⟩ := Manifold.exists_interior_fundamentalGroup_mulEquiv (J := 𝓡∂ 3)
    (S.proj (UpperHalfSpace.mk 0 1 one_pos) : M)
  obtain ⟨q, rfl⟩ := S.proj_isQuotientCoveringMap.surjective y
  have := Canon.fundamentalGroup_fg_of_isCompact (𝓡∂ 3)
    (S.proj (UpperHalfSpace.mk 0 1 one_pos) : M)
  let f := (e.symm.trans (S.proj_isQuotientCoveringMap.fundamentalGroupEquiv ⟨q, rfl⟩)).trans
      (MulEquiv.inv' S.Γ).symm
  exact Group.fg_of_surjective (f := f.toMonoidHom) f.surjective

/-- **Symmetries of long fillings.** Let `M` be a compact orientable manifold with boundary tori
whose interior has a structure of finite volume with group `Γ`, and let fillings along slopes that
leave every finite set have symmetries for infinitely many indices: isometries `f n` outside the
groups of structures on the fillings that normalise these groups. Then one isometry outside `Γ`
normalises `Γ` and corresponds, for infinitely many indices, to an isometry of the coset of `f n`
under given surjections of `Γ` onto the groups that kill the slopes. -/
theorem exists_symmetry_of_fillings {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {k : ℕ} (T : Manifold3.BoundaryTori M k)
    (hor : Manifold.IsOrientableB (𝓡∂ 3) M) (S : CompleteStructure ((𝓡∂ 3).interior M))
    (hvol : S.volume < ⊤) :
    ∃ b : S.CuspBasis k,
      (∀ i p q, S.HasSlope Subtype.val (T.curve i p q) (b.meridian i) (b.longitude i) p q) ∧
      ∀ (J : ℕ → Set (Fin k)) (s : ℕ → Fin k → ℤ × ℤ),
        (∀ n, ∀ i ∈ J n, IsCoprime (s n i).1 (s n i).2) →
        (∀ E : Finset (ℤ × ℤ), ∀ᶠ n in atTop, ∀ i ∈ J n, s n i ∉ E) →
        ∀ (X : ℕ → Type*) [∀ n, TopologicalSpace (X n)],
          (∀ n, Manifold3.IsDehnFilling M (fun i : J n => range (T.torus i))
            (fun i : J n => T.curve i (s n i).1 (s n i).2) (X n)) →
          ∀ (Y : ℕ → Type*) [∀ n, TopologicalSpace (Y n)]
            (_ : ∀ n, Y n ≃ₜ ↥(TopManifold.boundary 3 (X n))ᶜ) (S' : ∀ n, CompleteStructure (Y n))
            (π : ∀ n, S.Γ →* (S' n).Γ), (∀ n, Function.Surjective (π n)) →
            (∀ n, ∀ i ∈ J n, π n (b.meridian i ^ (s n i).1 * b.longitude i ^ (s n i).2) = 1) →
            ∀ (f : ℕ → UpperHalfSpace ≃ᵢ UpperHalfSpace) (P : ℕ → Prop), (∃ᶠ n in atTop, P n) →
            (∀ n, P n → (S' n).Γ.map (MulAut.conj (f n)).toMonoidHom = (S' n).Γ ∧
              f n ∉ (S' n).Γ) →
            ∃ (c : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ : S.Γ ≃* S.Γ), c ∉ S.Γ ∧
              (∀ γ, (ψ γ).1 = c * γ * c⁻¹) ∧
              ∃ᶠ n in atTop, P n ∧ IsFillingMap b.meridian b.longitude (J n) (s n) (π n) ∧
                ∃ δ : (S' n).Γ, ∀ γ, δ * f n * π n γ * (δ * f n)⁻¹ = π n (ψ γ) := by
  have := fg_group_of_interior S
  obtain ⟨c, g, a, b, M₀, e, H, hlift, hm, hl, hslope⟩ := S.exists_markedTruncation T hor hvol
  have hfill := CompleteStructure.exists_filling_homeomorph_boundaryTori T c H hm hl
    IsEmbedding.subtypeVal Subtype.range_coe hslope
  refine ⟨c, hslope, fun J s hs hE X _ hX Y _ φ S' π hπ hπs f P hP hf => ?_⟩
  choose d N _ hJ hd hN hφ using fun n => hfill (J n) (s n) (hs n) (X n) (hX n)
  exact exists_symmetry_of_truncation hvol H hlift hm hl (fun E => by
      filter_upwards [hE (Finset.univ.biUnion E)] with n hn i pq hpq hmem
      obtain ⟨hi, heq⟩ := hd n i pq hpq
      exact hn i hi (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, heq ▸ hmem⟩))
    N hN (fun n => (φ n).trans (hφ n).some) S' hJ hd hπ hπs hP hf

end FurtherProofs.HaydenSundberg

end
