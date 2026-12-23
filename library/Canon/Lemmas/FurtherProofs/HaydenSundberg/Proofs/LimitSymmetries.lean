import Canon.Bridge.Proofs.Hyperbolic.VolumeContinuity.Continuity
import Canon.Bridge.Proofs.Hyperbolic.VolumeContinuity.Discreteness
import Canon.Hyperbolic.GeometricLimit
import Canon.Manifold3.Hyperbolisation.Proofs.Descent

/-!
# Symmetries of groups that converge to a group of finite covolume

Isometries that normalise the groups of a sequence with a limit group of finite covolume have, up
to elements of the groups, a limit isometry, for the volume bounds how far they move a point. The
limit normalises the limit group and acts on it as the isometries act on the groups.

## Main results

* `FurtherProofs.HaydenSundberg.isLimitGroup_of_isGeometricLimit`: a geometric limit is a limit
  along every free ultrafilter.
* `FurtherProofs.HaydenSundberg.exists_dist_apply_le`: points without small elements stay near.
* `FurtherProofs.HaydenSundberg.exists_symmetry_of_tendsto`: the limit symmetry.
-/

noncomputable section

open MeasureTheory Set Topology Filter Metric
open scoped ENNReal

namespace FurtherProofs.HaydenSundberg

open Hyperbolic
open Canon.UpperHalfSpace3 (hyperbolicMeasure)
open Hyperbolic.UpperHalfSpace (toOther)

variable {𝒰 : Ultrafilter ℕ}

/-- Isometries that converge along a free ultrafilter and have a property for almost all indices
have a subsequence with the property that converges to the same isometry. -/
theorem exists_strictMono_tendsto {δ : ℕ → UpperHalfSpace ≃ᵢ UpperHalfSpace}
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    (hg : ∀ p, Tendsto (fun n => δ n p) 𝒰 (𝓝 (g p))) {P : ℕ → Prop} (hP : ∀ᶠ n in 𝒰, P n) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ (∀ n, P (j n)) ∧
      ∀ p, Tendsto (fun n => δ (j n) p) atTop (𝓝 (g p)) := by
  obtain ⟨x, hx⟩ := TopologicalSpace.exists_dense_seq UpperHalfSpace
  have hfreq : ∀ n : ℕ, ∃ᶠ k in atTop, P k ∧ ∀ i ∈ Iic n,
      dist (δ k (x i)) (g (x i)) < 1 / ((n : ℝ) + 1) := fun n =>
    ((hP.and ((eventually_all_finite (finite_Iic n)).2 fun i _ =>
      Metric.tendsto_nhds.1 (hg (x i)) _ Nat.one_div_pos_of_nat)).frequently).filter_mono h𝒰
  obtain ⟨j, hj, hjP⟩ := extraction_forall_of_frequently hfreq
  refine ⟨j, hj, fun n => (hjP n).1, fun p => Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨i, hi⟩ := hx.exists_dist_lt p (show (0 : ℝ) < ε / 3 by positivity)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / 3 by positivity)
  refine ⟨max i N, fun n hn => ?_⟩
  have h1 := (hjP n).2 i ((le_max_left i N).trans hn)
  have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    Nat.one_div_le_one_div ((le_max_right i N).trans hn)
  have h3 := dist_triangle4 (δ (j n) p) (δ (j n) (x i)) (g (x i)) (g p)
  rw [(δ (j n)).dist_eq, g.dist_eq, dist_comm (x i) p] at h3
  linarith

/-- A compact set that the nontrivial elements of the limit group move off itself is eventually
moved off itself by those of the groups. -/
theorem eventually_eq_one_of_apply_mem {Γ : ℕ → Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    {G : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} (h : IsLimitGroup 𝒰 Γ G)
    {C : Set UpperHalfSpace} (hC : IsCompact C) (hCG : ∀ g ∈ G, ∀ p ∈ C, g p ∈ C → g = 1) :
    ∀ᶠ n in 𝒰, ∀ δ ∈ Γ n, ∀ p ∈ C, δ p ∈ C → δ = 1 := by
  by_contra hne
  have hbad : ∀ᶠ n in 𝒰, ∃ x : (UpperHalfSpace ≃ᵢ UpperHalfSpace) × UpperHalfSpace,
      x.1 ∈ Γ n ∧ x.1 ≠ 1 ∧ x.2 ∈ C ∧ x.1 x.2 ∈ C := by
    refine (Ultrafilter.eventually_not.2 hne).mono fun n hn => ?_
    push Not at hn
    obtain ⟨δ, hδ, p, hp, hδp, h1⟩ := hn
    exact ⟨(δ, p), hδ, h1, hp, hδp⟩
  obtain ⟨x, hx⟩ := hbad.choice
  obtain ⟨p, hp, hxp⟩ := hC.ultrafilter_le_nhds (𝒰.map fun n => (x n).2)
    (le_principal_iff.2 (hx.mono fun n hn => hn.2.2.1))
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall p
  obtain ⟨g, hg, hlim⟩ := h.exists_mem_tendsto (δ := fun n => (x n).1) (o := p) (C := R + R)
    (hx.mono fun n hn => hn.1) (hx.mono fun n hn =>
      (dist_triangle _ ((x n).1 (x n).2) _).trans (add_le_add
        (by rw [(x n).1.dist_eq, dist_comm]; exact mem_closedBall.1 (hR hn.2.2.1))
        (mem_closedBall.1 (hR hn.2.2.2))))
  have hgp : g p ∈ C := hC.isClosed.mem_of_tendsto
    ((tendsto_apply_of_tendsto hlim p).comp (tendsto_id.prodMk hxp))
    (hx.mono fun n hn => hn.2.2.2)
  obtain ⟨ρ, hρ, hρn⟩ := h.2.2 p
  have hlp := hlim p
  rw [hCG g hg p hp hgp] at hlp
  obtain ⟨n, h1, h2, h3⟩ := (hx.and (hρn.and (hlp.eventually (ball_mem_nhds _ hρ)))).exists
  exact ((h2 _ h1.1 h1.2.1).trans_lt (mem_ball.1 h3)).false

variable {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)] {Y : Type*} [TopologicalSpace Y]
  {S : ∀ n, CompleteStructure (X n)} {T : CompleteStructure Y}

/-- A geometric limit of the groups of complete structures is their limit along every free
ultrafilter. -/
theorem isLimitGroup_of_isGeometricLimit (h : IsGeometricLimit (fun n => (S n).Γ) T.Γ)
    (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) : IsLimitGroup 𝒰 (fun n => (S n).Γ) T.Γ := by
  have hlim : ∀ (δ : ℕ → UpperHalfSpace ≃ᵢ UpperHalfSpace) (g : UpperHalfSpace ≃ᵢ UpperHalfSpace),
      (∀ᶠ n in 𝒰, δ n ∈ (S n).Γ) → (∀ p, Tendsto (fun n => δ n p) 𝒰 (𝓝 (g p))) → g ∈ T.Γ :=
    fun δ g hδ hg => by
      obtain ⟨j, hj, hjS, hjg⟩ := exists_strictMono_tendsto h𝒰 hg hδ
      exact h.2 j (fun n => δ (j n)) g hj hjS hjg
  refine ⟨fun g hg => ?_, hlim, fun p => ?_⟩
  · obtain ⟨δ, hδ, hδg⟩ := h.1 g hg
    exact ⟨δ, .of_forall hδ, fun p => (hδg p).mono_left h𝒰⟩
  · obtain ⟨ρ, hρ, hρT⟩ := T.exists_pos_forall_mem_dist_lt p
    refine ⟨ρ / 3, div_pos hρ three_pos, exists_forall_le_dist_of_forall_limit
      (fun n => (S n).free) (fun n => (S n).properlyDiscontinuous) hρ fun δ R hδ hR => ?_⟩
    obtain ⟨g, hg⟩ := exists_tendsto_isometry (δ := δ) (o := p) (C := dist R p + 1)
      ((hR.dist tendsto_const_nhds).eventually (Iic_mem_nhds (lt_add_one _)))
    obtain rfl := tendsto_nhds_unique hR (hg p)
    by_contra! hne
    exact hne.1 (by rw [hρT g (hlim δ g hδ hg) (by rw [dist_comm]; exact hne.2)]; rfl)

/-- **Points without small elements stay near.** If groups have a limit group of finite covolume and
have no small elements at the points `q n`, then translates of these points stay in a ball. -/
theorem exists_dist_apply_le (h : IsLimitGroup 𝒰 (fun n => (S n).Γ) T.Γ) (hT : T.volume < ⊤)
    (o : UpperHalfSpace) {ε : ℝ} (hε : 0 < ε) {q : ℕ → UpperHalfSpace}
    (hq : ∀ᶠ n in 𝒰, ∀ δ ∈ (S n).Γ, δ ≠ 1 → 2 * ε ≤ dist (q n) (δ (q n))) :
    ∃ R, ∀ᶠ n in 𝒰, ∃ γ ∈ (S n).Γ, dist (γ (q n)) o ≤ R := by
  have hU := T.isUniformizingGroup
  have := hU.countable
  have : IsFiniteMeasureOnCompacts hyperbolicMeasure :=
    ⟨fun K hK => (Canon.UpperHalfSpace3.hyperbolicMeasure_ne_top_of_isCompact hK).lt_top⟩
  obtain ⟨D, hDm, hD⟩ := hU.exists_measurableSet_existsUnique
  have hvol := T.volume_eq_hyperbolicMeasure (.mk' hDm.nullMeasurableSet hD)
  have hv : volume (ball o ε) ≠ 0 := (isOpen_ball.measure_pos _ (nonempty_ball.2 hε)).ne'
  obtain ⟨C', hCD, hC', hlt⟩ := hDm.exists_isCompact_lt_add (hvol ▸ hT).ne hv
  set C := toOther ⁻¹' C'
  have hC : IsCompact C := toOther.toHomeomorph.isCompact_preimage.2 hC'
  rw [← hvol, ← image_preimage_eq C' toOther.surjective,
    UpperHalfSpace.hyperbolicMeasure_image_toOther hC.measurableSet] at hlt
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall o
  have hCT : ∀ g ∈ T.Γ, ∀ p ∈ C, g p ∈ C → g = 1 := fun g hg p hp hgp =>
    congrArg Subtype.val ((otherGroupEquiv T.Γ).injective (a₁ := ⟨g, hg⟩) (a₂ := 1)
      ((hD (toOther p)).unique (by rw [otherGroupEquiv_smul]; exact hCD hgp)
        (by rw [map_one, one_smul]; exact hCD hp)))
  refine ⟨ε + R, ?_⟩
  filter_upwards [eventually_eq_one_of_apply_mem h hC hCT, h.eventually_volume_lt hT hlt, hq]
    with n h1 h2 h3
  by_contra! hfar
  have hne : ∀ γ ∈ (S n).Γ, ∀ p ∈ C, ε ≤ dist (γ (q n)) p := fun γ hγ p hp => by
    by_contra! hlt
    exact (hfar γ hγ).not_ge ((dist_triangle _ p _).trans
      (add_le_add hlt.le (mem_closedBall.1 (hR hp))))
  have hdisj : Disjoint C (ball (q n) ε) := disjoint_left.2 fun p hp hpq =>
    (hne 1 (one_mem _) p hp).not_gt (by rw [dist_comm]; exact mem_ball.1 hpq)
  refine h2.not_ge ?_
  rw [UpperHalfSpace.volume_ball_eq o (q n), ← measure_union hdisj measurableSet_ball]
  refine le_iSup₂_of_le (C ∪ ball (q n) ε)
    ⟨hC.measurableSet.union measurableSet_ball, fun g hg hg1 => disjoint_left.2 ?_⟩ le_rfl
  rintro _ ⟨p, hp | hp, rfl⟩ (hgp | hgp)
  · exact hg1 (h1 g hg p hp hgp)
  · refine (hne g⁻¹ (inv_mem hg) p hp).not_gt ?_
    rw [← g.dist_eq, IsometryEquiv.apply_inv_self, dist_comm]
    exact mem_ball.1 hgp
  · refine (hne g hg _ hgp).not_gt ?_
    rw [g.dist_eq, dist_comm]
    exact mem_ball.1 hp
  · refine (h3 g hg hg1).not_gt ((dist_triangle _ (g p) _).trans_lt ?_)
    rw [g.dist_eq, dist_comm, two_mul]
    exact add_lt_add (mem_ball.1 hgp) (mem_ball.1 hp)

/-- A limit of isometries that normalise groups normalises their limit group. -/
theorem map_conj_eq_of_tendsto {Γ : ℕ → Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    {G : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} (h : IsLimitGroup 𝒰 Γ G)
    {f : ℕ → UpperHalfSpace ≃ᵢ UpperHalfSpace} {c : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hf : ∀ᶠ n in 𝒰, (Γ n).map (MulAut.conj (f n)).toMonoidHom = Γ n)
    (hc : ∀ p, Tendsto (fun n => f n p) 𝒰 (𝓝 (c p))) :
    G.map (MulAut.conj c).toMonoidHom = G := by
  refine le_antisymm ?_ fun g hg => ?_
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨δ, hδ, hδg⟩ := h.1 g hg
    refine h.2.1 (fun n => f n * δ n * (f n)⁻¹) _ ?_ fun p =>
      tendsto_mul_apply (g := c * g) (fun p => tendsto_mul_apply hc hδg p) (tendsto_inv_apply hc) p
    filter_upwards [hf, hδ] with n h1 h2
    rw [← h1]
    exact ⟨_, h2, rfl⟩
  · obtain ⟨δ, hδ, hδg⟩ := h.1 g hg
    refine ⟨c⁻¹ * g * c, h.2.1 (fun n => (f n)⁻¹ * δ n * f n) _ ?_ fun p =>
      tendsto_mul_apply (g := c⁻¹ * g) (h := c)
        (fun p => tendsto_mul_apply (g := ⇑c⁻¹) (tendsto_inv_apply hc) hδg p) hc p, by
        simp [mul_assoc]⟩
    filter_upwards [hf, hδ] with n h1 h2
    rw [← h1] at h2
    obtain ⟨ε, hε, hεδ⟩ := h2
    rw [← hεδ]
    simpa [mul_assoc] using hε

/-- **Limits of symmetries.** Isometries that normalise groups with a limit group of finite covolume
have, after multiplication by elements of the groups, a limit that normalises the limit group. -/
theorem exists_tendsto_symmetry (h : IsLimitGroup 𝒰 (fun n => (S n).Γ) T.Γ) (hT : T.volume < ⊤)
    {f : ℕ → UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hf : ∀ᶠ n in 𝒰, (S n).Γ.map (MulAut.conj (f n)).toMonoidHom = (S n).Γ) :
    ∃ (γ : ℕ → UpperHalfSpace ≃ᵢ UpperHalfSpace) (c : UpperHalfSpace ≃ᵢ UpperHalfSpace),
      (∀ᶠ n in 𝒰, γ n ∈ (S n).Γ) ∧ ∀ p, Tendsto (fun n => (γ n * f n) p) 𝒰 (𝓝 (c p)) := by
  set o := UpperHalfSpace.mk 0 1 one_pos
  obtain ⟨ε, hε, hεn⟩ := h.2.2 o
  obtain ⟨R, hR⟩ := exists_dist_apply_le h hT o (half_pos hε) (q := fun n => f n o) <| by
    filter_upwards [hεn, hf] with n h1 h2 δ hδ hδ1
    rw [← h2] at hδ
    obtain ⟨δ', hδ', rfl⟩ := hδ
    have h3 := h1 δ' hδ' fun he => hδ1 (by simp [he])
    rw [mul_div_cancel₀ _ two_ne_zero, dist_comm]
    refine h3.trans_eq ?_
    rw [← (f n).dist_eq]
    simp
  obtain ⟨γ, hγ⟩ := hR.choice
  obtain ⟨c, hc⟩ := exists_tendsto_isometry (δ := fun n => γ n * f n) (o := o) (C := R)
    (hγ.mono fun n hn => hn.2)
  exact ⟨γ, c, hγ.mono fun n hn => hn.1, hc⟩

/-- **Symmetries of approximating groups.** Let groups have a limit group `Γ` of finite covolume,
be images of `Γ` under homomorphisms `ρ n` that tend to the inclusion, and be normalised by
isometries `f n` outside them. Then one isometry `c` outside `Γ` normalises `Γ` and, for almost
all `n`, the conjugations by `c` and by an element of the coset of `f n` correspond under `ρ n`. -/
theorem exists_symmetry_of_tendsto [Group.FG T.Γ]
    (h : IsLimitGroup 𝒰 (fun n => (S n).Γ) T.Γ) (hT : T.volume < ⊤)
    {ρ : ℕ → T.Γ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)} (hρS : ∀ᶠ n in 𝒰, (ρ n).range = (S n).Γ)
    (hρ : ∀ g p, Tendsto (fun n => ρ n g p) 𝒰 (𝓝 (g.1 p)))
    {f : ℕ → UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hf : ∀ᶠ n in 𝒰, (S n).Γ.map (MulAut.conj (f n)).toMonoidHom = (S n).Γ)
    (hfS : ∀ᶠ n in 𝒰, f n ∉ (S n).Γ) :
    ∃ (c : UpperHalfSpace ≃ᵢ UpperHalfSpace) (φ : T.Γ ≃* T.Γ), c ∉ T.Γ ∧
      (∀ g, (φ g).1 = c * g * c⁻¹) ∧
      ∀ᶠ n in 𝒰, ∃ γ ∈ (S n).Γ, ∀ g, γ * f n * ρ n g * (γ * f n)⁻¹ = ρ n (φ g) := by
  obtain ⟨γ, c, hγ, hc⟩ := exists_tendsto_symmetry h hT hf
  have hF : ∀ᶠ n in 𝒰, (S n).Γ.map (MulAut.conj (γ n * f n)).toMonoidHom = (S n).Γ := by
    filter_upwards [hf, hγ] with n h1 h2
    rw [map_mul, show (MulAut.conj (γ n) * MulAut.conj (f n)).toMonoidHom =
      (MulAut.conj (γ n)).toMonoidHom.comp (MulAut.conj (f n)).toMonoidHom from rfl,
      ← Subgroup.map_map, h1]
    exact Subgroup.conj_smul_eq_self_of_mem h2
  have hcT := map_conj_eq_of_tendsto h hF hc
  set φ : T.Γ ≃* T.Γ := (T.Γ.equivMapOfInjective (MulAut.conj c).toMonoidHom
    (MulAut.conj c).injective).trans (MulEquiv.subgroupCongr hcT)
  have hφ : ∀ g, (φ g).1 = c * g * c⁻¹ := fun g => rfl
  have hmem : ∀ g, ∀ᶠ n in 𝒰, ρ n g ∈ (S n).Γ := fun g => hρS.mono fun n hn => hn ▸ ⟨g, rfl⟩
  have heq : ∀ g, ∀ᶠ n in 𝒰, γ n * f n * ρ n g * (γ n * f n)⁻¹ = ρ n (φ g) := fun g => by
    refine h.eventually_eq (g := c * g * c⁻¹) ?_ (hmem _) (fun p => tendsto_mul_apply (g := c * g.1)
      (fun p => tendsto_mul_apply hc (hρ g) p) (tendsto_inv_apply hc) p) (hρ _)
    filter_upwards [hF, hmem g] with n h1 h2
    rw [← h1]
    exact ⟨_, h2, rfl⟩
  obtain ⟨s, hs, hsf⟩ := Group.fg_iff.1 ‹Group.FG T.Γ›
  have hall : ∀ᶠ n in 𝒰, ∀ g, γ n * f n * ρ n g * (γ n * f n)⁻¹ = ρ n (φ g) :=
    ((eventually_all_finite hsf).2 fun g _ => heq g).mono fun n hn => DFunLike.congr_fun
      (MonoidHom.eq_of_eqOn_dense hs (f := (MulAut.conj (γ n * f n)).toMonoidHom.comp (ρ n))
        (g := (ρ n).comp φ.toMonoidHom) hn)
  refine ⟨c, φ, fun hcΓ => ?_, hφ, (hall.and hγ).mono fun n hn => ⟨γ n, hn.2, hn.1⟩⟩
  obtain ⟨n, h1, h2, h3, h4, h5⟩ := (hall.and (hγ.and (hfS.and
    (hρS.and (h.eventually_volume_lt hT hT))))).exists
  have hone := (S n).eq_one_of_forall_mul_comm h5.ne (T := (ρ n ⟨c, hcΓ⟩)⁻¹ * (γ n * f n))
    fun δ hδ => by
      obtain ⟨g, rfl⟩ := h4 ▸ hδ
      have h6 := h1 g
      rw [show φ g = ⟨c, hcΓ⟩ * g * ⟨c, hcΓ⟩⁻¹ from Subtype.ext (hφ g), map_mul, map_mul, map_inv,
        mul_inv_eq_iff_eq_mul] at h6
      rw [mul_assoc, h6]
      group
  refine h3 ((Subgroup.mul_mem_cancel_left _ h2).1 ?_)
  rw [inv_mul_eq_one.1 hone |>.symm, ← h4]
  exact ⟨_, rfl⟩

end FurtherProofs.HaydenSundberg

end
