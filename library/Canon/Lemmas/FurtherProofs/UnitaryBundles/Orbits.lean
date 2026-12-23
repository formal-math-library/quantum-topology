/-
Functions on the half-plane with poles in finitely many orbits.
-/
import Canon.Lemmas.FurtherProofs.LaszloTheta.Estimate.Divisor
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Basic

/-!
# Functions that change by matrices

A vector function on the upper half-plane which changes by matrices under the elements of a group
has poles of the same order at all points of an orbit, and the rule for its values extends to the
points where it has no poles.

## Main results

* `UnitaryBundles.eventually_notMem`: finitely many orbits are discrete.
* `UnitaryBundles.exists_mem_mulVec`: the rule for generators gives the rule for the group.
* `UnitaryBundles.le_meromorphicOrderAt_smul`: the orders at the points of an orbit.
* `UnitaryBundles.mulVec_of_forall_notMem`: the rule extends.
-/

noncomputable section

open Filter Topology UpperHalfPlane LaszloTheta LowDimensionalTopology.TwistedHodge
open scoped MatrixGroups

namespace UnitaryBundles

variable {Γ : Type} [Group Γ] {j : Γ →* SL(2, ℝ)} {D : Set ℍ} {M : ℕ}

/-- Next to every point of the half-plane there is no point of finitely many orbits. -/
theorem eventually_notMem (hj : IsProperCocompact j) {S : Set ℍ} (hS : S.Finite)
    (hD : ∀ z, z ∈ D ↔ ∃ γ, j γ • z ∈ S) (z : ℍ) :
    ∀ᶠ w in 𝓝[≠] (z : ℂ), ∃ z' : ℍ, z' ∉ D ∧ (z' : ℂ) = w := by
  obtain ⟨K, hK, hzK, hKU⟩ := exists_compact_between (isCompact_singleton (x := (z : ℂ)))
    isOpen_upperHalfPlaneSet (by simpa using z.im_pos)
  have h1 := hj.1 K ((fun z : ℍ => (z : ℂ)) '' S) hK hKU (hS.image _).isCompact (by
    rintro _ ⟨w, -, rfl⟩
    exact w.im_pos)
  have h2 : {w | w ∈ K ∧ ∃ z' ∈ D, (z' : ℂ) = w}.Finite := by
    refine (h1.image2 (fun γ (s : ℍ) => moebius (j γ)⁻¹ s) hS).subset ?_
    rintro _ ⟨hw, z', hz', rfl⟩
    obtain ⟨γ, hγ⟩ := (hD z').1 hz'
    exact ⟨γ, ⟨_, hw, _, hγ, (moebius_coe _ _).symm⟩, _, hγ,
      (moebius_coe _ _).trans (by rw [inv_smul_smul])⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 (hzK rfl)),
    mem_nhdsWithin_of_mem_nhds ((h2.sdiff (t := {(z : ℂ)})).isClosed.isOpen_compl.mem_nhds
      fun h => h.2 rfl), self_mem_nhdsWithin] with w hw hn hne
  exact ⟨⟨w, hKU hw⟩, fun h => hn ⟨⟨hw, _, h, rfl⟩, hne⟩, rfl⟩

/-- A function that changes by invertible matrices under generators does so under the group; the
matrices are in a subgroup with those of the generators. -/
theorem exists_mem_mulVec {X : Type*} {s : X → Γ} (hs : Subgroup.closure (Set.range s) = ⊤)
    (hD : ∀ γ z, j γ • z ∈ D ↔ z ∈ D) {T : Subgroup (Γ × (Matrix (Fin M) (Fin M) ℂ)ˣ)}
    {u : {z // z ∉ D} → Fin M → ℂ} (hu : ∀ x, ∃ R : (Matrix (Fin M) (Fin M) ℂ)ˣ, (s x, R) ∈ T ∧
      ∀ z z' : {z // z ∉ D}, j (s x) • z.1 = z' → u z' = R.1.mulVec (u z)) (γ : Γ) :
    ∃ R : (Matrix (Fin M) (Fin M) ℂ)ˣ, (γ, R) ∈ T ∧
      ∀ z z' : {z // z ∉ D}, j γ • z.1 = z' → u z' = R.1.mulVec (u z) := by
  induction (show γ ∈ Subgroup.closure (Set.range s) from hs ▸ Subgroup.mem_top γ) using
    Subgroup.closure_induction with
  | mem _ hx =>
    obtain ⟨x, rfl⟩ := hx
    exact hu x
  | one => exact ⟨1, one_mem T, fun z z' h => by
      rw [Units.val_one, Matrix.one_mulVec,
        Subtype.ext (h.symm.trans (by simp) : z'.1 = z.1)]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨R, hR, ha⟩ := ha
    obtain ⟨R', hR', hb⟩ := hb
    refine ⟨R * R', mul_mem hR hR', fun z z' h => ?_⟩
    rw [ha ⟨j b • z.1, fun h' => z.2 ((hD b _).1 h')⟩ z' (by rw [← h, map_mul, mul_smul]),
      hb z _ rfl, Matrix.mulVec_mulVec, Units.val_mul]
  | inv a _ ha =>
    obtain ⟨R, hR, ha⟩ := ha
    refine ⟨R⁻¹, inv_mem hR, fun z z' h => ?_⟩
    rw [ha z' z (by rw [← h, map_inv, smul_inv_smul]), Matrix.mulVec_mulVec, Units.inv_mul,
      Matrix.one_mulVec]

/-- The order of a pole at a translate of a point. -/
theorem le_meromorphicOrderAt_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E}
    {a : SL(2, ℝ)} {z : ℍ} {L : E →L[ℂ] E} {n : ℤ} (hf : MeromorphicAt f z)
    (hn : (n : WithTop ℤ) ≤ meromorphicOrderAt f z)
    (hL : ∀ᶠ w in 𝓝[≠] ((a • z : ℍ) : ℂ), f w = L (f (moebius a⁻¹ w))) :
    MeromorphicAt f (a • z : ℍ) ∧ (n : WithTop ℤ) ≤ meromorphicOrderAt f (a • z : ℍ) := by
  set z' := a • z
  have hm : moebius a⁻¹ z' = z := by rw [moebius_coe, inv_smul_smul]
  have ha : AnalyticAt ℂ (moebius a⁻¹) z' := (differentiableOn_halfPlane_moebius a⁻¹).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds z'.im_pos)
  have hd : deriv (moebius a⁻¹) z' ≠ 0 := by
    rw [(hasDerivAt_moebius a⁻¹ z'.im_pos).deriv]
    exact inv_ne_zero (pow_ne_zero _ (denom_moebius_ne_zero a⁻¹ z'.im_pos))
  have h3 : MeromorphicAt (f ∘ moebius a⁻¹) z' :=
    (meromorphicAt_comp_iff_of_deriv_ne_zero ha hd).2 (hm.symm ▸ hf)
  have h4 : (n : WithTop ℤ) ≤ meromorphicOrderAt (f ∘ moebius a⁻¹) z' := by
    rwa [meromorphicOrderAt_comp_of_deriv_ne_zero ha hd, hm]
  exact ⟨(meromorphicAt_clm L h3).congr (hL.mono fun _ hw => hw.symm),
    (le_meromorphicOrderAt_clm L h3 h4).trans (meromorphicOrderAt_congr hL).ge⟩

/-- The order of a pole in the coordinate at a point. -/
theorem le_meromorphicOrderAt_iff_exists {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {x : ℂ} {n : ℕ} :
    MeromorphicAt f x ∧ ((-n : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f x ↔
      ∃ b, AnalyticAt ℂ b 0 ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ^ n • f (x + s) = b s := by
  have h1 : map (fun s => x + s) (𝓝[≠] 0) = 𝓝[≠] x := by
    rw [map_add_left_nhdsNE, add_zero]
  constructor
  · rintro ⟨hf, hn⟩
    obtain ⟨b, hb, hfb⟩ := (le_meromorphicOrderAt_iff hf).1 hn
    refine ⟨fun s => b (x + s), AnalyticAt.comp_of_eq hb (by fun_prop) (add_zero _), ?_⟩
    rw [← h1, eventually_map] at hfb
    filter_upwards [hfb, self_mem_nhdsWithin] with s hs hne
    rw [hs, add_sub_cancel_left, smul_smul, ← zpow_natCast, ← zpow_add₀ hne, add_neg_cancel,
      zpow_zero, one_smul]
  · rintro ⟨b, hb, hfb⟩
    have hb' : AnalyticAt ℂ (fun w => b (w - x)) x :=
      AnalyticAt.comp_of_eq hb (by fun_prop) (sub_self _)
    have h2 : ∀ᶠ w in 𝓝[≠] x, f w = (w - x) ^ (-n : ℤ) • b (w - x) := by
      rw [← h1, eventually_map]
      filter_upwards [hfb, self_mem_nhdsWithin] with s hs hne
      rw [add_sub_cancel_left, ← hs, smul_smul, ← zpow_natCast, ← zpow_add₀ hne, neg_add_cancel,
        zpow_zero, one_smul]
    have h3 : MeromorphicAt (fun w : ℂ => (w - x) ^ (-n : ℤ)) x := by fun_prop
    have hf : MeromorphicAt f x :=
      (h3.fun_smul hb'.meromorphicAt).congr (h2.mono fun w hw => hw.symm)
    exact ⟨hf, (le_meromorphicOrderAt_iff hf).2 ⟨_, hb', h2⟩⟩

/-- A function with poles that changes by a matrix off finitely many orbits does so everywhere. -/
theorem mulVec_of_forall_notMem (hj : IsProperCocompact j) {S D' : Set ℍ} (hS : S.Finite)
    (hD : ∀ z, z ∈ D' ↔ ∃ γ, j γ • z ∈ S) (hDD : D ⊆ D') {n : ℕ} {u : {z // z ∉ D} → Fin M → ℂ}
    (hu : ∀ i, HasPoles n fun z => u z i) {γ : Γ} {R : Matrix (Fin M) (Fin M) ℂ}
    (h : ∀ z z' : {z // z ∉ D}, z.1 ∉ D' → j γ • z.1 = z' → u z' = R.mulVec (u z))
    {z z' : {z // z ∉ D}} (hz : j γ • z.1 = z') : u z' = R.mulVec (u z) := by
  choose f hf ha _ using hu
  have hf' : ∀ z : {z // z ∉ D}, (fun i => f i z.1) = u z := fun z => funext fun i => (hf i z).symm
  have hc : ∀ z : {z // z ∉ D}, ContinuousAt (fun (w : ℂ) i => f i w) z.1 := fun z =>
    continuousAt_pi.2 fun i => (ha i z.1 z.2).continuousAt
  have hm : moebius (j γ) z.1 = z'.1 := by rw [moebius_coe, hz]
  have h1 : Tendsto (fun w i => f i (moebius (j γ) w)) (𝓝[≠] (z.1 : ℂ)) (𝓝 (u z')) := by
    rw [← hf' z', ← hm]
    exact ((hm ▸ hc z').comp (hasDerivAt_moebius (j γ) z.1.im_pos).continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds
  have h2 : Tendsto (fun (w : ℂ) => R.mulVec fun i => f i w) (𝓝[≠] (z.1 : ℂ))
      (𝓝 (R.mulVec (u z))) := by
    rw [← hf' z]
    exact (R.mulVecLin.toContinuousLinearMap.continuous.continuousAt.comp (hc z)).tendsto.mono_left
      nhdsWithin_le_nhds
  refine tendsto_nhds_unique_of_eventuallyEq h1 h2 ?_
  filter_upwards [eventually_notMem hj hS hD z.1] with w hw
  obtain ⟨w, hw, rfl⟩ := hw
  have h3 : j γ • w ∉ D := fun h => hw (by
    obtain ⟨δ, hδ⟩ := (hD _).1 (hDD h)
    exact (hD w).2 ⟨δ * γ, by rwa [map_mul, mul_smul]⟩)
  rw [moebius_coe, hf' ⟨_, h3⟩, hf' ⟨w, fun h => hw (hDD h)⟩]
  exact h _ _ hw rfl

end UnitaryBundles
