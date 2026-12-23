/-
The points of a chart of a quotient of the half-plane.
-/
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Orbits
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Unique

/-!
# The points of a chart

If a group acts on the upper half-plane with compact quotient, every character of the ring of
functions on a chart of the quotient is the value at a point.  Otherwise a function in the kernel
would divide a function that is not in the kernel but has zeros of sufficiently high order.

## Main results

* `UnitaryBundles.exists_finite_of_eventually`: discrete invariant sets are finitely many orbits.
* `UnitaryBundles.exists_hasPoles_of_tendsto`: functions that change by linear maps have poles of
  bounded order.
* `UnitaryBundles.IsChart.exists_eq_of_tendsto`: invariant functions as functions on a chart.
* `UnitaryBundles.IsChart.surjective`: the characters of the ring of a chart.
-/

noncomputable section

open Filter Topology UpperHalfPlane LaszloTheta LowDimensionalTopology.TwistedHodge
open scoped MatrixGroups

namespace UnitaryBundles

variable {Γ : Type} [Group Γ] {j : Γ →* SL(2, ℝ)} {D : Set ℍ} {A : Type} [CommRing A] [Algebra ℂ A]
  {v : {z // z ∉ D} → A →ₐ[ℂ] ℂ}

/-- What holds off the complement of a chart holds next to every point. -/
theorem IsChart.eventually (hj : IsProperCocompact j) (h : IsChart j D v) {p : ℂ → Prop}
    (hp : ∀ z : ℍ, z ∉ D → p z) (z : ℍ) : ∀ᶠ w in 𝓝[≠] (z : ℂ), p w := by
  obtain ⟨S, hS, -, hD⟩ := h.exists_finite
  filter_upwards [eventually_notMem hj hS hD z] with w hw
  obtain ⟨w, hw, rfl⟩ := hw
  exact hp w hw

/-- **A discrete invariant set** consists of finitely many orbits. -/
theorem exists_finite_of_eventually (hj : IsProperCocompact j) (hD : ∀ γ z, j γ • z ∈ D ↔ z ∈ D)
    (h : ∀ z : ℍ, ∀ᶠ w in 𝓝[≠] (z : ℂ), ∀ z' ∈ D, (z' : ℂ) ≠ w) :
    ∃ S : Set ℍ, S.Finite ∧ ∀ z, z ∈ D ↔ ∃ γ, j γ • z ∈ S := by
  obtain ⟨K, hK, hKU, hcov⟩ := hj.2
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun x => {w | w ≠ x → ∀ z ∈ D, (z : ℂ) ≠ w})
    fun x hx => eventually_nhdsWithin_iff.1 (h ⟨x, hKU hx⟩)
  refine ⟨{z | z ∈ D ∧ (z : ℂ) ∈ t}, (t.finite_toSet.preimage
    UpperHalfPlane.coe_injective.injOn).subset fun z hz => hz.2, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · obtain ⟨γ, hγ⟩ := hcov z z.im_pos
    rw [moebius_coe] at hγ
    obtain ⟨x, hx, hxz⟩ := Set.mem_iUnion₂.1 (ht hγ)
    have hz' := (hD γ z).2 hz
    exact ⟨γ, hz', (not_not.1 fun hne => hxz hne _ hz' rfl : ((j γ • z : ℍ) : ℂ) = x) ▸ hx⟩
  · rintro ⟨γ, hγ, -⟩
    exact (hD γ z).1 hγ

/-- **Meromorphic functions that change by linear maps** have poles of bounded order. -/
theorem exists_hasPoles_of_tendsto {S : Set ℍ} (hS : S.Finite)
    (hD : ∀ z, z ∈ D ↔ ∃ γ, j γ • z ∈ S) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ → E} (hF : ∀ z : ℍ, MeromorphicAt F z)
    (hL : ∀ γ, ∃ L : E →L[ℂ] E, ∀ z : ℍ, ∀ᶠ w in 𝓝[≠] (z : ℂ), F w = L (F (moebius (j γ) w)))
    {u : {z // z ∉ D} → E} (hu : ∀ z, Tendsto F (𝓝[≠] (z.1 : ℂ)) (𝓝 (u z))) :
    ∃ n, ∀ l : E →L[ℂ] ℂ, HasPoles n fun z => l (u z) := by
  have hP : MeromorphicOn F upperHalfPlaneSet := fun z hz => by
    lift z to ℍ using hz
    exact hF z
  let G := toMeromorphicNFOn F upperHalfPlaneSet
  have hGn (z : ℍ) : MeromorphicNFAt G z := meromorphicNFOn_toMeromorphicNFOn _ _ z.im_pos
  have hGF (z : ℍ) : F =ᶠ[𝓝[≠] (z : ℂ)] G :=
    (hP.toMeromorphicNFOn_eq_self_on_nhdsNE z.im_pos).symm
  have hGa (z : {z // z ∉ D}) : AnalyticAt ℂ G z.1 :=
    (hGn z).meromorphicOrderAt_nonneg_iff_analyticAt.1 <| (meromorphicOrderAt_congr (hGF z)) ▸
      (tendsto_nhds_iff_meromorphicOrderAt_nonneg (hF z)).1 ⟨_, hu z⟩
  obtain ⟨n, hn⟩ := (hS.image fun s : ℍ => (-(meromorphicOrderAt F s).untop₀).toNat).bddAbove
  refine ⟨n, fun l => ⟨fun z => l (G z), fun z => congrArg l (tendsto_nhds_unique ((hu z).congr'
    (hGF z)) ((hGa z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)), fun z hz =>
      (l.analyticAt _).comp (hGa ⟨z, hz⟩), fun z hz => ?_⟩⟩
  obtain ⟨γ, hγ⟩ := (hD z).1 hz
  obtain ⟨L, hL⟩ := hL γ
  have h1 : ((-n : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt F ↑(j γ • z) := by
    have h1 := hn ⟨_, hγ, rfl⟩
    dsimp only at h1
    cases h2 : meromorphicOrderAt F ↑(j γ • z) with
    | top => exact le_top
    | coe k =>
      rw [h2, WithTop.untop₀_coe] at h1
      exact_mod_cast (by omega : -(n : ℤ) ≤ k)
  have h2 := (le_meromorphicOrderAt_smul (a := (j γ)⁻¹) (L := L) (hF _) h1 (by
    rw [inv_smul_smul, inv_inv]
    exact hL z)).2
  rw [inv_smul_smul, meromorphicOrderAt_congr (hGF z)] at h2
  exact ⟨meromorphicAt_clm l (hGn z).meromorphicAt,
    le_meromorphicOrderAt_clm l (hGn z).meromorphicAt h2⟩

/-- **Invariant meromorphic functions** that have values on a chart are functions on it. -/
theorem IsChart.exists_eq_of_tendsto (h : IsChart j D v) {F : ℂ → ℂ}
    (hF : ∀ z : ℍ, MeromorphicAt F z)
    (hinv : ∀ γ (z : ℍ), ∀ᶠ w in 𝓝[≠] (z : ℂ), F w = F (moebius (j γ) w))
    {u : {z // z ∉ D} → ℂ} (hu : ∀ z, Tendsto F (𝓝[≠] (z.1 : ℂ)) (𝓝 (u z))) :
    ∃ a, ∀ z, v z a = u z := by
  obtain ⟨S, hS, -, hD⟩ := h.exists_finite
  obtain ⟨n, hn⟩ := exists_hasPoles_of_tendsto hS hD hF (fun γ => ⟨.id ℂ ℂ, hinv γ⟩) hu
  refine (h.existsUnique n u (hn (.id ℂ ℂ)) fun γ z z' hz => ?_).exists
  have h1 := (hasDerivAt_moebius (j γ) z.1.im_pos).tendsto_nhdsNE
    (inv_ne_zero (pow_ne_zero _ (denom_moebius_ne_zero _ z.1.im_pos)))
  rw [moebius_coe, hz] at h1
  exact tendsto_nhds_unique ((hu z').comp h1) ((hu z).congr' (hinv γ z))

/-- **The characters of the ring of a chart** are the values at the points. -/
theorem IsChart.surjective (hj : IsProperCocompact j) (h : IsChart j D v) :
    Function.Surjective v := by
  intro χ
  by_contra! hχ
  obtain ⟨S, hS, -, hD⟩ := h.exists_finite
  obtain ⟨_, z₀, hz₀, -⟩ := (eventually_notMem hj hS hD I).exists
  obtain ⟨b, hb, hχb⟩ : ∃ b, b ≠ 0 ∧ χ b = 0 := by
    by_contra! hb
    refine hχ ⟨z₀, hz₀⟩ (AlgHom.ext fun a => ?_)
    have h1 : a = algebraMap ℂ A (χ a) := sub_eq_zero.1 (by_contra fun h1 => hb _ h1 (by simp))
    rw [h1]
    simp
  choose n hn using h.exists_hasPoles
  choose f hf hfa hfm using hn
  replace hf (a) (z : {z // z ∉ D}) : v z a = f a z.1 := hf a z
  have hfM (a) (z : ℍ) : MeromorphicAt (f a) z := by
    by_cases hz : z ∈ D
    exacts [(hfm a z hz).1, (hfa a z hz).meromorphicAt]
  have hf0 (a) (z : ℍ) (hz : z ∉ D) : 0 ≤ meromorphicOrderAt (f a) z :=
    (hfa a z hz).meromorphicOrderAt_nonneg
  have hlim (a) (z : {z // z ∉ D}) : Tendsto (f a) (𝓝[≠] (z.1 : ℂ)) (𝓝 (v z a)) := by
    rw [hf]
    exact (hfa a _ z.2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hmul (a a' : A) (z : ℍ) : meromorphicOrderAt (f (a * a')) z =
      meromorphicOrderAt (f a) z + meromorphicOrderAt (f a') z := by
    rw [← meromorphicOrderAt_mul (hfM a z) (hfM a' z)]
    refine meromorphicOrderAt_congr (h.eventually hj (fun w hw => ?_) z)
    rw [Pi.mul_apply, ← hf _ ⟨w, hw⟩, ← hf _ ⟨w, hw⟩, ← hf _ ⟨w, hw⟩, map_mul]
  -- the function `b` has isolated zeros
  have hbo (z : ℍ) : meromorphicOrderAt (f b) z ≠ ⊤ := by
    obtain ⟨z₁, hz₁⟩ : ∃ z₁ : {z // z ∉ D}, v z₁ b ≠ 0 := by
      by_contra! h1
      exact hb (h.eq_of_forall fun z => by rw [h1, map_zero])
    have hP : MeromorphicOn (f b) upperHalfPlaneSet := fun z hz => by
      lift z to ℍ using hz
      exact hfM b z
    refine hP.meromorphicOrderAt_ne_top_of_isPreconnected (convex_halfSpace_im_gt 0).isPreconnected
      z₁.1.im_pos z.im_pos ?_
    rw [(meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hfM b _))]
    exact ((hfa b _ z₁.2).continuousAt.eventually_ne (hf b z₁ ▸ hz₁)).filter_mono nhdsWithin_le_nhds
  have hne (z : ℍ) := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hfM b z)).1 (hbo z)
  obtain ⟨K, hK, hKU, hcov⟩ := hj.2
  obtain ⟨q, hq, hbq⟩ : ∃ q, χ q = 1 ∧ ∀ z : ℍ, (z : ℂ) ∈ K → z ∉ D →
      meromorphicOrderAt (f b) z ≤ meromorphicOrderAt (f q) z := by
    refine hK.induction_on (p := fun s => ∃ q, χ q = 1 ∧ ∀ z : ℍ, (z : ℂ) ∈ s → z ∉ D →
      meromorphicOrderAt (f b) z ≤ meromorphicOrderAt (f q) z) ⟨1, map_one χ, by simp⟩
      (fun s t hst ⟨q, hq, h1⟩ => ⟨q, hq, fun z hz => h1 z (hst hz)⟩) ?_ fun x hx => ?_
    · rintro s t ⟨q, hq, h1⟩ ⟨q', hq', h1'⟩
      refine ⟨q * q', by rw [map_mul, hq, hq', mul_one], fun z hz hzD => ?_⟩
      rw [hmul]
      rcases hz with hz | hz
      · exact (h1 z hz hzD).trans (le_add_of_nonneg_right (hf0 q' z hzD))
      · exact (h1' z hz hzD).trans (le_add_of_nonneg_left (hf0 q z hzD))
    have hx := hKU hx
    lift x to ℍ using hx
    obtain ⟨q, hq, hqx⟩ : ∃ q, χ q = 1 ∧ (x ∉ D →
        meromorphicOrderAt (f b) x ≤ meromorphicOrderAt (f q) x) := by
      by_cases hx : x ∈ D
      · exact ⟨1, map_one χ, fun h => (h hx).elim⟩
      obtain ⟨c, hc⟩ : ∃ c, v ⟨x, hx⟩ c ≠ χ c := by
        by_contra! h1
        exact hχ ⟨x, hx⟩ (AlgHom.ext h1)
      obtain ⟨m, hm⟩ : ∃ m : ℕ, meromorphicOrderAt (f b) x ≤ (m : ℤ) := by
        lift meromorphicOrderAt (f b) x to ℤ using hbo x with k
        exact ⟨k.toNat, WithTop.coe_le_coe.2 k.self_le_toNat⟩
      let c' := (χ c - v ⟨x, hx⟩ c)⁻¹ • (c - algebraMap ℂ A (v ⟨x, hx⟩ c))
      have h1 : χ c' = 1 := by
        simp [c', inv_mul_cancel₀ (sub_ne_zero.2 hc.symm)]
      have h2 : v ⟨x, hx⟩ c' = 0 := by simp [c']
      have h3 : ((1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (f c') x := by
        have h4 : 0 < meromorphicOrderAt (f c') x :=
          (tendsto_zero_iff_meromorphicOrderAt_pos (hfM c' x)).1 (h2 ▸ hlim c' ⟨x, hx⟩)
        cases h5 : meromorphicOrderAt (f c') x with
        | top => exact le_top
        | coe k => exact WithTop.coe_le_coe.2 (WithTop.coe_pos.1 (h5 ▸ h4))
      refine ⟨c' ^ m, by rw [map_pow, h1, one_pow], fun _ => hm.trans ?_⟩
      clear hm
      induction m with
      | zero => simpa using hf0 _ x hx
      | succ m ih =>
        rw [pow_succ, hmul, Nat.cast_succ, WithTop.coe_add]
        exact add_le_add ih h3
    refine ⟨{w | w ≠ x → f b w ≠ 0}, mem_nhdsWithin_of_mem_nhds
      (eventually_nhdsWithin_iff.1 (hne x)), q, hq, fun z hz hzD => ?_⟩
    rcases eq_or_ne (z : ℂ) x with hzx | hzx
    · obtain rfl := UpperHalfPlane.ext hzx
      exact hqx hzD
    · exact ((tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (hfM b z)).1 ⟨_, hz hzx,
        hf b ⟨z, hzD⟩ ▸ hlim b ⟨z, hzD⟩⟩).trans_le (hf0 q z hzD)
  have hinv (γ) (z : ℍ) : ∀ᶠ w in 𝓝[≠] (z : ℂ), (f q / f b) w = (f q / f b) (moebius (j γ) w) :=
    h.eventually hj (fun w hw => by
      have h1 := h.apply_smul γ ⟨w, hw⟩ ⟨_, fun h1 => hw ((h.smul_mem_iff γ w).1 h1)⟩ rfl
      rw [moebius_coe, Pi.div_apply, Pi.div_apply, ← hf _ ⟨w, hw⟩, ← hf _ ⟨w, hw⟩, ← h1, hf, hf]) z
  have hu (z : {z // z ∉ D}) : ∃ c, Tendsto (f q / f b) (𝓝[≠] (z.1 : ℂ)) (𝓝 c) := by
    obtain ⟨γ, hγ⟩ := hcov z.1 z.1.im_pos
    rw [moebius_coe] at hγ
    have h0 : 0 ≤ meromorphicOrderAt (f q / f b) ↑(j γ • z.1) := by
      have h0 := hbq _ hγ fun h1 => z.2 ((h.smul_mem_iff γ z).1 h1)
      rw [meromorphicOrderAt_div (hfM q _) (hfM b _)]
      lift meromorphicOrderAt (f b) ↑(j γ • z.1) to ℤ using hbo _ with k
      cases h1 : meromorphicOrderAt (f q) ↑(j γ • z.1) with
      | top => simp
      | coe m => exact WithTop.coe_le_coe.2 (sub_nonneg.2 (WithTop.coe_le_coe.1 (h1 ▸ h0)))
    have h1 := (le_meromorphicOrderAt_smul (a := (j γ)⁻¹) (L := .id ℂ ℂ) (n := 0)
      ((hfM q _).div (hfM b _)) h0 (by
        rw [inv_smul_smul, inv_inv]
        exact hinv γ z)).2
    rw [inv_smul_smul] at h1
    exact tendsto_nhds_of_meromorphicOrderAt_nonneg ((hfM q _).div (hfM b _)) h1
  choose u hu using hu
  obtain ⟨a, ha⟩ := h.exists_eq_of_tendsto (fun z => (hfM q z).div (hfM b z)) hinv hu
  have hab : a * b = q := h.eq_of_forall fun z => by
    rw [map_mul, ha]
    refine tendsto_nhds_unique_of_eventuallyEq ((hu z).mul (hlim b z)) (hlim q z) ?_
    filter_upwards [hne z] with w hw
    exact div_mul_cancel₀ _ hw
  rw [← hab, map_mul, hχb, mul_zero] at hq
  exact zero_ne_one hq

end UnitaryBundles
