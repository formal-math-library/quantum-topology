import Canon.Lemmas.Cluster.Scattering.ClusterUnique
import Canon.Lemmas.Cluster.Scattering.Mutation.Shear
import Canon.Lemmas.Cluster.Scattering.SignConstant
import Canon.Lemmas.Cluster.Scattering.ThetaProduct

/-!
# Sums over broken lines only see the exchangeable coordinates

Let a bijection of the indices carry the exchangeable indices of a matrix to those of a second
one and the square part of the first to that of the second.  Then a cluster family of the second
pulls back to one of the first, and the sums over broken lines of two diagrams agree for exponents
that have corresponding exchangeable coordinates, whatever the other rows and coordinates are.

## Main statement

* `GarsideBaxter.DonaldsonThomas.lineSum_reindex`.
-/

open Cluster Matrix Finset Filter

namespace GarsideBaxter.DonaldsonThomas

variable {ι κ : Type*} {ex : Finset ι} {ex' : Finset κ}
  (e : ι ≃ κ) (he : ∀ i, i ∈ ex ↔ e i ∈ ex')

/-- A degree with its indices renamed. -/
noncomputable def reindexDegree : (ex →₀ ℕ) ≃+ (ex' →₀ ℕ) :=
  Finsupp.domCongr (e.subtypeEquiv he)

/-- The value of a renamed degree. -/
theorem reindexDegree_apply (n : ex →₀ ℕ) (j : ex) :
    reindexDegree e he n (e.subtypeEquiv he j) = n j := by
  simp [reindexDegree, Finsupp.domCongr]

/-- Renaming keeps the degree. -/
theorem degree_reindexDegree (n : ex →₀ ℕ) : (reindexDegree e he n).degree = n.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, ← (e.subtypeEquiv he).sum_comp]
  exact Finset.sum_congr rfl fun j _ => reindexDegree_apply e he n j

/-- Renaming keeps the greatest common divisor. -/
theorem gcd_reindexDegree (n : ex →₀ ℕ) :
    Finset.univ.gcd (reindexDegree e he n) = Finset.univ.gcd n := by
  refine Nat.dvd_antisymm (Finset.dvd_gcd fun j _ => ?_) (Finset.dvd_gcd fun j _ => ?_)
  · exact reindexDegree_apply e he n j ▸ Finset.gcd_dvd (Finset.mem_univ _)
  · obtain ⟨j, rfl⟩ := (e.subtypeEquiv he).surjective j
    exact (reindexDegree_apply e he n j).symm ▸ Finset.gcd_dvd (Finset.mem_univ _)

/-- Renaming keeps the order. -/
theorem reindexDegree_le {n n' : ex →₀ ℕ} :
    reindexDegree e he n ≤ reindexDegree e he n' ↔ n ≤ n' := by
  refine ⟨fun h j => ?_, fun h j => ?_⟩
  · simpa only [reindexDegree_apply] using h (e.subtypeEquiv he j)
  · obtain ⟨j, rfl⟩ := (e.subtypeEquiv he).surjective j
    simpa only [reindexDegree_apply] using h j

/-- The covector of a renamed degree. -/
theorem wallNormal_reindexDegree (n : ex →₀ ℕ) (i : ι) :
    wallNormal (reindexDegree e he n) (e i) = wallNormal n i := by
  by_cases hi : i ∈ ex
  · rw [wallNormal_coe n ⟨i, hi⟩, ← reindexDegree_apply e he n ⟨i, hi⟩]
    exact wallNormal_coe _ (e.subtypeEquiv he ⟨i, hi⟩)
  · rw [wallNormal_of_notMem n hi, wallNormal_of_notMem _ fun h => hi ((he i).2 h)]

variable [Fintype ι] [Fintype κ]

/-- The pairing of a renamed point. -/
theorem intPairing_comp_symm (c : κ → ℤ) (y : ι → ℝ) :
    intPairing c (y ∘ e.symm) = intPairing (c ∘ e) y := by
  simp only [intPairing, dotProduct, Function.comp_apply]
  rw [← e.sum_comp]
  simp

/-- The pairing of a renamed degree and a renamed point. -/
theorem intPairing_reindex (n : ex →₀ ℕ) (y : ι → ℝ) :
    intPairing (wallNormal (reindexDegree e he n)) (y ∘ e.symm) =
      intPairing (wallNormal n) y := by
  rw [intPairing_comp_symm]
  exact congrArg (intPairing · y) (funext (wallNormal_reindexDegree e he n))

/-- The height on an exponent with corresponding exchangeable coordinates. -/
theorem wallHeight_reindex {m : ι → ℤ} {m' : κ → ℤ} (hm : ∀ j ∈ ex, m' (e j) = m j)
    (n : ex →₀ ℕ) : wallHeight (reindexDegree e he n) m' = wallHeight n m := by
  simp only [wallHeight, dotProduct]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ ex
  · rw [hm i hi, wallNormal_reindexDegree e he]
  · rw [wallNormal_reindexDegree e he, wallNormal_of_notMem n hi, mul_zero, mul_zero]

/-- Generic points rename to generic points. -/
theorem isGenericOn_comp_symm {c : κ → ℤ} {y : ι → ℝ} (h : IsGenericOn (c ∘ e) y) :
    IsGenericOn c (y ∘ e.symm) := by
  refine ⟨by rw [intPairing_comp_symm, h.1], fun a ha => ?_⟩
  obtain ⟨p, q, hp, hpq⟩ := h.2 (a ∘ e) (by rw [← intPairing_comp_symm, ha])
  refine ⟨p, q, hp, funext fun i => ?_⟩
  obtain ⟨i, rfl⟩ := e.surjective i
  exact congrFun hpq i

/-- The velocity of a renamed path. -/
theorem deriv_comp_symm {γ : ℝ → ι → ℝ} {t : ℝ} (hγ : DifferentiableAt ℝ γ t) :
    deriv (fun u => γ u ∘ e.symm) t = deriv γ t ∘ e.symm :=
  HasDerivAt.deriv (hasDerivAt_pi.2 fun i => hasDerivAt_pi.1 hγ.hasDerivAt (e.symm i))

/-- Generic paths rename to generic paths. -/
theorem isGenericPath_comp_symm {γ : ℝ → ι → ℝ} (hγ : IsGenericPath γ) :
    IsGenericPath fun t => γ t ∘ e.symm := by
  have hd : Differentiable ℝ γ := hγ.1.differentiable (by simp)
  refine ⟨contDiff_pi.2 fun i => contDiff_pi.1 hγ.1 (e.symm i), fun t ht h0 => ?_,
    isGenericOn_comp_symm e hγ.2.2.1, isGenericOn_comp_symm e hγ.2.2.2.1, fun t ht c hc hct => ?_⟩
  · refine hγ.2.1 t ht (funext fun i => ?_)
    simpa [deriv_comp_symm e (hd t)] using congrFun h0 (e i)
  · obtain ⟨h1, h2⟩ := hγ.2.2.2.2 t ht (c ∘ e)
      (fun h => hc (funext fun i => by simpa using congrFun h (e.symm i)))
      (by rw [← intPairing_comp_symm]; exact hct)
    refine ⟨isGenericOn_comp_symm e h1, ?_⟩
    rw [deriv_comp_symm e (hd t), intPairing_comp_symm]
    exact h2

/-- Crossing times rename to crossing times. -/
theorem isCrossingTimes_comp_symm {γ : ℝ → ι → ℝ} {N : ℕ} {ts : List ℝ} {n : ℝ → ex →₀ ℕ}
    (h : IsCrossingTimes γ N ts n) :
    IsCrossingTimes (fun t => γ t ∘ e.symm) N ts fun t => reindexDegree e he (n t) := by
  refine ⟨h.1, fun t ht => ?_, fun t ht ν hν hd hz => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h.2.1 t ht
    exact ⟨h1, by rwa [gcd_reindexDegree], by rwa [degree_reindexDegree],
      by rwa [intPairing_reindex]⟩
  · obtain ⟨μ, rfl⟩ := (reindexDegree e he).surjective ν
    obtain ⟨hmem, c, hc⟩ := h.2.2 t ht μ (fun h0 => hν (by rw [h0, map_zero]))
      (by rwa [degree_reindexDegree] at hd) (by rwa [intPairing_reindex] at hz)
    exact ⟨hmem, c, by rw [hc, map_nsmul]⟩

section

variable [DecidableEq ι] [DecidableEq κ] {k : Type*} [CommRing k] {q : kˣ}
  {B : Matrix ι ex ℤ} {B' : Matrix κ ex' ℤ}

omit [Fintype ι] [Fintype κ] in
/-- The pairs with a given sum, renamed. -/
theorem antidiagonal_reindexDegree (ν : ex →₀ ℕ) :
    antidiagonal (reindexDegree e he ν) =
      (antidiagonal ν).map ((reindexDegree e he).toEquiv.prodCongr
        (reindexDegree e he).toEquiv).toEmbedding := by
  ext ⟨a, b⟩
  obtain ⟨a, rfl⟩ := (reindexDegree e he).surjective a
  obtain ⟨b, rfl⟩ := (reindexDegree e he).surjective b
  simp [mem_antidiagonal, ← map_add]

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] in
/-- The exponent of a degree has corresponding exchangeable coordinates. -/
theorem wallExponent_reindex (hB : ∀ i j : ex, B' (e i) (e.subtypeEquiv he j) = B i j)
    (n : ex →₀ ℕ) {i : ι} (hi : i ∈ ex) :
    wallExponent B' (reindexDegree e he n) (e i) = wallExponent B n i := by
  simp only [wallExponent, mulVec, dotProduct, Function.comp_apply]
  rw [← (e.subtypeEquiv he).sum_comp]
  exact Finset.sum_congr rfl fun j _ => by
    rw [reindexDegree_apply, ← hB ⟨i, hi⟩ j]

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] in
/-- Exponents with corresponding exchangeable coordinates keep them under translations. -/
theorem add_wallExponent_reindex (hB : ∀ i j : ex, B' (e i) (e.subtypeEquiv he j) = B i j)
    {m : ι → ℤ} {m' : κ → ℤ} (hm : ∀ j ∈ ex, m' (e j) = m j) (n : ex →₀ ℕ) :
    ∀ j ∈ ex, (m' + wallExponent B' (reindexDegree e he n)) (e j) =
      (m + wallExponent B n) j := fun j hj => by
  simp [hm j hj, wallExponent_reindex e he hB n hj]

/-- A composite of crossings only sees the square part and the exchangeable coordinates. -/
theorem coeff_eventProduct_reindex (hB : ∀ i j : ex, B' (e i) (e.subtypeEquiv he j) = B i j)
    (L : List ((ex →₀ ℕ) × PowerSeries k × SignType)) :
    ∀ {m : ι → ℤ} {m' : κ → ℤ}, (∀ j ∈ ex, m' (e j) = m j) → ∀ ν : ex →₀ ℕ,
      MvPowerSeries.coeff (reindexDegree e he ν) (eventProduct B' q
          (L.map fun x => (reindexDegree e he x.1, x.2.1, x.2.2)) m') =
        MvPowerSeries.coeff ν (eventProduct B q L m) := by
  induction L with
  | nil =>
    intro m m' _ ν
    simp only [List.map_nil, eventProduct, MvPowerSeries.coeff_one]
    exact if_congr (by rw [EmbeddingLike.map_eq_zero_iff]) rfl rfl
  | cons x L ih =>
    intro m m' hm ν
    simp only [List.map_cons, eventProduct, coeff_crossingComp]
    rw [antidiagonal_reindexDegree, Finset.sum_map]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Equiv.coe_toEmbedding, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
      AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
    rw [ih (add_wallExponent_reindex e he hB hm p.1) p.2]
    congr 1
    simp only [wallAutomorphism, MvPowerSeries.coeff_apply, monomialAutomorphism]
    rw [degree_reindexDegree, wallHeight_reindex e he hm]
    refine Finset.sum_congr rfl fun j _ => if_congr ?_ rfl rfl
    rw [← map_nsmul, (reindexDegree e he).injective.eq_iff]

/-- The family of the first matrix pulled back from one of the second. -/
noncomputable def pullbackFamily (F' : (ex' →₀ ℕ) → (κ → ℝ) → PowerSeries k) :
    (ex →₀ ℕ) → (ι → ℝ) → PowerSeries k :=
  fun n y => F' (reindexDegree e he n) (y ∘ e.symm)

omit [DecidableEq ι] [DecidableEq κ] [CommRing k] in
/-- The crossings of a renamed path. -/
theorem map_crossingEvent_reindex (F' : (ex' →₀ ℕ) → (κ → ℝ) → PowerSeries k) {γ : ℝ → ι → ℝ}
    (hγ : IsGenericPath γ) (n : ℝ → ex →₀ ℕ) (ts : List ℝ) :
    ts.map (crossingEvent F' (fun t => γ t ∘ e.symm) fun t => reindexDegree e he (n t)) =
      (ts.map (crossingEvent (pullbackFamily e he F') γ n)).map
        fun x => (reindexDegree e he x.1, x.2.1, x.2.2) := by
  rw [List.map_map]
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply, crossingEvent, pullbackFamily,
    deriv_comp_symm e (hγ.1.differentiable (by simp) t), intPairing_reindex]

/-- A consistent family pulls back to a consistent one. -/
theorem isConsistentFamily_pullback (hB : ∀ i j : ex, B' (e i) (e.subtypeEquiv he j) = B i j)
    {F' : (ex' →₀ ℕ) → (κ → ℝ) → PowerSeries k} (hF' : IsConsistentFamily B' q F') :
    IsConsistentFamily B q (pullbackFamily e he F') := by
  refine ⟨fun n y => hF'.1 _ _, fun γ γ' hγ hγ' h0 h1 ν ts ts' n n' hts hts' m => ?_⟩
  have hm : ∀ j ∈ ex, (m ∘ e.symm) (e j) = m j := fun j _ => by simp
  rw [← coeff_eventProduct_reindex e he hB _ hm, ← map_crossingEvent_reindex e he F' hγ,
    ← coeff_eventProduct_reindex e he hB (ts'.map _) hm, ← map_crossingEvent_reindex e he F' hγ']
  refine hF'.2 _ _ (isGenericPath_comp_symm e hγ) (isGenericPath_comp_symm e hγ')
    (by simp [h0]) (by simp [h1]) _ ts ts' _ _ ?_ ?_ _ <;> rw [degree_reindexDegree]
  · exact isCrossingTimes_comp_symm e he hts
  · exact isCrossingTimes_comp_symm e he hts'

/-- The transport pulls back. -/
theorem coeff_pathTransport_reindex (hB : ∀ i j : ex, B' (e i) (e.subtypeEquiv he j) = B i j)
    {F' : (ex' →₀ ℕ) → (κ → ℝ) → PowerSeries k} (hF' : IsConsistentFamily B' q F')
    {a b : ι → ℝ} (ha : IsGenericOn 0 a) (hb : IsGenericOn 0 b) {m : ι → ℤ} {m' : κ → ℤ}
    (hm : ∀ j ∈ ex, m' (e j) = m j) (ν : ex →₀ ℕ) :
    MvPowerSeries.coeff (reindexDegree e he ν)
        (pathTransport B' q F' (a ∘ e.symm) (b ∘ e.symm) m') =
      MvPowerSeries.coeff ν (pathTransport B q (pullbackFamily e he F') a b m) := by
  rcases eq_or_ne a b with rfl | hne
  · rw [pathTransport_self, pathTransport_self, MvPowerSeries.coeff_one, MvPowerSeries.coeff_one]
    exact if_congr (by rw [EmbeddingLike.map_eq_zero_iff]) rfl rfl
  obtain ⟨γ, hγ, rfl, rfl, -⟩ := exists_isGenericPath_segment hne ha hb isOpen_univ
    fun _ _ => Set.mem_univ _
  obtain ⟨ts, n, hts⟩ := hγ.exists_isCrossingTimes (ex := ex) ν.degree
  have hne' : γ 0 ∘ e.symm ≠ γ 1 ∘ e.symm := fun h =>
    hne (funext fun i => by simpa using congrFun h (e i))
  rw [(isConsistentFamily_pullback e he hB hF').coeff_pathTransport_eq hγ hne hts le_rfl,
    hF'.coeff_pathTransport_eq (isGenericPath_comp_symm e hγ) hne'
      (isCrossingTimes_comp_symm e he hts) (degree_reindexDegree e he ν).le,
    map_crossingEvent_reindex e he F' hγ, coeff_eventProduct_reindex e he hB _ hm]

end

section

variable [DecidableEq ι] [DecidableEq κ] {K : Type*} [Field K] [CharZero K]
  {B : Matrix ι ex ℤ} {B' : Matrix κ ex' ℤ} {d : ι → ℕ+} {d' : κ → ℕ+}

/-- The far series of a renamed degree, for equal multipliers. -/
theorem farSeries_reindexDegree (hd : ∀ i, d' (e i) = d i) (n : ex →₀ ℕ) :
    farSeries K d' (reindexDegree e he n) = farSeries K d n := by
  by_cases h : ∃ i : ex, n = Finsupp.single i 1
  · obtain ⟨i, rfl⟩ := h
    have hi : reindexDegree e he (Finsupp.single i 1 : ex →₀ ℕ) =
        Finsupp.single (e.subtypeEquiv he i) 1 := by
      simp [reindexDegree, Finsupp.domCongr]
    have hL : multiplierLcm d' = multiplierLcm d := by
      simp only [multiplierLcm]
      rw [← Finset.map_univ_equiv e, Finset.map_eq_image, Finset.lcm_image]
      exact congrArg _ (funext fun i => by simp [hd])
    rw [hi, farSeries_single, farSeries_single, rescaleExponent, rescaleExponent,
      normalMultiplier_single, normalMultiplier_single, hL,
      show ((e.subtypeEquiv he i : ex') : κ) = e i from rfl, hd]
  · rw [farSeries_of_ne d fun i hi => h ⟨i, hi⟩, farSeries_of_ne d' fun i hi => h ?_]
    obtain ⟨i, rfl⟩ := (e.subtypeEquiv he).surjective i
    exact ⟨i, (reindexDegree e he).injective (hi.trans (by simp [reindexDegree, Finsupp.domCongr]))⟩

/-- The pullback of the family of a cluster diagram of the second matrix is the family of any
cluster diagram of the first. -/
theorem coeff_pullback_eq (hB : ∀ i j : ex, B' (e i) (e.subtypeEquiv he j) = B i j)
    (hd : ∀ i, d' (e i) = d i) {𝔇 : ScatteringDiagram B K} (h : 𝔇.IsClusterDiagram d)
    {𝔇' : ScatteringDiagram B' K} (h' : 𝔇'.IsClusterDiagram d') {n : ex →₀ ℕ}
    (hn : Finset.univ.gcd n = 1) {y : ι → ℝ} (hy : IsGenericOn (wallNormal n) y) (j : ℕ) :
    PowerSeries.coeff j ((𝔇.rescale d).wallFunctionAt n y) =
      PowerSeries.coeff j (pullbackFamily e he (𝔇'.rescale d').wallFunctionAt n y) := by
  have hF' := h'.isConsistentFamily_rescale h'.skew
  have hid : Units.map (RingHom.id K).toMonoidHom (1 : Kˣ) = 1 := map_one _
  refine IsConsistentFamily.map_coeff_eq (RingHom.id K) (h.isConsistentFamily_rescale h.skew)
    (hid.symm ▸ isConsistentFamily_pullback e he hB hF')
    (fun n i => (wallExponent B n i : ℝ))
    (fun n => by rw [intPairing_intCast, dotProduct_comm,
      wallExponent_dotProduct_wallNormal h.skew, Int.cast_zero])
    (fun n y hn hy j _ => ?_) hn hy j
  set n' := reindexDegree e he n with hn'def
  have hn' : Finset.univ.gcd n' = 1 := by rwa [gcd_reindexDegree]
  set u : ι → ℝ := fun i => (wallExponent B n i : ℝ) with hu
  set u' : κ → ℝ := fun i => (wallExponent B' n' i : ℝ) with hu'
  obtain ⟨T₁, hT₁⟩ := h.exists_coeff_rescale_eq_farSeries h.skew hn y j
  obtain ⟨T₂, hT₂⟩ := h'.exists_coeff_rescale_eq_farSeries h'.skew hn' (y ∘ e.symm) j
  have hpair : ∀ ν : ex →₀ ℕ, intPairing (wallNormal (reindexDegree e he ν)) u' =
      intPairing (wallNormal ν) u := fun ν => by
    simp only [hu, hu', intPairing_intCast]
    rw [dotProduct_comm, dotProduct_comm (wallNormal ν), ← wallHeight, ← wallHeight,
      wallHeight_reindex e he fun i hi => wallExponent_reindex e he hB n hi]
  have hstab : ∀ a b : ℝ, ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ T' ≥ T₀,
      SignType.sign (a + T * b) = SignType.sign (a + T' * b) := by
    intro a b
    rcases eq_or_ne b 0 with rfl | hb
    · exact ⟨0, fun T _ T' _ => by simp⟩
    refine ⟨|a| / |b| + 1, fun T hT T' hT' => ?_⟩
    have key : ∀ S ≥ |a| / |b| + 1, SignType.sign (a + S * b) = SignType.sign b := by
      intro S hS
      have hb' := abs_pos.2 hb
      have h1 : |a| < S * |b| := (div_lt_iff₀ hb').1 (by linarith)
      rcases lt_or_gt_of_ne hb with hb0 | hb0
      · rw [sign_neg hb0, sign_neg]
        rw [abs_of_neg hb0] at h1
        linarith [le_abs_self a]
      · rw [sign_pos hb0, sign_pos]
        rw [abs_of_pos hb0] at h1
        linarith [neg_abs_le a]
    rw [key T hT, key T' hT']
  choose T₃ hT₃ using fun ν : ex →₀ ℕ =>
    hstab (intPairing (wallNormal ν) y) (intPairing (wallNormal ν) u)
  have hfin : {ν : ex →₀ ℕ | ν.degree ≤ j * n.degree}.Finite :=
    (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun _ => j * n.degree)).subset fun ν hν i =>
      (Finsupp.le_degree i ν).trans hν
  obtain ⟨T₄, hT₄⟩ := (hfin.image T₃).bddAbove
  refine ⟨max T₁ T₄, fun T hT hgen => ?_⟩
  obtain ⟨T', hT', hgen'⟩ := (isGenericOn_comp_symm e (c := wallNormal n') (y := y)
      (by rwa [show wallNormal n' ∘ e = wallNormal n from
        funext (wallNormal_reindexDegree e he n)])).exists_add_smul_ge (u := u')
    (by rw [hn'def, hpair]; simp only [hu, intPairing_intCast]
        rw [dotProduct_comm, wallExponent_dotProduct_wallNormal h.skew, Int.cast_zero])
    (max T₂ T₄)
  rw [RingHom.id_apply, hT₁ T ((le_max_left _ _).trans hT) hgen, pullbackFamily, ← hn'def,
    hF'.coeff_eq_of_sign_eq hn' (N := j * n.degree) ?_ hgen' ?_ (le_of_eq (by
      rw [hn'def, degree_reindexDegree])),
    hT₂ T' ((le_max_left _ _).trans hT') hgen', hn'def, farSeries_reindexDegree e he hd]
  · exact isGenericOn_comp_symm e (by
      rwa [show wallNormal n' ∘ e = wallNormal n from funext (wallNormal_reindexDegree e he n)])
  · intro ν hν
    obtain ⟨ν, rfl⟩ := (reindexDegree e he).surjective ν
    rw [degree_reindexDegree] at hν
    rw [intPairing_reindex, intPairing_add_right, intPairing_smul_right, intPairing_add_right,
      intPairing_smul_right, intPairing_reindex, hpair]
    exact hT₃ ν T ((hT₄ ⟨ν, hν, rfl⟩).trans ((le_max_right _ _).trans hT)) T'
      ((hT₄ ⟨ν, hν, rfl⟩).trans ((le_max_right _ _).trans hT'))

/-- **The sums over broken lines only see the exchangeable part**: they agree for exponents with
corresponding exchangeable coordinates. -/
theorem lineSum_reindex (hB : ∀ i j : ex, B' (e i) (e.subtypeEquiv he j) = B i j)
    (hd : ∀ i, d' (e i) = d i) {𝔇 : ScatteringDiagram B K} (h : 𝔇.IsClusterDiagram d)
    {𝔇' : ScatteringDiagram B' K} (h' : 𝔇'.IsClusterDiagram d') (ν : ex →₀ ℕ) :
    ∀ {m : ι → ℤ} {m' : κ → ℤ}, (∀ j ∈ ex, m' (e j) = m j) →
      ∀ {Q : ι → ℝ}, IsGenericOn 0 Q →
        (𝔇'.rescale d').lineSum 1 m' (Q ∘ e.symm) (reindexDegree e he ν) =
          (𝔇.rescale d).lineSum 1 m Q ν := by
  classical
  have hF := h.isConsistentFamily_rescale h.skew
  have hF' := h'.isConsistentFamily_rescale h'.skew
  have hgen0 : ∀ {y : ι → ℝ}, IsGenericOn 0 y → IsGenericOn (0 : κ → ℤ) (y ∘ e.symm) :=
    fun hy => isGenericOn_comp_symm e hy
  induction hN : ν.degree using Nat.strong_induction_on generalizing ν with
  | _ N ih =>
    subst hN
    intro m m' hm Q hQ
    obtain ⟨f, hf, hfar⟩ := exists_isFarPoint (m + wallExponent B ν) ν
    have hfar' : IsFarPoint (f ∘ e.symm) (m' + wallExponent B' (reindexDegree e he ν))
        (reindexDegree e he ν) := by
      intro p hp hne
      obtain ⟨p, rfl⟩ := (reindexDegree e he).surjective p
      rw [wallHeight_reindex e he (add_wallExponent_reindex e he hB hm ν)] at hne ⊢
      rw [intPairing_reindex]
      exact hfar p ((reindexDegree_le e he).1 hp) hne
    rw [ScatteringDiagram.lineSum_pathTransport h'.skew hF' m' (hgen0 hf) (hgen0 hQ),
      ScatteringDiagram.lineSum_pathTransport h.skew hF m hf hQ,
      antidiagonal_reindexDegree, Finset.sum_map]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [Equiv.coe_toEmbedding, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
      AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
    congr 1
    · rcases (Finsupp.degree_mono ((mem_antidiagonal.1 hp) ▸ le_self_add :
          p.1 ≤ ν)).lt_or_eq with hlt | heq
      · exact ih _ hlt p.1 rfl hm hf
      · have hp1 : p.1 = ν := by
          have h2 := congrArg Finsupp.degree (mem_antidiagonal.1 hp)
          rw [map_add, heq] at h2
          have := (Finsupp.degree_eq_zero_iff p.2).1 (by omega)
          simpa [this] using mem_antidiagonal.1 hp
        rw [hp1, ScatteringDiagram.lineSum_of_isFarPoint h.skew hF hf hfar,
          ScatteringDiagram.lineSum_of_isFarPoint h'.skew hF' (hgen0 hf) hfar']
        exact if_congr (by rw [EmbeddingLike.map_eq_zero_iff]) rfl rfl
    · rw [coeff_pathTransport_reindex e he hB hF' hf hQ
        (add_wallExponent_reindex e he hB hm p.1)]
      exact congrArg (fun Θ => MvPowerSeries.coeff p.2 (Θ (m + wallExponent B p.1)))
        ((isConsistentFamily_pullback e he hB hF').pathTransport_congr hF
          (fun n hn y hy j => (coeff_pullback_eq e he hB hd h h' hn hy j).symm) hf hQ)

end

end GarsideBaxter.DonaldsonThomas
