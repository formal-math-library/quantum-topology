/-
Coordinates of space round a row of flat strips.
-/
import Canon.Bridge.Proofs.Export.Skein.BoxInsertionPlanar
import Canon.Lemmas.Clasper.PureBraidMirror
import Canon.Lemmas.FurtherNotions.FlatCrossing.Tubes
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.FramedBands
import Canon.Lemmas.Skein.StripGraph.Cells

/-!
# Coordinates round a row of strips

The first strips of a flat link in a tube lie in a copy of space, in which the link, framed anew,
is planar along straight lines.

## Main definitions and results

* `FurtherNotions.FlatCrossing.boxPoint f g h`: product coordinates of a tube.
* `FurtherNotions.FlatCrossing.exists_isPositiveEmbedding`: they are oriented, up to a reflection.
* `FurtherNotions.FlatCrossing.exists_planarChart`: coordinates given along the real axis and the
  height.
* `FurtherNotions.FlatCrossing.exists_rowChart`: coordinates round the first strips.
-/

noncomputable section

open Set Function Module Skein
open Canon.Skein (IsPositiveEmbedding)
open Canon.Skein.LineKink (Space)
open scoped Manifold ContDiff Topology

namespace FurtherNotions.FlatCrossing

/-- The point of a tube over `f + h i` in the plane and at the height `g`. -/
def boxPoint (f g h : ℝ → ℝ) (p : Space) : ℂ × ℝ :=
  (Complex.equivRealProdCLM.symm (f (p 0), h (p 2)), g (p 1))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {f g h : ℝ → ℝ}

/-- Different coordinates belong to different points. -/
theorem injective_boxPoint (hf : Injective f) (hg : Injective g) (hh : Injective h) :
    Injective (boxPoint f g h) := fun p q e => by
  have h1 := Complex.equivRealProdCLM.symm.injective (congrArg Prod.fst e)
  ext k
  fin_cases k
  exacts [hf (congrArg Prod.fst h1), hg (congrArg Prod.snd e), hh (congrArg Prod.snd h1)]

/-- The product coordinates are smooth. -/
theorem contDiff_boxPoint (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (boxPoint f g h) :=
  (Complex.equivRealProdCLM.symm.contDiff.comp ((hf.comp (by fun_prop)).prodMk
    (hh.comp (by fun_prop)))).prodMk (hg.comp (by fun_prop))

/-- The product coordinates have bijective derivatives. -/
theorem bijective_fderiv_boxPoint (hf : ∀ t, deriv f t ≠ 0) (hg : ∀ t, deriv g t ≠ 0)
    (hh : ∀ t, deriv h t ≠ 0) (p : Space) : Bijective (fderiv ℝ (boxPoint f g h) p) := by
  have hd : ∀ {u : ℝ → ℝ}, (∀ t, deriv u t ≠ 0) → ∀ i : Fin 3, HasFDerivAt
      (fun q : Space => u (q i)) (deriv u (p i) • (EuclideanSpace.proj i : Space →L[ℝ] ℝ)) p :=
    fun {u} hu i =>
    (differentiableAt_of_deriv_ne_zero (hu (p i))).hasDerivAt.comp_hasFDerivAt p
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt
  have hT := (Complex.equivRealProdCLM.symm.hasFDerivAt.comp p ((hd hf 0).prodMk (hd hh 2))).prodMk
    (hd hg 1)
  have hinj : Injective (fderiv ℝ (boxPoint f g h) p) := by
    rw [show fderiv ℝ (boxPoint f g h) p = _ from hT.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 := Complex.equivRealProdCLM.symm.injective
      ((congrArg Prod.fst hv).trans (map_zero Complex.equivRealProdCLM.symm).symm)
    ext k
    fin_cases k
    exacts [(mul_eq_zero.1 (congrArg Prod.fst h1)).resolve_left (hf _),
      (mul_eq_zero.1 (congrArg Prod.snd hv)).resolve_left (hg _),
      (mul_eq_zero.1 (congrArg Prod.snd h1)).resolve_left (hh _)]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hinj⟩

/-- A product chart of a tube, or its mirror image, gives oriented coordinates of space. -/
theorem exists_isPositiveEmbedding (o : Manifold.Orientation I M) {e : ℂ × ℝ → M}
    {O : Set (ℂ × ℝ)} (he : ∀ q ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) I ∞ e q)
    (hinj : InjOn e O) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hf' : ∀ t, deriv f t ≠ 0) (hg' : ∀ t, deriv g t ≠ 0) (hh' : ∀ t, deriv h t ≠ 0)
    (hfi : Injective f) (hgi : Injective g) (hhi : Injective h)
    (hO : ∀ p, boxPoint f g h p ∈ O) :
    ∃ σ : ℝ, |σ| = 1 ∧ IsPositiveEmbedding o.toOther (e ∘ boxPoint f g fun t => h (σ * t)) := by
  have hs : ContMDiff (𝓡 3) I ∞ (e ∘ boxPoint f g h) := fun p =>
    (he _ (hO p)).contMDiffAt.comp p (contDiff_boxPoint hf hg hh).contMDiff.contMDiffAt
  have hi : Injective (e ∘ boxPoint f g h) := fun p q hpq =>
    injective_boxPoint hfi hgi hhi (hinj (hO p) (hO q) hpq)
  have hb : ∀ p, Bijective (mfderiv (𝓡 3) I (e ∘ boxPoint f g h) p) := fun p => by
    rw [mfderiv_comp p ((he _ (hO p)).mdifferentiableAt (by simp))
      ((contDiff_boxPoint hf hg hh).contMDiff.mdifferentiable (by simp) p), mfderiv_eq_fderiv]
    exact ((he _ (hO p)).mfderivToContinuousLinearEquiv (by simp)).bijective.comp
      (bijective_fderiv_boxPoint hf' hg' hh' p)
  have key : ∀ {φ : Space → M}, ContMDiff (𝓡 3) I ∞ φ → Injective φ →
      (Manifold.Orientation.euclidean 3).Preserves o φ → IsPositiveEmbedding o.toOther φ :=
    fun hφ hφi hφo => Canon.Skein.isPositiveEmbedding_of_isOrientationPreserving hφ hφi (by
      rw [← Manifold.Orientation.toOther_euclidean]
      exact (Manifold.Orientation.preserves_toOther_iff _ _ _).2 hφo)
  rcases Clasper.Link.preserves_or_preserves_neg_of_bijective o hs hb with h1 | h1
  · exact ⟨1, abs_one, by simpa using key hs hi h1⟩
  · have hv : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ≠ 0 := fun h0 => by
      simpa using congrArg (fun x : Space => x 2) h0
    let R := (ℝ ∙ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))ᗮ.reflection
    have hR : ∀ p : Space, R p = !₂[p 0, p 1, -p 2] := fun p => by
      have h2 : R p = p - (2 * p 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
        simp only [R]
        rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
        simp [EuclideanSpace.inner_single_left, two_mul, add_smul, two_nsmul]
      rw [h2]
      ext j
      fin_cases j
      · simp
      · simp
      · simp
        ring
    have hRs : ContMDiff (𝓡 3) (𝓡 3) ∞ R := R.contDiff.contMDiff
    refine ⟨-1, by simp, ?_⟩
    have h3 : e ∘ boxPoint f g (fun t => h (-1 * t)) = (e ∘ boxPoint f g h) ∘ R := by
      ext p
      simp [boxPoint, hR]
    rw [h3]
    exact key (hs.comp hRs) (hi.comp R.injective) fun x =>
      (Manifold.Orientation.neg_preserves_iff.2 h1 (R x)).comp
        (Manifold.Orientation.euclidean_reverses_reflection _ hv x)
        (hs.mdifferentiable (by simp) _) (hRs.mdifferentiable (by simp) x)

/-- The derivative of the inverse of an increasing or decreasing function. -/
theorem hasDerivAt_invFun (hf : ContDiff ℝ ∞ f) (hi : Injective f) (h' : ∀ t, deriv f t ≠ 0)
    (t : ℝ) : HasDerivAt (invFun f) (deriv f t)⁻¹ (f t) ∧ ∀ᶠ y in 𝓝 (f t), f (invFun f y) = y := by
  have ho : Topology.IsOpenEmbedding f := .of_continuous_injective_isOpenMap hf.continuous hi
    (isOpenMap_of_hasStrictDerivAt (fun t => hf.contDiffAt.hasStrictDerivAt (by simp)) h')
  have hy : ∀ᶠ y in 𝓝 (f t), f (invFun f y) = y := by
    filter_upwards [ho.isOpen_range.mem_nhds (mem_range_self t)] with y hy
    exact invFun_eq hy
  refine ⟨HasDerivAt.of_local_left_inverse (ho.continuousAt_iff.1 ?_) ?_ (h' t) hy, hy⟩
  · rw [invFun_comp hi]
    exact continuousAt_id
  · rw [leftInverse_invFun hi t]
    exact (differentiableAt_of_deriv_ne_zero (h' t)).hasDerivAt

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Where a band of a flat link meets a tube between the two heights, it runs along a strip. -/
theorem exists_strip {ι : Type*} {D : Set ℂ} {e : ι → ℂ × ℝ → M} {a m r : ℝ} {N : ι → ℕ}
    {J : FramedLink I M} (hJ : IsFlat D e a m r N J) {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) (hset : (J : Set M) = bandSet b)
    (hstrip : ∀ i k, ∃ j τ κ σ, 0 < κ * σ ∧ |σ| = 1 ∧ ∀ z ∈ Icc (-a) a, ∀ t ∈ Icc (-1 : ℝ) 1,
      b j (τ + κ * z, σ * t) = e i ((m + r * cableStrand (N i) k t : ℝ), z))
    {i : ι} {v : ℂ} (hv : v ∈ D) {z : ℝ} (hz : z ∈ Icc (-a) a) {j : Fin n} {s t : ℝ} (ht : |t| ≤ 1)
    (h : b j (s, t) = e i (v, z)) :
    ∃ (k : Fin (N i)) (τ κ σ : ℝ), 0 < κ * σ ∧ |σ| = 1 ∧ s = τ + κ * z ∧
      v = (m + r * cableStrand (N i) k (σ * t) : ℝ) ∧
      ∀ z ∈ Icc (-a) a, ∀ t ∈ Icc (-1 : ℝ) 1,
        b j (τ + κ * z, t) = e i ((m + r * cableStrand (N i) k (σ * t) : ℝ), z) := by
  have hmem : e i (v, z) ∈ (J : Set M) := by
    rw [hset, ← h]
    exact ⟨j, s, t, ht, rfl⟩
  obtain ⟨k, t', ht', hvk⟩ := (hJ.mem_iff i v hv z hz).1 hmem
  obtain ⟨j', τ, κ, σ, hκ, hσ, hs⟩ := hstrip i k
  have hσσ : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  have h1 := hs z hz t' ht'
  rw [← hvk, ← h] at h1
  have ht1 : |σ * t'| ≤ 1 := by
    rw [abs_mul, hσ, one_mul]
    exact abs_le.2 ht'
  obtain ⟨rfl, h2, l, hl⟩ := hb.2.2.2.1 _ _ _ _ _ _ ht1 ht h1
  refine ⟨k, τ + l, κ, σ, hκ, hσ, by rw [hl]; ring, ?_, fun z' hz' u hu => ?_⟩
  · rw [hvk, ← h2, ← mul_assoc, hσσ, one_mul]
  · have hper : b j' (τ + l + κ * z', u) = b j' (τ + κ * z', u) := by
      have h3 : Periodic (fun s => b j' (s, u)) 1 := fun s => hb.2.1 j' s u
      have h4 := h3.int_mul l (τ + κ * z')
      rw [mul_one] at h4
      rw [← h4]
      congr 2
      ring
    have hu' : σ * u ∈ Icc (-1 : ℝ) 1 := abs_le.1 (by
      rw [abs_mul, hσ, one_mul]
      exact abs_le.2 hu)
    rw [hper, ← hs z' hz' _ hu', ← mul_assoc, hσσ, one_mul]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Between the two heights the cores of a flat link are vertical lines in the tubes. -/
theorem mem_coreSet_iff {ι : Type*} {D : Set ℂ} {e : ι → ℂ × ℝ → M} {a m r : ℝ} {N : ι → ℕ}
    {J : FramedLink I M} (hJ : IsFlat D e a m r N J) {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) (hset : (J : Set M) = bandSet b)
    (hstrip : ∀ i k, ∃ j τ κ σ, 0 < κ * σ ∧ |σ| = 1 ∧ ∀ z ∈ Icc (-a) a, ∀ t ∈ Icc (-1 : ℝ) 1,
      b j (τ + κ * z, σ * t) = e i ((m + r * cableStrand (N i) k t : ℝ), z))
    {i : ι} {v : ℂ} (hv : v ∈ D) {z : ℝ} (hz : z ∈ Icc (-a) a) :
    e i (v, z) ∈ Canon.Skein.BoxAlgebra.coreSet b ↔
      v ∈ range fun k => ((m + r * cableCentre (N i) k : ℝ) : ℂ) := by
  constructor
  · rintro ⟨j, s, hjs⟩
    obtain ⟨k, -, -, σ, -, -, -, hvk, -⟩ := exists_strip hJ hb hset hstrip hv hz (by simp) hjs
    exact ⟨k, by simpa [cableStrand] using hvk.symm⟩
  · rintro ⟨k, rfl⟩
    obtain ⟨j, τ, κ, σ, -, -, h1⟩ := hstrip i k
    exact ⟨j, τ + κ * z, by simpa [cableStrand] using h1 z hz 0 (by simp)⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The bands of a flat link are flat in a product chart of a tube. -/
theorem isFlatInBox_boxPoint {ι : Type*} {D : Set ℂ} {e : ι → ℂ × ℝ → M} {a m r : ℝ} (hr : 0 < r)
    {N : ι → ℕ} {J : FramedLink I M} (hJ : IsFlat D e a m r N J) {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) (hset : (J : Set M) = bandSet b)
    (hstrip : ∀ i k, ∃ j τ κ σ, 0 < κ * σ ∧ |σ| = 1 ∧ ∀ z ∈ Icc (-a) a, ∀ t ∈ Icc (-1 : ℝ) 1,
      b j (τ + κ * z, σ * t) = e i ((m + r * cableStrand (N i) k t : ℝ), z))
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hf' : ∀ t, 0 < deriv f t)
    (hg' : ∀ t, deriv g t < 0) (h0 : h 0 = 0) (hga : ∀ t, g t ∈ Ioo (-a) a) {i : ι}
    (hD : ∀ p, (boxPoint f g h p).1 ∈ D) :
    Export.IsFlatInBox (e i ∘ boxPoint f g h) b := by
  rintro j s t ht ⟨p, hp⟩
  obtain ⟨k, τ, κ, σ, hκ, hσ, hs, hv, hs'⟩ := exists_strip hJ hb hset hstrip (hD p)
    (Ioo_subset_Icc_self (hga (p 1))) ht.le hp.symm
  have hfi : Injective f := (strictMono_of_deriv_pos hf').injective
  have hgi : Injective g := (strictAnti_of_deriv_neg hg').injective
  have hN : (0 : ℝ) < N i := Nat.cast_pos.2 k.pos
  have hκ0 : κ ≠ 0 := left_ne_zero_of_mul hκ.ne'
  have hσ0 : σ ≠ 0 := right_ne_zero_of_mul hκ.ne'
  have hfp : f (p 0) = m + r * cableStrand (N i) k (σ * t) := by
    simpa [boxPoint] using congrArg Complex.re hv
  have hgp : g (p 1) = (s - τ) / κ := by
    rw [hs]
    field_simp
    ring
  obtain ⟨hF, hFe⟩ := hasDerivAt_invFun hf hfi (fun t => (hf' t).ne') (p 0)
  obtain ⟨hG, hGe⟩ := hasDerivAt_invFun hg hgi (fun t => (hg' t).ne) (p 1)
  have hu : HasFDerivAt (fun q : ℝ × ℝ => m + r * cableStrand (N i) k (σ * q.2))
      ((r * (σ / (2 * N i))) • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, t) := by
    have h1 : HasDerivAt (fun u => m + r * cableStrand (N i) k (σ * u))
        (r * (σ / (2 * N i))) t := by
      simpa [cableStrand] using (((((hasDerivAt_id t).const_mul σ).div_const
        (2 * (N i : ℝ))).const_add (cableCentre (N i) k)).const_mul r).const_add m
    exact h1.comp_hasFDerivAt (f := Prod.snd) (s, t) hasFDerivAt_snd
  have hw : HasFDerivAt (fun q : ℝ × ℝ => (q.1 - τ) / κ) (κ⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ)
      (s, t) := by
    have h1 : HasDerivAt (fun u => (u - τ) / κ) κ⁻¹ s := by
      simpa using ((hasDerivAt_id s).sub_const τ).div_const κ
    exact h1.comp_hasFDerivAt (f := Prod.fst) (s, t) hasFDerivAt_fst
  refine ⟨fun q => (invFun f (m + r * cableStrand (N i) k (σ * q.2)), invFun g ((q.1 - τ) / κ)),
    ?_, ?_⟩
  · rw [hfp] at hFe
    rw [hgp] at hGe
    have h2 : (s - τ) / κ ∈ Ioo (-a) a := hgp ▸ hga (p 1)
    filter_upwards [hu.continuousAt.eventually hFe, hw.continuousAt.eventually hGe,
      hw.continuousAt.eventually (isOpen_Ioo.mem_nhds h2),
      continuousAt_snd.eventually (isOpen_Ioo.mem_nhds (abs_lt.1 ht))] with q h3 h4 h5 h6
    have h7 := hs' _ (Ioo_subset_Icc_self h5) _ (Ioo_subset_Icc_self h6)
    rw [show τ + κ * ((q.1 - τ) / κ) = q.1 by field_simp; ring] at h7
    rw [show b j q = _ from h7]
    simp only [boxPoint, Export.boxPlane, comp_apply]
    refine congrArg (e i) (Prod.ext (Complex.ext ?_ ?_) ?_) <;> simp [h3, h4, h0]
  · rw [hfp] at hF
    rw [hgp] at hG
    have h2 := (hF.comp_hasFDerivAt (s, t) hu).prodMk (hG.comp_hasFDerivAt (s, t) hw)
    have h3 : 0 < σ / κ := by
      rw [show σ / κ = κ * σ / κ ^ 2 by field_simp]
      positivity
    have h4 := hf' (p 0)
    refine (congrArg ContinuousLinearMap.det h2.fderiv).symm.subst (motive := fun x => 0 < x) ?_
    rw [Export.det_prod_eq]
    have h5 : (deriv f (p 0))⁻¹ * (r * (σ / (2 * N i))) * ((deriv g (p 1))⁻¹ * κ⁻¹) =
        (deriv f (p 0))⁻¹ * (r / (2 * N i)) * (σ / κ) * (deriv g (p 1))⁻¹ := by ring
    simpa [h5] using mul_neg_of_pos_of_neg (by positivity) (inv_lt_zero.2 (hg' (p 1)))

open Canon.Skein.BoxAlgebra in
/-- The framed middle lines of bands are a framed link, which has the class of the set that the
bands sweep out. -/
theorem exists_link_of_isFramedBands [T2Space M] [BoundarylessManifold I M] {U : FramedLink I M}
    {Q : Set (TangentBundle I M)} (h : PointAction.IsFramedBands I (U : Set M) Q) :
    ∃ L : Canon.FramedLink I M, L.support = Q ∧
      OtherBridge.linkClass L = Quotient.mk (FramedLink.isotopySetoid I M) U := by
  obtain ⟨k, b, W, hb, hset, hW, rfl⟩ := h
  have hT : IsTransverseField I b W :=
    ⟨fun j t => (hW j t).smooth, fun j t => (hW j t).independent⟩
  obtain ⟨L, hi, hs⟩ := hT.exists_fieldLink hb.isBandGerm
  exact ⟨L, hs, Export.linkClass_eq_mk_of_bandLink hb hi hset.symm⟩

/-- A framed link with the framed middle lines of bands has the class of the set they sweep out. -/
theorem linkClass_eq_of_isFramedBands [T2Space M] [BoundarylessManifold I M] {U : FramedLink I M}
    {L : Canon.FramedLink I M} (h : PointAction.IsFramedBands I (U : Set M) L.support) :
    OtherBridge.linkClass L = Quotient.mk (FramedLink.isotopySetoid I M) U := by
  obtain ⟨L', hs, hL'⟩ := exists_link_of_isFramedBands h
  exact (OtherBridge.linkClass_eq_of_isIsotopic
    (Canon.FramedLink.isIsotopic_of_support_eq hs.symm)).trans hL'

open Canon.Skein.BoxAlgebra in
/-- **Coordinates round strips.**  Let `f` and `g ∘ G` give coordinates along the real axis and the
height in a tube of a flat link, with the cores of its strips at the places `x` of the real axis.
With a third one they are oriented coordinates of space, and the link is isotopic to one that runs
along the cores and is planar there. -/
theorem exists_planarChart [T2Space M] [I.Boundaryless] (o : Manifold.Orientation I M)
    (hE : finrank ℝ E = 3) {ι : Type*} {e : ι → ℂ × ℝ → M} {B a m r : ℝ} (haB : a < B)
    (he : IsTubes I (annulus ×ˢ Ioo (-B) B) e) (hr : 0 < r) {N : ι → ℕ} {J : FramedLink I M}
    (hJ : IsFlat annulus e a m r N J) (i : ι) {f g G : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ t, 0 < deriv f t) {u v : ℝ} (hu : 0 < u) (hv : v < 1) (hfr : ∀ t, f t ∈ Ioo u v)
    (hg : ContDiff ℝ ∞ g) (hg' : ∀ t, deriv g t < 0) (hga : ∀ t, |g t| < a) (hG : ContDiff ℝ ∞ G)
    (hG' : ∀ t, 0 < deriv G t) (hG2 : ∀ t, |G t| < 2) {s : ℕ} {x : Fin s → ℝ} (hx : ∀ j, |x j| < 1)
    (hfx : ∀ t, (∃ k, f t = m + r * cableCentre (N i) k) ↔ ∃ j, t = x j) :
    ∃ (h : ℝ → ℝ) (L : Canon.FramedLink I M), Continuous h ∧ Injective h ∧ h 0 = 0 ∧
      (∀ p, boxPoint f (g ∘ G) h p ∈ annulus ×ˢ Ioo (-a) a) ∧
      IsPositiveEmbedding o.toOther (e i ∘ boxPoint f (g ∘ G) h) ∧
      IsPlanarOver (e i ∘ boxPoint f (g ∘ G) h) L (Canon.Skein.Encircling.rowLines x) ∧
      PointAction.IsFramedBands I (J : Set M) L.support ∧
      ∀ j, ∀ v ∈ annulus, ∀ z ∈ Icc (-a) a,
        e j (v, z) ∈ L.image ↔ v ∈ range fun k => ((m + r * cableCentre (N j) k : ℝ) : ℂ) := by
  obtain ⟨n, b, hb, hset, hstrip⟩ := hJ.exists_bands
  have hsub : Icc (-a) a ⊆ Ioo (-B) B := Icc_subset_Ioo (neg_lt_neg haB) haB
  have hfi : Injective f := (strictMono_of_deriv_pos hf').injective
  have hgi : Injective g := (strictAnti_of_deriv_neg hg').injective
  -- the third coordinate
  set ρ := 1 - v
  have hρ : 0 < ρ := sub_pos.2 hv
  have hc : ContDiff ℝ ∞ fun t => ρ / 2 * Export.boxLevel t :=
    contDiff_const.mul Export.contDiff_boxLevel
  have hci : Injective fun t => ρ / 2 * Export.boxLevel t := fun u v h =>
    Export.strictMono_boxLevel.injective (mul_left_cancel₀ (by positivity) h)
  have hbd : ∀ t, |ρ / 2 * Export.boxLevel t| < ρ := fun t => by
    have h1 := Export.abs_boxLevel_lt t
    rw [abs_mul, abs_of_pos (half_pos hρ)]
    nlinarith
  have hO : ∀ {g h : ℝ → ℝ}, (∀ t, |g t| < a) → (∀ t, |h t| < ρ) → ∀ p,
      boxPoint f g h p ∈ annulus ×ˢ Ioo (-a) a := fun {g h} hg hh p => by
    refine ⟨?_, abs_lt.1 (hg _)⟩
    have h1 := hfr (p 0)
    have h2 := hh (p 2)
    have hre : (boxPoint f g h p).1.re = f (p 0) := by simp [boxPoint]
    have him : (boxPoint f g h p).1.im = h (p 2) := by simp [boxPoint]
    have h3 := Complex.re_le_norm (boxPoint f g h p).1
    have h4 := Complex.norm_le_abs_re_add_abs_im (boxPoint f g h p).1
    have h5 : 0 < f (p 0) := by linarith [h1.1]
    rw [hre] at h3
    rw [hre, him, abs_of_pos h5] at h4
    exact ⟨by linarith, by linarith [h1.2]⟩
  obtain ⟨σ, hσ, hφ⟩ := exists_isPositiveEmbedding o (he.isLocalDiffeomorphAt i)
    (fun q hq q' hq' h => (he.eq_of_eq i i q hq q' hq' h).2) hf hg hc (fun t => (hf' t).ne')
    (fun t => (hg' t).ne)
    (fun t => by
      rw [deriv_const_mul _ (differentiableAt_of_deriv_ne_zero (Export.deriv_boxLevel_pos t).ne')]
      exact mul_ne_zero (by positivity) (Export.deriv_boxLevel_pos t).ne')
    hfi hgi hci fun p => by
      have h1 := hO hga hbd p
      exact ⟨h1.1, hsub (Ioo_subset_Icc_self h1.2)⟩
  have hσ0 : σ ≠ 0 := fun h0 => by simp [h0] at hσ
  set h : ℝ → ℝ := fun t => ρ / 2 * Export.boxLevel (σ * t)
  have hhρ : ∀ t, |h t| < ρ := fun t => hbd _
  have hhi : Injective h := fun u v huv => mul_left_cancel₀ hσ0 (hci huv)
  have hh0 : h 0 = 0 := by simp [h, Export.boxLevel]
  -- the cores over the box
  have hrow : ∀ {g' : ℝ → ℝ}, (∀ t, |g' t| < a) → ∀ p, e i (boxPoint f g' h p) ∈ coreSet b ↔
      p 2 = 0 ∧ ∃ k, p 0 = x k := fun {g'} hg' p => by
    have h1 := hO hg' hhρ p
    rw [show boxPoint f g' h p = ((boxPoint f g' h p).1, (boxPoint f g' h p).2) from rfl,
      mem_coreSet_iff hJ hb hset hstrip h1.1 (Ioo_subset_Icc_self h1.2), ← hfx]
    constructor
    · rintro ⟨k, hk⟩
      have him : h (p 2) = 0 := by simpa [boxPoint] using (congrArg Complex.im hk).symm
      exact ⟨hhi (him.trans hh0.symm), k, by
        simpa [boxPoint] using (congrArg Complex.re hk).symm⟩
    · rintro ⟨h2, k, hk⟩
      refine ⟨k, Complex.ext ?_ ?_⟩
      · simpa [boxPoint] using hk.symm
      · simpa [boxPoint, h2] using hh0.symm
  have hflat : Export.IsFlatInBox (e i ∘ boxPoint f g h) b := isFlatInBox_boxPoint hr hJ hb hset
    hstrip hf hg hf' hg' hh0 (fun t => abs_lt.1 (hga t)) fun p => (hO hga hhρ p).1
  have hnear : ∀ w : ℝ × ℝ, |w.2| < 2 → (e i ∘ boxPoint f g h) (flatPt w) ∈ coreSet b →
      |w.1| < 1 := fun w _ hw => by
    obtain ⟨-, k, hk⟩ := (hrow hga _).1 hw
    rw [show w.1 = x k from hk]
    exact hx k
  -- the field and the smaller coordinates
  obtain ⟨W, hWv, hWt⟩ := Export.exists_box_field hE hφ hb hflat hnear
  have hW := hWt b hb hflat hnear rfl rfl
  obtain ⟨L, -, hLs⟩ := hW.exists_fieldLink hb.isBandGerm
  obtain ⟨ψ, hψ, hsub'⟩ := exists_isSubChart hφ (f := id) (g := G) contDiff_id hG
    (fun t => by simp) hG'
  have hvert : ∀ u, W (ψ (flatPt u)) = mfderiv (𝓡 3) I ψ (flatPt u) Canon.Skein.vertical :=
    fun u => by
      rw [hsub'.flatPt_eq u, hWv _ (hG2 u.2)]
      exact (congrArg (fun z : TangentBundle I M => (show E from z.2))
        (hsub'.framed_flatPt hφ u)).symm
  have hψe : ψ = e i ∘ boxPoint f (g ∘ G) h := by
    rw [hsub'.eq]
    funext p
    simp [boxPoint, Canon.verticalShear, Canon.planeProj]
  have himage : L.image = coreSet b := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨w, hw, rfl⟩ := hLs ▸ hz
      exact hw
    · exact fun hy => ⟨_, hLs.symm.subset ⟨y, hy, rfl⟩, rfl⟩
  have hga' : ∀ t, |(g ∘ G) t| < a := fun t => hga _
  refine ⟨h, L, hc.continuous.comp (continuous_const_mul σ), hhi, hh0, hO hga' hhρ, hψe ▸ hψ,
    hψe ▸ isPlanarOver_of_field hLs hvert ?_,
    ⟨n, b, W, hb, hset.symm, fun j t => ⟨(hb.1 j).contMDiffAt, (hW.smooth j).contMDiffAt,
      hW.independent j t⟩, hLs.symm⟩, fun j v hv z hz => ?_⟩
  · ext y
    constructor
    · rintro ⟨hy, p, rfl⟩
      rw [hψe] at hy ⊢
      obtain ⟨hp, k, hk⟩ := (hrow hga' p).1 hy
      have hp' : flatPt (p 0, p 1) = p := by
        ext l
        fin_cases l <;> simp [flatPt, Canon.Skein.Encircling.graphPt, hp]
      exact ⟨(p 0, p 1), ⟨k, hk⟩, by rw [comp_apply, hp']⟩
    · rintro ⟨u, ⟨k, hk⟩, rfl⟩
      refine ⟨?_, mem_range_self _⟩
      rw [hψe]
      exact (hrow hga' _).2 ⟨rfl, k, hk⟩
  · rw [himage]
    exact mem_coreSet_iff hJ hb hset hstrip hv hz

open Canon.Skein.BoxAlgebra in
/-- **Coordinates round a row of strips.**  For the first `s` strips of a flat link in a tube there
are oriented coordinates of space in the tube, with the strips over places near zero, and the link
is isotopic to one that runs along the midlines and is planar in these coordinates. -/
theorem exists_rowChart [T2Space M] [I.Boundaryless] (o : Manifold.Orientation I M)
    (hE : finrank ℝ E = 3) {ι : Type*} {e : ι → ℂ × ℝ → M} {B a m r : ℝ} (ha : 0 < a) (haB : a < B)
    (he : IsTubes I (annulus ×ˢ Ioo (-B) B) e) (hr : 0 < r) (hm : 0 < m - r) (hm1 : m + r < 1)
    {N : ι → ℕ} {J : FramedLink I M} (hJ : IsFlat annulus e a m r N J) (i : ι) {s : ℕ} (hs : 0 < s)
    (hsN : s ≤ N i) :
    ∃ (f g h : ℝ → ℝ) (x : Fin s → ℝ) (L : Canon.FramedLink I M),
      (∀ p, boxPoint f g h p ∈ annulus ×ˢ Ioo (-a) a) ∧ IsOpenMap g ∧ h 0 = 0 ∧
      IsPositiveEmbedding o.toOther (e i ∘ boxPoint f g h) ∧ StrictMono x ∧ (∀ j, |x j| < 1 / 16) ∧
      IsPlanarOver (e i ∘ boxPoint f g h) L (Canon.Skein.Encircling.rowLines x) ∧
      PointAction.IsFramedBands I (J : Set M) L.support ∧
      ∀ j, ∀ v ∈ annulus, ∀ z ∈ Icc (-a) a,
        e j (v, z) ∈ L.image ↔ v ∈ range fun k => ((m + r * cableCentre (N j) k : ℝ) : ℂ) := by
  have hN : (0 : ℝ) < N i := Nat.cast_pos.2 (hs.trans_le hsN)
  have hsN' : (s : ℝ) ≤ N i := Nat.cast_le.2 hsN
  -- the part of the segment that holds the first strips
  have hlt : ∀ k : Fin (N i), m + r * cableCentre (N i) k < m + r * (-1 + 2 * s / N i) ↔
      (k : ℕ) < s := fun k => by
    rw [add_lt_add_iff_left, mul_lt_mul_iff_right₀ hr, cableCentre, add_lt_add_iff_left,
      div_lt_div_iff_of_pos_right hN]
    constructor
    · intro h1
      have h2 : ((2 * k + 1 : ℕ) : ℝ) < (2 * s : ℕ) := by push_cast; exact h1
      have h3 := Nat.cast_lt.1 h2
      omega
    · intro h1
      have h2 : ((k + 1 : ℕ) : ℝ) ≤ s := Nat.cast_le.2 h1
      push_cast at h2
      linarith
  have hgt : ∀ k : Fin (N i), m - r < m + r * cableCentre (N i) k := fun k => by
    nlinarith [(cableCentre_mem_Ioo k).1]
  have hle : m + r * (-1 + 2 * s / N i) ≤ m + r := by
    have h1 : 2 * (s : ℝ) / N i ≤ 2 := by
      rw [div_le_iff₀ hN]
      linarith
    nlinarith
  obtain ⟨f, x, hf, hf', hfr, hx, hfx⟩ := exists_squeeze (a := m - r)
    (b := m + r * (-1 + 2 * s / N i)) (η := 1 / 16) (by
      have h1 : 0 < 2 * (s : ℝ) / N i := div_pos (by exact_mod_cast Nat.mul_pos two_pos hs) hN
      nlinarith) (by norm_num) (fun k : Fin s => m + r * cableCentre (N i) (Fin.castLE hsN k))
    fun k => ⟨hgt _, (hlt _).2 k.2⟩
  have hfi : Injective f := (strictMono_of_deriv_pos hf').injective
  have hd : ∀ t, deriv (fun t => -a / 2 * Export.boxLevel t) t = -a / 2 * deriv Export.boxLevel t :=
    fun t => deriv_const_mul _
      (differentiableAt_of_deriv_ne_zero (Export.deriv_boxLevel_pos t).ne')
  have hg : ContDiff ℝ ∞ fun t => -a / 2 * Export.boxLevel t :=
    contDiff_const.mul Export.contDiff_boxLevel
  obtain ⟨h, L, -, -, h0, hO, hφ, hplan, hQ, hL⟩ := exists_planarChart o hE haB he hr hJ i hf hf' hm
    (hle.trans_lt hm1) hfr hg (fun t => by
      rw [hd]
      exact mul_neg_of_neg_of_pos (by linarith) (Export.deriv_boxLevel_pos t))
    (fun t => by
      have h1 := Export.abs_boxLevel_lt t
      rw [abs_mul, abs_div, abs_neg, abs_of_pos ha, abs_two]
      nlinarith)
    Export.contDiff_boxLevel Export.deriv_boxLevel_pos Export.abs_boxLevel_lt
    (fun j => (hx j).trans (by norm_num)) fun t =>
      ⟨fun ⟨k, hk⟩ => ⟨⟨k, (hlt k).1 (hk ▸ (hfr t).2)⟩, hfi (hk.trans (hfx ⟨k, _⟩).symm)⟩,
        fun ⟨j, hj⟩ => ⟨Fin.castLE hsN j, hj ▸ hfx j⟩⟩
  refine ⟨f, _, h, x, L, hO, ?_, h0, hφ, fun j k hjk => ?_, hx, hplan, hQ, hL⟩
  · exact (isOpenMap_of_hasStrictDerivAt (fun t => hg.contDiffAt.hasStrictDerivAt (by simp))
      fun t => by
        rw [hd]
        exact mul_ne_zero (by linarith) (Export.deriv_boxLevel_pos t).ne').comp
      (isOpenMap_of_hasStrictDerivAt (fun t =>
        Export.contDiff_boxLevel.contDiffAt.hasStrictDerivAt (by simp))
        fun t => (Export.deriv_boxLevel_pos t).ne')
  · refine (strictMono_of_deriv_pos hf').lt_iff_lt.1 ?_
    rw [hfx, hfx, add_lt_add_iff_left, mul_lt_mul_iff_right₀ hr]
    exact strictMono_cableCentre _ hjk

end FurtherNotions.FlatCrossing
