/-
Signs of holomorphic discs in a manifold and in an extension of it.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.CrossedCount
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.OpenSection
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Sign
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.OpenExtension

/-!
# Signs in an extension

A manifold `X` extends the manifold `Z` with its charts.  A system of orientations for two subsets
of `X` gives one for their parts in `Z`, and the discs of `Z` have the signs that they have in `X`.
If the rigid discs of `X` between two points lie in `Z`, their signed numbers are the same.

## Main results

* `Manifold.IsChartExtension.isCrossedSection`: the manifold as a section of the extension.
* `SeidelSmith.hasFieldSign_comp_iff`: conditions on the fields along a disc have the same sign.
* `SeidelSmith.diskSign_comp`, `SeidelSmith.signedCount_comp`: discs and their numbers.
-/

open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs Function
open SeidelSmith SingularInstanton
open EmbeddedKahler (rigidStrips IsCutOutWithIndex)
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.IsChartExtension

/-- The inclusion is a local diffeomorphism. -/
theorem isLocalDiffeomorph {E H M X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace X] [ChartedSpace H X] {j : M → X} (hj : IsChartExtension H j)
    (n : WithTop ℕ∞) [IsManifold I n M] [IsManifold I n X] : IsLocalDiffeomorph I I n j := fun x =>
  have : Nonempty M := ⟨x⟩
  let e := hj.isOpenEmbedding.toOpenPartialHomeomorph j
  ⟨⟨e.toPartialEquiv, e.open_source, e.open_target, (hj.contMDiff n).contMDiffOn,
    by simpa [e] using hj.contMDiffOn_symm n⟩, mem_univ x, fun _ _ => rfl⟩

variable {d : ℕ} {Z X : Type} [TopologicalSpace Z] [ChartedSpace (Fin d → ℂ) Z]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {j : C(Z, X)} {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {Aα Aβ : Set Z} {Tα Tβ : Set X}

/-- The inclusion is an embedding. -/
theorem isSmoothEmbedding (hj : IsChartExtension (Fin d → ℂ) j) :
    IsSmoothEmbedding 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ j :=
  ⟨isImmersion_of_injective_mfderiv (by simp) (hj.contMDiff ∞) fun z => by
    rw [hj.mfderiv_eq]
    exact injective_id, hj.isOpenEmbedding.isEmbedding⟩

/-- **The manifold is a section of the extension** without normal directions. -/
theorem isCrossedSection (hj : IsChartExtension (Fin d → ℂ) j) (hJ : IntertwinesPaths j K J)
    (hα : j '' Aα = Tα) (hβ : j '' Aβ = Tβ) :
    IsCrossedSection (trivialSplitting d) 0 j (fun _ => 0) K J Aα Aβ Tα Tβ := by
  subst hα hβ
  have hi := hj.isOpenEmbedding.injective
  have h := isCrossedSection_of_isLocalDiffeomorph (Tα := j '' Aα) (Tβ := j '' Aβ)
    (hj.isLocalDiffeomorph ∞) hi hJ
  rwa [preimage_image_eq _ hi, preimage_image_eq _ hi] at h

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A strip of the manifold has the same frame in the extension. -/
theorem crossedRep_eq (hj : IsChartExtension (Fin d → ℂ) j) (r : StripRep d Z) :
    crossedRep (trivialSplitting d) 0 j (fun _ => 0) r = (fun p => j (r.map p), r.2) := by
  have h z : crossedFrame (trivialSplitting d) j (fun _ => 0) z = 1 :=
    (crossedFrame_trivialSplitting z).trans (hj.mfderiv_eq z)
  refine Prod.ext rfl (Prod.ext (funext fun p => ?_) (Prod.ext (funext fun p => ?_)
    (funext fun p => blockMap_trivialSplitting _ _)))
  · change (crossedFrame _ _ _ _).comp (blockMap _ _ _) = _
    rw [h, blockMap_trivialSplitting]
    rfl
  · change (blockMap _ _ _).comp (Ring.inverse (crossedFrame _ _ _ _)) = _
    rw [h, blockMap_trivialSplitting, Ring.inverse_one]
    rfl

end Manifold.IsChartExtension

namespace SeidelSmith

/-- **Conditions have their sign in every frame** along the disc. -/
theorem HasFieldSign.exists_border {d n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {x y : ↥(Tα ∩ Tβ)}
    {o : CoherentOrientation 𝒥 Tα Tβ} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {φ : WhitneyClass Tα Tβ (x : X) y} {u : C(closedBall (0 : ℂ) 1, X)}
    {Λ : (ℝ × ℝ → Fin d → ℂ) → Fin n → ℝ} {ε : ℤ} (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (h : HasFieldSign o J φ u Λ ε) {r : StripRep d X} (hr : r.IsSmoothlyOver φ)
    (hmap : ∀ q ∈ HeegaardFloer.strip, r.map q = stripForm u q) (hl : r.IsLinearization J) :
    ∃ (Q : (ℝ × ℝ → Fin d → ℂ) → Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ),
      Border.IsFraming (⟨0, n, Fin.elim0, Q, 0⟩ : StripBorder d) (r.operator J) (stripSections d)
        (stripTargets d) (stripForms d) ∧
      (∀ v ∈ stripSections d, r.operator J v = 0 →
        Λ (fun q => r.frame q (v q)) = A.mulVec (Q v)) ∧
      o.sign φ J r ⟨0, n, Fin.elim0, Q, 0⟩ * (SignType.sign A.det : ℤ) = ε := by
  obtain ⟨hm, r', Q, A, hr', hmap', hl', hb, hΛ, rfl⟩ := h
  have hmm : ∀ q ∈ HeegaardFloer.strip, r.map q = r'.map (q.1, q.2 - 0) := fun q hq => by
    rw [hmap q hq, sub_zero, hmap' q hq]
  have hmm' : ∀ q ∈ HeegaardFloer.strip, r'.map q = r.map (q.1, q.2 - -0) := fun q hq => by
    rw [hmap' q hq, neg_zero, sub_zero, hmap q hq]
  have e : Border.transport (r'.reframe r 0) (r.reframe r' (-0))
      (⟨0, n, Fin.elim0, Q, 0⟩ : StripBorder d) =
        ⟨0, n, Fin.elim0, fun v => Q (r.reframe r' (-0) v), 0⟩ := by
    simp only [Border.transport]
    congr 3
    exact funext fun i => i.elim0
  refine ⟨fun v => Q (r.reframe r' (-0) v), A, ?_, fun v hv h0 => ?_, ?_⟩
  · rw [← e]
    exact isFraming_transport hr' hr hmm hJ hl' hl hb
  · rw [← hΛ _ (reframe_mem_stripSections hr hr' hmm' hv), frame_reframe hr'.1 r hv]
    funext q
    by_cases hq : q ∈ HeegaardFloer.strip
    · rw [operator_reframe hr hr' hmm' hJ hl hl' hv q hq]
      simp [StripRep.reframe, h0]
    · simp [StripRep.operator, hq]
  · rw [← e]
    exact congrArg (· * _) (o.sign_reframe φ J r' (r, 0) _ hm hr'.1 hr.1 hmm
      (fun ξ hξ => operator_reframe hr' hr hmm hJ hl' hl hξ) hb)

variable {d n : ℕ} {Z X : Type} [TopologicalSpace Z] [ChartedSpace (Fin d → ℂ) Z]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {j : C(Z, X)} {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {Aα Aβ : Set Z} {Tα Tβ : Set X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {h : IsCrossedSection (trivialSplitting d) 0 j (fun _ => 0) K J Aα Aβ Tα Tβ}
  {o : CoherentOrientation 𝒥 Tα Tβ}
  {o' : CoherentOrientation ({K} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z)) Aα Aβ}
  {x y : ↥(Aα ∩ Aβ)} {φ : WhitneyClass Aα Aβ (x : Z) y} {w : C(closedBall (0 : ℂ) 1, Z)}
  (hj : Manifold.IsChartExtension (Fin d → ℂ) j) (ho : h.IsRestriction o o') (hJ : J ∈ 𝒥)
  (hJa : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
include hj

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The operator of a strip in the manifold is its operator in the extension. -/
theorem operator_crossedRep_trivialSplitting (hKJ : IntertwinesPaths j K J) (r : StripRep d Z) :
    (crossedRep (trivialSplitting d) 0 j (fun _ => 0) r).operator J = r.operator K := by
  rw [hj.crossedRep_eq]
  funext v p
  by_cases hp : p ∈ HeegaardFloer.strip
  · have h1 : ∀ a : Fin d → ℂ, J p.1 (j (r.map p)) a = K p.1 (r.map p) a := fun a => by
      have h2 := hKJ p.1 hp.1 (r.map p) a
      rw [hj.mfderiv_eq] at h2
      exact h2.symm
    simp only [StripRep.operator, if_pos hp]
    change _ + r.coframe p (J p.1 (j (r.map p)) (r.frame p _)) + _ = _
    rw [h1]
    rfl
  · simp only [StripRep.operator, if_neg hp]

include ho hJ hJa in
/-- **Conditions on the fields along a disc** of the manifold have the sign that they have in the
extension. -/
theorem hasFieldSign_comp_iff (hw : w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) K Aα Aβ (x : Z) y φ) {k : ℕ}
    (hcut : IsCutOutWithIndex K φ w k) {Λ : (ℝ × ℝ → Fin d → ℂ) → Fin n → ℝ} {ε : ℤ} :
    HasFieldSign o' K φ w Λ ε ↔ HasFieldSign (x := h.point x) (y := h.point y) o J
      (crossedClass h.mapsTo_fst h.mapsTo_snd φ) (j.comp w) Λ ε := by
  -- a frame along the disc is one in the extension, with the same operator
  have key : ∀ r : StripRep d Z, r.IsOver φ →
      (∀ q ∈ HeegaardFloer.strip, r.map q = stripForm w q) → r.IsLinearization K →
      ∃ r' : StripRep d X, r'.IsOver (crossedClass h.mapsTo_fst h.mapsTo_snd φ) ∧
        (∀ q ∈ HeegaardFloer.strip, r'.map q = stripForm (j.comp w) q) ∧ r'.IsLinearization J ∧
        r'.operator J = r.operator K ∧ r'.frame = r.frame ∧
        ∀ Q : (ℝ × ℝ → Fin d → ℂ) → Fin n → ℝ, o'.sign φ K r ⟨0, n, Fin.elim0, Q, 0⟩ =
          o.sign (x := h.point x) (y := h.point y) (crossedClass h.mapsTo_fst h.mapsTo_snd φ) J r'
            ⟨0, n, Fin.elim0, Q, 0⟩ := fun r hr hm hl => by
    refine ⟨_, h.isOver_crossedRep hr, fun q hq => ?_,
      isLinearization_crossedRep_trivialSplitting (hj.isLocalDiffeomorph ∞)
        hj.isOpenEmbedding.injective h.intertwinesPaths hw hr
        (fun q hq => (hm q hq).trans (Transverse.diskExtension_stripPoint w q).symm) hl,
      operator_crossedRep_trivialSplitting hj h.intertwinesPaths r, ?_, fun Q => ?_⟩
    · rw [← Transverse.diskExtension_stripPoint, MaslovTransport.diskExtension_comp,
        Transverse.diskExtension_stripPoint]
      exact congrArg j (hm q hq)
    · rw [hj.crossedRep_eq]
      rfl
    · refine (ho x y φ r _).trans (congrArg _ ?_)
      simp only [liftBorder, carryBorder]
      congr 1
  constructor
  · rintro ⟨-, r, Q, A, hr, hm, hl, hb, hΛ, rfl⟩
    obtain ⟨r', hr', hm', hl', hop, hfr, hs⟩ := key r hr.1 hm hl
    exact ⟨hJ, r', Q, A, isSmoothlyOver_of_isOver hr', hm', hl', hop ▸ hb, hop ▸ hfr ▸ hΛ,
      congrArg (· * _) (hs Q).symm⟩
  · intro hΛ
    obtain ⟨r, b, hr, hm, hl, -⟩ := hcut
    have hm₁ : ∀ q ∈ HeegaardFloer.strip, r.map q = stripForm w q := fun q hq =>
      (hm q hq).trans (Transverse.diskExtension_stripPoint w q)
    obtain ⟨r', hr', hm', hl', hop, hfr, hs⟩ := key r hr hm₁ hl
    obtain ⟨Q, A, hb, hA, hε⟩ := hΛ.exists_border hJa (isSmoothlyOver_of_isOver hr') hm' hl'
    rw [hop] at hb hA
    rw [hfr] at hA
    exact ⟨rfl, r, Q, A, isSmoothlyOver_of_isOver hr, hm₁, hl, hb, hA, (hs Q).symm ▸ hε⟩

include hj ho hJ hJa in
/-- **The rigid discs** of the manifold have the signs that they have in the extension. -/
theorem diskSign_comp (hK : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) K) (hreg : IsRegularFor K Aα Aβ)
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) K Aα Aβ (x : Z) y φ) :
    o'.diskSign K φ {v | IsTranslate w v} = o.diskSign (x := h.point x) (y := h.point y) J
      (crossedClass h.mapsTo_fst h.mapsTo_snd φ) {v | IsTranslate (j.comp w) v} := by
  have hlin : ∀ (φ : WhitneyClass Aα Aβ (x : Z) y),
      ∀ v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) K Aα Aβ (x : Z) y φ, ∀ r : StripRep d Z, r.IsOver φ →
      (∀ p ∈ HeegaardFloer.strip, r.map p = diskExtension v (stripPoint p)) → r.IsLinearization K →
      (crossedRep (trivialSplitting d) 0 j (fun _ => 0) r).IsLinearization J :=
    fun φ v hv r hr hm hl => isLinearization_crossedRep_trivialSplitting (hj.isLocalDiffeomorph ∞)
      hj.isOpenEmbedding.injective h.intertwinesPaths hv hr hm hl
  by_cases hr : {v | IsTranslate w v} ∈ rigidStrips K Aα Aβ (x : Z) y
  · obtain ⟨φ', hφ, u, hu, hcut⟩ := hr
    obtain rfl := Stab.eq_of_mem_unparametrizedModuli ⟨w, hw, rfl⟩ hφ
    obtain ⟨hwu, hmem⟩ := GLUB.eq_setOf_isTranslate hφ hu
    exact (congrArg (o'.diskSign K φ) hwu).trans ((ho.diskSign_eq hJ hJa hmem hcut
      (hlin φ u hmem)).trans (congrArg (o.diskSign J _) (isTranslate_comp j hu).setOf_eq))
  · rw [not_ne_iff.1 fun h0 => hr (mem_rigidStrips_of_diskSign_ne_zero h0), eq_comm]
    refine not_ne_iff.1 fun h0 => hr (h.mem_rigidStrips_of_isCutOutWithIndex hJa hK hreg
      ((mem_moduliSpace_iff hK x.2 y.2).1 hw).1 (fun φ v hv k hcut => ?_)
        (mem_rigidStrips_of_diskSign_ne_zero h0))
    obtain ⟨r, b, hr, hm, hl, hb0, hbn, hb⟩ := hcut
    exact ⟨_, liftBorder (trivialSplitting d) b, h.isOver_crossedRep hr, fun q hq =>
      (congrArg j (hm q hq)).trans (MaslovTransport.diskExtension_comp j v _).symm,
      hlin φ v hv r hr hm hl, hb0, hbn, h.isFraming_liftBorder hb⟩

include hj ho hJ hJa in
/-- **The signed numbers of rigid discs** between two points of the manifold are those in the
extension, if the rigid discs of the extension lie in the manifold. -/
theorem signedCount_comp (hα : j '' Aα = Tα) (hβ : j '' Aβ = Tβ)
    (hK : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) K) (hreg : IsRegularFor K Aα Aβ)
    (hfin : (rigidStrips K Aα Aβ (x : Z) y).Finite)
    (hrange : ∀ u, IsDiscBetween Tα Tβ J (j x) (j y) u →
      {v | IsTranslate u v} ∈ rigidStrips J Tα Tβ (j x) (j y) → ∀ z, u z ∈ range j) :
    o'.signedCount K x y (fun _ => True) =
      o.signedCount J (h.point x) (h.point y) (fun _ => True) := by
  have hi := hj.isOpenEmbedding.injective
  have hj' : Injective fun w : C(closedBall (0 : ℂ) 1, Z) => j.comp w := fun w w' h =>
    ContinuousMap.ext fun z => hi (DFunLike.congr_fun h z)
  set E : WhitneyClass Aα Aβ (x : Z) y × Set C(closedBall (0 : ℂ) 1, Z) →
      WhitneyClass Tα Tβ (h.point x : X) (h.point y) × Set C(closedBall (0 : ℂ) 1, X) := fun t =>
    (crossedClass h.mapsTo_fst h.mapsTo_snd t.1, (fun w => j.comp w) '' t.2)
  set F' := fun t : WhitneyClass Aα Aβ (x : Z) y × Set C(closedBall (0 : ℂ) 1, Z) =>
    o'.diskSign K t.1 t.2
  set F := fun t : WhitneyClass Tα Tβ (h.point x : X) (h.point y) × Set C(closedBall (0 : ℂ) 1, X)
    => o.diskSign J t.1 t.2
  have key : ∀ t, t.2 ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) K Aα Aβ (x : Z) y t.1 →
      F' t = F (E t) := by
    rintro ⟨φ, _⟩ ⟨w, hw, rfl⟩
    exact (diskSign_comp hj ho hJ hJa hK hreg hw).trans
      (congrArg (o.diskSign J _) (setOf_isTranslate_comp j))
  have hinj : InjOn E (support F') := fun t ht t' ht' h => by
    have h2 : t.2 = t'.2 := hj'.image_injective (congrArg Prod.snd h)
    exact Prod.ext (Stab.eq_of_mem_unparametrizedModuli
      (mem_unparametrizedModuli_of_diskSign_ne_zero ht)
        (h2 ▸ mem_unparametrizedModuli_of_diskSign_ne_zero ht')) h2
  have hmaps : MapsTo E (support F') (support F) := fun t ht => by
    rw [mem_support, ← key t (mem_unparametrizedModuli_of_diskSign_ne_zero ht)]
    exact ht
  have hsurj : SurjOn E (support F') (support F) := by
    rintro ⟨ψ, O⟩ ht
    obtain ⟨u, hu, rfl⟩ := mem_unparametrizedModuli_of_diskSign_ne_zero ht
    obtain ⟨hu', hψ⟩ := (mem_moduliSpace_iff hJa (h.point x).2 (h.point y).2).1 hu
    obtain ⟨w, rfl⟩ := exists_comp_eq hj.isOpenEmbedding.isEmbedding
      (hrange u hu' (mem_rigidStrips_of_diskSign_ne_zero ht))
    have hw : IsDiscBetween Aα Aβ K (x : Z) y w := by
      have h1 := (isWhitneyDisk_comp_iff hi).1 hu'.isWhitneyDisk
      rw [← hα, ← hβ, preimage_image_eq _ hi, preimage_image_eq _ hi] at h1
      exact ⟨x.2, y.2, h1, (isHolomorphicDisk_comp_iff hj.isSmoothEmbedding h.intertwinesPaths).1
        hu'.isHolomorphicDisk⟩
    have hE : E (Quot.mk _ ⟨w, hw.isWhitneyDisk⟩, {w' | IsTranslate w w'}) =
        (ψ, {v | IsTranslate (j.comp w) v}) :=
      Prod.ext hψ (setOf_isTranslate_comp j).symm
    refine ⟨_, ?_, hE⟩
    rw [mem_support, key _ ⟨w, (mem_moduliSpace_iff hK x.2 y.2).2 ⟨hw, rfl⟩, rfl⟩, hE]
    exact ht
  have hF := finite_support_diskSign (o := o') hfin
  rw [signedCount_eq_finsum_diskSign hF, signedCount_eq_finsum_diskSign ((hF.image E).subset hsurj),
    ← finsum_mem_support, ← finsum_mem_support F]
  exact finsum_mem_eq_of_bijOn E ⟨hmaps, hinj, hsurj⟩ fun t ht =>
    key t (mem_unparametrizedModuli_of_diskSign_ne_zero ht)

end SeidelSmith
