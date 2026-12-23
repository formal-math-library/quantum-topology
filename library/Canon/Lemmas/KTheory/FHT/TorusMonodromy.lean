/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.PointRestrict
import Canon.Lemmas.KTheory.FHT.TorusChain
import Canon.Lemmas.KTheory.FHT.WeightShift

/-!
# Unit translations of the coordinates are multiplications by the monodromies

Pull a twisting back to the coordinates of a torus that fixes its points, and let a field of
splittings along the coordinates move by the weight `-ℓ` under a unit translation.  A class on a
segment of that length has the same weights at both ends, so the translate of a class of the
origin is the class with the same weights times the character of `ℓ`.  Shifted to the whole
coordinate space, the unit translation is multiplication by this character.

## Main results

* `KTheory.CompactOperatorBundle.eq_twistPart_of_hasPointWeights`: classes from their weights.
* `KTheory.CompactOperatorBundle.translateK_whole_eq_twistPart`: translation of the coordinate space.
-/

open Function Set Topology LieStrata
open scoped ZeroAtInfty

noncomputable section

namespace KTheory

namespace CompactOperatorBundle

section Along

variable {G X X' H P P' : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction G P']
  {τ : CompactOperatorBundle G X H P} {τ' : CompactOperatorBundle G X' H P'}
  {f : X' → X} {F : P' → P}

variable [T2Space G] {𝔾 Y R ι : Type*} [Fintype ι] [Group 𝔾] [TopologicalSpace 𝔾]
  [TopologicalSpace Y] [MulAction 𝔾 Y] [ContinuousSMul 𝔾 Y] [TopologicalSpace R] [MulAction 𝔾 R]
  {τ₀ : CompactOperatorBundle 𝔾 Y H R} {a : (ι → ℝ) → 𝔾}

/-- A pull-back between points keeps the weights. -/
private theorem IsBundleMap.hasPointWeights_pullK (hb : IsBundleMap τ' τ f F) {S : SubMulAction G X}
    {S' : SubMulAction G X'} [Subsingleton S] [Subsingleton S'] (h : MapsTo f S' S)
    (hp : IsProperMap (h.restrict f S' S)) {j m : ℕ} (hj : j = 2 * m) {inc : G →* 𝔾} {F₀ : P → R}
    {F₀' : P' → R} (hF : ∀ e, F₀ (F e) = F₀' e) {C : τ₀.SplittingClass a} {g : (ι → ℤ) →₀ ℤ}
    (q : τ'.frames S') (q₁ : τ.frames S) (hq : F q.1 = q₁.1) (x : τ.PartK S j)
    (y : τ'.PartK S' j) (hy : hb.pullK h hp j x = y)
    (hw : HasPointWeights a C inc (fun e => F₀ e.1) q₁
      ((τ.restrict S).pointEquiv q₁ hj x).1 g) :
    HasPointWeights a C inc (fun e => F₀' e.1) q
      ((τ'.restrict S').pointEquiv q hj y).1 g := by
  obtain rfl : F₀' = fun e => F₀ (F e) := funext fun e => (hF e).symm
  obtain ⟨q₁, hq₁⟩ := q₁
  obtain rfl : F q.1 = q₁ := hq
  subst hy
  have h1 := (hb.isBundleMapAlong_id.restrictParts h).hasPointWeights_pullback continuous_id hp
    (q := q) hj hw
  exact Eq.mp (congrArg (fun z => HasPointWeights a C inc (fun e => F₀ (F e.1)) q
    ((τ'.restrict S').pointEquiv q hj z).1 g) (hb.pullK_isBundleMapAlong_id h hp j x)) h1

variable [T2Space 𝔾] {inc : G →* 𝔾} {F₀ : P → R} {C : τ₀.SplittingClass a} {c : Y}
  {S : SubMulAction G X} [Subsingleton S]

/-- A class with the weights of another one moved by the weight of a character is the other one
times the character. -/
theorem eq_twistPart_of_hasPointWeights
    (hpm : IsPointMap (τ.restrict S) τ₀ inc (fun e => F₀ e.1) c) (ha : Continuous a)
    (ha_add : ∀ z z', a (z + z') = a z * a z')
    (ha_int : ∀ m : ι → ℤ, a (fun i => (m i : ℝ)) = 1) (hrange : range inc = range a)
    (hC : C.point = c) {ℓ : ι → ℤ} {ν : G →* ℂ} (hν : Continuous ν)
    (hνℓ : ∀ k z, inc k = a z → ν k = weightExp ℓ z) {j m : ℕ} (hj : j = 2 * m)
    (q : τ.frames S) (x y : τ.PartK S j) {g : (ι → ℤ) →₀ ℤ}
    (hy : HasPointWeights a C inc (fun e => F₀ e.1) q ((τ.restrict S).pointEquiv q hj y).1 g)
    (hx : HasPointWeights a C inc (fun e => F₀ e.1) q ((τ.restrict S).pointEquiv q hj x).1
      (g.mapDomain (· + ℓ))) : x = twistPart hν τ S j y :=
  ((τ.restrict S).pointEquiv q hj).injective (Subtype.ext (hpm.eq_of_hasPointWeights ha ha_add
    ha_int hrange hC (Subtype.prop _) (Subtype.prop _) hx (hy.twist hν hνℓ)))

end Along

variable {ι G X K P Δ Q : Type*} [Fintype ι] [DecidableEq ι] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [T2Space G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X K P} {a : (ι → ℝ) → G}
  [Group Δ] [TopologicalSpace Δ] [IsTopologicalGroup Δ] [CompactSpace Δ] [T2Space Δ]
  [TopologicalSpace Q] [MulAction Δ Q]
  {σ : CompactOperatorBundle Δ (WithTrivialAction Δ (ι → ℝ)) K Q} {inc : Δ →* G}
  {γ : (ι → ℝ) → X} {Fσ : Q → P}
  (hb : IsBundleMapAlong inc σ τ (fun x => γ x.out) Fσ)

omit [TopologicalSpace Δ] [IsTopologicalGroup Δ] [CompactSpace Δ] [T2Space Δ] in
/-- The box of a point is the point. -/
theorem coe_coordBox_pointBox (p : ι → ℝ) :
    (coordBox (G := Δ) (pointBox p (Finset.univ : Finset ι)) :
      Set (WithTrivialAction Δ (ι → ℝ))) = {WithTrivialAction.mk p} :=
  Set.ext fun x => by
    simp only [SetLike.mem_coe, mem_coordBox, pointBox, Finset.mem_univ, if_true,
      mem_singleton_iff]
    exact ⟨fun h => funext h, fun h i => by rw [h]; rfl⟩

instance subsingleton_coordBox_pointBox (p : ι → ℝ) :
    Subsingleton (coordBox (G := Δ) (pointBox p (Finset.univ : Finset ι))) :=
  ⟨fun x y => Subtype.ext (((coe_coordBox_pointBox (Δ := Δ) p).le x.2).trans
    ((coe_coordBox_pointBox (Δ := Δ) p).le y.2).symm)⟩

variable (hacont : Continuous a) (ha_add : ∀ y y', a (y + y') = a y * a y')
  (ha_int : ∀ m : ι → ℤ, a (fun i => (m i : ℝ)) = 1) (hinc : Continuous inc)
  (hinj : Injective inc) (hrange : range inc = range a)
  {Λ : (ι → ℝ) → τ.SplittingClass a} (hΛ : IsSplittingField γ univ Λ)

include hb hacont ha_add ha_int hinc hinj hrange hΛ

/-- **A class on a unit segment with given value at its start has the same weights at its end.** -/
private theorem exists_segment_pullK (c : ι) {j m : ℕ} (hj : j = 2 * m)
    (q₀ : σ.frames (coordBox (pointBox (0 : ι → ℝ) Finset.univ)))
    (q₁ : σ.frames (coordBox (pointBox (0 + Pi.single c 1 : ι → ℝ) Finset.univ)))
    (hab : (0 : ι → ℝ) c < (0 + Pi.single c 1 : ι → ℝ) c)
    (hbe : ∀ i, i ≠ c → (0 + Pi.single c 1 : ι → ℝ) i = (0 : ι → ℝ) i)
    {w : (ι → ℤ) →₀ ℤ} (x : σ.PartK (coordBox (pointBox 0 Finset.univ)) j)
    (hw : HasPointWeights a (Λ 0) inc (fun e => Fσ e.1) q₀
      ((σ.restrict _).pointEquiv q₀ hj x).1 w) :
    ∃ z : σ.PartK (coordBox (segmentBox (0 : ι → ℝ) c ((0 + Pi.single c 1 : ι → ℝ) c)
        Finset.univ)) j,
      σ.boxPull (fun i => (segment_ends_subset hbe hab (Finset.mem_univ c) i).1)
          (fun i => (exists_isClosed_segment_ends hbe hab (Finset.mem_univ c) i).1) j z = x ∧
        HasPointWeights a (Λ (0 + Pi.single c 1)) inc (fun e => Fσ e.1) q₁
          ((σ.restrict _).pointEquiv q₁ hj
            (σ.boxPull (fun i => (segment_ends_subset hbe hab (Finset.mem_univ c) i).2)
              (fun i => (exists_isClosed_segment_ends hbe hab (Finset.mem_univ c) i).2) j z)).1
          w := by
  have := locallyCompactSpace_coords (G := Δ) (ι := ι)
  let e : ι → ℝ := 0 + Pi.single c 1
  let C : ι → Set ℝ := fun _ => Icc (-1) 2
  have hseg : ∀ i, segmentBox (0 : ι → ℝ) c (e c) Finset.univ i ⊆ C i := fun i r hr => by
    rcases eq_or_ne i c with rfl | hi
    · simp only [segmentBox, update_self, e, Pi.zero_apply, Pi.single_eq_same,
        zero_add] at hr
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    · simp only [segmentBox, update_of_ne hi, pointBox, Finset.mem_univ, if_true,
        mem_singleton_iff, Pi.zero_apply] at hr
      simp [C, hr]
  have hsegc : ∀ i, ∃ D, IsClosed D ∧ segmentBox (0 : ι → ℝ) c (e c) Finset.univ i = C i ∩ D :=
    fun i => ⟨segmentBox (0 : ι → ℝ) c (e c) Finset.univ i, by
      rcases eq_or_ne i c with rfl | hi
      · simpa [segmentBox] using isClosed_Icc
      · simp [segmentBox, hi, pointBox], (inter_eq_right.2 (hseg i)).symm⟩
  have h0 : ∀ i, pointBox (0 : ι → ℝ) Finset.univ i ⊆ C i := fun i =>
    ((segment_ends_subset hbe hab (Finset.mem_univ c) i).1).trans (hseg i)
  have h0c : ∀ i, ∃ D, IsClosed D ∧ pointBox (0 : ι → ℝ) Finset.univ i = C i ∩ D := fun i =>
    ⟨pointBox (0 : ι → ℝ) Finset.univ i, by simp [pointBox], (inter_eq_right.2 (h0 i)).symm⟩
  have h1 : ∀ i, pointBox e Finset.univ i ⊆ C i := fun i =>
    ((segment_ends_subset hbe hab (Finset.mem_univ c) i).2).trans (hseg i)
  have h1c : ∀ i, ∃ D, IsClosed D ∧ pointBox e Finset.univ i = C i ∩ D := fun i =>
    ⟨pointBox e Finset.univ i, by simp [pointBox], (inter_eq_right.2 (h1 i)).symm⟩
  let out : WithTrivialAction Δ (ι → ℝ) → ι → ℝ := WithTrivialAction.out
  have hout : IsEmbedding out := (Homeomorph.refl (ι → ℝ)).isEmbedding
  have hG : ∀ (d : Δ) y, out (d • y) = out y := fun _ _ => rfl
  have hA : (coordBox (G := Δ) C : Set (WithTrivialAction Δ (ι → ℝ))) =
      out ⁻¹' Icc (fun _ => -1) fun _ => 2 := Set.ext fun y => by
    simp [mem_coordBox, C, out, Pi.le_def, forall_and]
  have hsi : (interior (Icc (fun _ : ι => (-1 : ℝ)) fun _ => 2)).Nonempty := by
    refine ⟨0, mem_interior.2 ⟨Set.univ.pi fun _ => Ioo (-1) 2, fun y hy => ?_,
      isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo, fun i _ => by simp⟩⟩
    exact ⟨fun i => (hy i (mem_univ i)).1.le, fun i => (hy i (mem_univ i)).2.le⟩
  have hsr : Icc (fun _ : ι => (-1 : ℝ)) (fun _ => 2) ⊆ range out := fun p _ =>
    ⟨WithTrivialAction.mk p, rfl⟩
  refine Exists.elim ((σ.bijective_pullK_point_of_convex hout (convex_Icc _ _) isCompact_Icc hsi
    hsr hG hA (coe_coordBox_pointBox (Δ := Δ) 0) (coordBox_mono h0)
    (isProperMap_coordBox h0 h0c) j).2 x) fun u hu => ⟨σ.boxPull hseg hsegc j u, ?_, ?_⟩
  · exact (σ.boxPull_boxPull (fun i => (segment_ends_subset hbe hab (Finset.mem_univ c) i).1)
      (fun i => (exists_isClosed_segment_ends hbe hab (Finset.mem_univ c) i).1) hseg hsegc h0 h0c
      j u).trans hu
  · have e1 := σ.boxPull_boxPull (fun i => (segment_ends_subset hbe hab (Finset.mem_univ c) i).2)
      (fun i => (exists_isClosed_segment_ends hbe hab (Finset.mem_univ c) i).2) hseg hsegc h1 h1c
      j u
    have hh := hΛ.hasPointWeights_of_convex hb hacont ha_add ha_int hinc hinj hrange hout hG
      (convex_Icc _ _) isCompact_Icc hsi hsr (fun _ _ => rfl) hA
      (coe_coordBox_pointBox (Δ := Δ) 0) (coe_coordBox_pointBox (Δ := Δ) e) (coordBox_mono h0)
      (isProperMap_coordBox h0 h0c) (coordBox_mono h1) (isProperMap_coordBox h1 h1c) hj u q₀ q₁
      (w := w) hu hw
    exact Eq.mpr (congrArg (fun y => HasPointWeights a (Λ e) inc (fun p => Fσ p.1) q₁
      ((σ.restrict (coordBox (pointBox e Finset.univ))).pointEquiv q₁ hj y).1 w) e1) hh

variable {T : WithTrivialAction Δ (ι → ℝ) → WithTrivialAction Δ (ι → ℝ)} {Ft : Q → Q}
  (hT : IsBundleMap σ σ T Ft) {c : ι} (hTc : ∀ x i, (T x).out i = x.out i + (Pi.single c 1 :
    ι → ℝ) i) (hTF : Fσ ∘ Ft = Fσ) {ℓ : ι → ℤ}
  (hℓ : Λ (0 + Pi.single c 1) = (Λ 0).shift (-ℓ)) {ν : Δ →* ℂ} (hν : Continuous ν)
  (hνℓ : ∀ k z, inc k = a z → ν k = weightExp ℓ z)

include hT hTF hℓ

omit [IsTopologicalGroup G] in
/-- The weights of a class of the origin from those of its translate. -/
private theorem hasPointWeights_of_translateK {j m : ℕ} (hj : j = 2 * m)
    (q₀ : σ.frames (coordBox (pointBox (0 : ι → ℝ) Finset.univ)))
    (q₁ : σ.frames (coordBox (pointBox (0 + Pi.single c 1 : ι → ℝ) Finset.univ)))
    (hq : Ft q₀.1 = q₁.1) (x : σ.PartK (coordBox (pointBox 0 Finset.univ)) j)
    {g : (ι → ℤ) →₀ ℤ}
    (hg : HasPointWeights a (Λ (0 + Pi.single c 1)) inc (fun e => Fσ e.1) q₁
      ((σ.restrict _).pointEquiv q₁ hj
        (σ.translateK hTc hT (pointBox_translation 0 (Pi.single c 1) Finset.univ) j x)).1 g) :
    HasPointWeights a (Λ 0) inc (fun e => Fσ e.1) q₀
      ((σ.restrict _).pointEquiv q₀ hj x).1 (g.mapDomain (· - ℓ)) := by
  let e : ι → ℝ := 0 + Pi.single c 1
  have hmaps := mapsTo_translation hTc (pointBox_translation 0 (Pi.single c 1) Finset.univ)
    (G := Δ)
  have hopen := isOpenEmbedding_translation hTc
    (pointBox_translation 0 (Pi.single c 1) Finset.univ) (G := Δ)
  have hp : IsProperMap (hmaps.restrict T _ _) :=
    ((hopen.isEmbedding.toHomeomorphOfSurjective fun y => ⟨⟨WithTrivialAction.mk 0,
      (coe_coordBox_pointBox (Δ := Δ) 0).ge rfl⟩,
        (subsingleton_coordBox_pointBox (Δ := Δ) e).elim _ _⟩).isProperMap)
  have hpm : IsPointMap (σ.restrict (coordBox (pointBox e Finset.univ))) τ inc
      (fun q => Fσ q.1) (γ e) :=
    hb.isPointMap_restrict hinc hinj fun u hu => by
      rw [(coe_coordBox_pointBox (Δ := Δ) e).le hu]
      rfl
  have hs := hpm.hasPointWeights_shift hacont ha_add ha_int hrange
    (hΛ.point_eq e trivial) (Subtype.prop _) hg ℓ
  have hC : (Λ e).shift ℓ = Λ 0 := by
    rw [show Λ e = (Λ 0).shift (-ℓ) from hℓ, SplittingClass.shift_shift, add_neg_cancel,
      SplittingClass.shift_zero]
  let y := σ.translateK hTc hT (pointBox_translation 0 (Pi.single c 1) Finset.univ) j x
  exact hT.hasPointWeights_pullK hmaps hp hj (congrFun hTF) q₀ q₁ hq y x
    (hT.pullK_pushK hmaps hopen hp j x)
    (Eq.mp (congrArg (fun D => HasPointWeights a D inc (fun e => Fσ e.1) q₁
      ((σ.restrict (coordBox (pointBox e Finset.univ))).pointEquiv q₁ hj y).1
        (g.mapDomain (· - ℓ))) hC) hs)

include hνℓ

/-- **The translate of a class of the origin** is the class with the same weights times the
monodromy. -/
private theorem translateK_point_eq_twistPart {j m : ℕ} (hj : j = 2 * m)
    (q₀ : σ.frames (coordBox (pointBox (0 : ι → ℝ) Finset.univ)))
    (hwt : ∀ x : σ.PartK (coordBox (pointBox (0 + Pi.single c 1 : ι → ℝ) Finset.univ)) j,
      ∀ q, ∃ g, HasPointWeights a (Λ (0 + Pi.single c 1)) inc (fun e => Fσ e.1) q
        ((σ.restrict _).pointEquiv q hj x).1 g)
    (hwt₀ : ∀ x : σ.PartK (coordBox (pointBox (0 : ι → ℝ) Finset.univ)) j,
      ∃ g, HasPointWeights a (Λ 0) inc (fun e => Fσ e.1) q₀
        ((σ.restrict _).pointEquiv q₀ hj x).1 g)
    (hab : (0 : ι → ℝ) c < (0 + Pi.single c 1 : ι → ℝ) c)
    (hbe : ∀ i, i ≠ c → (0 + Pi.single c 1 : ι → ℝ) i = (0 : ι → ℝ) i)
    (x : σ.PartK (coordBox (pointBox 0 Finset.univ)) j) :
    ∃ z : σ.PartK (coordBox (segmentBox (0 : ι → ℝ) c ((0 + Pi.single c 1 : ι → ℝ) c)
        Finset.univ)) j,
      σ.boxPull (fun i => (segment_ends_subset hbe hab (Finset.mem_univ c) i).1)
          (fun i => (exists_isClosed_segment_ends hbe hab (Finset.mem_univ c) i).1) j z = x ∧
        σ.translateK hTc hT (pointBox_translation 0 (Pi.single c 1) Finset.univ) j x =
          twistPart hν σ _ j
            (σ.boxPull (fun i => (segment_ends_subset hbe hab (Finset.mem_univ c) i).2)
              (fun i => (exists_isClosed_segment_ends hbe hab (Finset.mem_univ c) i).2) j z) := by
  let e : ι → ℝ := 0 + Pi.single c 1
  let q₁ : σ.frames (coordBox (pointBox e Finset.univ)) := ⟨Ft q₀.1, by
    show σ.proj (Ft q₀.1) ∈ (coordBox (G := Δ) (pointBox e Finset.univ) :
      Set (WithTrivialAction Δ (ι → ℝ)))
    rw [hT.proj_map]
    exact mapsTo_translation hTc (pointBox_translation 0 (Pi.single c 1) Finset.univ) q₀.2⟩
  have hpm : ∀ p : ι → ℝ, IsPointMap (σ.restrict (coordBox (pointBox p Finset.univ))) τ inc
      (fun q => Fσ q.1) (γ p) := fun p =>
    hb.isPointMap_restrict hinc hinj fun u hu => by
      rw [(coe_coordBox_pointBox (Δ := Δ) p).le hu]
      rfl
  refine Exists.elim (hwt₀ x) fun g hg => ?_
  refine Exists.elim (exists_segment_pullK hb hacont ha_add ha_int hinc hinj hrange hΛ c hj q₀ q₁
    hab hbe x hg) fun z hz => ?_
  let y := σ.translateK hTc hT (pointBox_translation 0 (Pi.single c 1) Finset.univ) j x
  refine ⟨z, hz.1, ?_⟩
  refine Exists.elim (hwt y q₁) fun g' hg' => ?_
  have h3 := hasPointWeights_of_translateK hb hacont ha_add ha_int hinc hinj hrange hΛ hT hTc hTF
    hℓ hj q₀ q₁ rfl x hg'
  have h4 := (hpm 0).hasPointWeights_unique hacont ha_add ha_int
    (fun z => hrange.ge ⟨z, rfl⟩) (hΛ.point_eq 0 trivial) hg h3
  have hgg : g.mapDomain (· + ℓ) = g' := by
    rw [h4, ← Finsupp.mapDomain_comp]
    conv_rhs => rw [← Finsupp.mapDomain_id (v := g')]
    exact congrArg (Finsupp.mapDomain · g') (funext fun μ => sub_add_cancel μ ℓ)
  exact eq_twistPart_of_hasPointWeights (hpm e) hacont ha_add ha_int hrange
    (hΛ.point_eq e trivial) hν hνℓ hj q₁ y _ hz.2
    (Eq.mpr (congrArg (fun w => HasPointWeights a (Λ e) inc (fun q => Fσ q.1) q₁
      ((σ.restrict (coordBox (pointBox e Finset.univ))).pointEquiv q₁ hj y).1 w) hgg) hg')

/-- **The unit translation of the coordinate space is the multiplication by the monodromy.** -/
theorem translateK_whole_eq_twistPart (hσ : σ.HalfBoxesVanish) {j m m' : ℕ}
    (hm : j + Fintype.card ι = m) (hj : m = 2 * m')
    (q₀ : σ.frames (coordBox (pointBox (0 : ι → ℝ) Finset.univ)))
    (hwt : ∀ x : σ.PartK (coordBox (pointBox (0 + Pi.single c 1 : ι → ℝ) Finset.univ)) m,
      ∀ q, ∃ g, HasPointWeights a (Λ (0 + Pi.single c 1)) inc (fun e => Fσ e.1) q
        ((σ.restrict _).pointEquiv q hj x).1 g)
    (hwt₀ : ∀ x : σ.PartK (coordBox (pointBox (0 : ι → ℝ) Finset.univ)) m,
      ∃ g, HasPointWeights a (Λ 0) inc (fun e => Fσ e.1) q₀
        ((σ.restrict _).pointEquiv q₀ hj x).1 g)
    (w : σ.PartK (coordBox (axisBox (∅ : Finset ι) univ)) j) :
    σ.translateK hTc hT (unit_translation_axisBox (Finset.notMem_empty c)) j w =
      twistPart hν σ _ j w := by
  have hbe : ∀ i, i ≠ c → (0 + Pi.single c 1 : ι → ℝ) i = (0 : ι → ℝ) i := fun i hi => by
    simp [hi]
  have hab : (0 : ι → ℝ) c < (0 + Pi.single c 1 : ι → ℝ) c := by simp
  obtain ⟨Φ, hΦb, hΦν, hΦv, hΦs⟩ := σ.exists_pointShift hσ (∅ : Finset ι) (j := j) (m := m)
    (by rw [Finset.sdiff_empty, Finset.card_univ, hm])
  obtain ⟨w, rfl⟩ := (σ.bijective_boxCast (pointBox_empty (0 : ι → ℝ)) j).2 w
  obtain ⟨x, rfl⟩ := (hΦb 0).2 w
  obtain ⟨z, hz₀, hz₁⟩ := translateK_point_eq_twistPart hb hacont ha_add ha_int hinc hinj hrange
    hΛ hT hTc hTF hℓ hν hνℓ hj q₀ hwt hwt₀ hab hbe x
  have hseg := (hΦs 0 (0 + Pi.single c 1) c hbe hab z).2 (Finset.notMem_empty c)
  rw [hz₀] at hseg
  have h1 : σ.translateK hTc hT (unit_translation_axisBox (Finset.notMem_empty c)) j
      (σ.boxCast (pointBox_empty (0 : ι → ℝ)) j (Φ 0 x)) =
      σ.boxCast (pointBox_empty (0 + Pi.single c 1 : ι → ℝ)) j
        (σ.translateK hTc hT (pointBox_translation 0 (Pi.single c 1) ∅) j (Φ 0 x)) :=
    σ.translateK_boxPush hTc hT _ _ _ _ _ _ j _
  rw [h1, hΦv (Pi.single c 1) T Ft hTc hT 0 x, hz₁, hΦν ν hν]
  have h2 : σ.boxCast (pointBox_empty (0 : ι → ℝ)) j (Φ 0 x) =
      σ.boxCast (pointBox_empty (0 + Pi.single c 1 : ι → ℝ)) j
        (Φ (0 + Pi.single c 1) (σ.boxPull
          (fun i => (segment_ends_subset hbe hab (Finset.mem_univ c) i).2)
          (fun i => (exists_isClosed_segment_ends hbe hab (Finset.mem_univ c) i).2) m z)) := by
    rw [← hseg]
    exact σ.boxPush_boxPush _ _ _ _ _ _ j _
  rw [h2]
  exact boxPush_twistPart σ hν _ _ j _

end CompactOperatorBundle

end KTheory

end
