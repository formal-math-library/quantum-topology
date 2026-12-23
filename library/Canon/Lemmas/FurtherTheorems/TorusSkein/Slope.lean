/-
The slopes of simple closed curves of the torus: classes in the skein algebra, crossings, isotopy.
-/
import Canon.Lemmas.FurtherTheorems.TorusSkein.Puncture
import Canon.Lemmas.Skein.Punctured.CappingTheorem
import Canon.Lemmas.Surface.CrossOnce

/-!
# Slopes of simple closed curves of the torus

A translation carries finitely many simple closed curves of the torus `Circle × Circle` into the
once-punctured torus, whose curves have slopes: the vectors by which their lifts to the plane
advance.  Translations do not change the classes in the skein algebra of the torus, so the results
on the slopes of the curves of the once-punctured torus hold for the curves of the torus.

## Main definitions and results

* `FurtherTheorems.TorusSkein.HasSlope`: the slope of a simple closed curve of the torus which misses
  a given point.
* `FurtherTheorems.TorusSkein.exists_hasSlope`: finitely many simple closed curves of the torus miss a
  common point and have slopes.
* `FurtherTheorems.TorusSkein.HasSlope.curveClass_eq`: the class of a curve of slope other than zero.
* `FurtherTheorems.TorusSkein.HasSlope.det_eq`: the slopes of two curves which cross once.
* `FurtherTheorems.TorusSkein.HasSlope.isotopicB`, `FurtherTheorems.TorusSkein.HasSlope.not_isotopicB`:
  isotopy of curves in terms of their slopes.
* `FurtherTheorems.TorusSkein.HasSlope.exists_crossOnce`: the two curves crossing a pair of curves
  which cross once.
-/

open scoped Manifold ContDiff
open Set Skein Skein.Punctured Skein.TorusProductToSum

noncomputable section

namespace FurtherTheorems.TorusSkein

/-- An embedding of the ambient spaces carries isotopic subsets to isotopic subsets. -/
theorem isotopicB_image_of_isEmbedding {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {C D : Set X} (h : Surface.IsotopicB C D) {e : X → Y} (he : Topology.IsEmbedding e) :
    Surface.IsotopicB (e '' C) (e '' D) := by
  obtain ⟨F, hF, hemb, h0, rfl⟩ := h
  have hC : Topology.IsEmbedding fun x : C => e x := he.comp Topology.IsEmbedding.subtypeVal
  have hrange : range (fun x : C => e x) = e '' C := by
    rw [show (fun x : C => e x) = e ∘ Subtype.val from rfl, range_comp, Subtype.range_coe]
  let φ : C ≃ₜ e '' C := hC.toHomeomorph.trans (Homeomorph.setCongr hrange)
  have hφ : ∀ x : C, (φ x : Y) = e x := fun x => rfl
  refine ⟨fun p => e (F (p.1, φ.symm p.2)), he.continuous.comp (by fun_prop), fun t =>
    he.comp ((hemb t).comp φ.symm.isEmbedding), fun y => ?_, ?_⟩
  · show e (F (0, φ.symm y)) = y
    rw [h0, ← hφ, φ.apply_symm_apply]
  · rw [← range_comp]
    exact φ.symm.surjective.range_comp fun x => e (F (1, x))

/-- A map to the circle has closed lifts over the image of a subset under an embedding exactly when
its restriction along the embedding has closed lifts over the subset. -/
theorem hasClosedLifts_image_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {e : X → Y} (he : Topology.IsEmbedding e) (χ : Y → Circle) (K : Set X) :
    Surface.HasClosedLifts χ (e '' K) ↔ Surface.HasClosedLifts (χ ∘ e) K := by
  refine ⟨fun h ℓ a hℓ ha h01 hK hlift => h (e ∘ ℓ) a (he.continuous.comp hℓ) ha
    (congrArg e h01) (fun t => mem_image_of_mem e (hK t)) hlift, fun h ℓ a hℓ ha h01 hK hlift => ?_⟩
  choose ℓ' hℓ'K hℓ' using hK
  obtain rfl : e ∘ ℓ' = ℓ := funext hℓ'
  exact h ℓ' a (he.continuous_iff.2 hℓ) ha (he.injective h01) hℓ'K hlift

/-- The simple closed curve `K` of the torus **has slope** `w` off the point `p`: the translation by
`p⁻¹` carries `K` into the once-punctured torus, and the image is covered by a curve of the plane
which advances by `w`. -/
def HasSlope (p : Circle × Circle) (K : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1)
    (w : ℤ × ℤ) : Prop :=
  ∃ c : ℝ → ℝ × ℝ, IsPLoop c w ∧ K.carrier = Homeomorph.mulLeft p '' (Subtype.val '' pSet ![c])

/-- **Slopes of finitely many curves.**  Finitely many simple closed curves of the torus miss a
common point, and each of them has a slope off this point. -/
theorem exists_hasSlope {ι : Type*} [Finite ι]
    (K : ι → Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1) :
    ∃ (p : Circle × Circle) (w : ι → ℤ × ℤ), ∀ i, HasSlope p (K i) (w i) := by
  obtain ⟨p, hp⟩ := exists_forall_notMem_carrier K
  choose K' hK' using fun i => exists_link_puncturedTorus (K i) (hp i)
  choose c w hc hset using fun i => exists_isPLoop_of_link (K' i)
  refine ⟨p, w, fun i => ⟨c i, hc i, ?_⟩⟩
  rw [hset, hK', image_image]
  simp

/-- The inclusion of the once-punctured torus into the torus, followed by a translation, is an open
embedding. -/
theorem isOpenEmbedding_mulLeft_val (p : Circle × Circle) :
    Topology.IsOpenEmbedding fun x : Surface.puncturedTorus =>
      Homeomorph.mulLeft p (x : Circle × Circle) :=
  (Homeomorph.mulLeft p).isOpenEmbedding.comp
    Surface.puncturedTorus.isOpen.isOpenEmbedding_subtypeVal

variable {p : Circle × Circle} {K K' : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1}
  {w w' : ℤ × ℤ}

/-- If a translation carries the image of a lifted curve of the once-punctured torus to a simple
closed curve of the torus, the class of the simple closed curve in the skein algebra of the torus is
the image of the class of the lifted curve. -/
theorem curveClass_eq_mapAlgHom_pClass {c : ℝ → ℝ × ℝ} (hc : IsPLoop c w)
    (hK : K.carrier = Homeomorph.mulLeft p '' (Subtype.val '' pSet ![c]))
    {o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)}
    {o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus}
    (ho : o'.Preserves o (Subtype.val : Surface.puncturedTorus → Circle × Circle))
    (R : Type*) [CommRing R] (A : Rˣ) :
    curveClass o R A K.carrier = SkeinAlgebra.mapAlgHom (R := R) (A := A) contMDiff_subtype_val
      Subtype.val_injective ho (pClass o' R A ![c]) := by
  obtain ⟨α, hα⟩ := Circle.exp_surjective p⁻¹.1
  obtain ⟨β, hβ⟩ := Circle.exp_surjective p⁻¹.2
  have hp : (fun q : Circle × Circle => (Circle.exp α * q.1, Circle.exp β * q.2)) =
      Homeomorph.mulLeft p⁻¹ := by
    rw [hα, hβ]
    rfl
  unfold pClass
  rw [mapAlgHom_val_curveClass o' R A ho (exists_framedLink_pSet (isPMulti_single hc)),
    ← curveClass_torus_translate R A o (exists_framedLink_carrier_prod_Icc K
      (fun _ _ => BoundarylessManifold.isInteriorPoint) (by norm_num)) α β, hp, hK, image_image]
  simp

/-- A simple closed curve of the torus with a slope other than zero has, in the skein algebra of the
torus, the image of the class of the straight curve of the same slope, up to sign, of the
once-punctured torus. -/
theorem HasSlope.curveClass_eq (h : HasSlope p K w) (hw : w ≠ 0) {u : ℤ × ℤ} (hu : w = u ∨ w = -u)
    {o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)}
    {o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus}
    (ho : o'.Preserves o (Subtype.val : Surface.puncturedTorus → Circle × Circle))
    (R : Type*) [CommRing R] (A : Rˣ) :
    curveClass o R A K.carrier = SkeinAlgebra.mapAlgHom (R := R) (A := A) contMDiff_subtype_val
      Subtype.val_injective ho (slopeClass o' R A u) := by
  obtain ⟨c, hc, hK⟩ := h
  have hslope : slopeClass o' R A u = slopeClass o' R A w := by
    rcases hu with rfl | rfl
    · rfl
    · have hco := hc.isCoprime_of_ne_zero hw
      rw [slopeClass_neg o' R A (by simpa using hco.neg_neg)]
  rw [hslope, ← hc.pClass_eq_slopeClass o' R A hw, curveClass_eq_mapAlgHom_pClass hc hK ho]

/-- The slopes of two curves which cross once have determinant `±1`. -/
theorem HasSlope.det_eq (h : HasSlope p K w) (h' : HasSlope p K' w')
    (hc : Surface.CrossOnce K.carrier K'.carrier) :
    w.1 * w'.2 - w.2 * w'.1 = 1 ∨ w.1 * w'.2 - w.2 * w'.1 = -1 := by
  obtain ⟨c, hcw, hK⟩ := h
  obtain ⟨c', hcw', hK'⟩ := h'
  rw [hK, hK', image_image, image_image] at hc
  exact det_eq_one_or_neg_one_of_crossOnce hcw hcw' (hc.of_image (isOpenEmbedding_mulLeft_val p))

/-- Two curves with the same slope up to sign, other than zero, are isotopic. -/
theorem HasSlope.isotopicB (h : HasSlope p K w) (h' : HasSlope p K' w') (hw : w ≠ 0)
    (hww : w' = w ∨ w' = -w) : Surface.IsotopicB K.carrier K'.carrier := by
  obtain ⟨c, hcw, hK⟩ := h
  obtain ⟨c', hcw', hK'⟩ := h'
  rw [hK, hK', image_image, image_image]
  exact isotopicB_image_of_isEmbedding (hcw.isotopic_of_eq_or_eq_neg hcw' hw hww)
    (isOpenEmbedding_mulLeft_val p).isEmbedding

/-- Two curves with linearly independent slopes are not isotopic in the torus: a character of the
torus has closed lifts over one of them only. -/
theorem HasSlope.not_isotopicB (h : HasSlope p K w) (h' : HasSlope p K' w')
    (hd : w.1 * w'.2 - w.2 * w'.1 ≠ 0) : ¬ Surface.IsotopicB K.carrier K'.carrier := by
  obtain ⟨c, hcw, hK⟩ := h
  obtain ⟨c', hcw', hK'⟩ := h'
  intro hiso
  have he := (isOpenEmbedding_mulLeft_val p).isEmbedding
  let χ : C(Circle × Circle, Circle) :=
    ⟨fun x => (p⁻¹ * x).1 ^ w'.2 * (p⁻¹ * x).2 ^ (-w'.1), by fun_prop⟩
  have hχ : (χ ∘ fun x : Surface.puncturedTorus => Homeomorph.mulLeft p (x : Circle × Circle)) =
      pchar (w'.2, -w'.1) := by
    funext x
    simp [χ, pchar]
  have h1 : Surface.HasClosedLifts χ K'.carrier := by
    rw [hK', image_image, hasClosedLifts_image_iff he, hχ, pSet_single]
    exact (hasClosedLifts_pchar_iff hcw' _).2 (by ring)
  have h2 := Surface.HasClosedLifts.of_isotopic hiso h1
  rw [hK, image_image, hasClosedLifts_image_iff he, hχ, pSet_single] at h2
  exact hd (by linarith [(hasClosedLifts_pchar_iff hcw _).1 h2])

/-- A curve of the plane which covers a simple closed curve of the once-punctured torus gives, for
every point `p`, a simple closed curve of the torus. -/
theorem exists_link_of_isPLoop (p : Circle × Circle) {c : ℝ → ℝ × ℝ} (hc : IsPLoop c w) :
    ∃ L : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1,
      L.carrier = Homeomorph.mulLeft p '' (Subtype.val '' pSet ![c]) := by
  obtain ⟨L, -, hL⟩ := hc.exists_link
  let Φ : (Circle × Circle) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle) :=
    ⟨Equiv.mulLeft p, contMDiff_mul_left, contMDiff_mul_left⟩
  refine ⟨(L.map Subtype.val contMDiff_subtype_val Subtype.val_injective fun x => ?_).mapDiffeo Φ,
    ?_⟩
  · rw [Manifold.mfderiv_opens_subtype_val]
    exact fun _ _ h => h
  · rw [Knot.Link.carrier_mapDiffeo, Knot.Link.carrier_map, hL]
    rfl

/-- **A curve crossing a pair of curves which cross once.**  If two simple closed curves of the
torus cross once, there is a simple closed curve which crosses each of them once and whose slope is
the sum of their slopes, and another one whose slope is the difference. -/
theorem HasSlope.exists_crossOnce (h : HasSlope p K w) (h' : HasSlope p K' w')
    (hc : Surface.CrossOnce K.carrier K'.carrier) {η : ℤ} (hη : η = 1 ∨ η = -1) :
    ∃ L : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1, HasSlope p L (w + η • w') ∧
      Surface.CrossOnce L.carrier K.carrier ∧ Surface.CrossOnce L.carrier K'.carrier := by
  obtain ⟨c, hcw, hK⟩ := h
  obtain ⟨c', hcw', hK'⟩ := h'
  have he := isOpenEmbedding_mulLeft_val p
  rw [hK, hK', image_image, image_image] at hc
  obtain ⟨c₃, hc₃, h1, h2⟩ : ∃ c₃ : ℝ → ℝ × ℝ, IsPLoop c₃ (w + η • w') ∧
      Surface.CrossOnce (pSet ![c₃]) (pSet ![c]) ∧
      Surface.CrossOnce (pSet ![c₃]) (pSet ![c']) := by
    obtain ⟨c₃, c₄, hc₃, hc₄, h31, h32, h41, h42⟩ :=
      exists_isPLoop_crossOnce hcw hcw' (hc.of_image he)
    rcases hη with rfl | rfl
    · exact ⟨c₃, by rwa [one_smul], h31, h32⟩
    · exact ⟨c₄, by rwa [neg_one_smul, ← sub_eq_add_neg], h41, h42⟩
  obtain ⟨L, hL⟩ := exists_link_of_isPLoop p hc₃
  refine ⟨L, ⟨c₃, hc₃, hL⟩, ?_, ?_⟩
  · rw [hL, hK, image_image, image_image]
    exact h1.image he
  · rw [hL, hK', image_image, image_image]
    exact h2.image he

end FurtherTheorems.TorusSkein
