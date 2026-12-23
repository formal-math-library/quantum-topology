/-
Maps of 2-handlebodies along isotopies of framed links.
-/
import Canon.Kirby.TwoHandlebody
import Canon.Lemmas.Export.CGP.SphereGluing.TubeIsotopy
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Kirby.UnknotSurgeryGroup
import Canon.Lemmas.Kirby.ZeroTrace.Transport
import Canon.Lemmas.Knot.TubeFlip
import Canon.Lemmas.Knot.TubePreservesOrientation
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Manifold3.OrientedSurgeryLink

/-!
# Transport of the maps of a 2-handlebody

Maps exhibiting a manifold as the 2-handlebody of a tube give such maps on the same manifold for
every tube of an isotopic link, the components possibly renumbered and reversed, whose parallels
link the components equally often.  The two tubes differ, up to reflections of the coordinates,
by the end of an isotopy of the sphere, and this end extends smoothly over the ball.

## Main results

* `Kirby.exists_ballExtension`: the extension over the ball.
* `Kirby.IsTwoHandlebodyData.exists_transfer`: transport along a norm preserving diffeomorphism.
* `Kirby.exists_ballMap`: such a diffeomorphism for tubes of isotopic framed links.
* `Kirby.IsTwoHandlebodyData.exists_of_isotopicB`: transport to tubes of isotopic framed links.
-/

open Metric Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Kirby

/-- The end of a smooth isotopy of the sphere from the identity extends to an orientation
preserving diffeomorphism of `ℝ⁴` that keeps the norms. -/
theorem exists_ballExtension
    {Ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : Manifold.IsSmoothlyIsotopicRefl Ξ) :
    ∃ Ψ Ψ' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4),
      ContDiff ℝ ∞ Ψ ∧ ContDiff ℝ ∞ Ψ' ∧ LeftInverse Ψ' Ψ ∧ RightInverse Ψ' Ψ ∧
        (∀ x, ‖Ψ x‖ = ‖x‖) ∧ (∀ x, 0 < (fderiv ℝ Ψ' x).det) ∧
        ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Ψ (x : EuclideanSpace ℝ (Fin 4)) = Ξ x := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨ψ, hψ, h0, h1⟩ := h.exists_family
  have hinv : ∀ s y, (ψ s).symm (ψ s y) = y := fun s y => (ψ s).symm_apply_apply y
  have hinv' : ∀ s y, ψ s ((ψ s).symm y) = y := fun s y => (ψ s).apply_symm_apply y
  have h0' : ∀ y, (ψ 0).symm y = y := fun y => by
    conv_rhs => rw [← hinv 0 y, h0]
  have hs : ∀ s, ContMDiff (𝓡 3) (𝓡 3) ∞ ((ψ s).symm : _ → _) := fun s => (ψ s).symm.contMDiff
  set v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  set Ψ := Knot.radialExtension v (fun s => ψ s) with hΨ
  set Ψ' := Knot.radialExtension v (fun s => (ψ s).symm) with hΨ'
  have hsm : ContDiff ℝ ∞ Ψ := Knot.contDiff_radialExtension _ _ hψ h0
  have hsm' : ContDiff ℝ ∞ Ψ' :=
    Knot.contDiff_radialExtension_symm _ _ (fun s => (ψ s).symm) hψ h0 hs hinv hinv'
  have hl : LeftInverse Ψ' Ψ := Knot.radialExtension_leftInverse _ _ _ hinv
  have hr : RightInverse Ψ' Ψ := Knot.radialExtension_leftInverse _ _ _ hinv'
  have hdet : ∀ x, 0 < (fderiv ℝ Ψ' x).det := by
    have hc : Continuous fun x => (fderiv ℝ Ψ' x).det :=
      ContinuousLinearMap.continuous_det.comp (hsm'.continuous_fderiv (by simp))
    have hne : ∀ x, (fderiv ℝ Ψ' x).det ≠ 0 := fun x =>
      (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective
        (fderiv ℝ Ψ' x : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
        (bijective_fderiv_of_inverse hsm' hsm hr hl x))).ne_zero
    have h1 : (fderiv ℝ Ψ' 0).det = 1 := by
      have : Ψ' =ᶠ[nhds 0] id := by
        filter_upwards [closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 4))
          (show (0 : ℝ) < 1 / 4 by norm_num)] with y hy
        exact Knot.radialExtension_of_norm_le _ _ h0' (mem_closedBall_zero_iff.1 hy)
      rw [this.fderiv_eq, fderiv_id]
      exact LinearMap.det_id
    intro x
    by_contra hx
    obtain ⟨y, -, hy⟩ := isPreconnected_univ.intermediate_value (mem_univ x) (mem_univ 0)
      hc.continuousOn (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hx, by rw [h1]; exact zero_le_one⟩)
    exact hne y hy
  exact ⟨Ψ, Ψ', hsm, hsm', hl, hr, Knot.norm_radialExtension _ _, hdet, fun x =>
    (Knot.radialExtension_coe v (fun s => ψ s) x).trans (congrArg Subtype.val (h1 x))⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I 1 W] {o : Manifold.Orientation I W} {m n : ℕ}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- The coordinate of a circle may be taken as the argument of its exponential. -/
theorem tube_apply_arg_exp (T : Knot.Tube K) (i : Fin n) (t : ℝ) (w : ℂ) :
    T i (Complex.arg (Circle.exp t : ℂ), w) = T i (t, w) := by
  refine T.apply_eq_iff.2 ⟨rfl, rfl, ?_⟩
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
  exact ⟨k, by rw [hk]; ring⟩

/-- Conjugation of a unit complex number reverses the coordinate of the circle. -/
theorem tube_apply_arg_conj (T : Knot.Tube K) (i : Fin n) (a : Circle) (w : ℂ) :
    T i (Complex.arg ((starRingEnd ℂ) (a : ℂ)), w) = T i (-Complex.arg (a : ℂ), w) := by
  rw [← Circle.coe_inv_eq_conj, ← tube_apply_arg_exp T i (-Complex.arg (a : ℂ)) w,
    Circle.exp_neg, Circle.exp_arg]

/-- **Transfer of the maps of a 2-handlebody.**  A norm preserving diffeomorphism of `ℝ⁴` of
positive determinant that carries the tube `T'` onto the renumbered tube `T`, the coordinates of
the solid tori moved by linear isometries, gives maps for `T'`. -/
theorem IsTwoHandlebodyData.exists_transfer {T : Knot.Tube K} {φ : Trace (attachingMap T) ≃ₜ W}
    {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin n → ℂ × ℂ → W}
    (h : IsTwoHandlebodyData o T φ g η) (T' : Knot.Tube K') (e : Fin m ≃ Fin n)
    {Ψ Ψ' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (hΨ : ContDiff ℝ ∞ Ψ) (hΨ' : ContDiff ℝ ∞ Ψ') (hl : LeftInverse Ψ' Ψ)
    (hr : RightInverse Ψ' Ψ) (hn : ∀ x, ‖Ψ x‖ = ‖x‖) (hdet : ∀ x, 0 < (fderiv ℝ Ψ' x).det)
    (α β : Fin m → ℂ ≃ₗᵢ[ℝ] ℂ)
    (hT : ∀ k (a : Circle) (b : ℂ), ‖b‖ ≤ 1 →
      Ψ' (T' k (Complex.arg (a : ℂ), b) : EuclideanSpace ℝ (Fin 4)) =
        T (e k) (Complex.arg (α k a), β k b)) :
    ∃ φ' : Trace (attachingMap T') ≃ₜ W, IsTwoHandlebodyData o T' φ' (g ∘ Ψ')
      fun k q => η (e k) (α k q.1, β k q.2) := by
  obtain ⟨hg, hη, hgd, hηd, hor⟩ := h
  have hn' : ∀ x, ‖Ψ' x‖ = ‖x‖ := fun x => by conv_rhs => rw [← hr x, hn]
  let u : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    { toFun := fun p => ⟨Ψ' p,
        mem_closedBall_zero_iff.2 ((hn' p).trans_le (mem_closedBall_zero_iff.1 p.2))⟩
      invFun := fun p => ⟨Ψ p,
        mem_closedBall_zero_iff.2 ((hn p).trans_le (mem_closedBall_zero_iff.1 p.2))⟩
      left_inv := fun p => Subtype.ext (hr p)
      right_inv := fun p => Subtype.ext (hl p)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let d : (ℂ ≃ₗᵢ[ℝ] ℂ) → (closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1) := fun γ =>
    γ.toHomeomorph.subtype fun z => by simp
  let v : Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 ≃ₜ
      Fin n × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 :=
    { toFun := fun x => (e x.1, d (α x.1) x.2.1, d (β x.1) x.2.2)
      invFun := fun x =>
        (e.symm x.1, (d (α (e.symm x.1))).symm x.2.1, (d (β (e.symm x.1))).symm x.2.2)
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      continuous_toFun := continuous_prod_of_discrete_left.2 fun k =>
        (continuous_const (y := e k)).prodMk (((d (α k)).continuous.comp continuous_fst).prodMk
          ((d (β k)).continuous.comp continuous_snd))
      continuous_invFun := continuous_prod_of_discrete_left.2 fun i =>
        (continuous_const (y := e.symm i)).prodMk
          (((d (α (e.symm i))).symm.continuous.comp continuous_fst).prodMk
            ((d (β (e.symm i))).symm.continuous.comp continuous_snd)) }
  let E := u.sumCongr v
  have hrel : ∀ x y, traceRel (attachingMap T') x y → traceRel (attachingMap T) (E x) (E y) := by
    rintro _ _ ⟨k, a, b, rfl, rfl⟩
    refine ⟨e k, ⟨α k a, mem_sphere_zero_iff_norm.2
      (((α k).norm_map _).trans a.norm_coe)⟩, d (β k) b,
      congrArg Sum.inl (Subtype.ext ?_), rfl⟩
    exact hT k a b (mem_closedBall_zero_iff.1 b.2)
  have hrel' : ∀ x y, traceRel (attachingMap T) x y →
      traceRel (attachingMap T') (E.symm x) (E.symm y) := by
    rintro _ _ ⟨i, a, b, rfl, rfl⟩
    obtain ⟨k, rfl⟩ := e.surjective i
    refine ⟨k, ⟨(α k).symm a, mem_sphere_zero_iff_norm.2
      (((α k).symm.norm_map _).trans a.norm_coe)⟩, (d (β k)).symm b,
      congrArg Sum.inl (u.injective ((u.apply_symm_apply _).trans (Subtype.ext ?_))), ?_⟩
    · refine Eq.trans ?_ (hT k ⟨(α k).symm a, mem_sphere_zero_iff_norm.2
      (((α k).symm.norm_map _).trans a.norm_coe)⟩
        ((d (β k)).symm b : closedBall (0 : ℂ) 1)
        (mem_closedBall_zero_iff.1 ((d (β k)).symm b).2)).symm
      show ((T (e k) (Complex.arg (a : ℂ), (b : ℂ)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = _
      simp [d]
    · refine congrArg Sum.inr ?_
      show (e.symm (e k), _, _) = _
      simp only [Equiv.symm_apply_apply]
      rfl
  let χ : Trace (attachingMap T') ≃ₜ Trace (attachingMap T) :=
    { toFun := Quot.map E hrel
      invFun := Quot.map E.symm hrel'
      left_inv := fun x => Quot.inductionOn x fun y =>
        congrArg (Quot.mk _) (E.symm_apply_apply y)
      right_inv := fun x => Quot.inductionOn x fun y =>
        congrArg (Quot.mk _) (E.apply_symm_apply y)
      continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp E.continuous)
      continuous_invFun :=
        continuous_quot_lift _ (continuous_quot_mk.comp E.symm.continuous) }
  refine ⟨χ.trans φ, fun p => ?_, fun k q => ?_, fun p hp => ?_, fun k q hq => ?_, fun p hp => ?_⟩
  · exact hg (u p)
  · exact hη (e k) (d (α k) q.1, d (β k) q.2)
  · refine (hgd (Ψ' p) ⟨by simpa [hn'] using hp.1, ?_⟩).comp_source hΨ'
      (bijective_fderiv_of_inverse hΨ' hΨ hr hl p) fun x hx => by simpa [hn'] using hx
    intro hmem
    obtain ⟨i, _, ⟨⟨s, w⟩, ⟨-, hw⟩, rfl⟩, hx⟩ := mem_iUnion.1 hmem
    obtain ⟨k, rfl⟩ := e.surjective i
    rw [mem_sphere_zero_iff_norm] at hw
    have h1 := hT k ⟨(α k).symm (Circle.exp s : ℂ), mem_sphere_zero_iff_norm.2 (by simp)⟩
      ((β k).symm w) (by simp [hw])
    simp only [LinearIsometryEquiv.apply_symm_apply, tube_apply_arg_exp] at h1
    refine hp.2 (mem_iUnion.2 ⟨k, _, ⟨(_, (β k).symm w), ⟨mem_univ _, ?_⟩, rfl⟩,
      hr.injective (h1.trans hx)⟩)
    simpa using hw
  · let A : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ :=
      (α k).toContinuousLinearEquiv.prodCongr (β k).toContinuousLinearEquiv
    refine (hηd (e k) (α k q.1, β k q.2) ?_).comp_source (F := (A : ℂ × ℂ → ℂ × ℂ))
      A.contDiff ?_ fun x hx => by simpa [A] using hx
    · simpa using hq
    · rw [A.fderiv]
      exact A.bijective
  · have hp' : Ψ' p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1 := by simpa [hn'] using hp
    have hg' : MDifferentiableAt (𝓡 4) I g (Ψ' p) := by
      refine ((hgd (Ψ' p) ⟨ball_subset_closedBall hp', ?_⟩).1.contMDiffAt
        (Filter.mem_of_superset (isOpen_ball.mem_nhds hp') ball_subset_closedBall)
        ).mdifferentiableAt (by simp)
      intro hmem
      obtain ⟨i, x, -, hx⟩ := mem_iUnion.1 hmem
      rw [mem_ball_zero_iff, ← hx, mem_sphere_zero_iff_norm.1 x.2] at hp'
      exact lt_irrefl _ hp'
    exact (hor _ hp').comp (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (hdet p)) hg'
      (hΨ'.contMDiff.mdifferentiableAt (by simp))

/-- **Tubes of isotopic framed links correspond under a diffeomorphism of the ball.**  Let `K'` be
isotopic to `K` with its components renumbered by `e` and reversed by `ε`, and let the parallels of
a tube `T'` of `K'` link the components as often as those of the tube `T` of `K`.  Then a norm
preserving diffeomorphism of `ℝ⁴` of positive determinant carries `T'` onto the renumbered tube `T`,
the coordinates of the solid tori moved by linear isometries. -/
theorem exists_ballMap (T : Knot.Tube K) (T' : Knot.Tube K') (e : Fin m ≃ Fin n) (ε : Fin m → Bool)
    (hiso : ((K.sublink e.toEmbedding).reorient ε).IsotopicB K')
    (hlk : ∀ k, (T'.corePair k).sphereLinkingNumber 0 1 =
      (T.corePair (e k)).sphereLinkingNumber 0 1) :
    ∃ (Ψ Ψ' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) (α β : Fin m → ℂ ≃ₗᵢ[ℝ] ℂ),
      ContDiff ℝ ∞ Ψ ∧ ContDiff ℝ ∞ Ψ' ∧ LeftInverse Ψ' Ψ ∧ RightInverse Ψ' Ψ ∧
        (∀ x, ‖Ψ x‖ = ‖x‖) ∧ (∀ x, 0 < (fderiv ℝ Ψ' x).det) ∧
        ∀ k (a : Circle) (b : ℂ), ‖b‖ ≤ 1 →
          Ψ' (T' k (Complex.arg (a : ℂ), b) : EuclideanSpace ℝ (Fin 4)) =
            T (e k) (Complex.arg (α k a), β k b) := by
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := hiso.exists_diffeomorph_family_sphere
  have hd : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) (ψ 1) x) := fun x =>
    (((ψ 1).isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective
  let T₁ : Knot.Tube K' :=
    ((T.relabel e.toEmbedding ε).map (ψ 1) (ψ 1).contMDiff (ψ 1).injective hd).copy K'
      (fun i t => (hψ1 i t).symm)
  have hlk₁ : ∀ k, (T₁.corePair k).sphereLinkingNumber 0 1 =
      (T'.corePair k).sphereLinkingNumber 0 1 := fun k => by
    have h1 : ((T.relabel e.toEmbedding ε).corePair k).IsotopicB (T₁.corePair k) :=
      Knot.Link.isotopic_of_smoothAmbientIsotopic ⟨inferInstance, inferInstance, ψ, hψ, hψ0, rfl⟩
    rw [← h1.sphereLinkingNumber_eq 0 1, Knot.Tube.sphereLinkingNumber_corePair_relabel, hlk]
    rfl
  obtain ⟨c₁, hc₁⟩ := T₁.exists_conjOn_preserves (Manifold.sphereOrientation 3)
  obtain ⟨c', hc'⟩ := T'.exists_conjOn_preserves (Manifold.sphereOrientation 3)
  obtain ⟨Ξ, hΞi, hΞ⟩ := Export.SphereGluing.exists_isotopicRefl_tube (T₁.conjOn c₁)
    (T'.conjOn c') hc₁ hc' fun i => by
      rw [Knot.Tube.corePair_conjOn, Knot.Tube.corePair_conjOn, hlk₁ i]
  have hψi : Manifold.IsSmoothlyIsotopicRefl (ψ 1) :=
    .of_family (Ψ := ψ) hψ (fun x => by rw [hψ0]; rfl) fun _ => rfl
  obtain ⟨Ψ, Ψ', hΨ, hΨ', hl, hr, hn, hdet, hres⟩ := exists_ballExtension (hψi.trans hΞi)
  let flip : Bool → ℂ ≃ₗᵢ[ℝ] ℂ := fun b =>
    bif b then Complex.conjLIE else LinearIsometryEquiv.refl ℝ ℂ
  refine ⟨Ψ, Ψ', fun k => flip (ε k), fun k => flip (xor (ε k) (xor (c₁ k) (c' k))), hΨ, hΨ', hl,
    hr, hn, hdet, fun k a b hb => ?_⟩
  beta_reduce
  have h3 := hΞ k (Complex.arg (a : ℂ)) (flip (c' k) b) (by simpa using hb)
  have hc : ∀ (c : Bool) (p : ℝ × ℂ), Knot.Tube.discConjIf c p = (p.1, flip c p.2) := by
    intro c p; cases c <;> rfl
  have hff : ∀ (c : Bool) (z : ℂ), flip c (flip c z) = z := by
    intro c z; cases c <;> simp [flip]
  rw [Knot.Tube.conjOn_apply, Knot.Tube.conjOn_apply, hc, hc, hff] at h3
  rw [← h3]
  have hrw : ∀ p, T₁ k p = ψ 1 (T (e k) (Knot.Tube.flipCLE (ε k) p)) := fun p => rfl
  have hres' : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Ψ' (Ξ (ψ 1 x) : EuclideanSpace ℝ (Fin 4)) = x := fun x =>
    (congrArg Ψ' (hres x).symm).trans (hl _)
  rw [hrw, hres']
  cases he : ε k
  · rcases Bool.eq_false_or_eq_true (c' k) with hb' | hb' <;>
      rcases Bool.eq_false_or_eq_true (c₁ k) with hb₁ | hb₁ <;>
      simp [flip, hb', hb₁]
  · have hα : ∀ z : ℂ, flip true z = (starRingEnd ℂ) z := fun z => rfl
    rw [hα, tube_apply_arg_conj]
    rcases Bool.eq_false_or_eq_true (c' k) with hb' | hb' <;>
      rcases Bool.eq_false_or_eq_true (c₁ k) with hb₁ | hb₁ <;>
      simp [flip, hb', hb₁]

/-- **Maps of a 2-handlebody depend only on the framed link up to isotopy.**  Let `K'` be isotopic
to `K` with its components renumbered by `e` and reversed by `ε`, and let the parallels of a tube
`T'` of `K'` link the components as often as those of the tube `T` of `K`.  Then maps for `T` give
maps for `T'`, on the same manifold. -/
theorem IsTwoHandlebodyData.exists_of_isotopicB {T : Knot.Tube K}
    {φ : Trace (attachingMap T) ≃ₜ W} {g : EuclideanSpace ℝ (Fin 4) → W}
    {η : Fin n → ℂ × ℂ → W} (h : IsTwoHandlebodyData o T φ g η) (T' : Knot.Tube K')
    (e : Fin m ≃ Fin n) (ε : Fin m → Bool)
    (hiso : ((K.sublink e.toEmbedding).reorient ε).IsotopicB K')
    (hlk : ∀ k, (T'.corePair k).sphereLinkingNumber 0 1 =
      (T.corePair (e k)).sphereLinkingNumber 0 1) :
    ∃ (φ' : Trace (attachingMap T') ≃ₜ W) (g' : EuclideanSpace ℝ (Fin 4) → W)
      (η' : Fin m → ℂ × ℂ → W), IsTwoHandlebodyData o T' φ' g' η' := by
  obtain ⟨Ψ, Ψ', α, β, hΨ, hΨ', hl, hr, hn, hdet, hT⟩ := exists_ballMap T T' e ε hiso hlk
  obtain ⟨φ', h'⟩ := h.exists_transfer T' e hΨ hΨ' hl hr hn hdet α β hT
  exact ⟨φ', _, _, h'⟩

end Kirby
