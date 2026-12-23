/-
Necks around surfaces of genus two as products of the line and one framed three-manifold.
-/
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherProofs.PropertyP.End.StretchedNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.BandedCover
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.LabelCrossing
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.NeckSheets
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CoverCylinder
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.CrossedPairs

/-!
# The standard neck of genus two

The covering of the product of an annulus and a surface of genus two is the product of the line and
the slice of an end of the product of the plane without two points and a double torus.

## Main definitions

* `FurtherProofs.PropertyP.SurfaceNeck.IsStandard K Φ`: the point in the plane in the coordinates
  of the product.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.exists_isCylinderMap`
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Module
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

section Time

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] {Φ : ℝ × N → M}

/-- The derivative of the coordinates if the time runs backwards. -/
theorem IsCylinderMap.mfderiv_neg_time (h : IsCylinderMap I J G univ Φ)
    {f : Fin 3 → (y : N) → TangentSpace J y} {p : ℝ × N} {B : Matrix (Fin 4) (Fin 4) ℝ}
    {e : Fin 4 → TangentSpace I (Φ (-p.1, p.2))} (hB : ∀ i, mfderiv (𝓘(ℝ, ℝ).prod J) I Φ (-p.1, p.2)
      (cylinderFrame f i (-p.1, p.2)) = ∑ j, B i j • e j) (i : Fin 4) :
    mfderiv (𝓘(ℝ, ℝ).prod J) I (fun p : ℝ × N => Φ (-p.1, p.2)) p (cylinderFrame f i p) =
      ∑ j, (Matrix.diagonal (Fin.cons (-1) fun _ => 1 : Fin 4 → ℝ) * B) i j • e j := by
  have h1 : ((ContinuousLinearMap.toSpanSingleton ℝ (-1 : ℝ)).prodMap (ContinuousLinearMap.id ℝ E'))
      (cylinderFrame f i p) = (Fin.cons (-1) fun _ => 1 : Fin 4 → ℝ) i •
        (cylinderFrame f i (-p.1, p.2) : ℝ × E') := by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact Prod.ext (mul_comm _ _) (smul_zero _).symm
    · exact Prod.ext ((zero_mul _).trans (mul_zero _).symm) (one_smul ℝ _).symm
  refine (congrArg (fun L : ℝ × E' →L[ℝ] E => L (cylinderFrame f i p))
    (h.hasMFDerivAt_comp_time isOpen_univ (θ := fun t => -t) (p := p) (hasDerivAt_neg p.1)
      (mem_univ _)).mfderiv).trans
        ((congrArg (mfderiv (𝓘(ℝ, ℝ).prod J) I Φ (-p.1, p.2)) h1).trans ?_)
  simp only [map_smul, hB, Finset.smul_sum, smul_smul, Matrix.diagonal_mul]

end Time

/-- A radius between `exp (-1)` and `exp 1` as a function of the time. -/
def neckRadius (t : ℝ) : ℝ := Real.exp (2 * Real.sigmoid t - 1)

theorem contDiff_neckRadius : ContDiff ℝ ∞ neckRadius :=
  ((contDiff_const.mul (contDiff_sigmoid.of_le le_top)).sub contDiff_const).exp

theorem hasStrictDerivAt_neckRadius (t : ℝ) : ∃ c, 0 < c ∧ HasStrictDerivAt neckRadius c t :=
  ⟨_, mul_pos (Real.exp_pos _) (mul_pos two_pos (mul_pos (Real.sigmoid_pos t)
    (sub_pos.2 (Real.sigmoid_lt_one t)))), contDiff_neckRadius.contDiffAt.hasStrictDerivAt'
      (((Real.hasDerivAt_sigmoid t).const_mul 2).sub_const 1).exp (by simp)⟩

/-- The annulus is the product of the line and the circle. -/
theorem isLocalDiffeomorph_annulus : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
    fun p : ℝ × Circle => (neckRadius p.1 : ℂ) * (p.2⁻¹ : Circle) := by
  rintro ⟨t, ζ⟩
  obtain ⟨s, rfl⟩ := Circle.exp_surjective ζ
  have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞
      (Prod.map id Circle.exp) (t, s) := IsLocalDiffeomorphAt.prodMap
    ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph t) (isLocalDiffeomorph_circleExp s)
  refine isLocalDiffeomorphAt_of_comp_right (j := Prod.map id Circle.exp) (w := (t, s)) h1 ?_
  obtain ⟨c, hc, hc'⟩ := hasStrictDerivAt_neckRadius t
  have h2 := (hasFDerivAt_polar (-1) (neckRadius t, s)).comp (t, s) (f := Prod.map neckRadius id)
    (hc'.hasDerivAt.hasFDerivAt.prodMap (t, s) (hasFDerivAt_id s))
  have h3 : ContDiff ℝ ∞ (polar (-1) ∘ Prod.map neckRadius (id : ℝ → ℝ)) :=
    (contDiff_polar (-1)).comp (contDiff_neckRadius.prodMap contDiff_id)
  have h4 : Bijective fun a : ℝ => a • c := ⟨fun a b hab => mul_right_cancel₀ hc.ne' hab,
    fun a => ⟨a / c, div_mul_cancel₀ a hc.ne'⟩⟩
  have h5 := isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (Filter.Eventually.of_forall fun y => h3.contDiffAt) h2
    ((bijective_polarFDeriv (by norm_num) (Real.exp_pos _).ne').comp (h4.prodMap bijective_id))
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h5
  have h6 : (fun p : ℝ × Circle => (neckRadius p.1 : ℂ) * (p.2⁻¹ : Circle)) ∘
      Prod.map id Circle.exp = polar (-1) ∘ Prod.map neckRadius id := funext fun p => by
    show (neckRadius p.1 : ℂ) * ((Circle.exp p.2)⁻¹ : Circle) =
      neckRadius p.1 * Complex.exp ((-1 * p.2 : ℝ) * Complex.I)
    rw [← Circle.exp_neg, Circle.coe_exp, neg_one_mul]
  rw [h6]
  exact h5

/-- A surface of genus two is a given double torus, such that a map to the circle which has an odd
pairing with some map becomes the second label of the double torus, up to a square. -/
theorem exists_diffeomorph_label {R : Type} [TopologicalSpace R] [T2Space R] [CompactSpace R]
    [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R] (o : Manifold.Orientation 𝓘(ℝ, ℂ) R)
    (hR : Surface.IsOfType R 2 0 0) {up low : ℂ → R} (h : IsDoubleTorus 𝓘(ℝ, ℂ) up low)
    {α : Fin 2 → R → Circle} (hα : IsTorusLabel 𝓘(ℝ, ℂ) up low α) (K : SurfaceNeck)
    (hK : K.complexity = 2) : ∃ (d : R ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ K) (t : R → ℂ), Continuous t ∧
      ∀ x, K.right (d x) = t x ^ 2 * α 1 x := by
  obtain ⟨S, _, _, _, oS, Ψ, -⟩ := o.exists_overEuclidean Complex.finrank_real_complex
  have := Ψ.toHomeomorph.t2Space
  have := Ψ.toHomeomorph.compactSpace
  have h1 := (hα.isCrossedPair h).comp_diffeomorph Ψ.symm
  obtain ⟨m, hm, hm'⟩ := h1.exists_odd_circlePairing_eq oS
  obtain ⟨oK, u, k, hu, hu1, hk, hk'⟩ := K.exists_odd
  obtain ⟨n, hn⟩ := exists_isOfType oK
  obtain rfl : n = 2 := by
    have h1 := hn.eulerCharacteristic_eq_of_compact.2
    have h2 : -AlgebraicTopology.eulerCharacteristic K = 2 := hK
    omega
  obtain ⟨Φ, r, t, -, ht, hΦ⟩ := exists_diffeomorph_sq_mul_eq oS oK
    (hR.of_homeomorph Ψ.toHomeomorph) hn h1.contMDiff_left h1.norm_left h1.contMDiff_right
    h1.norm_right hu hu1 K.contMDiff_right K.norm_right hm hk hm' hk'
  refine ⟨Ψ.trans Φ, t ∘ Ψ, ht.continuous.comp Ψ.continuous, fun x => ?_⟩
  have h2 := (hΦ (Ψ x)).2
  simp only [comp_apply, Ψ.symm_apply_apply] at h2
  exact h2.symm

theorem neckRadius_mem (t : ℝ) : Real.exp (-1) < neckRadius t ∧ neckRadius t < Real.exp 1 :=
  ⟨Real.exp_lt_exp.2 (by linarith [Real.sigmoid_pos t]),
    Real.exp_lt_exp.2 (by linarith [Real.sigmoid_lt_one t])⟩

theorem injective_neckRadius : Injective neckRadius := fun s t h =>
  Real.sigmoid_injective (by linarith [Real.exp_injective h])

theorem exists_neckRadius_eq {r : ℝ} (h0 : Real.exp (-1) < r) (h1 : r < Real.exp 1) :
    ∃ t, neckRadius t = r := by
  have hr := (Real.exp_pos (-1)).trans h0
  obtain ⟨t, ht⟩ : (Real.log r + 1) / 2 ∈ range Real.sigmoid := by
    rw [Real.range_sigmoid]
    have h2 := (Real.lt_log_iff_exp_lt hr).2 h0
    have h3 := (Real.log_lt_iff_lt_exp hr).2 h1
    constructor <;> linarith
  refine ⟨t, ?_⟩
  rw [neckRadius, ht, mul_div_cancel₀ _ two_ne_zero, add_sub_cancel_right, Real.exp_log hr]

section Map

variable {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R]
  {K : SurfaceNeck} (d : R ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ K) {v : R → ℂ}

/-- The product of the annulus and a surface, turned over the surface. -/
theorem isLocalDiffeomorph_turnedAnnulus (hv : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ v)
    (hv0 : ∀ x, v x ≠ 0) : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞
      fun p : ℝ × CircleProduct R =>
        (((neckRadius p.1 : ℂ) * (p.2.1⁻¹ : Circle) * v p.2.2, d p.2.2) : ℂ × K) := by
  let S : (ℂ × R) ≃ₘ^∞⟮𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ).prod (𝓡 2)⟯ (ℂ × K) :=
    { toFun := fun p => (p.1 * v p.2, d p.2)
      invFun := fun p => (p.1 / v (d.symm p.2) * 1, d.symm p.2)
      left_inv := fun p => Prod.ext (by simp [hv0]) (d.symm_apply_apply _)
      right_inv := fun p => Prod.ext (by simp [hv0]) (d.apply_symm_apply _)
      contMDiff_toFun := (contMDiffOn_univ.1 (contMDiffOn_complex_mul contMDiff_fst.contMDiffOn
        (hv.comp contMDiff_snd).contMDiffOn)).prodMk (d.contMDiff.comp contMDiff_snd)
      contMDiff_invFun := (contMDiff_complex_div_mul contMDiff_fst
        (hv.comp (d.symm.contMDiff.comp contMDiff_snd)) (fun _ => hv0 _) contMDiff_const).prodMk
          (d.symm.contMDiff.comp contMDiff_snd) }
  let T : (ℝ × Circle × R) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ)),
      (𝓘(ℝ, ℝ).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)⟯ ((ℝ × Circle) × R) :=
    { toEquiv := (Equiv.prodAssoc ℝ Circle R).symm
      contMDiff_toFun := (contMDiff_fst.prodMk contMDiff_snd.fst).prodMk contMDiff_snd.snd
      contMDiff_invFun := contMDiff_fst.fst.prodMk (contMDiff_fst.snd.prodMk contMDiff_snd) }
  have hT (p) : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) ((𝓘(ℝ, ℝ).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) ∞
      (fun p : ℝ × CircleProduct R => ((p.1, p.2.1), p.2.2)) p :=
    (IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph p.1)
      ((CircleProduct.toProd R).isLocalDiffeomorph p.2)).comp _ _ (T.isLocalDiffeomorph _)
  exact fun p => (hT p).comp _ _ ((IsLocalDiffeomorphAt.prodMap (isLocalDiffeomorph_annulus _)
    ((Diffeomorph.refl 𝓘(ℝ, ℂ) R ∞).isLocalDiffeomorph _)).comp _ _ (S.isLocalDiffeomorph _))

end Map

/-- The coordinates `Φ` of the neck are standard: up to the sign and to the first map of the surface
to the circle, the point in the plane is the first function of the covering times the radius. -/
def SurfaceNeck.IsStandard {R : Type} [TopologicalSpace R] {α : Fin 2 → C(R, Circle)}
    (K : SurfaceNeck) (Φ : ℝ × (circleProductRoots α 0).Cover → K.piece) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧ ∀ p, K.left (K.base (Φ p)).2 * K.plane (Φ p) =
    -(neckRadius (c * p.1) * (circleProductRoots α 0).toFun 0 ((circleProductRoots α 0).proj p.2))

/-- **The standard neck of genus two**, with its coordinates in the plane and on the surface. -/
theorem SurfaceNeck.exists_isCylinderMap {R : Type} [TopologicalSpace R] [T2Space R]
    [CompactSpace R] [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R]
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) R) (hR : Surface.IsOfType R 2 0 0) {up low : ℂ → R}
    {α : Fin 2 → C(R, Circle)} {n : Fin 3 → R → ℝ}
    {u : Fin 3 → (x : R) → TangentSpace 𝓘(ℝ, ℂ) x} (h : IsFramedDoubleTorus up low α n u)
    (K : SurfaceNeck) (hK : K.complexity = 2) :
    ∃ (Φ : ℝ × (circleProductRoots α 0).Cover → K.piece) (c : ℝ) (d : R ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ K)
      (v : R → ℂ), (c = 1 ∨ c = -1) ∧ IsCylinderMap (𝓡 4) (𝓡 3) (Fin 2 → ℤˣ) univ Φ ∧
      Surjective Φ ∧ (∀ p, ∃ A : Matrix (Fin 4) (Fin 4) ℝ, 0 < A.det ∧ ∀ i,
        mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) Φ p
          (cylinderFrame ((circleProductRoots α 0).liftFrame (circleProductFrame n u)) i p) =
          ∑ j, A i j • K.piece.frame j (Φ p)) ∧
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ v ∧ (∀ x, ‖v x‖ = 1) ∧ K.IsStandard Φ ∧
      ∀ p : ℝ × (circleProductRoots α 0).Cover, K.base (Φ p) =
        ((neckRadius (c * p.1) : ℂ) * (((circleProductRoots α 0).proj p.2).1⁻¹ : Circle) *
          v ((circleProductRoots α 0).proj p.2).2, d ((circleProductRoots α 0).proj p.2).2) := by
  obtain ⟨d, t, ht, hdt⟩ := exists_diffeomorph_label o hR h.isDoubleTorus h.isTorusLabel K hK
  have := Fact.mk Complex.finrank_real_complex
  have hl0 : ∀ s, K.left s ≠ 0 := fun s => norm_ne_zero_iff.1 (K.norm_left s ▸ one_ne_zero)
  let v : R → ℂ := fun x => α 0 x / K.left (d x) * (-1)
  have hv : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ v := contMDiff_complex_div_mul
    (contMDiff_coe_sphere.comp (h.isTorusLabel.contMDiff 0))
    (K.contMDiff_left.comp d.contMDiff) (fun _ => hl0 _) contMDiff_const
  have hv1 : ∀ x, ‖v x‖ = 1 := fun x => by
    rw [norm_mul, norm_div, Circle.norm_coe, K.norm_left, norm_neg, norm_one, div_one, mul_one]
  have hvl : ∀ x, K.left (d x) * v x = -α 0 x := fun x => by
    rw [← mul_assoc, mul_div_cancel₀ _ (hl0 _), mul_neg_one]
  have hv0 : ∀ x, v x ≠ 0 := fun x => norm_ne_zero_iff.1 (hv1 x ▸ one_ne_zero)
  let g : ℝ × CircleProduct R → ℂ × K := fun p =>
    ((neckRadius p.1 : ℂ) * (p.2.1⁻¹ : Circle) * v p.2.2, d p.2.2)
  have hg : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞ g :=
    isLocalDiffeomorph_turnedAnnulus d hv hv0
  have hr0 : ∀ t, 0 < neckRadius t := fun t => Real.exp_pos _
  have hg1 : ∀ p, ‖(g p).1‖ = neckRadius p.1 := fun p => by
    rw [norm_mul, norm_mul, hv1, Circle.norm_coe, mul_one, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hr0 _).le]
  have hgi : Injective g := fun p p' hp => by
    have h1 : p.1 = p'.1 := injective_neckRadius (by rw [← hg1, hp, hg1])
    have h2 : p.2.2 = p'.2.2 := d.injective (congrArg Prod.snd hp)
    have h3 : (neckRadius p.1 : ℂ) * (p.2.1⁻¹ : Circle) * v p.2.2 =
      neckRadius p'.1 * (p'.2.1⁻¹ : Circle) * v p'.2.2 := congrArg Prod.fst hp
    rw [h1, h2] at h3
    exact Prod.ext h1 (Prod.ext (inv_injective (Circle.ext (mul_left_cancel₀
      (Complex.ofReal_ne_zero.2 (hr0 _).ne') (mul_right_cancel₀ (hv0 _) h3)))) h2)
  have hgU : range g = K.region := by
    refine Subset.antisymm (range_subset_iff.2 fun p => ?_) ?_
    · show _ < ‖(g p).1‖ ∧ ‖(g p).1‖ < _
      rw [hg1]
      exact neckRadius_mem p.1
    · rintro ⟨z, s⟩ hz
      obtain ⟨x, rfl⟩ := d.surjective s
      obtain ⟨t, ht⟩ := exists_neckRadius_eq hz.1 hz.2
      have h1 : ‖z / (neckRadius t * v x)‖ = 1 := by
        rw [norm_div, norm_mul, hv1, mul_one, Complex.norm_real, Real.norm_of_nonneg (hr0 _).le,
          ht, div_self (ht ▸ (hr0 t).ne')]
      let ζ : Circle := ⟨z / (neckRadius t * v x), mem_sphere_zero_iff_norm.2 h1⟩
      refine ⟨(t, ζ⁻¹, x), Prod.ext ?_ rfl⟩
      show (neckRadius t : ℂ) * ((ζ⁻¹)⁻¹ : Circle) * v x = z
      rw [inv_inv, mul_right_comm]
      exact mul_div_cancel₀ _ (mul_ne_zero (Complex.ofReal_ne_zero.2 (hr0 _).ne') (hv0 _))
  let r : Fin 2 → ℝ × CircleProduct R → ℂ :=
    ![fun p => Complex.I * (√(neckRadius p.1) : ℝ), fun p => t p.2.2]
  have hrc : ∀ i, Continuous (r i) := Fin.forall_fin_two.2
    ⟨continuous_const.mul (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
      (contDiff_neckRadius.continuous.comp continuous_fst))),
      ht.comp ((continuous_snd (X := Circle) (Y := R)).comp continuous_snd)⟩
  have hr : ∀ i p, K.label i (g p) = r i p ^ 2 * (circleProductRoots α 0).toFun i p.2 := by
    refine Fin.forall_fin_two.2 ⟨fun p => ?_, fun p => ?_⟩
    · show K.left (d p.2.2) * (neckRadius p.1 * (p.2.1⁻¹ : Circle) * v p.2.2) =
        (Complex.I * (√(neckRadius p.1) : ℝ)) ^ 2 * (p.2.1 ^ (-1 : ℤ) * α 0 p.2.2 : Circle)
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (hr0 _).le, zpow_neg_one,
        Circle.coe_mul, mul_left_comm, hvl]
      ring
    · show K.right (d p.2.2) = t p.2.2 ^ 2 * (p.2.1 ^ (0 : ℤ) * α 1 p.2.2 : Circle)
      rw [zpow_zero, one_mul, hdt]
  obtain ⟨Φ, hΦ, hΦs, hΦb, hΦe⟩ := IsLabelling.exists_isCylinderMap (hA := K.isLabelling)
    (hE := finrank_neck) (he := K.isLocalFrameOn) hg hgi hgU hrc hr
  have := hR.pathConnectedSpace
  have : PreconnectedSpace (ℝ × CircleProduct R) :=
    inferInstanceAs (PreconnectedSpace (ℝ × Circle × R))
  obtain ⟨M, hM1, hM0, hM⟩ := exists_frameMatrix hg (isLocalFrameOn_cylinderFrame
    (isLocalFrameOn_circleProductFrame h.isStableFrame)) K.isLocalFrameOn
  have hfr := fun p : ℝ × (circleProductRoots α 0).Cover =>
    hΦe (f := circleProductFrame n u) (p := p) (hM _)
  have hpl : ∀ (c : ℝ) (Ψ : ℝ × (circleProductRoots α 0).Cover → K.piece), c ≠ 0 →
      (∀ p, K.base (Ψ p) = g (c * p.1, (circleProductRoots α 0).proj p.2)) → K.IsStandard Ψ :=
    fun c Ψ hc hΨ => ⟨c, hc, fun p => by
      rw [SurfaceNeck.plane, hΨ]
      refine (mul_left_comm _ _ _).trans ?_
      rw [hvl]
      show _ = -((neckRadius (c * p.1) : ℂ) *
        (((circleProductRoots α 0).proj p.2).1 ^ (-1 : ℤ) *
          α 0 ((circleProductRoots α 0).proj p.2).2 : Circle))
      rw [zpow_neg_one, Circle.coe_mul]
      ring⟩
  rcases forall_det_pos_or_neg hM1 hM0 with h1 | h1
  · have h2 : ∀ p : ℝ × (circleProductRoots α 0).Cover,
        K.base (Φ p) = g (1 * p.1, (circleProductRoots α 0).proj p.2) := fun p => by
      rw [one_mul]
      exact hΦb p
    exact ⟨Φ, 1, d, v, .inl rfl, hΦ, hΦs, fun p => ⟨_, h1 _, hfr p⟩, hv, hv1,
      hpl 1 Φ one_ne_zero h2, h2⟩
  · have h2 : ∀ p : ℝ × (circleProductRoots α 0).Cover,
        K.base (Φ (-p.1, p.2)) = g (-1 * p.1, (circleProductRoots α 0).proj p.2) := fun p => by
      rw [neg_one_mul]
      exact hΦb (-p.1, p.2)
    refine ⟨fun p => Φ (-p.1, p.2), -1, d, v, .inr rfl, hΦ.comp_time isOpen_univ (θ := fun t => -t)
      contDiff_neg (fun t => by simp) neg_injective, fun x => ?_, fun p => ⟨Matrix.diagonal
        (Fin.cons (-1) fun _ => 1 : Fin 4 → ℝ) * M (-p.1, (circleProductRoots α 0).proj p.2), ?_,
          fun i => ?_⟩, hv, hv1, hpl (-1) _ (by norm_num) h2, h2⟩
    · obtain ⟨p, rfl⟩ := hΦs x
      exact ⟨(-p.1, p.2), congrArg Φ (Prod.ext (neg_neg _) rfl)⟩
    · rw [Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_succ]
      simpa using h1 _
    · exact hΦ.mfderiv_neg_time (hfr _) i

end FurtherProofs.PropertyP
