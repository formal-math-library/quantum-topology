/-
The algebra of joining a short curve to the next one.
-/
import Canon.Lemmas.Hyperbolic.CuspidalHalfSpace
import Canon.Lemmas.Kleinian.Deformation.Moebius
import Canon.Lemmas.Kleinian.Gluing.Atoroidal

/-!
# Joined curves

A loxodromic element of a discrete torsion-free group that preserves a disc and commutes with a
non-trivial element preserving a second disc preserves the second disc, the translates of the two
discs being permuted.  So a loxodromic element of the stabiliser of a translate of one disc of a
piece that commutes with the stabiliser of another disc lies in that stabiliser, and the two discs
are linked through it.  Loxodromic elements are carried to loxodromic elements by homeomorphisms
that conjugate them, so the statement may be read in any deformation of the piece.  Linking
depends on elements only up to powers and conjugation in their stabilisers, so it is a relation of
curves without closed chains.

## Main results

* `Kleinian.Gluing.isLoxodromic_of_tendsto_pow`: loxodromy from the dynamics on the sphere;
* `Kleinian.Gluing.IsLoxodromic.exists_tendsto_pow`: the dynamics of a loxodromic element;
* `Kleinian.Gluing.IsLoxodromic.of_semiconj`: loxodromy is topological;
* `Kleinian.Gluing.GluingData.IsValid.mem_stab_of_commute`: the element lies in the stabiliser;
* `Kleinian.Gluing.GluingData.IsValid.linked_of_mem_stab`: the discs are linked through it;
* `Kleinian.Gluing.GluingData.not_transGen_joined`: no chain of joined curves closes up.

-/

open Set Filter Topology Hyperbolic Kleinian.Deformation
open scoped MatrixGroups OnePoint

noncomputable section

namespace Kleinian.Gluing

/-- A matrix fixing `0` and `∞` is the matrix of a multiplication. -/
theorem exists_eq_affineMatrix_of_fixed {g : SL(2, ℂ)}
    (h0 : moebiusAtInfinity g ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ))
    (hinf : moebiusAtInfinity g ∞ = ∞) : ∃ u : ℂ, g = affineMatrix u 0 := by
  have hc : g 1 0 = 0 := by
    by_contra h
    rw [Deformation.moebiusAtInfinity_infty, if_neg h] at hinf
    exact OnePoint.coe_ne_infty _ hinf
  have hdet := Deformation.det_entries g
  rw [hc, mul_zero, sub_zero] at hdet
  have hd : g 1 1 ≠ 0 := fun h => by rw [h, mul_zero] at hdet; exact zero_ne_one hdet
  have ha : g 0 0 ≠ 0 := fun h => by rw [h, zero_mul] at hdet; exact zero_ne_one hdet
  rw [moebiusAtInfinity_coe_of_ne (by simp [hd]), OnePoint.coe_eq_coe, moebiusMap, mul_zero,
    zero_add, mul_zero, zero_add, div_eq_zero_iff, or_iff_left hd] at h0
  refine ⟨2 * Complex.log (g 0 0), ?_⟩
  have he : Complex.exp (2 * Complex.log (g 0 0) / 2) = g 0 0 := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, Complex.exp_log ha]
  obtain ⟨h00, h01, h10, h11⟩ := affineMatrix_apply (2 * Complex.log (g 0 0)) 0
  ext i j
  fin_cases i <;> fin_cases j
  · exact (h00.trans he).symm
  · simpa [h01] using h0
  · simpa [h10] using hc
  · show g 1 1 = affineMatrix _ 0 1 1
    rw [h11, Complex.exp_neg, he]
    exact eq_inv_of_mul_eq_one_right hdet

/-- A multiplication whose powers move one finite point other than zero to zero or to infinity is
not by a number of modulus one. -/
theorem re_ne_zero_of_tendsto {u z : ℂ} {x : OnePoint ℂ} (hz : z ≠ 0)
    (hx : x = ((0 : ℂ) : OnePoint ℂ) ∨ x = ∞)
    (h : Tendsto (fun n : ℕ => ((Complex.exp u ^ n * z : ℂ) : OnePoint ℂ)) atTop (𝓝 x)) :
    u.re ≠ 0 := by
  intro hu
  have hnorm : ∀ n : ℕ, ‖Complex.exp u ^ n * z‖ = ‖z‖ := fun n => by
    rw [norm_mul, norm_pow, Complex.norm_exp, hu, Real.exp_zero, one_pow, one_mul]
  let K : Set (OnePoint ℂ) := (↑) '' Metric.sphere (0 : ℂ) ‖z‖
  have hK : IsClosed K :=
    ((isCompact_sphere (0 : ℂ) ‖z‖).image OnePoint.continuous_coe).isClosed
  have hmem : x ∈ K := hK.mem_of_tendsto h
    (.of_forall fun n => ⟨_, by rw [mem_sphere_zero_iff_norm, hnorm], rfl⟩)
  obtain ⟨w, hw, hwx⟩ := hmem
  rw [mem_sphere_zero_iff_norm] at hw
  rcases hx with rfl | rfl
  · rw [OnePoint.coe_eq_coe] at hwx
    rw [hwx, norm_zero, eq_comm, norm_eq_zero] at hw
    exact hz hw
  · exact OnePoint.coe_ne_infty _ hwx

/-- An orientation-preserving isometry that fixes two points of the sphere and moves a third one
towards one of them is loxodromic. -/
theorem isLoxodromic_of_tendsto_pow {s : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hs : s ∈ orientationPreserving) {p q x : OnePoint ℂ} (hpq : p ≠ q) (hp : sphereMap s p = p)
    (hq : sphereMap s q = q) (hxp : x ≠ p) (hxq : x ≠ q)
    (h : Tendsto (fun n : ℕ => sphereMap (s ^ n) x) atTop (𝓝 p)) : IsLoxodromic s := by
  obtain ⟨A, rfl⟩ := hs
  obtain ⟨Q, hQinf, hQ0⟩ := exists_moebiusAtInfinity_eq hpq
  rw [← sphereMap_moebius] at hQinf hQ0
  set B := Q⁻¹ * A * Q with hB
  have hBmap : ∀ y, sphereMap (moebius B) (sphereMap (moebius Q)⁻¹ y) =
      sphereMap (moebius Q)⁻¹ (sphereMap (moebius A) y) := fun y => by
    rw [hB, map_mul, map_mul, map_inv, sphereMap_mul, sphereMap_mul, sphereMap_apply_inv]
  have hBinf : sphereMap (moebius B) ∞ = ∞ := by
    conv_lhs => rw [← sphereMap_inv_apply (moebius Q) ∞, hQinf, hBmap, hp, ← hQinf,
      sphereMap_inv_apply]
  have hB0 : sphereMap (moebius B) ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    conv_lhs => rw [← sphereMap_inv_apply (moebius Q) ((0 : ℂ) : OnePoint ℂ), hQ0, hBmap, hq,
      ← hQ0, sphereMap_inv_apply]
  rw [sphereMap_moebius] at hBinf hB0
  obtain ⟨v, hv⟩ := exists_eq_affineMatrix_of_fixed hB0 hBinf
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 fun e : sphereMap (moebius Q)⁻¹ x = ∞ =>
    hxp (by rw [← hQinf, ← e, sphereMap_apply_inv])
  have hw0 : w ≠ 0 := fun e =>
    hxq (by rw [← hQ0, ← e, hw, sphereMap_apply_inv])
  have hiter : ∀ n : ℕ, ((Complex.exp v ^ n * w : ℂ) : OnePoint ℂ) =
      sphereMap (moebius Q)⁻¹ (sphereMap (moebius A ^ n) x) := by
    intro n
    induction n with
    | zero => rw [pow_zero, one_mul, pow_zero, sphereMap_one, hw]
    | succ n ih =>
      rw [pow_succ' _ n, mul_assoc, ← sphereMap_affineMatrix, ← hv, ih, hBmap,
        pow_succ' (moebius A), sphereMap_mul]
  have hlim : sphereMap (moebius Q)⁻¹ p = ∞ := by rw [← hQinf, sphereMap_inv_apply]
  have hre : v.re ≠ 0 := re_ne_zero_of_tendsto hw0 (Or.inr hlim)
    (((continuous_sphereMap _).tendsto _).comp h |>.congr fun n => (hiter n).symm)
  have hA : moebius A = dilationHom (moebius Q) (Multiplicative.ofAdd v) := by
    rw [dilationHom_ofAdd, ← hv, hB, map_mul, map_mul, map_inv]
    group
  rcases lt_or_gt_of_ne hre with hlt | hgt
  · have := (isLoxodromic_dilationHom Q (u := -v) (by simpa using hlt)).inv
    rwa [← map_inv, ← ofAdd_neg, neg_neg, ← hA] at this
  · exact hA ▸ isLoxodromic_dilationHom Q hgt

/-- A loxodromic isometry has two fixed points on the sphere, and its powers move every other
point towards one of them and the powers of its inverse towards the other. -/
theorem IsLoxodromic.exists_tendsto_pow {r : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hr : IsLoxodromic r) :
    ∃ p q : OnePoint ℂ, p ≠ q ∧ sphereMap r p = p ∧ sphereMap r q = q ∧
      ∀ x, x ≠ p → x ≠ q → Tendsto (fun n : ℕ => sphereMap (r ^ n) x) atTop (𝓝 p) ∧
        Tendsto (fun n : ℕ => sphereMap (r⁻¹ ^ n) x) atTop (𝓝 q) := by
  obtain ⟨P, u, hu, rfl⟩ := hr.exists_eq_dilationHom
  set r := dilationHom (moebius P) (Multiplicative.ofAdd u) with hrdef
  set φ := sphereHomeomorph (moebius P) with hφ
  have hmap : ∀ y, sphereMap r (φ y) = φ (sphereMap (moebius (affineMatrix u 0)) y) := fun y => by
    show sphereMap r (sphereMap (moebius P) y) = sphereMap (moebius P) _
    rw [hrdef, dilationHom_ofAdd, sphereMap_mul, sphereMap_mul, sphereMap_inv_apply]
  have hiter : ∀ (i : ℤ) (z : ℂ), sphereMap (r ^ i) (φ z) =
      φ ((Complex.exp u ^ i * z : ℂ) : OnePoint ℂ) := fun i z => by
    show sphereMap (r ^ i) (sphereMap (moebius P) z) = sphereMap (moebius P) _
    rw [hrdef, dilationHom_zpow, dilationHom_ofAdd, sphereMap_mul, sphereMap_mul,
      sphereMap_inv_apply, sphereMap_affineMatrix, Complex.exp_int_mul]
  refine ⟨φ ∞, φ ((0 : ℂ) : OnePoint ℂ), fun e => OnePoint.infty_ne_coe _ (φ.injective e),
    ?_, ?_, fun x hxp hxq => ?_⟩
  · rw [hmap, sphereMap_moebius, Deformation.moebiusAtInfinity_infty,
      if_pos (affineMatrix_apply u 0).2.2.1]
  · rw [hmap, sphereMap_affineMatrix, mul_zero]
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 fun e : φ.symm x = ∞ =>
    hxp (by rw [← e, φ.apply_symm_apply])
  obtain rfl : x = φ z := by rw [hz, φ.apply_symm_apply]
  have hz0 : z ≠ 0 := fun e => hxq (by rw [e])
  have hgt : 1 < ‖Complex.exp u‖ := by
    rw [Complex.norm_exp]; exact Real.one_lt_exp_iff.2 hu
  constructor
  · refine ((φ.continuous.tendsto _).comp (OnePoint.tendsto_coe_infty.comp ?_)).congr
      fun n => (by rw [← zpow_natCast r n, hiter, zpow_natCast] :
        φ ((Complex.exp u ^ n * z : ℂ) : OnePoint ℂ) = sphereMap (r ^ n) (φ z))
    rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded]
    simp only [norm_mul, norm_pow]
    exact (tendsto_pow_atTop_atTop_of_one_lt hgt).atTop_mul_const (norm_pos_iff.2 hz0)
  · refine ((φ.continuous.tendsto _).comp ((OnePoint.continuous_coe.tendsto _).comp ?_)).congr
      fun n => (by rw [inv_pow r, ← zpow_natCast r n, ← zpow_neg, hiter, zpow_neg, zpow_natCast,
          inv_pow] :
        φ (((Complex.exp u)⁻¹ ^ n * z : ℂ) : OnePoint ℂ) = sphereMap (r⁻¹ ^ n) (φ z))
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hgt :
        ‖(Complex.exp u)⁻¹‖ < 1)).mul_const z

/-- **Loxodromy is topological.**  An orientation-preserving isometry which a homeomorphism of the
sphere conjugates to a loxodromic one is loxodromic. -/
theorem IsLoxodromic.of_semiconj {r s : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hr : IsLoxodromic r)
    (hs : s ∈ orientationPreserving) (H : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (h : ∀ x, H (sphereMap r x) = sphereMap s (H x)) : IsLoxodromic s := by
  obtain ⟨p, q, hpq, hp, hq, htend⟩ := hr.exists_tendsto_pow
  have hpow : ∀ (n : ℕ) (x : OnePoint ℂ), H (sphereMap (r ^ n) x) = sphereMap (s ^ n) (H x) :=
    fun n => by
    induction n with
    | zero => simp [sphereMap_one]
    | succ n ih => exact fun x => by rw [pow_succ, pow_succ, sphereMap_mul, sphereMap_mul, ih, h]
  obtain ⟨x, hxp, hxq⟩ : ∃ x : OnePoint ℂ, x ≠ p ∧ x ≠ q := by
    simpa using ((Set.finite_singleton q).insert p).exists_notMem
  exact isLoxodromic_of_tendsto_pow hs (H.injective.ne hpq) (by rw [← h, hp]) (by rw [← h, hq])
    (H.injective.ne hxp) (H.injective.ne hxq)
    (((H.continuous.tendsto p).comp (htend x hxp hxq).1).congr fun n => hpow n x)

/-- In a discrete torsion-free group of orientation-preserving isometries, a loxodromic element
that preserves a Jordan disc and commutes with a non-trivial element preserving a second disc
preserves the second disc, the translates of the two being equal or disjoint. -/
theorem IsLoxodromic.mem_setStabiliser_of_commute
    {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} (hΓ : DiscreteTopology (Γ.comap moebius))
    (hN : ∀ g ∈ Γ, g ∈ orientationPreserving ∧ (IsOfFinOrder g → g = 1))
    {U W : Set (OnePoint ℂ)} (hU : IsJordanDisc U) (hW : IsJordanDisc W)
    (hUU : ∀ f ∈ Γ, sphereMap f '' U = U ∨ Disjoint (sphereMap f '' U) U)
    (hWW : ∀ f ∈ Γ, sphereMap f '' W = W ∨ Disjoint (sphereMap f '' W) W)
    (hWU : ∀ f ∈ Γ, sphereMap f '' W = U ∨ Disjoint (sphereMap f '' W) U)
    {g h : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : IsLoxodromic g) (hgΓ : g ∈ Γ)
    (hgU : g ∈ setStabiliser U) (hhΓ : h ∈ Γ) (hh : h ≠ 1) (hhW : h ∈ setStabiliser W)
    (hc : Commute h g) : g ∈ setStabiliser W := by
  obtain ⟨s, hsΓ, hs, hsg, hgen⟩ := hg.exists_generator_commute hΓ hN hgΓ
  obtain ⟨a, rfl⟩ := hgen g hgΓ (Commute.refl g)
  obtain ⟨b, rfl⟩ := hgen h hhΓ hc
  have ha : a ≠ 0 := by
    rintro rfl
    exact hg.zpow_ne_one one_ne_zero (by simp)
  have hb : b ≠ 0 := by
    rintro rfl
    exact hh (zpow_zero s)
  exact (hs.zpow_image_eq_iff hU hW.isOpen hW.isConnected hW.exists_ne_notMem
    (fun i => hUU _ (Γ.zpow_mem hsΓ i)) (fun i => hWW _ (Γ.zpow_mem hsΓ i))
    (fun i => hWU _ (Γ.zpow_mem hsΓ i)) ⟨a, ha, hgU⟩ ⟨b, hb, hhW⟩ a).1 hgU

namespace GluingData

variable {I J : Type*} {𝒢 : GluingData I J}

/-- An element preserves a translate of a set exactly when its conjugate preserves the set. -/
theorem mem_setStabiliser_image_iff {U : Set (OnePoint ℂ)}
    {g z : UpperHalfSpace ≃ᵢ UpperHalfSpace} :
    z ∈ setStabiliser (sphereMap g '' U) ↔ g⁻¹ * z * g ∈ setStabiliser U := by
  have hi : Function.Injective (sphereMap g) :=
    Function.LeftInverse.injective (sphereMap_inv_apply g)
  rw [mem_setStabiliser, mem_setStabiliser]
  conv_rhs => rw [← hi.image_injective.eq_iff, image_image]
  rw [image_image]
  refine Eq.congr (image_congr fun x _ => ?_) rfl
  simp only [← sphereMap_mul, mul_assoc, mul_inv_cancel_left]

/-- **The element lies in the stabiliser.**  In a torsion-free part `Γ` of a piece, a loxodromic
element of the stabiliser of a translate of a disc that commutes with a non-trivial element of
the stabiliser of the disc `j` lies in that stabiliser. -/
theorem IsValid.mem_stab_of_commute (hv : 𝒢.IsValid) {j k : J}
    {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} (hΓle : Γ ≤ 𝒢.G (𝒢.piece j))
    (hN : ∀ g ∈ Γ, g ∈ orientationPreserving ∧ (IsOfFinOrder g → g = 1))
    (hk : 𝒢.piece k = 𝒢.piece j) {g₀ y h : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hg₀ : g₀ ∈ 𝒢.G (𝒢.piece j)) (hy : IsLoxodromic y) (hyΓ : y ∈ Γ)
    (hyk : g₀⁻¹ * y * g₀ ∈ 𝒢.stab k) (hhΓ : h ∈ Γ) (hh : h ≠ 1) (hhj : h ∈ 𝒢.stab j)
    (hc : Commute h y) : y ∈ 𝒢.stab j := by
  have hone : sphereMap 1 '' 𝒢.U j = 𝒢.U j := by
    rw [show sphereMap 1 = id from funext sphereMap_one, image_id]
  have htr : ∀ f : UpperHalfSpace ≃ᵢ UpperHalfSpace,
      sphereMap f '' (sphereMap g₀ '' 𝒢.U k) = sphereMap (f * g₀) '' 𝒢.U k := fun f => by
    rw [image_image]
    exact image_congr fun x _ => (sphereMap_mul _ _ x).symm
  refine ⟨hΓle hyΓ, hy.mem_setStabiliser_of_commute
    (DiscreteTopology.of_subset (hv.discrete (𝒢.piece j)) (Subgroup.comap_mono hΓle)) hN
    ((hv.isJordanDisc k).sphereMap_image g₀) (hv.isJordanDisc j) (fun f hf => ?_) (fun f hf => ?_)
    (fun f hf => ?_) hyΓ (mem_setStabiliser_image_iff.2 hyk.2) hhΓ hh hhj.2 hc⟩
  · rw [htr]
    exact hv.image_eq_or_disjoint hk hk (mul_mem (hΓle hf) hg₀) hg₀
  · simpa [hone] using hv.image_eq_or_disjoint rfl rfl (hΓle hf) (one_mem _)
  · exact hv.image_eq_or_disjoint rfl hk (hΓle hf) hg₀

/-- **The discs are linked.**  A loxodromic element that lies in the stabiliser of the disc `j`
and in that of another translate of a disc links `j` to the partner of that disc, through the
element that the gluing map carries it to. -/
theorem linked_of_mem_stab {j k : J} (hk : 𝒢.piece k = 𝒢.piece j)
    {g₀ y h' : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg₀ : g₀ ∈ 𝒢.G (𝒢.piece j))
    (hne : sphereMap g₀ '' 𝒢.U k ≠ 𝒢.U j) (hy : IsLoxodromic y) (hyj : y ∈ 𝒢.stab j)
    (hyk : g₀⁻¹ * y * g₀ ∈ 𝒢.stab k) (hh' : h' ∈ 𝒢.stab (𝒢.τ k)) (hl : IsLoxodromic h')
    (hcar : 𝒢.Carries k (g₀⁻¹ * y * g₀) h') : 𝒢.Linked (j, y) (𝒢.τ k, h') :=
  ⟨k, g₀, 1, g₀⁻¹ * y * g₀, h', 1, 1, 1, 1, hy, hyj, hk, hg₀, hne, one_ne_zero, one_ne_zero, hyk,
    by simp [mul_assoc], hcar, rfl, hh', hl, one_mem _, one_ne_zero, one_ne_zero, by simp⟩

variable (𝒢) in
/-- Two elements of disc stabilisers give one curve: they belong to one disc and have nonzero
powers conjugate in its stabiliser. -/
def SameCurve (x y : J × (UpperHalfSpace ≃ᵢ UpperHalfSpace)) : Prop :=
  x.1 = y.1 ∧ ∃ c ∈ 𝒢.stab x.1, ∃ a b : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ x.2 ^ a = c * y.2 ^ b * c⁻¹

/-- An element gives the same curve as itself. -/
theorem sameCurve_refl (x : J × (UpperHalfSpace ≃ᵢ UpperHalfSpace)) : 𝒢.SameCurve x x :=
  ⟨rfl, 1, one_mem _, 1, 1, one_ne_zero, one_ne_zero, by simp⟩

/-- Giving one curve is symmetric. -/
theorem SameCurve.symm {x y : J × (UpperHalfSpace ≃ᵢ UpperHalfSpace)} (h : 𝒢.SameCurve x y) :
    𝒢.SameCurve y x := by
  obtain ⟨h1, c, hc, a, b, ha, hb, hab⟩ := h
  refine ⟨h1.symm, c⁻¹, h1 ▸ inv_mem hc, b, a, hb, ha, ?_⟩
  rw [hab]
  group

/-- Giving one curve is transitive. -/
theorem SameCurve.trans {x y z : J × (UpperHalfSpace ≃ᵢ UpperHalfSpace)} (h : 𝒢.SameCurve x y)
    (h' : 𝒢.SameCurve y z) : 𝒢.SameCurve x z := by
  obtain ⟨h1, c, hc, a, b, ha, hb, hab⟩ := h
  obtain ⟨h2, d, hd, a', b', ha', hb', hab'⟩ := h'
  refine ⟨h1.trans h2, c * d, mul_mem hc (h1 ▸ hd), a * a', b' * b, mul_ne_zero ha ha',
    mul_ne_zero hb' hb, ?_⟩
  rw [zpow_mul, hab, conj_zpow, ← zpow_mul, mul_comm b a', zpow_mul, hab', conj_zpow,
    ← zpow_mul]
  group

/-- Linking does not depend on the elements that give the curves. -/
theorem Linked.congr {x x' y y' : J × (UpperHalfSpace ≃ᵢ UpperHalfSpace)} (h : 𝒢.Linked x y)
    (hx : 𝒢.SameCurve x' x) (hx' : IsLoxodromic x'.2) (hxs : x'.2 ∈ 𝒢.stab x'.1)
    (hy : 𝒢.SameCurve y' y) (hy' : IsLoxodromic y'.2) (hys : y'.2 ∈ 𝒢.stab y'.1) :
    𝒢.Linked x' y' := by
  obtain ⟨k, g, c, w, w', a, b, a', b', -, -, hk, hg, hne, ha, hb, hw, hab, hcar, hyk, -, -, hc,
    ha', hb', hab'⟩ := h
  obtain ⟨hx1, d, hd, p, q, hp, hq, hpq⟩ := hx
  obtain ⟨hy1, e, he, p', q', hp', hq', hpq'⟩ := hy
  have hd1 : d ∈ 𝒢.stab x.1 := hx1 ▸ hd
  refine ⟨k, d * g, e * c, w, w', p * a, b * q, p' * a', b' * q', hx', hxs, hk.trans (hx1 ▸ rfl),
    hx1 ▸ mul_mem hd1.1 hg, fun hne' => hne ?_, mul_ne_zero hp ha, mul_ne_zero hb hq, hw, ?_,
    hcar, hy1.trans hyk, hys, hy', mul_mem he (hy1 ▸ hc), mul_ne_zero hp' ha',
    mul_ne_zero hb' hq', ?_⟩
  · rw [hx1] at hne'
    have hinj : Function.Injective (sphereMap d) :=
      Function.LeftInverse.injective (sphereMap_inv_apply d)
    refine hinj.image_injective ?_
    rw [mem_setStabiliser.1 hd1.2, image_image]
    simpa only [← sphereMap_mul] using hne'
  · rw [zpow_mul, hpq, conj_zpow, ← zpow_mul, mul_comm q a, zpow_mul, hab, conj_zpow, ← zpow_mul]
    group
  · rw [zpow_mul, hpq', conj_zpow, ← zpow_mul, mul_comm q' a', zpow_mul, hab', conj_zpow,
      ← zpow_mul]
    group

variable (𝒢) in
/-- Curves are joined when elements that give them are linked. -/
def Joined (x y : J × (UpperHalfSpace ≃ᵢ UpperHalfSpace)) : Prop :=
  ∃ x' y', 𝒢.SameCurve x x' ∧ 𝒢.Linked x' y' ∧ 𝒢.SameCurve y' y

/-- **No chain of joined curves closes up.** -/
theorem not_transGen_joined (hA : 𝒢.IsAtoroidal) (x : J × (UpperHalfSpace ≃ᵢ UpperHalfSpace)) :
    ¬ Relation.TransGen 𝒢.Joined x x := by
  have key : ∀ {a b}, Relation.TransGen 𝒢.Joined a b →
      ∃ a' b', 𝒢.SameCurve a a' ∧ Relation.TransGen 𝒢.Linked a' b' ∧ 𝒢.SameCurve b' b ∧
        IsLoxodromic a'.2 ∧ a'.2 ∈ 𝒢.stab a'.1 := by
    intro a b hab
    induction hab with
    | single h =>
      obtain ⟨x', y', hx', hl, hy'⟩ := h
      obtain ⟨-, -, -, -, -, -, -, -, -, h1, h2, -⟩ := id hl
      exact ⟨x', y', hx', .single hl, hy', h1, h2⟩
    | @tail b c _ h ih =>
      obtain ⟨a', b', ha', hl, hb', h1, h2⟩ := ih
      obtain ⟨x', y', hx', hl', hy'⟩ := h
      obtain ⟨a'', hal, hlast⟩ := Relation.TransGen.tail'_iff.1 hl
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h3, h4, -⟩ := id hlast
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h5, h6, -⟩ := id hl'
      exact ⟨a', y', ha',
        hl.tail (hl'.congr (hb'.trans hx') h4 h3 (sameCurve_refl y') h6 h5), hy', h1, h2⟩
  intro hx
  obtain ⟨a', b', ha', hl, hb', h1, h2⟩ := key hx
  obtain ⟨a'', hal, hlast⟩ := Relation.TransGen.tail'_iff.1 hl
  obtain ⟨k, g, c, w, w', a, b, a₁, b₁, h3, h4, -⟩ := id hlast
  exact hA.acyclic a' (Relation.TransGen.tail' hal
    (hlast.congr (sameCurve_refl a'') h3 h4 (hb'.trans ha').symm h1 h2))

end GluingData

end Kleinian.Gluing
