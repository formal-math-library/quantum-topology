/-
Change of normalisation of the space of deformations by a Möbius transformation.
-/
import Canon.Lemmas.Kleinian.Teichmueller.Space

/-!
# Change of normalisation

A Möbius transformation `m` carrying one group with its invariant set to another carries
deformations to deformations: `y ∘ m = c ∘ x` for a Möbius `c`, and `y` is as quasiconformal as
`x`.  So it induces an isometry of the spaces of classes; in particular a Möbius symmetry of a
group acts by an isometry of its space.

## Main definitions

* `Kleinian.Teichmueller.Frame.Carries A B m`: `m` carries the group and the set of `A` to those
  of `B`.
* `Kleinian.Teichmueller.Transported m x y`: `y ∘ m = c ∘ x` for a Möbius `c`.
* `Kleinian.Teichmueller.Space.transport`: the isometry of the spaces.

## Main results

* `Kleinian.Teichmueller.isNormalisedQC_of_moebius`: invariance of the dilatation bound.
* `Kleinian.Teichmueller.Space.transport_mk`: the value on a class.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Metric Set Topology
open scoped MatrixGroups OnePoint ComplexConjugate
open StableMappingClass.Moduli MeasurableRiemann Kleinian.Deformation

namespace Kleinian.Teichmueller

variable {F F' : ℂ ≃ₜ ℂ} {k : ℝ} {m c : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}

/-- **The coefficient after Möbius changes on both sides** is the pulled-back one. -/
theorem exists_hasWeakWirtinger_of_moebius (h₀ : 0 ≤ k) (h₁ : k < 1) {μ p : ℂ → ℂ}
    (hμ : AEStronglyMeasurable μ volume) (hb : ∀ᵐ z, ‖μ z‖ ≤ k) (F0 : F 0 = 0) (F1 : F 1 = 1)
    (hp : HasWeakWirtinger F p fun z => μ z * p z) (h0 : F' 0 = 0) (h1 : F' 1 = 1) {g : SL(2, ℂ)}
    (h : ∀ u, F'.onePointCongr (moebiusAtInfinity g u) = sphereMoebius c (F.onePointCongr u)) :
    ∃ r, HasWeakWirtinger F' r fun z => beltramiPullback g⁻¹ μ z * r z := by
  induction c using QuotientGroup.induction_on with | _ C => ?_
  have hm := aestronglyMeasurable_beltramiPullback g⁻¹ hμ
  have hb' : ∀ᵐ z, ‖beltramiPullback g⁻¹ μ z‖ ≤ k :=
    (ae_comp_moebiusMap g⁻¹ hb).mono fun z hz => norm_beltramiPullback_le z h₀ hz
  obtain ⟨f, r, f0, f1, hr⟩ := exists_solution h₀ h₁ hm hb'
  obtain ⟨M, hM⟩ := exists_moebius_of_weakSolutions h₀ h₁ hμ hb g⁻¹ (ae_eq_refl _) hm F0
    F1 hp (ae_of_all _ fun _ => rfl) f0 f1 hr (ae_of_all _ fun _ => rfl)
  have hF' : ∀ u, F'.onePointCongr u =
      sphereMoebius (C : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
        (F.onePointCongr (moebiusAtInfinity g⁻¹ u)) := fun u => by
    have := h (moebiusAtInfinity g⁻¹ u)
    rwa [show moebiusAtInfinity g (moebiusAtInfinity g⁻¹ u) = u by
      simpa using moebiusAtInfinity_inv_apply g⁻¹ u] at this
  suffices hCM : (C : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = M by
    obtain rfl : f = F' := Homeomorph.ext fun z => OnePoint.coe_injective <| by
      rw [← onePointCongr_coe, ← onePointCongr_coe, hM, hF', hCM, sphereMoebius_mk]
    exact ⟨r, hr⟩
  set P : OnePoint ℂ → OnePoint ℂ := fun u => F.onePointCongr (moebiusAtInfinity g⁻¹ u)
  have key : ∀ u, F'.onePointCongr u = u → f.onePointCongr u = u →
      sphereMoebius ((C : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)⁻¹) u = P u ∧
        sphereMoebius ((M : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)⁻¹) u = P u := by
    intro u hu hu'
    rw [map_inv, map_inv, Equiv.Perm.inv_eq_iff_eq, Equiv.Perm.inv_eq_iff_eq]
    exact ⟨hu.symm.trans (hF' u), hu'.symm.trans (by rw [hM u, sphereMoebius_mk])⟩
  have k0 := key (0 : ℂ) (by rw [onePointCongr_coe, h0]) (by rw [onePointCongr_coe, f0])
  have k1 := key (1 : ℂ) (by rw [onePointCongr_coe, h1]) (by rw [onePointCongr_coe, f1])
  have ki := key ∞ rfl rfl
  exact inv_injective (eq_of_three (k0.1.trans k0.2.symm) (k1.1.trans k1.2.symm)
    (ki.1.trans ki.2.symm))

/-- **The bound is invariant under Möbius changes on both sides.** -/
theorem isNormalisedQC_of_moebius (hF : IsNormalisedQC k F) (h₀ : 0 ≤ k) (h₁ : k < 1)
    (h0 : F' 0 = 0) (h1 : F' 1 = 1)
    (h : ∀ u, F'.onePointCongr (sphereMoebius m u) = sphereMoebius c (F.onePointCongr u)) :
    IsNormalisedQC k F' := by
  induction m using QuotientGroup.induction_on with | _ g => ?_
  obtain ⟨μ, p, hμ, hb, hp⟩ := hF.exists_coefficient
  obtain ⟨r, hr⟩ := exists_hasWeakWirtinger_of_moebius h₀ h₁ hμ hb hF.map_zero hF.map_one hp h0 h1
    fun u => by simpa only [sphereMoebius_mk] using h u
  exact ⟨h0, h1, _, r, aestronglyMeasurable_beltramiPullback g⁻¹ hμ,
    (ae_comp_moebiusMap g⁻¹ hb).mono fun z hz => norm_beltramiPullback_le z h₀ hz, hr⟩

variable {A B : Frame} {x x' : Deformation A} {y y' : Deformation B}

/-- `m` carries the group and the set of `A` to those of `B`. -/
structure Frame.Carries (A B : Frame) (m : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) :
    Prop where
  mem_group : ∀ a, m * a * m⁻¹ ∈ B.group ↔ a ∈ A.group
  mem_boundary : ∀ u, sphereMoebius m u ∈ B.boundary ↔ u ∈ A.boundary

/-- The inverse carries back. -/
theorem Frame.Carries.symm (h : A.Carries B m) : B.Carries A m⁻¹ where
  mem_group a := by simpa [mul_assoc] using (h.mem_group (m⁻¹ * a * (m⁻¹)⁻¹)).symm
  mem_boundary u := by simpa using (h.mem_boundary (sphereMoebius m⁻¹ u)).symm

/-- The deformation `y` is `x` in the normalisation changed by `m`: `y ∘ m = c ∘ x`. -/
def Transported (m : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) (x : Deformation A)
    (y : Deformation B) : Prop :=
  ∃ c, ∀ u, y.map.onePointCongr (sphereMoebius m u) = sphereMoebius c (x.map.onePointCongr u)

/-- Transporting back. -/
theorem Transported.symm (h : Transported m x y) : Transported m⁻¹ y x := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c⁻¹, fun u => ?_⟩
  have := hc (sphereMoebius m⁻¹ u)
  rw [map_inv, Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at this
  simp only [map_inv, Equiv.Perm.coe_inv, this, Equiv.symm_apply_apply]

/-- A normalised quasiconformal map seen after a Möbius change of its argument, normalised
again. -/
theorem exists_isNormalisedQC_moebius (h₀ : 0 ≤ k) (h₁ : k < 1) (hF : IsNormalisedQC k F)
    (g : SL(2, ℂ)) :
    ∃ (F' : ℂ ≃ₜ ℂ) (M : SL(2, ℂ)), IsNormalisedQC k F' ∧ ∀ u,
      F'.onePointCongr (moebiusAtInfinity g u) = moebiusAtInfinity M (F.onePointCongr u) := by
  set G := (moebiusHomeomorph g⁻¹).trans F.onePointCongr
  obtain ⟨M, hM0, hM1, hMinf⟩ := exists_moebiusAtInfinity_three
    (p := G ((0 : ℂ) : OnePoint ℂ)) (q := G ((1 : ℂ) : OnePoint ℂ)) (r := G ∞)
    (G.injective.ne (by simp)) (G.injective.ne (OnePoint.coe_ne_infty _))
    (G.injective.ne (OnePoint.coe_ne_infty _))
  obtain ⟨F', hF'⟩ := exists_onePointCongr_eq (G.trans (moebiusHomeomorph M)) hMinf
  have hval : ∀ u, F'.onePointCongr u =
      moebiusAtInfinity M (F.onePointCongr (moebiusAtInfinity g⁻¹ u)) := fun u => by
    rw [hF']
    rfl
  have hc : ∀ u, F'.onePointCongr (moebiusAtInfinity g u) =
      moebiusAtInfinity M (F.onePointCongr u) := fun u => by
    rw [hval, moebiusAtInfinity_inv_apply]
  exact ⟨F', M, isNormalisedQC_of_moebius (m := QuotientGroup.mk g) (c := QuotientGroup.mk M) hF
    h₀ h₁ (OnePoint.coe_injective ((hval (0 : ℂ)).trans hM0))
    (OnePoint.coe_injective ((hval (1 : ℂ)).trans hM1))
    (fun u => by simpa only [sphereMoebius_mk] using hc u), hc⟩

/-- A deformation has a transport. -/
theorem exists_transported (h : A.Carries B m) (x : Deformation A) :
    ∃ y : Deformation B, Transported m x y := by
  obtain ⟨d, hd, hx⟩ := x.exists_bound
  induction m using QuotientGroup.induction_on with | _ g => ?_
  obtain ⟨F', M, hq, hc'⟩ :=
    exists_isNormalisedQC_moebius (tanh_nonneg hd) (Real.tanh_lt_one d) hx g
  have hc : ∀ u, F'.onePointCongr (sphereMoebius (g : Matrix.ProjectiveSpecialLinearGroup _ ℂ) u) =
      sphereMoebius (M : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) (x.map.onePointCongr u) :=
    fun u => by rw [sphereMoebius_mk, sphereMoebius_mk, hc']
  refine ⟨⟨F', ⟨d, hd, hq⟩, fun b hb => ?_⟩, M, hc⟩
  set gP : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ := QuotientGroup.mk g
  set MP : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ := QuotientGroup.mk M
  obtain ⟨e, he⟩ := x.exists_conjugates (gP⁻¹ * b * gP)
    ((h.mem_group _).1 (by simpa [mul_assoc] using hb))
  refine ⟨MP * e * MP⁻¹, fun v => ?_⟩
  obtain ⟨u, rfl⟩ := (sphereMoebius gP).surjective v
  have h1 : sphereMoebius b (sphereMoebius gP u) =
      sphereMoebius gP (sphereMoebius (gP⁻¹ * b * gP) u) := by
    rw [← Equiv.Perm.mul_apply, ← map_mul, ← Equiv.Perm.mul_apply, ← map_mul, ← mul_assoc,
      mul_inv_cancel_left]
  rw [h1, hc, hc, he, ← Equiv.Perm.mul_apply, ← map_mul, ← Equiv.Perm.mul_apply (sphereMoebius _)
    (sphereMoebius MP), ← map_mul, inv_mul_cancel_right]

/-- Transports of equivalent deformations are equivalent. -/
theorem Transported.equiv (h : A.Carries B m) (hx : x ≈ x') (h₁ : Transported m x y)
    (h₂ : Transported m x' y') : y ≈ y' := by
  obtain ⟨c, hc⟩ := h₁
  obtain ⟨c', hc'⟩ := h₂
  have key : ∀ v ∈ B.boundary, y.map.onePointCongr v = v → y'.map.onePointCongr v = v →
      sphereMoebius c⁻¹ v = sphereMoebius c'⁻¹ v := by
    intro v hv hv1 hv2
    obtain ⟨u, rfl⟩ := (sphereMoebius m).surjective v
    rw [map_inv, map_inv]
    conv_lhs => rw [← hv1, hc, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
    conv_rhs => rw [← hv2, hc', Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
    exact hx ((h.mem_boundary u).1 hv)
  obtain rfl : c = c' := inv_injective <| eq_of_three
    (key _ B.zero_mem (by rw [onePointCongr_coe, y.map_zero]) (by rw [onePointCongr_coe, y'.map_zero]))
    (key _ B.one_mem (by rw [onePointCongr_coe, y.map_one]) (by rw [onePointCongr_coe, y'.map_one]))
    (key _ B.infty_mem rfl rfl)
  intro v hv
  obtain ⟨u, rfl⟩ := (sphereMoebius m).surjective v
  rw [hc, hc', hx ((h.mem_boundary u).1 hv)]

/-- The maps between transports are the maps between the deformations, changed by Möbius
transformations. -/
theorem Transported.intertwines (hc : ∀ u, y.map.onePointCongr (sphereMoebius m u) =
      sphereMoebius c (x.map.onePointCongr u)) (h₂ : Transported m x' y') :
    ∃ c', ∀ v, (y.map.symm.trans y'.map).onePointCongr (sphereMoebius c v) =
      sphereMoebius c' ((x.map.symm.trans x'.map).onePointCongr v) := by
  obtain ⟨c', hc'⟩ := h₂
  refine ⟨c', fun v => ?_⟩
  have e : ∀ (f g : ℂ ≃ₜ ℂ) u,
      (f.symm.trans g).onePointCongr (f.onePointCongr u) = g.onePointCongr u := fun f g u => by
    induction u using OnePoint.rec with
    | infty => rfl
    | coe z => simp
  obtain ⟨u, rfl⟩ := x.map.onePointCongr.surjective v
  rw [← hc, e, e, hc']

/-- The maps between transports have the same bounds. -/
theorem Transported.isNormalisedQC {d : ℝ} (hd : 0 ≤ d) (h₁ : Transported m x y)
    (h₂ : Transported m x' y') (hq : IsNormalisedQC (Real.tanh d) (x.map.symm.trans x'.map)) :
    IsNormalisedQC (Real.tanh d) (y.map.symm.trans y'.map) := by
  obtain ⟨c, hc⟩ := h₁
  obtain ⟨c', hc'⟩ := Transported.intertwines hc h₂
  exact isNormalisedQC_of_moebius hq (tanh_nonneg hd) (Real.tanh_lt_one d)
    (by simp [y.map.symm_apply_eq.2 y.map_zero.symm, y'.map_zero])
    (by simp [y.map.symm_apply_eq.2 y.map_one.symm, y'.map_one]) hc'

namespace Space

/-- The transport of a class. -/
def transportFun (h : A.Carries B m) (v : Space A) : Space B :=
  mk (exists_transported h v.rep).choose

/-- The transport of the class of `x` is the class of any transport of `x`. -/
theorem transportFun_mk (h : A.Carries B m) (hy : Transported m x y) :
    transportFun h (mk x) = mk y :=
  mk_eq_mk.2 <| Transported.equiv h (mk_eq_mk.1 (mk_rep (mk x)))
    (exists_transported h (mk x).rep).choose_spec hy

/-- Transporting does not increase distances. -/
theorem dist_transportFun_le (h : A.Carries B m) (v w : Space A) :
    dist (transportFun h v) (transportFun h w) ≤ dist v w := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨x, rfl⟩ := mk_surjective v
  obtain ⟨x', rfl, hq⟩ := exists_mk_of_dist_lt (lt_add_of_pos_right (dist (mk x) w) hε)
  obtain ⟨y, hy⟩ := exists_transported h x
  obtain ⟨y', hy'⟩ := exists_transported h x'
  rw [transportFun_mk h hy, transportFun_mk h hy']
  have hd : 0 ≤ dist (mk x) (mk x') + ε := by positivity
  exact dist_mk_le hd (hy.isNormalisedQC hd hy' hq)

/-- Transporting back is the inverse. -/
theorem transportFun_symm_transportFun (h : A.Carries B m) (v : Space A) :
    transportFun h.symm (transportFun h v) = v := by
  obtain ⟨x, rfl⟩ := mk_surjective v
  obtain ⟨y, hy⟩ := exists_transported h x
  rw [transportFun_mk h hy, transportFun_mk h.symm hy.symm]

/-- **The isometry of the change of normalisation.** -/
def transport (h : A.Carries B m) : Space A ≃ᵢ Space B :=
  IsometryEquiv.mk
    { toFun := transportFun h
      invFun := transportFun h.symm
      left_inv := transportFun_symm_transportFun h
      right_inv := fun w => by
        obtain ⟨y, rfl⟩ := mk_surjective w
        obtain ⟨x, hx⟩ := exists_transported h.symm y
        rw [transportFun_mk h.symm hx, transportFun_mk h (by simpa using hx.symm)] }
    (Isometry.of_dist_eq fun v w => le_antisymm (dist_transportFun_le h v w) <| by
      have := dist_transportFun_le h.symm (transportFun h v) (transportFun h w)
      rwa [transportFun_symm_transportFun, transportFun_symm_transportFun] at this)

/-- The value of the transport on a class. -/
theorem transport_mk (h : A.Carries B m) (hy : Transported m x y) : transport h (mk x) = mk y :=
  transportFun_mk h hy

end Space

end Kleinian.Teichmueller
