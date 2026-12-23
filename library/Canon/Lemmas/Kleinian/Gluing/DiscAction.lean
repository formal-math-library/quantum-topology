/-
The stabiliser of a disc of a gluing setting acting in the chart of the deformed disc.
-/
import Canon.Lemmas.Kleinian.Gluing.DiscImageChart
import Canon.Lemmas.Kleinian.Gluing.DiscTiling
import Canon.Lemmas.Kleinian.LengthDistortion.Quasiconformal

/-!
# Stabilisers in the charts of deformed discs

A deformation carries the stabiliser of a disc to transformations preserving the deformed disc;
in the chart of that disc they are real Möbius transformations.  If an element is seen as the
dilation by `a` at one deformation and by `b` at another, the map between the two deformations is
`tanh d`-quasiconformal and so `|log b| ≤ exp (2 d) * |log a|`, as Wolpert's lemma says.

## Main definitions

* `Kleinian.Gluing.Setup.discStab`: the stabiliser of a disc in the coordinates of its group.
* `Kleinian.Gluing.Setup.discAct`: its action in the chart of the deformed disc.

## Main results

* `Kleinian.Gluing.Setup.exists_discAct_eq_smul`: the action is by real matrices.
* `Kleinian.Gluing.Setup.abs_log_le_exp_mul`: the distortion of the multipliers.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Set Topology
open scoped MatrixGroups OnePoint UpperHalfPlane
open MeasurableRiemann Kleinian.Deformation Kleinian.Teichmueller Kleinian.Skinning

namespace Kleinian.Gluing

/-- `exp (2 d)` is the quotient of dilatations of the bound `tanh d`. -/
theorem one_add_tanh_div_one_sub_tanh (d : ℝ) :
    (1 + Real.tanh d) / (1 - Real.tanh d) = Real.exp (2 * d) := by
  have h1 : 1 + Real.tanh d = Real.exp d / Real.cosh d := by
    rw [Real.tanh_eq_sinh_div_cosh, ← Real.cosh_add_sinh, add_div,
      div_self (Real.cosh_pos d).ne']
  have h2 : 1 - Real.tanh d = Real.exp (-d) / Real.cosh d := by
    rw [Real.tanh_eq_sinh_div_cosh, ← Real.cosh_sub_sinh, sub_div,
      div_self (Real.cosh_pos d).ne']
  rw [h1, h2, div_div_div_cancel_right₀ (Real.cosh_pos d).ne', ← Real.exp_sub]
  ring_nf

/-- A real matrix as a complex Möbius map. -/
theorem moebiusMap_map_coe (M : SL(2, ℝ)) (w : ℍ) :
    moebiusMap (Matrix.SpecialLinearGroup.map (algebraMap ℝ ℂ) M) w = ((M • w : ℍ) : ℂ) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [moebiusMap]

/-- A real matrix has no pole in the half plane. -/
theorem denom_map_ne_zero (M : SL(2, ℝ)) (w : ℍ) :
    Matrix.SpecialLinearGroup.map (algebraMap ℝ ℂ) M 1 0 * w +
      Matrix.SpecialLinearGroup.map (algebraMap ℝ ℂ) M 1 1 ≠ 0 := by
  simpa [UpperHalfPlane.denom] using
    UpperHalfPlane.denom_ne_zero ((M : SL(2, ℝ)) : GL (Fin 2) ℝ) w

namespace Setup

variable {I J : Type*} {S : Setup I J} {j : J}

/-- The elements of the group of a disc that are in its stabiliser. -/
def discStab (S : Setup I J) (j : J) :
    Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) :=
  (S.glued j).group.comap (MulAut.conj (S.chart j)).toMonoidHom

/-- Membership in the stabiliser. -/
theorem mem_discStab {a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} :
    a ∈ S.discStab j ↔ S.chart j * a * (S.chart j)⁻¹ ∈ (S.glued j).group :=
  Iff.rfl

/-- The stabiliser lies in the group. -/
theorem discStab_le (hS : S.IsValid) (j : J) : S.discStab j ≤ (S.frame (S.piece j)).group :=
  fun _ ha => ((hS.carries j).mem_group _).1 (hS.glued_le j ha)

variable (hS : S.IsValid) (hQ : ∀ j, Nonempty (QuasidiscChart (S.disc j)))
  {z z' : Deformation (S.frame (S.piece j))}

include hS in
/-- A deformed element of the stabiliser preserves the deformed disc. -/
theorem sphereMoebius_mem_discImage {a b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (ha : a ∈ S.discStab j) (hb : Conjugates z.map a b) {w : ℂ} (hw : w ∈ S.discImage j z) :
    ∃ w' ∈ S.discImage j z, sphereMoebius b (w : OnePoint ℂ) = (w' : OnePoint ℂ) := by
  obtain ⟨u, hu, he⟩ := hw
  have hmem := mem_translate_of_mem hS (mem_discStab.1 ha) hu
  rw [← he, ← hb]
  induction hv : sphereMoebius a u using OnePoint.rec with
  | infty =>
    rw [hv] at hmem
    exact absurd (S.frame _).infty_mem (notMem_boundary_of_mem_translate hS (one_mem _) hmem)
  | coe v =>
    rw [hv] at hmem
    exact ⟨z.map v, ⟨v, hmem, onePointCongr_coe _ _⟩, onePointCongr_coe _ _⟩

include hS in
/-- The deformed stabiliser preserves the deformed disc. -/
theorem map_discGroup_mapsTo :
    ∀ b ∈ (S.discGroup j z).map z.deformedGroup.subtype, ∀ w ∈ S.discImage j z,
      ∃ w' ∈ S.discImage j z, sphereMoebius b (w : OnePoint ℂ) = (w' : OnePoint ℂ) := by
  rintro _ ⟨b, ⟨a, ha, hab⟩, rfl⟩ w hw
  exact sphereMoebius_mem_discImage hS ha hab hw

include hS in
/-- The deformed element of an element of the stabiliser. -/
theorem mem_map_discGroup {a b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (ha : a ∈ S.discStab j) (hb : Conjugates z.map a b) :
    b ∈ (S.discGroup j z).map z.deformedGroup.subtype :=
  ⟨⟨b, a, discStab_le hS j ha, hb⟩, ⟨a, ha, hb⟩, rfl⟩

/-- **The action** of the stabiliser in the chart of the deformed disc. -/
def discAct (z : Deformation (S.frame (S.piece j))) (a : S.discStab j) (w : ℍ) : ℍ :=
  UpperHalfPlane.ofComplex ((discChart hS hQ j z).invFun
    (planeMap (z.exists_conjugates a (discStab_le hS j a.2)).choose
      ((discChart hS hQ j z).toFun w)))

/-- In the plane of the deformation the action is that of the deformed element. -/
theorem toFun_discAct (a : S.discStab j) {b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hb : Conjugates z.map a b) (w : ℍ) :
    (discChart hS hQ j z).toFun ↑(discAct hS hQ z a w) =
      planeMap b ((discChart hS hQ j z).toFun w) := by
  set c := discChart hS hQ j z
  rw [discAct, (z.exists_conjugates _ (discStab_le hS j a.2)).choose_spec.unique hb]
  obtain ⟨hv, -, -⟩ := planeMap_mem (map_discGroup_mapsTo hS) (mem_map_discGroup hS a.2 hb)
    (c.mapsTo w.im_pos)
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (c.mapsTo_invFun hv)]
  exact c.rightInvOn hv

/-- **The action is by real matrices.** -/
theorem exists_discAct_eq_smul (a : S.discStab j) :
    ∃ M : SL(2, ℝ), ∀ w, discAct hS hQ z a w = M • w := by
  set c := discChart hS hQ j z
  obtain ⟨b, hb⟩ := z.exists_conjugates _ (discStab_le hS j a.2)
  obtain ⟨M, hM⟩ := exists_chartMatrix c.differentiableOn_toFun c.injOn_toFun c.image_eq
    (map_discGroup_mapsTo hS) (mem_map_discGroup hS a.2 hb)
  exact ⟨M, fun w => UpperHalfPlane.ext (c.injOn_toFun (discAct hS hQ z a w).im_pos (M • w).im_pos
    ((toFun_discAct hS hQ a hb w).trans (hM w).symm))⟩

/-- The action is by isometries. -/
theorem isometry_discAct (a : S.discStab j) : Isometry (discAct hS hQ z a) := by
  obtain ⟨M, hM⟩ := exists_discAct_eq_smul hS hQ (z := z) a
  rw [funext hM]
  exact isometry_smul ℍ M

/-- Products act by compositions. -/
theorem discAct_mul (a a' : S.discStab j) (w : ℍ) :
    discAct hS hQ z (a * a') w = discAct hS hQ z a (discAct hS hQ z a' w) := by
  set c := discChart hS hQ j z
  obtain ⟨b, hb⟩ := z.exists_conjugates _ (discStab_le hS j a.2)
  obtain ⟨b', hb'⟩ := z.exists_conjugates _ (discStab_le hS j a'.2)
  have hbb : Conjugates z.map (↑(a * a')) (b * b') := fun u => by
    rw [Subgroup.coe_mul, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hb, hb']
  refine UpperHalfPlane.ext (c.injOn_toFun (UpperHalfPlane.im_pos _) (UpperHalfPlane.im_pos _) ?_)
  rw [toFun_discAct hS hQ _ hbb, toFun_discAct hS hQ _ hb, toFun_discAct hS hQ _ hb',
    planeMap_mul (map_discGroup_mapsTo hS) (mem_map_discGroup hS a.2 hb)
      (mem_map_discGroup hS a'.2 hb') (c.mapsTo w.im_pos)]

/-- The unit acts trivially. -/
theorem discAct_one (w : ℍ) : discAct hS hQ z (1 : S.discStab j) w = w := by
  set c := discChart hS hQ j z
  refine UpperHalfPlane.ext (c.injOn_toFun (UpperHalfPlane.im_pos _) w.im_pos ?_)
  rw [toFun_discAct hS hQ _ (b := 1) (fun u => by simp),
    planeMap_one_disc (map_discGroup_mapsTo hS) (c.mapsTo w.im_pos)]

/-- **Multipliers at two deformations.**  An element seen as the dilation by `α` at `z` and by `β`
at `z'`, a deformation equivalent to one at bound `tanh d` from `z`, has
`|log β| ≤ exp (2 d) * |log α|`. -/
theorem abs_log_le_exp_mul {d : ℝ} (hd : 0 ≤ d) {y : Deformation (S.frame (S.piece j))}
    (hy : y ≈ z') (hF : IsNormalisedQC (Real.tanh d) (z.map.symm.trans y.map))
    (a : S.discStab j) {P Q : SL(2, ℝ)} {α β : {x : ℝ // 0 < x}} (hα : (α : ℝ) ≠ 1)
    (hz : ∀ w, discAct hS hQ z a w = P • α • P⁻¹ • w)
    (hz' : ∀ w, discAct hS hQ z' a w = Q • β • Q⁻¹ • w) :
    |Real.log β| ≤ Real.exp (2 * d) * |Real.log α| := by
  set c := discChart hS hQ j z
  set c' := discChart hS hQ j z'
  set A := Matrix.SpecialLinearGroup.map (algebraMap ℝ ℂ) P
  set B := Matrix.SpecialLinearGroup.map (algebraMap ℝ ℂ) Q⁻¹
  set F := z.map.symm.trans y.map
  have hA : MapsTo (moebiusMap A) {u : ℂ | 0 < u.im} {u : ℂ | 0 < u.im} := fun u hu =>
    (moebiusMap_map_coe P ⟨u, hu⟩).symm ▸ (P • (⟨u, hu⟩ : ℍ)).im_pos
  have hB : MapsTo (moebiusMap B) {u : ℂ | 0 < u.im} {u : ℂ | 0 < u.im} := fun u hu =>
    (moebiusMap_map_coe Q⁻¹ ⟨u, hu⟩).symm ▸ (Q⁻¹ • (⟨u, hu⟩ : ℍ)).im_pos
  have hAd : DifferentiableOn ℂ (moebiusMap A) {u : ℂ | 0 < u.im} := fun u hu =>
    (differentiableAt_moebiusMap (denom_map_ne_zero P ⟨u, hu⟩)).differentiableWithinAt
  have hBd : DifferentiableOn ℂ (moebiusMap B) {u : ℂ | 0 < u.im} := fun u hu =>
    (differentiableAt_moebiusMap (denom_map_ne_zero Q⁻¹ ⟨u, hu⟩)).differentiableWithinAt
  have hinj : ∀ (M : SL(2, ℝ)), InjOn (moebiusMap (Matrix.SpecialLinearGroup.map
      (algebraMap ℝ ℂ) M)) {u : ℂ | 0 < u.im} := fun M u hu v hv e => by
    rw [moebiusMap_map_coe M ⟨u, hu⟩, moebiusMap_map_coe M ⟨v, hv⟩] at e
    exact congrArg UpperHalfPlane.coe (MulAction.injective M (UpperHalfPlane.ext e))
  have himg : S.discImage j y = S.discImage j z' := discImage_congr hS rfl hy
  have hFV : MapsTo F (S.discImage j z) (S.discImage j z') := fun v hv => by
    rw [← himg, ← image_discImage j z y]
    exact mem_image_of_mem _ hv
  obtain ⟨b, hb⟩ := z.exists_conjugates _ (discStab_le hS j a.2)
  obtain ⟨b', hb'⟩ := z'.exists_conjugates _ (discStab_le hS j a.2)
  have hbF : ∀ v ∈ S.discImage j z, F (planeMap b v) = planeMap b' (F v) := by
    intro v hv
    have h := (hb.symm.trans (Teichmueller.Deformation.conjugates_congr (Setoid.symm hy) (discStab_le hS j a.2) hb'))
      (v : OnePoint ℂ)
    rw [← (planeMap_mem (map_discGroup_mapsTo hS) (mem_map_discGroup hS a.2 hb) hv).2.2,
      onePointCongr_coe, onePointCongr_coe,
      ← (planeMap_mem (map_discGroup_mapsTo hS) (mem_map_discGroup hS a.2 hb') (hFV hv)).2.2] at h
    exact OnePoint.coe_injective h
  rw [← one_add_tanh_div_one_sub_tanh]
  refine LengthDistortion.abs_log_multiplier_le_of_charts (h := c.toFun ∘ moebiusMap A)
    (p := moebiusMap B ∘ c'.invFun) (V := S.discImage j z) (V' := S.discImage j z')
    (tanh_nonneg hd) (Real.tanh_lt_one d) hF (c.differentiableOn_toFun.comp hAd hA)
    (c.injOn_toFun.comp (hinj P) hA) (c.mapsTo.comp hA) c'.isOpen
    (hBd.comp c'.differentiableOn_invFun c'.mapsTo_invFun)
    ((hinj Q⁻¹).comp c'.rightInvOn.injOn c'.mapsTo_invFun)
    (hB.comp c'.mapsTo_invFun) hFV α.2 hα fun u hu => ?_
  set w : ℍ := ⟨u, hu⟩
  have hαw : ((α : ℝ) : ℂ) * u = ((α • w : ℍ) : ℂ) := by
    rw [UpperHalfPlane.coe_pos_real_smul, Complex.real_smul]
  have hmem : c.toFun ↑(P • w) ∈ S.discImage j z := c.mapsTo (P • w).im_pos
  set v : ℍ := ⟨c'.invFun (F (c.toFun ↑(P • w))), c'.mapsTo_invFun (hFV hmem)⟩
  have h1 : c.toFun ↑(P • α • w) = planeMap b (c.toFun ↑(P • w)) := by
    rw [← toFun_discAct hS hQ a hb, hz, inv_smul_smul]
  have h2 : c'.invFun (planeMap b' (F (c.toFun ↑(P • w)))) = ((Q • β • Q⁻¹ • v : ℍ) : ℂ) := by
    rw [← hz', ← c'.leftInvOn (discAct hS hQ z' a v).im_pos, toFun_discAct hS hQ a hb']
    congr 2
    exact (c'.rightInvOn (hFV hmem)).symm
  simp only [comp_apply]
  rw [hαw, moebiusMap_map_coe P (α • w), moebiusMap_map_coe P w, h1, hbF _ hmem, h2,
    moebiusMap_map_coe, inv_smul_smul, UpperHalfPlane.coe_pos_real_smul, Complex.real_smul,
    show c'.invFun (F (c.toFun ↑(P • w))) = (v : ℂ) from rfl, moebiusMap_map_coe]

end Setup

end Kleinian.Gluing
