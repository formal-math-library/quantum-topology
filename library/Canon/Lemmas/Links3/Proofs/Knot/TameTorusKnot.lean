/-
Torus knots as subsets of the 3-sphere.
-/
import Canon.Bridge.Proofs.Knot.TorusKnotTypes
import Canon.Lemmas.Links3.Proofs.Knot.TorusLink
import Canon.Lemmas.Manifold3.GlueCollar
import Canon.Other.Proofs.Knot.Sphere.TorusKnot

/-!
# Torus knots as subsets of the 3-sphere

For the proofs a torus knot is a subset of the 3-sphere ambient isotopic to a curve of coprime type
`(p, q)` on the standard torus, `Canon.IsTameTorusKnot`.  The official `Knot.IsTorusKnot` asks for a
simple closed curve of any kind on the torus.  The two agree, because every such curve is isotopic
on the torus to a linear one or bounds a disc there.

## Main results

* `Published3.Links.TameTorusKnot.ambientIsotopic_image_cliffordMap`: isotopies of the torus extend
  to isotopies of the sphere.
* `Published3.Links.TameTorusKnot.isTameTorusKnot_iff`: the agreement.
-/

noncomputable section

open Set Metric Topology
open Knot (AmbientIsotopic cliffordMap)
open scoped Manifold unitInterval

namespace Published3.Links.TameTorusKnot

/-- The collar of the Clifford torus in the 3-sphere: at the time `r` the torus of the points
`(u, (1 / 2 + r) v)`, divided by their length. -/
def collar (p : (Circle × Circle) × I) : Canon.SphereThree :=
  Canon.standardTubeMap (p.1.1, ((1 / 2 + p.2 : ℝ) : ℂ) * p.1.2)

/-- The length of the second coordinate on the collar. -/
theorem norm_collar_snd (v : Circle) (r : I) :
    ‖((1 / 2 + r : ℝ) : ℂ) * v‖ = 1 / 2 + r := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos]
  linarith [r.2.1]

/-- The collar is injective. -/
theorem injective_collar : Function.Injective collar := by
  rintro ⟨⟨u, v⟩, r⟩ ⟨⟨u', v'⟩, r'⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj (Canon.isOpenEmbedding_standardTubeMap.injective h)
  have hr := congrArg norm h2
  rw [norm_collar_snd, norm_collar_snd] at hr
  obtain rfl : r = r' := Subtype.ext (by simpa using hr)
  have h0 : ((1 / 2 + r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith [r.2.1])
  exact Prod.ext (Prod.ext h1 (Circle.ext (mul_left_cancel₀ h0 h2))) rfl

/-- The collar is continuous. -/
theorem continuous_collar : Continuous collar :=
  Canon.isOpenEmbedding_standardTubeMap.continuous.comp (by fun_prop)

/-- Between its two ends the collar is open in the sphere. -/
theorem isOpen_image_collar : IsOpen (collar '' {p | p.2 ≠ 0 ∧ p.2 ≠ 1}) := by
  have h : collar '' {p | p.2 ≠ 0 ∧ p.2 ≠ 1} =
      Canon.standardTubeMap '' {p | ‖p.2‖ ∈ Ioo (1 / 2 : ℝ) (3 / 2)} := by
    ext x
    constructor
    · rintro ⟨⟨⟨u, v⟩, r⟩, ⟨h0, h1⟩, rfl⟩
      refine ⟨_, ?_, rfl⟩
      rw [mem_ofPred, norm_collar_snd]
      have h0' : (0 : ℝ) < r := lt_of_le_of_ne r.2.1 fun h => h0 (Subtype.ext h.symm)
      have h1' : (r : ℝ) < 1 := lt_of_le_of_ne r.2.2 fun h => h1 (Subtype.ext h)
      constructor <;> linarith
    · rintro ⟨⟨u, w⟩, ⟨h0, h1⟩, rfl⟩
      dsimp only at h0 h1
      have hw : ‖w‖ ≠ 0 := by linarith
      refine ⟨((u, ⟨w / ‖w‖, mem_sphere_zero_iff_norm.2 ?_⟩),
        ⟨‖w‖ - 1 / 2, by linarith, by linarith⟩), ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
      · rw [norm_div, Complex.norm_real, norm_norm, div_self hw]
      · have := congrArg Subtype.val h
        simp only [Icc.coe_zero] at this
        linarith
      · have := congrArg Subtype.val h
        simp only [Icc.coe_one] at this
        linarith
      · refine congrArg Canon.standardTubeMap (Prod.ext rfl ?_)
        change ((1 / 2 + (‖w‖ - 1 / 2) : ℝ) : ℂ) * (w / ‖w‖) = w
        rw [add_sub_cancel, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hw)]
  rw [h]
  exact Canon.isOpenEmbedding_standardTubeMap.isOpenMap _
    (isOpen_Ioo.preimage continuous_snd.norm)

/-- The Clifford torus lies in the middle of the collar. -/
theorem collar_half (p : Circle × Circle) {r : I} (hr : (r : ℝ) = 1 / 2) :
    collar (p, r) = cliffordMap p.1 p.2 := by
  obtain ⟨h0, h1, h2, h3⟩ := Knot.cliffordMap_apply p.1 p.2
  have h : collar (p, r) = Canon.standardTubeMap (p.1, (p.2 : ℂ)) := by
    simp only [collar, hr]
    norm_num
  rw [h]
  apply Knot.sphere_ext_apply <;> simp only [h0, h1, h2, h3] <;>
    simp [Canon.standardTubeMap, Canon.SphereThree.mk', Knot.cliffordRadius, div_eq_inv_mul,
      one_add_one_eq_two]

/-- How far an isotopy is run at each level of the collar: the whole way in the middle, not at all
at the ends. -/
def level (r : I) : I :=
  ⟨4 * r * (1 - r), mul_nonneg (mul_nonneg zero_le_four r.2.1) (sub_nonneg.2 r.2.2), by
    nlinarith [sq_nonneg (2 * (r : ℝ) - 1)]⟩

/-- **Isotopies of the torus extend to the sphere.** -/
theorem ambientIsotopic_image_cliffordMap {A B : Set (Circle × Circle)} (h : AmbientIsotopic A B) :
    AmbientIsotopic ((fun p : Circle × Circle => cliffordMap p.1 p.2) '' A)
      ((fun p : Circle × Circle => cliffordMap p.1 p.2) '' B) := by
  obtain ⟨φ, hφ, h0, rfl⟩ := h
  have hlevel : Continuous level := Continuous.subtype_mk (by fun_prop) _
  have hφs := Canon.continuous_symm_family_of_compactSpace φ hφ
  -- the isotopy in the collar, as a homeomorphism of its cylinder
  let Θ : I × ((Circle × Circle) × I) ≃ₜ I × ((Circle × Circle) × I) :=
    { toFun := fun p => (p.1, φ (p.1 * level p.2.2) p.2.1, p.2.2)
      invFun := fun p => (p.1, (φ (p.1 * level p.2.2)).symm p.2.1, p.2.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun := continuous_fst.prodMk ((hφ.comp ((continuous_fst.mul
        (hlevel.comp continuous_snd.snd)).prodMk continuous_snd.fst)).prodMk continuous_snd.snd)
      continuous_invFun := continuous_fst.prodMk ((hφs.comp ((continuous_fst.mul
        (hlevel.comp continuous_snd.snd)).prodMk continuous_snd.fst)).prodMk continuous_snd.snd) }
  let κ : I × ((Circle × Circle) × I) → I × Canon.SphereThree := Prod.map id collar
  have hcl : IsClosedEmbedding κ :=
    IsClosedEmbedding.id.prodMap (continuous_collar.isClosedEmbedding injective_collar)
  obtain ⟨T, hT, hT'⟩ := Manifold3.GluePieces.exists_homeomorph_extend_fixing hcl
    (V := univ ×ˢ {p | p.2 ≠ 0 ∧ p.2 ≠ 1})
    (by
      rw [show κ '' univ ×ˢ {p | p.2 ≠ 0 ∧ p.2 ≠ 1} = _ from (prodMap_image_prod _ _ _ _), image_id]
      exact isOpen_univ.prod isOpen_image_collar) Θ (fun p hp => by
      have h1 : level p.2.2 = 0 := by
        by_contra hne
        refine hp ⟨trivial, fun h => hne ?_, fun h => hne ?_⟩ <;>
          exact Subtype.ext (by simp [level, h])
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      change φ (p.1 * level p.2.2) p.2.1 = p.2.1
      rw [h1, mul_zero, h0]
      rfl)
  have h1 : ∀ p, (T p).1 = p.1 := fun p => by
    by_cases hp : p ∈ range κ
    · obtain ⟨q, rfl⟩ := hp
      rw [hT]
      rfl
    · rw [hT' p hp]
  -- it is level preserving and starts at the identity
  have hid : ∀ x, T (0, x) = (0, x) := fun x => by
    by_cases hp : ((0 : I), x) ∈ range κ
    · obtain ⟨⟨t, q⟩, hq⟩ := hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
      have h2 := hT (0, q)
      have h3 : Θ (0, q) = (0, q) := by
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        change φ (0 * level q.2) q.1 = q.1
        rw [zero_mul, h0]
        rfl
      rw [h3] at h2
      exact h2
    · exact hT' _ hp
  have h2 : ∀ p, (T.symm p).1 = p.1 := fun p => by rw [← h1, T.apply_symm_apply]
  let ψ : I → Canon.SphereThree ≃ₜ Canon.SphereThree := fun t =>
    { toFun := fun x => (T (t, x)).2
      invFun := fun x => (T.symm (t, x)).2
      left_inv := fun x => by
        dsimp only
        rw [show (t, (T (t, x)).2) = T (t, x) from Prod.ext (h1 (t, x)).symm rfl,
          T.symm_apply_apply]
      right_inv := fun x => by
        dsimp only
        rw [show (t, (T.symm (t, x)).2) = T.symm (t, x) from Prod.ext (h2 (t, x)).symm rfl,
          T.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨ψ, continuous_snd.comp T.continuous,
    Homeomorph.ext fun x => congrArg Prod.snd (hid x), ?_⟩
  -- in the middle of the collar it is the given isotopy
  have hmid : ∀ p : Circle × Circle, ψ 1 (cliffordMap p.1 p.2) =
      cliffordMap (φ 1 p).1 (φ 1 p).2 := fun p => by
    have hr : ((⟨1 / 2, by norm_num, by norm_num⟩ : I) : ℝ) = 1 / 2 := rfl
    rw [← collar_half p hr, ← collar_half (φ 1 p) hr]
    refine (congrArg Prod.snd (hT (1, p, _))).trans (congrArg collar (Prod.ext ?_ rfl))
    change φ (1 * level _) p = φ 1 p
    congr 2
    exact Subtype.ext (by simp [level]; norm_num)
  rw [image_image, image_image]
  exact image_congr fun p _ => hmid p

/-- The curve of type `(p, q)` on the torus of revolution and the one on the Clifford torus are
ambient isotopic in the sphere. -/
theorem ambientIsotopic_torusLink {p q : ℤ} (h : IsCoprime p q) :
    AmbientIsotopic (Canon.Link.torusLink p q).sphereImage (range (Knot.cliffordCurve p q)) := by
  have hg := Int.isCoprime_iff_gcd_eq_one.1 h
  let e : Fin 1 ≃ Fin (Canon.torusKnot p q h).1.numComponents := finCongr hg.symm
  rw [← Knot.carrier_torusKnot_eq_range_cliffordCurve p q hg,
    Knot.Link.sphereImage_eq_carrier_toSphere (Canon.Link.torusLink p q) e]
  exact (Canon.AreAmbientIsotopic.ambientIsotopic
    (TorusLink.torusKnot_agreement p q h e).areAmbientIsotopic_carrier)

/-- **Torus knots.** A subset of the 3-sphere is ambient isotopic to a curve of coprime type on the
standard torus exactly when it is ambient isotopic to some simple closed curve on that torus. -/
theorem isTameTorusKnot_iff {K : Set Canon.SphereThree} :
    Canon.IsTameTorusKnot K ↔ Knot.IsTorusKnot K := by
  constructor
  · rintro ⟨p, q, h, hK⟩
    refine ⟨Knot.cliffordCurve p q, Knot.isEmbedding_cliffordCurve h, ?_,
      hK.ambientIsotopic.symm.trans (ambientIsotopic_torusLink h)⟩
    rintro _ ⟨z, rfl⟩
    exact (Knot.exists_cliffordMap_eq_iff _).1 ⟨z ^ q, z ^ p, rfl⟩
  · rintro ⟨γ, hγ, hT, hK⟩
    suffices h : ∃ p q : ℤ, IsCoprime p q ∧
        AmbientIsotopic (range γ) (range (Knot.cliffordCurve p q)) by
      obtain ⟨p, q, h, hpq⟩ := h
      exact ⟨p, q, h, Canon.areAmbientIsotopic_iff_of_compactSpace.2
        ((ambientIsotopic_torusLink h).trans (hK.trans hpq).symm)⟩
    -- the curve on the torus
    choose δ hδ using fun z => (Knot.exists_cliffordMap_eq_iff _).2 (hT (mem_range_self z))
    choose δ' hδ using hδ
    have hδe : IsEmbedding fun z => (δ z, δ' z) := by
      refine IsEmbedding.of_comp ?_ Knot.isEmbedding_cliffordMap.continuous ?_
      · exact Knot.isEmbedding_cliffordMap.continuous_iff.2
          (by simpa [Function.comp_def, hδ] using hγ.continuous)
      · simpa [Function.comp_def, hδ] using hγ
    have hrange : range γ = (fun x : Circle × Circle => cliffordMap x.1 x.2) ''
        range fun z => (δ z, δ' z) := by
      rw [← range_comp]
      exact congrArg range (funext fun z => (hδ z).symm)
    rw [hrange]
    by_cases hnull : (⟨_, hδe.continuous⟩ : C(Circle, Circle × Circle)).Nullhomotopic
    · -- one that bounds a disc is an unknot
      refine ⟨1, 0, isCoprime_one_left, ?_⟩
      have h1 := Knot.isUnknotInSphere_image_cliffordMap_of_nullhomotopic
        (γ := ⟨_, hδe.continuous⟩) hδe hnull
      have h2 := Knot.Link.isotopicB_unknot_toSphere_iff_isUnknotInSphere.1
        (Knot.torusKnot_isotopic_unknot_of_dvd 1 0 rfl (Or.inl (one_dvd 0)))
      rw [← Knot.carrier_torusKnot_eq_range_cliffordCurve 1 0 rfl]
      exact (Canon.AreAmbientIsotopic.ambientIsotopic h1).symm.trans
        (Canon.AreAmbientIsotopic.ambientIsotopic h2)
    · -- any other one is isotopic on the torus to a linear curve
      obtain ⟨p, q, h, hpq⟩ := Canon.exists_areAmbientIsotopic_torusCurve
        ⟨⟨_, hδe.continuous⟩, hδe, rfl, hnull⟩
      refine ⟨p, q, h, ?_⟩
      have hr : range (Knot.cliffordCurve p q) =
          (fun x : Circle × Circle => cliffordMap x.1 x.2) '' range (Canon.torusCurve p q) := by
        rw [← range_comp]
        rfl
      rw [hr]
      exact ambientIsotopic_image_cliffordMap hpq.ambientIsotopic

end Published3.Links.TameTorusKnot
