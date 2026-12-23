/-
The Euler characteristic of dotted surfaces.
-/
import Canon.Lemmas.Jordan.SmoothDisc
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Evaluation
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Stack
import Canon.Lemmas.SingularHomology.CompactDeformation

/-!
# The Euler characteristic of a dotted surface

A dotted surface is a product off the levels between `0` and `1`, so it deforms into a compact
part, and its homology is of finite type.  The Euler characteristic is additive for stacks, since
that of a closed curve is zero.

## Main results

* `FurtherNotions.AnnularCobordism.DottedSurface.exists_isHomologyFinite`: finiteness.
* `FurtherNotions.AnnularCobordism.DottedSurface.eulerCharacteristic_stack`: additivity.
-/

open Set TopologicalSpace Function Topology AlgebraicTopology Module
open scoped ContDiff unitInterval

noncomputable section

namespace FurtherNotions.AnnularCobordism

variable {M : Opens ℂ} {C D E : Curve M} {k : Type*} [CommRing k]

/-! ### The part of a surface between two levels -/

namespace DottedSurface

/-- The levels off the unit interval may be pushed into it. -/
theorem mem_of_mem (W : DottedSurface C D) {z : ℂ} {t s : ℝ} (h : (z, t) ∈ W.carrier)
    (hs : s ∈ I) : (z, (1 - s) * t + s * max 0 (min 1 t)) ∈ W.carrier := by
  obtain ⟨ε, hε, hcol⟩ := W.exists_collar
  rcases lt_or_ge t 0 with ht | ht
  · rw [max_eq_left (min_le_of_right_le ht.le), mul_zero, add_zero]
    exact ((hcol z _).1 (by nlinarith [hs.2])).2 (((hcol z t).1 (by linarith)).1 h)
  rcases lt_or_ge 1 t with ht' | ht'
  · rw [min_eq_left ht'.le, max_eq_right zero_le_one]
    exact ((hcol z _).2 (by nlinarith [hs.2])).2 (((hcol z t).2 (by linarith)).1 h)
  · rwa [min_eq_right ht', max_eq_right ht, ← add_mul, sub_add_cancel, one_mul]

/-- The nearest point of the unit interval lies in the unit interval. -/
theorem max_min_mem (t : ℝ) : max 0 (min 1 t) ∈ I :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The push of a part of a surface between the levels `0` and `1`. -/
def push (W : DottedSurface C D) {J J' : Set ℝ} (h : I ⊆ J') :
    C(↥(W.carrier ∩ Prod.snd ⁻¹' J), ↥(W.carrier ∩ Prod.snd ⁻¹' J')) where
  toFun q := ⟨(q.1.1, max 0 (min 1 q.1.2)), by simpa using W.mem_of_mem q.2.1 (s := 1) (by simp),
    h (max_min_mem _)⟩
  continuous_toFun := by fun_prop

/-- Pushing a part of a surface between the levels `0` and `1` is homotopic to the identity, if the
part consists of the levels in a convex set. -/
theorem homotopic_push (W : DottedSurface C D) {J : Set ℝ} (hJ : Convex ℝ J) (h : I ⊆ J) :
    (ContinuousMap.id _).Homotopic (W.push (J := J) h) :=
  ⟨{ toFun := fun x => ⟨(x.2.1.1, (1 - x.1) * x.2.1.2 + x.1 * max 0 (min 1 x.2.1.2)),
        W.mem_of_mem x.2.2.1 x.1.2, hJ x.2.2.2 (h (max_min_mem _)) (sub_nonneg.2 x.1.2.2) x.1.2.1
          (sub_add_cancel _ _)⟩
     continuous_toFun := by fun_prop
     map_zero_left := fun x => by simp
     map_one_left := fun x => Subtype.ext (by simp [push]) }⟩

/-- Pushing twice between the levels `0` and `1` is the same as pushing once. -/
theorem push_comp_push (W : DottedSurface C D) {J J' : Set ℝ} (h : I ⊆ J) (h' : I ⊆ J') :
    (W.push (J := J') h).comp (W.push (J := J) h') = W.push h :=
  ContinuousMap.ext fun q => Subtype.ext (Prod.ext rfl (by
    show max 0 (min 1 (max 0 (min 1 q.1.2))) = max 0 (min 1 q.1.2)
    rw [min_eq_right (max_min_mem _).2, max_eq_right (max_min_mem _).1]))

/-- The parts of a surface that contain the levels between `0` and `1` have homology of finite
type and the Euler characteristic of the surface. -/
theorem exists_isHomologyFinite_inter (W : DottedSurface C D) :
    ∃ N, ∀ J : Set ℝ, Convex ℝ J → I ⊆ J →
    IsHomologyFinite ↥(W.carrier ∩ Prod.snd ⁻¹' J) N ∧
      eulerCharacteristic ↥(W.carrier ∩ Prod.snd ⁻¹' J) = eulerCharacteristic W.carrier := by
  have hu : W.carrier ∩ Prod.snd ⁻¹' univ = W.carrier := by rw [preimage_univ, inter_univ]
  have hS : IsHypersurface (W.carrier ∩ Prod.snd ⁻¹' univ) := hu.symm ▸ W.isSurfaceAt
  have hSc : IsClosed (W.carrier ∩ Prod.snd ⁻¹' univ) := hu.symm ▸ W.isClosed
  obtain ⟨G, hG⟩ := hS.exists_isSubmersiveLevelSet hSc
  let _ := hG.chartedSpace (n := 2) (by rw [finrank_complex_prod_real, finrank_self])
  obtain ⟨K, hK, -, hWK⟩ := W.exists_isCompact
  have hc : IsCompact (W.carrier ∩ univ ×ˢ I) :=
    (hK.prod isCompact_Icc).of_isClosed_subset (W.isClosed.inter (isClosed_univ.prod isClosed_Icc))
      fun q hq => ⟨(hWK hq.1).1, hq.2.2⟩
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_homotopic (n := 2)
    (hSc.isClosedEmbedding_subtypeVal.isCompact_preimage hc)
    (W.homotopic_push convex_univ (subset_univ I)) fun x =>
      ⟨(W.push (subset_univ I) x).2.1, mem_univ _, max_min_mem _⟩
  refine ⟨N, fun J hJ h => ?_⟩
  let e : ContinuousMap.HomotopyEquiv ↥(W.carrier ∩ Prod.snd ⁻¹' univ)
      ↥(W.carrier ∩ Prod.snd ⁻¹' J) :=
    { toFun := W.push h
      invFun := W.push (subset_univ I)
      left_inv := by
        rw [push_comp_push]
        exact (W.homotopic_push convex_univ (subset_univ I)).symm
      right_inv := by
        rw [push_comp_push]
        exact (W.homotopic_push hJ h).symm }
  exact ⟨hN.of_homotopyEquiv e.symm, by
    rw [← eulerCharacteristic_eq_of_homotopyEquiv e, hu]⟩

/-- The homology of a dotted surface is of finite type. -/
theorem exists_isHomologyFinite (W : DottedSurface C D) : ∃ N, IsHomologyFinite W.carrier N := by
  obtain ⟨N, hN⟩ := W.exists_isHomologyFinite_inter
  have h := (hN univ convex_univ (subset_univ _)).1
  rw [preimage_univ, inter_univ] at h
  exact ⟨N, h⟩

end DottedSurface

/-! ### Curves -/

/-- A smooth closed curve has Euler characteristic zero. -/
theorem Curve.exists_isHomologyFinite (C : Curve M) :
    ∃ N, IsHomologyFinite C.carrier N ∧ eulerCharacteristic C.carrier = 0 := by
  obtain ⟨𝒞, hf, hU, hd, h⟩ := PlaneCurve.exists_circles C.isCompact C.isCurveAt
  have := hf.to_subtype
  choose γ hγ hinj hr using fun c : 𝒞 => (h c c.2).1
  have e := Finite.equivFin 𝒞
  let f : Circle × Fin (Nat.card 𝒞) → C.carrier := fun x => ⟨γ (e.symm x.2) x.1, hU.le
    ⟨_, (e.symm x.2).2, (hr _).le (mem_range_self x.1)⟩⟩
  have hfc : Continuous f :=
    (continuous_prod_of_discrete_right.2 fun i => hγ (e.symm i)).subtype_mk _
  have hfb : Bijective f := by
    constructor
    · rintro ⟨x, i⟩ ⟨y, j⟩ hxy
      have hxy : γ (e.symm i) x = γ (e.symm j) y := congrArg Subtype.val hxy
      have hij : e.symm i = e.symm j := Subtype.ext (hd.elim_set (e.symm i).2 (e.symm j).2 _
        ((hr _).le (mem_range_self x)) ((hr _).le ⟨y, hxy.symm⟩))
      obtain rfl := e.symm.injective hij
      exact Prod.ext (hinj _ hxy) rfl
    · rintro ⟨z, hz⟩
      obtain ⟨c, hc, hzc⟩ := hU.ge hz
      obtain ⟨x, rfl⟩ := (hr ⟨c, hc⟩).ge hzc
      exact ⟨(x, e ⟨c, hc⟩), Subtype.ext (congrArg (γ · x) (e.symm_apply_apply ⟨c, hc⟩))⟩
  have e' : Circle × Fin (Nat.card 𝒞) ≃ₜ C.carrier :=
    hfc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb)
  have hfin : IsHomologyFinite (Fin (Nat.card 𝒞)) (1 + Nat.card 𝒞) :=
    (((isHomologyFinite_of_contractibleSpace (X := PUnit.{1})).fin_prod _).1).of_homeomorph
      (Homeomorph.prodPUnit _)
  obtain ⟨h1, h2⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero hfin
  exact ⟨_, h1.of_homeomorph e', (eulerCharacteristic_eq_of_homeomorph e').symm.trans h2⟩

/-! ### The stack -/

/-- The affine map as a homeomorphism. -/
def squeezeHomeomorph {a : ℝ} (ha : a ≠ 0) (b : ℝ) : ℂ × ℝ ≃ₜ ℂ × ℝ where
  toFun := squeeze a b
  invFun := squeeze a⁻¹ (-(a⁻¹ * b))
  left_inv q := Prod.ext rfl (by simp [squeeze, mul_add, ha])
  right_inv q := Prod.ext rfl (by simp [squeeze, mul_add, ha])
  continuous_toFun := (contDiff_squeeze _ _).continuous
  continuous_invFun := (contDiff_squeeze _ _).continuous

/-- **The Euler characteristic is additive.** -/
theorem DottedSurface.eulerCharacteristic_stack (W : DottedSurface C D) (V : DottedSurface D E) :
    eulerCharacteristic (W.stack V).carrier =
      eulerCharacteristic W.carrier + eulerCharacteristic V.carrier := by
  obtain ⟨δ, hδ, h1, h2⟩ := exists_mem_stackCarrier_iff W V
  obtain ⟨ε, hε, hW⟩ := W.exists_collar
  obtain ⟨ε', hε', hV⟩ := V.exists_collar
  obtain ⟨N₁, hN₁⟩ := W.exists_isHomologyFinite_inter
  obtain ⟨N₂, hN₂⟩ := V.exists_isHomologyFinite_inter
  obtain ⟨N₃, hN₃, hχ⟩ := D.exists_isHomologyFinite
  have hm : ∀ q : ℂ × ℝ, q.2 ∈ Ioo (1 / 2 - δ) (1 / 2 + δ) →
      (q ∈ (W.stack V).carrier ↔ q.1 ∈ D.carrier) := fun q hq => by
    rcases le_total (1 / 2) q.2 with h | h
    · exact (h1 q hq.2).trans ((hW q.1 _).2 (by linarith))
    · exact (h2 q hq.1).trans ((hV q.1 _).1 (by linarith))
  -- the part below, the part above, and the cylinder between them
  have e1 : ↥((W.stack V).carrier ∩ {q | q.2 < 1 / 2 + δ}) ≃ₜ
      ↥(W.carrier ∩ Prod.snd ⁻¹' Iio (1 + 2 * δ)) :=
    (squeezeHomeomorph two_ne_zero 0).sets (by
      ext q
      refine (and_congr_left fun hq => h1 q hq).trans (and_congr_right fun _ => ?_)
      show q.2 < 1 / 2 + δ ↔ 2 * q.2 + 0 < 1 + 2 * δ
      constructor <;> intro h <;> linarith)
  have e2 : ↥((W.stack V).carrier ∩ {q | 1 / 2 - δ < q.2}) ≃ₜ
      ↥(V.carrier ∩ Prod.snd ⁻¹' Ioi (-(2 * δ))) :=
    (squeezeHomeomorph two_ne_zero (-1)).sets (by
      ext q
      refine (and_congr_left fun hq => h2 q hq).trans (and_congr_right fun _ => ?_)
      show 1 / 2 - δ < q.2 ↔ -(2 * δ) < 2 * q.2 + -1
      constructor <;> intro h <;> linarith)
  have e3 : ↥((W.stack V).carrier ∩ {q | q.2 < 1 / 2 + δ} ∩ {q | 1 / 2 - δ < q.2}) ≃ₜ
      D.carrier × Ioo (1 / 2 - δ) (1 / 2 + δ) :=
    (Homeomorph.setCongr (by
      ext q
      exact ⟨fun h => ⟨(hm q ⟨h.2, h.1.2⟩).1 h.1.1, h.2, h.1.2⟩, fun h =>
        ⟨⟨(hm q h.2).2 h.1, h.2.2⟩, h.2.1⟩⟩)).trans (Homeomorph.Set.prod _ _)
  have := (convex_Ioo (1 / 2 - δ) (1 / 2 + δ)).contractibleSpace (nonempty_Ioo.2 (by linarith))
  obtain ⟨f1, χ1⟩ := hN₁ (Iio (1 + 2 * δ)) (convex_Iio _) fun t ht => ht.2.trans_lt (by linarith)
  obtain ⟨f2, χ2⟩ := hN₂ (Ioi (-(2 * δ))) (convex_Ioi _) fun t ht =>
    (by linarith : -(2 * δ) < 0).trans_le ht.1
  obtain ⟨f3, χ3⟩ := hN₃.prod_of_contractibleSpace (Y := Ioo (1 / 2 - δ) (1 / 2 + δ))
  have key := (isHomologyFinite_of_isOpen (K := (W.stack V).carrier) (N := N₁ + N₂ + N₃)
    (isOpen_lt continuous_snd continuous_const) (isOpen_lt continuous_const continuous_snd)
    (fun q _ => (lt_or_ge q.2 (1 / 2 + δ)).imp_right fun h => by
      show 1 / 2 - δ < q.2
      linarith)
    ((f1.of_homeomorph e1.symm).mono (by omega)) ((f2.of_homeomorph e2.symm).mono (by omega))
    ((f3.of_homeomorph e3.symm).mono (by omega))).2
  rw [key, eulerCharacteristic_eq_of_homeomorph e1, eulerCharacteristic_eq_of_homeomorph e2,
    eulerCharacteristic_eq_of_homeomorph e3, χ1, χ2, χ3, hχ, sub_zero]

end FurtherNotions.AnnularCobordism
