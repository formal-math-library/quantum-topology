/-
Dehn surgery coefficients of hyperbolic structures in the two forms.
-/
import Canon.Lemmas.DehnSurgeryCompleteness.CompleteNear
import Canon.Lemmas.Links2.Proofs.HyperbolicStructures.TubeEnd

/-!
# Dehn surgery coefficients of hyperbolic structures

`Canon.HasSurgeryCoefficient` describes a hyperbolic structure near a boundary torus of a manifold,
the official `Hyperbolic.DevelopingPair.HasDehnSurgeryCoefficient` describes it at the end with a
given group.  They agree for a torus that lies at this end.

## Main definition

* `Published2.Links.HyperbolicStructures.ClosesCusp`: the torus lies at the end.

## Main statements

* `Published2.Links.HyperbolicStructures.ClosesCusp.hasCuspEnd_iff`
* `Published2.Links.HyperbolicStructures.ClosesCusp.hasSurgeryEnd_iff`
* `Published2.Links.HyperbolicStructures.ClosesCusp.exists_hasSurgeryCoefficient_iff`
-/

open Set Topology Filter
open Hyperbolic Hyperbolic.UpperHalfSpace
open scoped MatrixGroups

noncomputable section

namespace Published2.Links.HyperbolicStructures

/-- In the coordinate of its axis the model deformation sends the point `(z, t)` to the point with
cylindrical coordinates `z` and `r`, where `sinh r = 1 / t`. -/
theorem toOther_inv_smul_cuspDev (p : UpperHalfSpace) :
    UpperHalfSpace.toOther ((affineMatrix 0 (-1 / 1))⁻¹ • cuspDev 1 p) =
      Canon.UpperHalfSpace3.axisCoordinates (Real.arsinh (1 / p.t)) p.z := by
  have ht := p.t_pos
  have hr : 0 < √(1 + p.t ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hcosh : Real.cosh (Real.arsinh (1 / p.t)) = √(1 + p.t ^ 2) / p.t := by
    rw [Real.cosh_arsinh, eq_div_iff ht.ne', ← Real.sqrt_sq ht.le, ← Real.sqrt_mul (by positivity),
      Real.sqrt_sq ht.le]
    congr 1
    field_simp
    ring
  have hcoord : cuspTubeCoord 1 p = (p.z + (Real.log (p.t / √(1 + p.t ^ 2)) : ℝ),
      Real.arsinh (1 / p.t)) := by
    simp [cuspTubeCoord]
  rw [cuspDev_eq_smul_axial one_ne_zero, inv_smul_smul, hcoord]
  have hexp : Real.exp (Real.log (p.t / √(1 + p.t ^ 2))) = p.t / √(1 + p.t ^ 2) :=
    Real.exp_log (div_pos ht hr)
  ext1
  · show Complex.exp (p.z + (Real.log (p.t / √(1 + p.t ^ 2)) : ℝ)) *
      (Real.sinh (Real.arsinh (1 / p.t)) : ℝ) = Complex.exp p.z * (Real.tanh _ : ℝ)
    rw [Complex.exp_add, ← Complex.ofReal_exp, hexp, Real.tanh_eq_sinh_div_cosh, hcosh, mul_assoc,
      ← Complex.ofReal_mul]
    congr 2
    field_simp
  · show Real.exp (p.z + (Real.log (p.t / √(1 + p.t ^ 2)) : ℝ)).re * 1 = Real.exp p.z.re / _
    rw [hcosh, Complex.add_re, Complex.ofReal_re, Real.exp_add, hexp]
    field_simp

variable {ι M : Type*} [TopologicalSpace M] {U : Set M} {X : Type*} [TopologicalSpace X]
  {S : CompleteStructure X} {e : ι → Canon.Torus → M}
  {φ : U ≃ₜ MulAction.orbitRel.Quotient (otherGroup S.Γ) Canon.UpperHalfSpace3} {i : ι}
  {m l : S.Γ} {g k : SL(2, ℂ)} {a b : ℂ} {D : Canon.HyperbolicDevelopingPair (otherGroup S.Γ)}

/-- The torus `e i` closes the cusp with coordinate `g`: a set `V` of hyperbolic space gives a
neighbourhood of the torus exactly if its translates cover the points above some height. -/
def ClosesCusp (S : CompleteStructure X) (e : ι → Canon.Torus → M)
    (φ : U ≃ₜ MulAction.orbitRel.Quotient (otherGroup S.Γ) Canon.UpperHalfSpace3) (i : ι)
    (g : SL(2, ℂ)) : Prop :=
  ∀ V : Set Canon.UpperHalfSpace3, Canon.cuspRegion e φ (fun _ => V) i ∈ 𝓝ˢ (range (e i)) ↔
    ∃ T : ℝ, ∀ p : UpperHalfSpace, T < p.t →
      ∃ γ : S.Γ, UpperHalfSpace.toOther ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • p)) ∈ V

/-- The description of an end by the model deformation, for the second model of hyperbolic space. -/
theorem ClosesCusp.isModelEnd_iff (h : ClosesCusp S e φ i g) {w u v : ℂ} {c : ℝ}
    {χ : UpperHalfSpace → Canon.UpperHalfSpace3} :
    IsModelEnd (DevelopingPair.ofOther S D) m l g k w c u v (UpperHalfSpace.toOther.symm ∘ χ) ↔
      0 < c ∧ LinearIndependent ℝ ![u, v] ∧ ContinuousOn χ {p | c < p.t} ∧
      (∀ p, c < p.t → D.developingMap (χ p) = UpperHalfSpace.toOther (k • cuspDev w p) ∧
        χ (shift u p) = otherGroupEquiv S.Γ m • χ p ∧
        χ (shift v p) = otherGroupEquiv S.Γ l • χ p) ∧
      (∀ p q, c < p.t → c < q.t → χ p ∈ MulAction.orbit (otherGroup S.Γ) (χ q) →
        ∃ x y : ℤ, p = shift (x * u + y * v) q) ∧
      ∀ t ≥ c, Canon.cuspRegion e φ (fun _ => χ '' {p | t < p.t}) i ∈ 𝓝ˢ (range (e i)) := by
  have hsmul : ∀ (γ : S.Γ) (q : Canon.UpperHalfSpace3), otherGroupEquiv S.Γ γ • q =
      UpperHalfSpace.toOther ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace)
        (UpperHalfSpace.toOther.symm q)) := fun γ q => by
    rw [← otherGroupEquiv_smul, IsometryEquiv.apply_symm_apply]
  have hsymm : ∀ (q : Canon.UpperHalfSpace3) (p : UpperHalfSpace),
      UpperHalfSpace.toOther.symm q = p ↔ q = UpperHalfSpace.toOther p := fun q p =>
    UpperHalfSpace.toOther.toEquiv.symm_apply_eq
  constructor
  · intro H
    refine ⟨H.pos, H.linearIndependent, ?_, fun p hp => ⟨?_, ?_, ?_⟩, fun p q hp hq hpq => ?_,
      fun t ht => ?_⟩
    · exact (UpperHalfSpace.toOther.continuous.comp_continuousOn H.continuousOn).congr fun p _ =>
        (UpperHalfSpace.toOther.apply_symm_apply _).symm
    · have h1 := H.dev_apply p hp
      rw [DevelopingPair.ofOther_dev, Function.comp_apply, IsometryEquiv.apply_symm_apply,
        hsymm] at h1
      exact h1
    · rw [hsmul, ← hsymm]
      exact H.apply_fst p hp
    · rw [hsmul, ← hsymm]
      exact H.apply_snd p hp
    · obtain ⟨δ, hδ⟩ := hpq
      obtain ⟨γ, rfl⟩ := (otherGroupEquiv S.Γ).surjective δ
      exact H.eq_shift p q hp hq γ ((hsymm _ _).2 (hδ.symm.trans (hsmul γ _)))
    · obtain ⟨T, hT⟩ := H.exists_apply t ht
      refine (h _).2 ⟨T, fun p hp => ?_⟩
      obtain ⟨γ, q, hq, hqp⟩ := hT p hp
      exact ⟨γ, q, hq, (hsymm _ _).1 hqp.symm⟩
  · rintro ⟨hc, huv, hχ, hp, horb, hreg⟩
    refine ⟨⟨hc, UpperHalfSpace.toOther.symm.continuous.comp_continuousOn hχ, fun p hpc => ?_,
      fun p hpc => (hsymm _ _).2 ((hp p hpc).2.1.trans (hsmul m _)),
      fun p hpc => (hsymm _ _).2 ((hp p hpc).2.2.trans (hsmul l _))⟩, huv,
      fun p q hpc hqc γ hpq => horb p q hpc hqc ⟨otherGroupEquiv S.Γ γ, ?_⟩, fun t ht => ?_⟩
    · rw [DevelopingPair.ofOther_dev, Function.comp_apply, IsometryEquiv.apply_symm_apply, hsymm]
      exact (hp p hpc).1
    · exact (hsmul γ _).trans ((hsymm _ _).1 hpq).symm
    · obtain ⟨T, hT⟩ := (h _).1 (hreg t ht)
      refine ⟨T, fun p hp => ?_⟩
      obtain ⟨γ, q, hq, hqp⟩ := hT p hp
      exact ⟨γ, q, hq, ((hsymm _ _).2 hqp).symm⟩

/-- The points above a height in the two models. -/
theorem image_toOther_setOf_lt (t : ℝ) :
    UpperHalfSpace.toOther '' {p | t < p.t} = {q | t < q.height} := by
  refine Subset.antisymm (image_subset_iff.2 fun p hp => hp) fun q hq => ?_
  obtain ⟨p, rfl⟩ := UpperHalfSpace.toOther.surjective q
  exact ⟨p, hq, rfl⟩

/-- **Cusps agree.** For a torus that closes the cusp with group generated by `m` and `l`, a
structure has a cusp at this torus in the sense of the proofs exactly if the end with this group is
a cusp of the official structure with the same developing map. -/
theorem ClosesCusp.hasCuspEnd_iff (h : ClosesCusp S e φ i g) (hg : IsCuspFrame m l g a b) :
    Canon.HasCuspEnd e φ D i (otherGroupEquiv S.Γ m) (otherGroupEquiv S.Γ l) ↔
      (DevelopingPair.ofOther S D).IsCuspEnd m l := by
  constructor
  · rintro ⟨k, c, u, v, ψ, hc, huv, hψ, hp, horb, hreg⟩
    refine ((h.isModelEnd_iff (k := k) (w := 0) (χ := ψ ∘ UpperHalfSpace.toOther)).2 ⟨hc, huv,
      hψ.comp UpperHalfSpace.toOther.continuous.continuousOn fun p hp => hp, fun p hpc => ?_,
      fun p q hpc hqc hpq => ?_, fun t ht => ?_⟩).isCuspEnd hg rfl
    · rw [cuspDev_zero, UpperHalfSpace.toOther_smul, Function.comp_apply, Function.comp_apply,
        Function.comp_apply, UpperHalfSpace.toOther_shift, UpperHalfSpace.toOther_shift]
      exact hp _ hpc
    · obtain ⟨x, y, hxy⟩ := horb _ _ hpc hqc hpq
      exact ⟨x, y, UpperHalfSpace.toOther.injective
        (hxy.trans (UpperHalfSpace.toOther_shift _ _).symm)⟩
    · rw [image_comp]
      have e : UpperHalfSpace.toOther '' {p | t < p.t} = {q | t < q.height} := by
        refine Subset.antisymm (image_subset_iff.2 fun p hp => hp) fun q hq => ?_
        obtain ⟨p, rfl⟩ := UpperHalfSpace.toOther.surjective q
        exact ⟨p, hq, rfl⟩
      rw [e]
      exact hreg t ht
  · intro hcusp
    obtain ⟨k, c, u, v, ψ, hψ⟩ := hg.exists_isModelEnd_of_isCuspEnd hcusp
    obtain ⟨χ, rfl⟩ : ∃ χ, ψ = UpperHalfSpace.toOther.symm ∘ χ ∘ UpperHalfSpace.toOther :=
      ⟨UpperHalfSpace.toOther ∘ ψ ∘ UpperHalfSpace.toOther.symm, funext fun p => by simp⟩
    obtain ⟨hc, huv, hχ, hp, horb, hreg⟩ := h.isModelEnd_iff.1 hψ
    have hall : ∀ {Q : Canon.UpperHalfSpace3 → Prop}, (∀ p, Q (UpperHalfSpace.toOther p)) →
        ∀ q, Q q := fun h => UpperHalfSpace.toOther.surjective.forall.2 h
    refine ⟨k, c, u, v, χ, hc, huv, ?_, hall fun p hpc => ?_,
      hall fun p => hall fun q hpc hqc hpq => ?_, fun t ht => ?_⟩
    · rw [← image_toOther_setOf_lt]
      exact UpperHalfSpace.toOther.toHomeomorph.isOpenEmbedding.continuousOn_image_iff.2 hχ
    · have h1 := hp p hpc
      rw [cuspDev_zero, UpperHalfSpace.toOther_smul, Function.comp_apply, Function.comp_apply,
        Function.comp_apply, UpperHalfSpace.toOther_shift, UpperHalfSpace.toOther_shift] at h1
      exact h1
    · obtain ⟨x, y, hxy⟩ := horb p q hpc hqc hpq
      exact ⟨x, y, (congrArg UpperHalfSpace.toOther hxy).trans (UpperHalfSpace.toOther_shift _ _)⟩
    · rw [← image_toOther_setOf_lt, ← image_comp]
      exact hreg t ht

/-! ### Cylindrical coordinates -/

/-- The cylindrical coordinates of the image of a point under the model deformation. -/
def tubeCoord (p : UpperHalfSpace) : ℝ × ℂ := (Real.arsinh (1 / p.t), p.z)

/-- The point whose image under the model deformation has given cylindrical coordinates. -/
def tubePoint (x : ℝ × ℂ) : UpperHalfSpace :=
  UpperHalfSpace.mk x.2 (Real.exp (-Real.log (Real.sinh x.1))) (Real.exp_pos _)

/-- A point is determined by its cylindrical coordinates. -/
theorem tubePoint_tubeCoord (p : UpperHalfSpace) : tubePoint (tubeCoord p) = p := by
  refine UpperHalfSpace.ext rfl ?_
  show Real.exp (-Real.log (Real.sinh (Real.arsinh (1 / p.t)))) = p.t
  rw [Real.sinh_arsinh, one_div, Real.log_inv, neg_neg, Real.exp_log p.t_pos]

/-- Every point with a positive radius is that of its cylindrical coordinates. -/
theorem tubeCoord_tubePoint {x : ℝ × ℂ} (hx : 0 < x.1) : tubeCoord (tubePoint x) = x := by
  refine Prod.ext ?_ rfl
  show Real.arsinh (1 / Real.exp (-Real.log (Real.sinh x.1))) = x.1
  rw [Real.exp_neg, one_div, inv_inv, Real.exp_log (Real.sinh_pos_iff.2 hx), Real.arsinh_sinh]

/-- The points above a height are those of small radius. -/
theorem lt_t_iff {t : ℝ} (ht : 0 < t) (p : UpperHalfSpace) :
    t < p.t ↔ tubeCoord p ∈ Ioo 0 (Real.arsinh (1 / t)) ×ˢ (univ : Set ℂ) := by
  rw [mem_prod, and_iff_left (mem_univ _), mem_Ioo, and_iff_right]
  · exact (one_div_lt_one_div p.t_pos ht).symm.trans Real.arsinh_lt_arsinh.symm
  · exact Real.arsinh_pos_iff.2 (one_div_pos.2 p.t_pos)

/-- The image of the points above a height. -/
theorem image_tubeCoord {t : ℝ} (ht : 0 < t) :
    tubeCoord '' {p | t < p.t} = Ioo 0 (Real.arsinh (1 / t)) ×ˢ (univ : Set ℂ) := by
  refine Subset.antisymm (image_subset_iff.2 fun p hp => (lt_t_iff ht p).1 hp) fun x hx => ?_
  have e := tubeCoord_tubePoint hx.1.1
  exact ⟨tubePoint x, (lt_t_iff ht _).2 (e.symm ▸ hx), e⟩

/-- The cylindrical coordinates are continuous. -/
theorem continuous_tubeCoord : Continuous tubeCoord :=
  (Real.continuous_arsinh.comp (continuous_const.div (continuous_snd.comp continuous_coords)
    fun p => p.t_pos.ne')).prodMk (continuous_fst.comp continuous_coords)

/-- The point depends continuously on its cylindrical coordinates. -/
theorem continuousOn_tubePoint : ContinuousOn tubePoint {x | 0 < x.1} := by
  refine isOpenEmbedding_coords.isInducing.continuousOn_iff.2 (continuousOn_snd.prodMk ?_)
  exact Real.continuous_exp.comp_continuousOn ((Real.continuousOn_log.comp
    (Real.continuous_sinh.comp continuous_fst).continuousOn fun x hx =>
      (Real.sinh_pos_iff.2 hx).ne').neg)

/-- **Ends of generalised Dehn surgery agree.** For a torus that closes the cusp with group
generated by `m` and `l`, a structure has at this torus a surgery end with complex lengths `u` and
`v` in the sense of the proofs exactly if the end with this group has these complex lengths for the
official structure with the same developing map. -/
theorem ClosesCusp.hasSurgeryEnd_iff (h : ClosesCusp S e φ i g) (hg : IsCuspFrame m l g a b)
    {u v : ℂ} :
    Canon.HasSurgeryEnd e φ D i (otherGroupEquiv S.Γ m) (otherGroupEquiv S.Γ l) u v ↔
      (DevelopingPair.ofOther S D).IsTubeEnd m l u v := by
  constructor
  · rintro ⟨k, R, ψ, hR, huv, hψ, hp, horb, hreg⟩
    have hs : 0 < Real.sinh R := Real.sinh_pos_iff.2 hR
    have hR' : Real.arsinh (1 / (1 / Real.sinh R)) = R := by
      rw [one_div_one_div, Real.arsinh_sinh]
    have hmem : ∀ p : UpperHalfSpace, 1 / Real.sinh R < p.t → tubeCoord p ∈ Ioo 0 R ×ˢ univ :=
      fun p hp => by
        have h1 := (lt_t_iff (one_div_pos.2 hs) p).1 hp
        rwa [hR'] at h1
    have hend := (h.isModelEnd_iff (k := k * (affineMatrix 0 (-1 / 1))⁻¹) (w := 1) (D := D) (m := m)
      (l := l) (χ := ψ ∘ tubeCoord)).2 ⟨one_div_pos.2 hs, huv,
        hψ.comp continuous_tubeCoord.continuousOn hmem, fun p hpc => ?_,
        fun p q hpc hqc hpq => ?_, fun t ht => ?_⟩
    · have h1 := hend.isTubeEnd hg one_ne_zero
      rwa [one_mul, one_mul] at h1
    · have h1 := hp _ (hmem p hpc).1 p.z
      rw [mul_smul, UpperHalfSpace.toOther_smul, toOther_inv_smul_cuspDev]
      exact h1
    · obtain ⟨x, y, hxy⟩ := horb _ (hmem p hpc) _ (hmem q hqc) hpq
      refine ⟨x, y, ?_⟩
      rw [← tubePoint_tubeCoord p, hxy, ← tubePoint_tubeCoord (shift _ q)]
      exact congrArg tubePoint (Prod.ext rfl (add_assoc _ _ _))
    · have ht0 : 0 < t := (one_div_pos.2 hs).trans_le ht
      rw [image_comp, image_tubeCoord ht0]
      exact hreg _ ⟨Real.arsinh_pos_iff.2 (one_div_pos.2 ht0),
        (Real.arsinh_le_arsinh.2 (one_div_le_one_div_of_le (one_div_pos.2 hs) ht)).trans_eq hR'⟩
  · intro htube
    obtain ⟨k, c, ψ, hψ⟩ := hg.exists_isModelEnd_of_isTubeEnd htube
    obtain ⟨χ, rfl⟩ : ∃ χ, ψ = UpperHalfSpace.toOther.symm ∘ χ :=
      ⟨UpperHalfSpace.toOther ∘ ψ, funext fun p => (IsometryEquiv.symm_apply_apply _ _).symm⟩
    obtain ⟨hc, huv, hχ, hp, horb, hreg⟩ := h.isModelEnd_iff.1 hψ
    have hmem : ∀ x ∈ Ioo 0 (Real.arsinh (1 / c)) ×ˢ (univ : Set ℂ), c < (tubePoint x).t :=
      fun x hx => (lt_t_iff hc _).2 (by rwa [tubeCoord_tubePoint hx.1.1])
    refine ⟨k * affineMatrix 0 (-1 / 1), Real.arsinh (1 / c), χ ∘ tubePoint,
      Real.arsinh_pos_iff.2 (one_div_pos.2 hc), huv,
      hχ.comp (continuousOn_tubePoint.mono fun x hx => hx.1.1) hmem, fun r hr w => ?_,
      fun x hx y hy hxy => ?_, fun r hr => ?_⟩
    · have h1 := hp _ (hmem (r, w) ⟨hr, mem_univ _⟩)
      have h2 := toOther_inv_smul_cuspDev (tubePoint (r, w))
      have h3 := tubeCoord_tubePoint (x := (r, w)) hr.1
      rw [show Real.arsinh (1 / (tubePoint (r, w)).t) = r from congrArg Prod.fst h3] at h2
      refine ⟨h1.1.trans ?_, h1.2⟩
      rw [mul_smul]
      refine Eq.trans ?_ (congrArg (fun q => k • affineMatrix 0 (-1 / 1) • q) h2)
      rw [← UpperHalfSpace.toOther_smul, ← UpperHalfSpace.toOther_smul, smul_inv_smul]
    · obtain ⟨i, j, hij⟩ := horb _ _ (hmem x hx) (hmem y hy) hxy
      have h1 := congrArg tubeCoord hij
      rw [tubeCoord_tubePoint hx.1.1] at h1
      have h2 : (tubeCoord (tubePoint y)).1 = y.1 := congrArg Prod.fst (tubeCoord_tubePoint hy.1.1)
      exact ⟨i, j, h1.trans (Prod.ext h2 (add_assoc _ _ _).symm)⟩
    · have hs : 0 < Real.sinh r := Real.sinh_pos_iff.2 hr.1
      have e : Ioo 0 r ×ˢ (univ : Set ℂ) = tubeCoord '' {p | 1 / Real.sinh r < p.t} := by
        rw [image_tubeCoord (one_div_pos.2 hs), one_div_one_div, Real.arsinh_sinh]
      rw [e, image_comp, ← image_comp tubePoint, show tubePoint ∘ tubeCoord = id from
        funext tubePoint_tubeCoord, image_id]
      refine hreg _ ((le_one_div hc hs).2 ?_)
      rw [← Real.sinh_arsinh (1 / c)]
      exact Real.sinh_le_sinh.2 hr.2

/-- At an end with independent complex lengths the holonomy is not trivial. -/
theorem hol_ne_one_or {P : DevelopingPair S.homeomorph} {u v : ℂ} (h : P.IsTubeEnd m l u v)
    (huv : LinearIndependent ℝ ![u, v]) : P.hol m ≠ 1 ∨ P.hol l ≠ 1 := by
  obtain ⟨-, -, g', -, -, -, -, -, -, -, -, -, hax, -⟩ := h
  have key : ∀ {γ : S.Γ} {L : ℂ}, (∀ p, P.hol γ (g' • p) = g' • UpperHalfSpace.axial L p) →
      P.hol γ = 1 → L.re = 0 := fun {γ L} hL hγ => by
    have h1 := hL (UpperHalfSpace.mk 0 1 one_pos)
    rw [hγ] at h1
    have h2 := congrArg UpperHalfSpace.t (smul_left_cancel g' h1)
    exact Real.exp_eq_one_iff _ |>.1 ((mul_one _).symm.trans h2.symm)
  by_contra! hne
  have hu := key (fun p => (hax p).1) hne.1
  have hv := key (fun p => (hax p).2) hne.2
  have h1 := LinearIndependent.pair_iff.1 huv v.im (-u.im) (Complex.ext (by simp [hu, hv])
    (by simp [mul_comm]))
  exact huv.ne_zero 0 (Complex.ext hu (neg_eq_zero.1 h1.2))

/-- **Dehn surgery coefficients agree.** For a torus that closes the cusp with group generated by
`m` and `l`, a structure has at this torus the surgery coefficient `d` in the sense of the proofs,
for some complex lengths, exactly if the end with this group has the generalised Dehn surgery
coefficient `d` for the official structure with the same developing map and, in case `d = ∞`, is a
cusp. The official coefficient is `∞` whenever the structure is complete near the end. -/
theorem ClosesCusp.exists_hasSurgeryCoefficient_iff (h : ClosesCusp S e φ i g)
    (hg : IsCuspFrame m l g a b) (d : OnePoint (ℝ × ℝ)) :
    (∃ u v, Canon.HasSurgeryCoefficient e φ D i (otherGroupEquiv S.Γ m) (otherGroupEquiv S.Γ l) u v
      d) ↔ (DevelopingPair.ofOther S D).HasDehnSurgeryCoefficient m l d ∧
        (d = OnePoint.infty → (DevelopingPair.ofOther S D).IsCuspEnd m l) := by
  have hgen : S.IsCuspGenerators m l := isCuspGenerators_iff.2 ⟨g, a, b, hg⟩
  induction d using OnePoint.rec with
  | infty =>
    refine ⟨?_, fun hd => ⟨0, 0, rfl, rfl, (h.hasCuspEnd_iff hg).2 (hd.2 rfl)⟩⟩
    rintro ⟨u, v, -, -, hcusp⟩
    have hc := (h.hasCuspEnd_iff hg).1 hcusp
    exact ⟨⟨hgen, Or.inl ⟨rfl, hc.isCompleteNear hgen⟩⟩, fun _ => hc⟩
  | coe d =>
    refine ⟨?_, ?_⟩
    · rintro ⟨u, v, hend, huv⟩
      have htube := (h.hasSurgeryEnd_iff hg).1 hend
      refine ⟨⟨hgen, Or.inr ⟨d.1, d.2, u, v, rfl, ?_, htube, huv⟩⟩,
        fun h0 => (OnePoint.coe_ne_infty _ h0).elim⟩
      obtain ⟨-, -, -, -, hli, -⟩ := hend
      exact hol_ne_one_or htube hli
    · rintro ⟨⟨-, ⟨hd, -⟩ | ⟨x, y, L₁, L₂, hd, -, htube, hxy⟩⟩, -⟩
      · exact (OnePoint.coe_ne_infty _ hd).elim
      · rw [OnePoint.coe_eq_coe] at hd
        subst hd
        exact ⟨L₁, L₂, (h.hasSurgeryEnd_iff hg).2 htube, hxy⟩

end Published2.Links.HyperbolicStructures

end
