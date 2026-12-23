/-
The Chern classes of the tangent lines at the marks.
-/
import Canon.Lemmas.FurtherTheory.DeligneMumford.Data
import Canon.Lemmas.GromovWitten.CurveBundle.EulerMap
import Canon.Lemmas.GromovWitten.Orbibundle.AtBasic
import Canon.Lemmas.GromovWitten.Tangent.Basic
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.SmallSimplex
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.Germ
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Multiplicity.PsiComparison

/-!
# The Chern classes of the tangent lines

On stable curves with a further mark near the mark `i` a coordinate of this mark, with values in
the tangent lines at `i`, pulls the Thom cocycle of the tangent lines back to a cocycle supported on
the section at `i`.  By its values on the smooth curves it is the class of the section, so that the
first Chern class of the tangent lines is minus the cotangent line class.

## Main definitions

* `GromovWitten.IsTangentCoordinate`: a coordinate of the last mark near the mark `i`.

## Main results

* `GromovWitten.psi_eq_neg_cohomologyTransport`: `ψ_i` from a map to any space.
* `GromovWitten.IsTangentCoordinate.eulerPolynomial_tangentBundle`: the Euler class `X - ψ_i`.
-/

open Set Filter Topology Metric AlgebraicTopology CategoryTheory Simplicial Opposite Polynomial
open StableMappingClass StableMappingClass.Moduli StableMappingClass.Recon ModuliIntersectionData
open FurtherTheory.DeligneMumford (data psi pointSection existsUnique_forget existsUnique_integral
  isDeligneMumford_data pointSection_apply psiClass_data relabel_eq glueSep_eq)
open scoped Manifold ContDiff

universe u v

noncomputable section

namespace GromovWitten

open StableNodalCurve (Moduli)

/-- A Thom cocycle is a cocycle. -/
theorem Orbibundle.IsThomCocycle.mem {D r : ℕ} {B : Type u} [TopologicalSpace B]
    {chart : B → OrbifoldChart D B} {w : Fin r → ℕ} {E : Orbibundle chart w}
    {τ : singularCochain E.Total ℂ (2 * r)} (hτ : E.IsThomCocycle τ) :
    τ ∈ singularCocyclesB ℂ E.Total ℂ (2 * r) :=
  mem_singularCocycles_iff.2 (isVanishingOn_univ_iff.1 hτ.isRelCocycleOn.2)

/-- **The value of a Thom cocycle on small discs** in the fibre over the centre of a chart. -/
theorem Orbibundle.IsThomCocycle.eventually_disc_eq_one {D : ℕ} {B : Type u} [TopologicalSpace B]
    {chart : B → OrbifoldChart D B} {w : Fin 1 → ℕ} {E : Orbibundle chart w}
    {τ : singularCochain E.Total ℂ 2} (hτ : E.IsThomCocycle τ) (b : B) {l : ℂ → ℂ}
    (hl : HasDegreeOneAt l 0) {α : Fin 3 → ℂ} (hαp : IsPositiveTriangle α) (hα : ∀ i, ‖α i‖ < 1) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ σ,
      IsDisc (fun z => (E.chartAt b).toFun (0, fun _ => l (ρ * z))) α σ → τ σ = 1 := by
  obtain ⟨r, hr, H, M, hHc, hHe, hHz⟩ := hl
  have hM : ∀ᶠ ρ : ℝ in 𝓝 0, ∀ j, ‖M (ρ * α j)‖ < 1 := eventually_all.2 fun j =>
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_lt_const one_pos
  filter_upwards [Ioo_mem_nhdsGT hr, hM.filter_mono nhdsWithin_le_nhds] with ρ hρ hMρ σ hσ
  have hρ0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.1.ne'
  have hρr : ∀ z : ℂ, ‖z‖ < 1 → (ρ : ℂ) * z ∈ closedBall (0 : ℂ) r := fun z hz => by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.1.le]
    exact (mul_le_of_le_one_right hρ.1.le hz.le).trans hρ.2.le
  let F : unitInterval → ℂ → E.Total := fun s z =>
    (E.chartAt b).toFun (0, fun _ => H (s, ρ * z))
  have hF : ContinuousOn (Function.uncurry F) (univ ×ˢ ball 0 1) :=
    (E.chartAt b).continuousOn.comp (continuousOn_const.prodMk (continuousOn_pi.2 fun _ =>
      hHc.comp (by fun_prop) fun q hq => ⟨q.1.2, hρr _ (mem_ball_zero_iff.1 hq.2)⟩))
      fun _ _ => ⟨(E.chartAt b).zero_mem, mem_univ _⟩
  obtain ⟨σ', hσ'⟩ := exists_isDisc (f := F 1) hα
    (hF.comp (f := fun z => (1, z)) (by fun_prop) fun z hz => ⟨mem_univ _, hz⟩)
  refine (hσ.value_eq_of_family hσ' hαp hα hτ.isRelCocycleOn hF (fun s z hz h => ?_)
    (fun z hz => ?_) fun _ _ => rfl).trans
    (hτ.apply_eq_one b (fun j _ => M (ρ * α j)) ?_ σ' fun t => ?_)
  · have h1 := hHz s s.2 _ (hρr z hz)
      (congrFun ((E.toFun_mem_range_zero (E.chartAt b).zero_mem).1 h) 0)
    exact (mul_eq_zero.1 h1).resolve_left hρ0
  · exact congrArg (fun y => (E.chartAt b).toFun (0, fun _ => y)) (hHe _ (hρr z hz)).1
  · exact isPositiveSimplexAtZero_comp (isPositiveSimplexAtZero_triangle hαp hα)
      ((ContinuousLinearEquiv.smulLeft (Units.mk0 (ρ : ℂ) hρ0)).trans
        (ContinuousLinearEquiv.piCongrRight fun _ => M)) fun j =>
      mem_ball_zero_iff.2 ((pi_norm_lt_iff one_pos).2 fun _ => hMρ j)
  · rw [hσ' t]
    refine congrArg (fun y => (E.chartAt b).toFun (0, y)) (funext fun _ => ?_)
    change H (1, ρ * _) = _
    rw [(hHe _ (hρr _ (norm_affine_triangle_lt_one hα t))).2, sub_zero]
    simp only [SingularSimplex.affine_apply, Finset.mul_sum, mul_smul_comm, map_sum,
      Finset.sum_apply, Pi.smul_apply]
    exact Finset.sum_congr rfl fun j _ => (M : ℂ →L[ℂ] ℂ).map_smul_of_tower (t j) _

variable {g m : ℕ}

/-- Forgetting the last mark. -/
theorem forget_data_apply {n : ℕ} (h : 2 < 2 * g + n) (x : Moduli g (n + 1)) :
    data.forget h x = forgetClass h x :=
  DFunLike.congr_fun ((existsUnique_forget h).unique
    (y₂ := ⟨forgetClass h, continuous_forgetClass_moduli h⟩)
    (existsUnique_forget h).choose_spec.1 fun _ _ => forgetClass_eq h) x

/-- The section at a mark, by the intersection data. -/
theorem sectionMap_data (i : Fin (m + 1)) (pt : Moduli 0 3) :
    sectionMap data (g := g) i pt = pointSection i :=
  ContinuousMap.ext fun x => (pointSection_apply i pt x).symm

/-- The section at a mark, by the maps of stable curves. -/
theorem pointSection_eq_moduliSection (i : Fin (m + 1)) (pt : Moduli 0 3) (x : Moduli g (m + 1)) :
    pointSection i x = moduliSection g i pt x := by
  rw [pointSection_apply i pt, relabel_eq, glueSep_eq, relabel_eq]
  rfl

/-- **The class `ψ_i` from a map of the curves with a further mark** near the mark `i` to a space
with a cocycle supported on a section.  The map goes to this section on the section at `i` alone,
and the cocycle has the value one on small discs across it on the smooth curves. -/
theorem psi_eq_neg_cohomologyTransport {Z : Type v} [TopologicalSpace Z]
    (hg : 2 < 2 * g + (m + 1)) {i : Fin (m + 1)} {zero : C(Moduli g (m + 1), Z)}
    {τ : singularCocyclesB ℂ Z ℂ 2} (hτ : IsVanishingOn τ.1 (range zero)ᶜ)
    {N : Set (Moduli g (m + 2))} {Ψ : Moduli g (m + 2) → Z} (hN : IsOpen N) (hΨ : ContinuousOn Ψ N)
    (hsec : ∀ x, pointSection i x ∈ N) (hzero : ∀ x, Ψ (pointSection i x) = zero x)
    (hrange : ∀ x ∈ N, Ψ x ∈ range zero → x ∈ range (pointSection i))
    (hdisc : ∀ C : StableNodalCurve g (m + 1), C.nodes = 0 →
      ∃ ξ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.carrier, C.mark i ∈ ξ.source ∧ ξ (C.mark i) = 0 ∧
        ∀ α : Fin 3 → ℂ, IsPositiveTriangle α → (∀ i, ‖α i‖ < 1) → ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ σ,
          IsDisc (fun z => Ψ (extraMarkClass C (ξ.symm (ρ * z)))) α σ → τ.1 σ = 1) :
    psi i = -ComplexCohomology.of 2 (cohomologyTransport ℂ zero 2 (Submodule.Quotient.mk τ)) := by
  have := compactSpace_moduli g (m + 1)
  have := t2Space g (m + 2)
  have hM := isDeligneMumford_data
  obtain ⟨P, -⟩ := exists_threePointedSphere
  have hs := sectionMap_data (g := g) i (.mk P)
  have hK : IsClosed (range (pointSection (g := g) i)) :=
    (isCompact_range (pointSection i).continuous).isClosed
  -- the cocycle on the universal curve
  let q : C(N, Z) := ⟨N.domRestrict Ψ, continuousOn_iff_continuous_domRestrict.1 hΨ⟩
  obtain ⟨d, hd, hdK, hdq⟩ := exists_cocycle_off hN hK q (Z := range zero)
    (fun x hx h => hx (hrange x x.2 h)) (τ := τ.1)
    ⟨hτ.mono fun x hx => hx.2, by rw [mem_singularCocycles_iff.1 τ.2]; exact isVanishingOn_zero _ _⟩
  have hcover : N ∪ (range (pointSection (g := g) i))ᶜ = univ := eq_univ_of_forall fun x =>
    (em (x ∈ range (pointSection i))).imp (fun ⟨y, hy⟩ => hy ▸ hsec y) id
  rw [hcover] at hd
  let T : singularCocyclesB ℂ (Moduli g (m + 2)) ℂ 2 :=
    ⟨d, mem_singularCocycles_iff.2 (isVanishingOn_univ_iff.1 hd.2)⟩
  have hT : IsRelCocycleOn (range (sectionMap data (g := g) i (.mk P))) univ T.1 := by
    rw [hs]
    exact ⟨hdK.mono fun x hx => hx.2, hd.2⟩
  obtain ⟨D, hD, hψ⟩ := exists_sectionClass hM hg i (.mk P)
  obtain ⟨μ, hμ⟩ := exists_isPushforward_forget_smul_one hM hg (Submodule.Quotient.mk T)
  have hTD := eq_smul_sectionClass hM hg i (.mk P) hD hT hμ
  have hval : ∀ σ : (TopCat.toSSet.obj (TopCat.of (Moduli g (m + 2)))) _⦋2⦌,
      (∀ t, SingularSimplex.toMap σ t ∈ N) → ∀ σ' : (TopCat.toSSet.obj (TopCat.of Z)) _⦋2⦌,
        (∀ t, SingularSimplex.toMap σ' t = Ψ (SingularSimplex.toMap σ t)) → T.1 σ = τ.1 σ' :=
    fun σ hσ σ' h => by
      rw [← singularSimplexMap_restrictSimplex σ hσ]
      refine (congrFun hdq (restrictSimplex σ hσ)).trans
        (congrArg τ.1 (SingularSimplex.ext_toMap fun t => ?_))
      rw [SingularSimplex.toMap_ofMap, h]
      exact congrArg Ψ (toMap_restrictSimplex σ hσ t)
  have hμ1 : μ = 1 := by
    obtain ⟨x₀⟩ := nonempty_moduli hg
    obtain ⟨B, hB, -⟩ := exists_localFamily_mem hg rfl isOpen_univ ⟨x₀, mem_univ _⟩
    obtain ⟨ξ, hξ, hξm, hξ0, hξd⟩ := hdisc (B.curve (ballCentre _)) (B.nodes_eq _)
    obtain ⟨α, hαp, hαmem⟩ := exists_triangle_mem (1 : ℂ) isOpen_ball
      (mem_ball_self (x := (0 : ℂ)) one_pos)
    have hα : ∀ l, ‖α l‖ < 1 := fun l => mem_ball_zero_iff.1 (by simpa using hαmem l)
    obtain ⟨ρ, ⟨σ, hσ, hσN, -, hv⟩, hρ⟩ := ((eventually_markDisc hM hg rfl
      (e := fun _ _ => .refl _) (fun _ _ => forget_data_apply) (fun _ _ i pt x =>
        (DFunLike.congr_fun (sectionMap_data i pt) x).trans (pointSection_eq_moduliSection i pt x))
      (fun g n _ => (existsUnique_integral g n).choose_spec.1.2) B hB i (.mk P) hξ hξm hξ0 hαp hα
      hN (hs ▸ hsec _)).and (hξd α hαp hα)).exists
    have hσN' := (mem_singularChainsIn_iff _).1 hσN σ (by simp)
    have h1 : ∀ t, SingularSimplex.toMap (SingularSimplex.ofMap (q.comp (SingularSimplex.toMap
        (restrictSimplex σ hσN')))) t = Ψ (SingularSimplex.toMap σ t) := fun t => by
      rw [SingularSimplex.toMap_ofMap]
      exact congrArg Ψ (toMap_restrictSimplex σ hσN' t)
    rw [← hv T μ hT hμ, hval σ hσN' _ h1]
    exact hρ _ fun t => (h1 t).trans (congrArg Ψ (hσ t))
  rw [← psiClass_data, hψ, ← one_smul ℂ D, ← hμ1, ← hTD, hs]
  refine congrArg Neg.neg ((singularCohomologyRingMap_of ℂ _ 2 _).trans
    (congrArg (ComplexCohomology.of 2) (congrArg Submodule.Quotient.mk
      (Subtype.ext (funext fun σ => hval _ (fun t => hsec _) _ fun t => ?_)))))
  rw [SingularSimplex.toMap_ofMap]
  exact (hzero _).symm

/-- Every vector of a fibre lies in the chart at its curve. -/
theorem CurveBundle.exists_chartAt_eq {n r : ℕ} {w : Fin r → ℕ} (V : CurveBundle g n w)
    (hw : ∀ i, 0 < w i) (hg : 2 < 2 * g + n) (C : StableNodalCurve g n) :
    ∃ A : V.fibre C ≃ₗ[ℂ] (Fin r → ℂ), ∀ v,
      ((V.orbibundle hw hg).chartAt (.mk C)).toFun (0, A v) = CurveBundle.Total.mk v := by
  let b : Moduli g n := .mk C
  obtain ⟨-, A, -, hA⟩ := (V.exists_orbibundleChart (curveChart hg b)).choose_spec 0
    (V.exists_orbibundleChart (curveChart hg b)).choose.zero_mem
  obtain ⟨e, he⟩ := mk_eq_mk_iff.1 (((isOrbifoldAtlas_curveAtlas hg).apply_zero b).symm.trans
    ((curveChart hg b).apply_eq 0 (curveAtlas hg b).zero_mem))
  refine ⟨(V.map e he).trans ((V.frame _ _ _).trans A.toLinearEquiv), fun v => (hA _).trans
    (CurveBundle.Total.mk_eq_mk_iff.2 ⟨_, he.symm, ?_⟩)⟩
  change V.map _ he.symm ((V.frame _ _ _).symm (A.symm (A (V.frame _ _ _ (V.map e he v))))) = v
  rw [ContinuousLinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, V.map_symm_map]

variable {i : Fin (m + 1)}

/-- A **tangential coordinate** of the last mark near the section at the mark `i`: it takes values
in the tangent lines at this mark, vanishes on the section alone, and has on every smooth curve a
simple zero at the mark. -/
structure IsTangentCoordinate (i : Fin (m + 1)) (N : Set (Moduli g (m + 2)))
    (Ψ : Moduli g (m + 2) → (tangentBundle (g := g) i).Total) : Prop where
  isOpen : IsOpen N
  continuousOn : ContinuousOn Ψ N
  section_mem : ∀ x, pointSection i x ∈ N
  apply_section : ∀ x, Ψ (pointSection i x) = (tangentBundle i).zeroSection x
  mem_range : ∀ x ∈ N, Ψ x ∈ range (tangentBundle i).zeroSection → x ∈ range (pointSection i)
  hasDegreeOneAt : ∀ C : StableNodalCurve g (m + 1), C.nodes = 0 →
    ∃ ξ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.carrier, C.mark i ∈ ξ.source ∧ ξ (C.mark i) = 0 ∧
      ∃ l : ℂ → ℂ, HasDegreeOneAt l 0 ∧ ∀ᶠ z in 𝓝 0, Ψ (extraMarkClass C (ξ.symm z)) =
        CurveBundle.Total.mk (V := tangentBundle i) (C := C) (l z)

/-- **The first Chern class of the tangent lines.** -/
theorem IsTangentCoordinate.eulerPolynomial_tangentBundle {N : Set (Moduli g (m + 2))}
    {Ψ : Moduli g (m + 2) → (tangentBundle (g := g) i).Total} (h : IsTangentCoordinate i N Ψ)
    (hg : 2 < 2 * g + (m + 1)) :
    (tangentBundle i).eulerPolynomial (fun _ => one_pos) hg = X - C (psi i) := by
  have := nonempty_moduli hg
  have : Nonempty (SmallModuli g (m + 1)) := (toSmallModuli g (m + 1)).symm.nonempty
  rw [CurveBundle.eulerPolynomial_eq (m := 0) finOneEquiv]
  set V := (tangentBundle (g := g) i).reindex finOneEquiv
  let E := V.smallOrbibundle (fun _ => one_pos) hg
  let j : (tangentBundle i).Total ≃ₜ E.Total := ((tangentBundle i).reindexHomeomorph _).trans
    (V.smallHomeomorph (fun _ => one_pos) hg)
  let z : C(Moduli g (m + 1), SmallModuli g (m + 1)) := toSmallModuli g (m + 1)
  let τ : singularCocyclesB ℂ E.Total ℂ 2 := ⟨E.thomCocycle.1, E.isThomCocycle_thomCocycle.mem⟩
  have hcoeff : cohomologyRingTransport ℂ z (E.eulerPolynomial.coeff 0) = ComplexCohomology.of 2
      (cohomologyTransport ℂ (E.zero.comp z) 2 (Submodule.Quotient.mk τ)) := by
    rw [E.coeff_zero_eulerPolynomial]
    refine (cohomologyRingTransport_of z _ _).trans (congrArg (ComplexCohomology.of 2) ?_)
    refine Eq.trans ?_ (cohomologyTransport_cohomologyTransport E.zero z _)
    rw [cohomologyTransport_eq_map E.zero]
    rfl
  have hz : ∀ x, E.zero (z x) = j ((tangentBundle i).zeroSection x) := fun x => by
    obtain ⟨C, rfl⟩ := exists_mk_eq x
    exact congrArg (fun y => V.smallHomeomorph (fun _ => one_pos) hg (V.zeroSection y))
      ((toSmallModuli g (m + 1)).symm_apply_apply _)
  have hpsi := psi_eq_neg_cohomologyTransport hg (i := i) (zero := E.zero.comp z) (τ := τ)
    (Ψ := fun x => j (Ψ x)) ?_ h.isOpen (j.continuous.comp_continuousOn h.continuousOn)
      h.section_mem (fun x => (congrArg j (h.apply_section x)).trans (hz x).symm) ?_ ?_
  · have h1 : E.eulerPolynomial.coeff 1 = 1 := by
      refine E.coeff_eulerPolynomial.trans ?_
      simp
    change E.eulerPolynomial.map (cohomologyRingTransport ℂ z).toRingHom = _
    rw [eq_X_add_C_of_natDegree_le_one E.natDegree_eulerPolynomial_le, h1, hpsi]
    simp [hcoeff]
  · refine E.isThomCocycle_thomCocycle.isRelCocycleOn.1.mono fun x hx => ⟨mem_univ x, ?_⟩
    rintro ⟨y, rfl⟩
    exact hx ⟨(toSmallModuli g (m + 1)).symm y,
      congrArg E.zero ((toSmallModuli g (m + 1)).apply_symm_apply y)⟩
  · rintro x hx ⟨y, hy⟩
    exact h.mem_range x hx ⟨y, j.injective ((hz y).symm.trans hy)⟩
  · intro C hC
    obtain ⟨ξ, hξ, hm, h0, l, hl, hΨ⟩ := h.hasDegreeOneAt C hC
    refine ⟨ξ, hξ, hm, h0, fun α hαp hα => ?_⟩
    obtain ⟨A, hA⟩ := V.exists_chartAt_eq (fun _ => one_pos) hg C
    let B : ℂ ≃ₗ[ℂ] ℂ := A.trans (LinearEquiv.funUnique (Fin 1) ℂ ℂ)
    have hB : ∀ v : ℂ, (E.chartAt (z (.mk C))).toFun (0, fun _ => B v) =
        j (CurveBundle.Total.mk (V := tangentBundle i) (C := C) v) := fun v =>
      (congrArg (fun y => V.smallHomeomorph (fun _ => one_pos) hg
        (((V.orbibundle (fun _ => one_pos) hg).chartAt y).toFun (0, fun _ => B v)))
        ((toSmallModuli g (m + 1)).symm_apply_apply _)).trans (congrArg _
          ((congrArg (fun y => ((V.orbibundle (fun _ => one_pos) hg).chartAt _).toFun (0, y))
            (funext fun k => congrArg (A v) (Subsingleton.elim _ k))).trans (hA v)))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hΨ
    filter_upwards [E.isThomCocycle_thomCocycle.eventually_disc_eq_one (z (.mk C))
      (l := fun z => B (l z)) (.of_comp B.symm.toContinuousLinearEquiv (by simpa using hl)) hαp hα,
      Ioo_mem_nhdsGT hε] with ρ hρ hρε σ hσ
    refine hρ σ fun t => (hσ t).trans ((congrArg j (hball _ ?_)).trans (hB _).symm)
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρε.1.le]
    exact (mul_lt_of_lt_one_right hρε.1 (norm_affine_triangle_lt_one hα t)).trans hρε.2

end GromovWitten
