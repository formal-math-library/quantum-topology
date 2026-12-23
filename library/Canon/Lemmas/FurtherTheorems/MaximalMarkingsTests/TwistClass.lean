/-
The action of any left-handed twist of the one-holed torus on the classes of loops.
-/
import Canon.Lemmas.BordismPresentation.Markings.Lego.BoundaryParallel
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.QuarterTurn
import Canon.Lemmas.FurtherTheory.TorusAction.Twist

/-!
# Twists on the classes of loops

A left-handed twist about an essential curve of class `k` in the one-holed torus takes the class
`x` to `x + (x ∧ k) k`, where `x ∧ k` is the determinant of the two.

## Main results

* `FurtherTheorems.MaximalMarkings.OneHoledTorus.disjoint_boundary_of_isLeftDehnTwist`: a curve with a
  Dehn twist lies in the interior.
* `FurtherTheorems.MaximalMarkings.OneHoledTorus.torusClass_leftTwist`: the action.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Function Surface BordismPresentation.OneHoledTorus

noncomputable section

namespace FurtherTheorems.MaximalMarkings.OneHoledTorus

/-- A curve with a Dehn twist lies in the interior of the surface. -/
theorem disjoint_boundary_of_isLeftDehnTwist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
    (hE : Module.finrank ℝ E = 2) {o : Manifold.Orientation I S} {P c : Set S} {φ : HomeoMod o P}
    (h : IsLeftDehnTwist o c φ) : Disjoint c (I.boundary S) := by
  obtain ⟨a, F, f, c₀, -, hf, rfl, -⟩ := h
  obtain ⟨e, -, he, -, -, -, rfl, -, -, -⟩ := hf
  let A : Circle × ℝ → S := fun p => (a : S ≃ₜ S) (e (p.1, projIcc 0 1 zero_le_one p.2))
  have hAc : Continuous A := (a : S ≃ₜ S).continuous.comp
    (he.continuous.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)))
  have hAi : InjOn A (univ ×ˢ Ioo 0 1) := fun p hp q hq h => by
    have h' := he.injective ((a : S ≃ₜ S).injective h)
    have h2 := congrArg (fun r : Circle × Icc (0 : ℝ) 1 => (r.2 : ℝ)) h'
    simp only [projIcc_of_mem _ (Ioo_subset_Icc_self hp.2),
      projIcc_of_mem _ (Ioo_subset_Icc_self hq.2)] at h2
    exact Prod.ext (congrArg (fun r : Circle × Icc (0 : ℝ) 1 => r.1) h') h2
  refine disjoint_compl_left.mono_left ((image_subset_iff.2 ?_).trans
    (BordismPresentation.Markings.isOpen_cylinder_image (I := I) hE
      (isOpen_univ.prod isOpen_Ioo) hAc.continuousOn hAi).2)
  rintro _ ⟨⟨z, t⟩, ht, rfl⟩
  refine ⟨(z, 1 / 2), ⟨mem_univ _, by norm_num, by norm_num⟩, ?_⟩
  show (a : S ≃ₜ S) (e (z, projIcc 0 1 zero_le_one (1 / 2))) = _
  rw [show projIcc (0 : ℝ) 1 zero_le_one (1 / 2) = t from Subtype.ext
    ((congrArg Subtype.val (projIcc_of_mem _ ⟨by norm_num, by norm_num⟩)).trans ht.symm)]

/-- The action on classes of a member of the homeomorphism group is that of its extension to the
torus. -/
theorem torusClass_comp_eq_loopMatrix (h : homeoGroup orientation (∅ : Set Body))
    (γ : C(Circle, Body)) : torusClass (((h : Body ≃ₜ Body) : C(Body, Body)).comp γ) =
      Torus.loopMatrix (extend h : Circle × Circle ≃ₜ Circle × Circle) *ᵥ torusClass γ :=
  (congrArg Torus.loopClass (ContinuousMap.ext fun z => (extendFun_toTorus h (γ z)).symm)).trans
    (Torus.loopClass_comp _ _)

/-- The extension to the torus has determinant one. -/
theorem det_loopMatrix_extend (h : homeoGroup orientation (∅ : Set Body)) :
    (Torus.loopMatrix (extend h : Circle × Circle ≃ₜ Circle × Circle)).det = 1 := by
  refine Torus.homeomorphPreserves_iff.1 (homeomorphPreserves_of_eventuallyEq (x₁ := 1)
    contMDiff_id (Manifold.Orientation.preservesAt_id _ _) ?_)
  filter_upwards [(continuous_level.comp continuous_coords).continuousAt.eventually
    (eventually_lt_nhds (show level (coords 1) < 0 by norm_num [level, coords]))] with p hp
  exact extendFun_of_neg h hp

/-- An essential simple closed curve of the torus goes to `Circle × {1}` under a homeomorphism of
determinant one. -/
theorem exists_homeomorph_loopFst {β : C(Circle, Circle × Circle)} (hβ : Injective β)
    (h0 : Torus.loopClass β ≠ 0) : ∃ K : Circle × Circle ≃ₜ Circle × Circle,
      (Torus.loopMatrix K).det = 1 ∧ ∀ z, K (β z) = (z, 1) := by
  obtain ⟨k, hk⟩ := Jordan.exists_homeomorph_torus_meridian β.continuous hβ
    fun hn => h0 (Torus.loopClass_eq_zero_iff.2 hn)
  have hk' : ∀ z, k.symm (β z) = (z, 1) := fun z => k.symm_apply_eq.2 (hk z).symm
  rcases Torus.det_loopMatrix_homeomorph k.symm with h1 | h1
  · exact ⟨k.symm, h1, hk'⟩
  · refine ⟨k.symm.trans ((Homeomorph.refl Circle).prodCongr (Homeomorph.inv Circle)), ?_,
      fun z => ?_⟩
    · rw [Torus.loopMatrix_trans, Matrix.det_mul, h1, Torus.loopMatrix_reflection]
      simp
    · show (Homeomorph.refl Circle).prodCongr (Homeomorph.inv Circle) (k.symm (β z)) = _
      rw [hk']
      exact Prod.ext rfl inv_one

/-- **The action of a left-handed twist** about an essential curve. -/
theorem torusClass_leftTwist {β : C(Circle, Body)} (hβ : Injective β) (h0 : torusClass β ≠ 0)
    {t : homeoGroup orientation (∅ : Set Body)}
    (ht : IsLeftDehnTwist orientation (range β) (HomeoMod.mk t)) (γ : C(Circle, Body)) :
    torusClass (((t : Body ≃ₜ Body) : C(Body, Body)).comp γ) = torusClass γ +
      (torusClass γ 0 * torusClass β 1 - torusClass γ 1 * torusClass β 0) • torusClass β := by
  obtain ⟨K, hK, hKβ⟩ := exists_homeomorph_loopFst (β := inclusion.comp β)
    (injective_toTorus.comp hβ) h0
  obtain ⟨h, f, f', c₀, hff, hpos, hhc, hmk⟩ := ht
  obtain ⟨e, fe, hemb, hsm, hor, -, hcore, hfe, hfo, hmkfe⟩ := hpos
  let i := Subgroup.inclusion (diffeoGroup_le_homeoGroup (o := orientation) (∅ : Set Body))
  have hiso : (QuotientGroup.mk (i fe) : HomeoMod orientation (∅ : Set Body)) =
      (QuotientGroup.mk f)⁻¹ := by
    have hf : i f'⁻¹ = f⁻¹ := by
      rw [map_inv]
      exact congrArg _ (Subtype.ext hff)
    rw [← QuotientGroup.mk_inv, ← hf]
    refine HomeoMod.mk_eq_mk_iff.2 ?_
    obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1
      (SmoothIsotopicThrough.isotopicThrough (Mod.mk_eq_mk_iff.1 hmkfe))
    exact Homeomorph.isotopicThrough_iff.2 ⟨F, h0, h1, fun u => (hF u).imp fun _ hk =>
      ⟨diffeoGroup_le_homeoGroup (o := orientation) ∅ hk.1, hk.2⟩⟩
  -- the inverse of the twist is the twist of a band carried along by `h`
  set m := h * i fe * h⁻¹ with hm
  have htm : (QuotientGroup.mk t : HomeoMod orientation (∅ : Set Body)) =
      QuotientGroup.mk m⁻¹ := by
    refine Eq.trans hmk.symm ?_
    rw [hm, QuotientGroup.mk_inv, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_mul, hiso, QuotientGroup.mk_inv]
    group
  have key := Torus.loopMatrix_of_homeomorph_twist (h := (extend h).trans K) (f := extend (i fe))
    (e := toTorus ∘ e) (by rw [Torus.loopMatrix_trans, Matrix.det_mul, hK, det_loopMatrix_extend,
      one_mul]) (contMDiff_toTorus.comp hsm) (injective_toTorus.comp hemb.injective)
    (fun p => (preserves_toTorus (e p)).comp (hor p)
      ((contMDiff_toTorus _).mdifferentiableAt (by simp)) ((hsm p).mdifferentiableAt (by simp)))
    ?_ (fun p => ?_) fun x hx => ?_
  · rw [Torus.loopMatrix_trans] at key
    have hN : Torus.loopMatrix K *ᵥ torusClass β = ![1, 0] := by
      rw [← Torus.loopClass_loopFst]
      exact (Torus.loopClass_comp _ _).symm.trans
        (congrArg Torus.loopClass (ContinuousMap.ext hKβ))
    set δ := (((h⁻¹ * m⁻¹ : homeoGroup orientation (∅ : Set Body)) : Body ≃ₜ Body) :
      C(Body, Body)).comp γ with hδ
    have hy : torusClass (((t : Body ≃ₜ Body) : C(Body, Body)).comp γ) =
        Torus.loopMatrix (extend h : Circle × Circle ≃ₜ Circle × Circle) *ᵥ torusClass δ := by
      rw [torusClass_eq_of_mk_eq htm, ← torusClass_comp_eq_loopMatrix]
      exact congrArg torusClass (ContinuousMap.ext fun z =>
        ((h : Body ≃ₜ Body).apply_symm_apply _).symm)
    have hx : torusClass γ = Torus.loopMatrix (extend h : Circle × Circle ≃ₜ Circle × Circle) *ᵥ
        (Torus.loopMatrix (extend (i fe) : Circle × Circle ≃ₜ Circle × Circle) *ᵥ
          torusClass δ) := by
      rw [← torusClass_comp_eq_loopMatrix, ← torusClass_comp_eq_loopMatrix]
      refine congrArg torusClass (ContinuousMap.ext fun z => ?_)
      show γ z = ((h * i fe * (h⁻¹ * m⁻¹) : homeoGroup orientation (∅ : Set Body)) :
        Body ≃ₜ Body) (γ z)
      rw [show h * i fe * (h⁻¹ * m⁻¹) = 1 by rw [hm]; group]
      rfl
    have hxy : Torus.loopMatrix K *ᵥ torusClass γ = !![1, 1; 0, 1] *ᵥ (Torus.loopMatrix K *ᵥ
        torusClass (((t : Body ≃ₜ Body) : C(Body, Body)).comp γ)) := by
      rw [hy, hx, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, key, Matrix.mul_assoc]
    rw [Matrix.det_fin_two] at hK
    have k0 := congrFun hN 0
    have k1 := congrFun hN 1
    have e0 := congrFun hxy 0
    have e1 := congrFun hxy 1
    generalize torusClass (((t : Body ≃ₜ Body) : C(Body, Body)).comp γ) = y at *
    generalize Torus.loopMatrix K = N at *
    generalize torusClass γ = x at *
    generalize torusClass β = k at *
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, zero_mul,
      zero_add] at k0 k1 e0 e1
    have hk0 : k 0 = N 1 1 := by linear_combination N 1 1 * k0 - N 0 1 * k1 - k 0 * hK
    have hk1 : k 1 = -N 1 0 := by linear_combination N 0 0 * k1 - N 1 0 * k0 - k 1 * hK
    ext j
    fin_cases j
    · show y 0 = x 0 + (x 0 * k 1 - x 1 * k 0) * k 0
      rw [hk0, hk1]
      linear_combination (-N 1 1) * e0 + (N 0 1 + N 1 1) * e1 - (y 0 - x 0) * hK
    · show y 1 = x 1 + (x 0 * k 1 - x 1 * k 0) * k 1
      rw [hk0, hk1]
      linear_combination N 1 0 * e0 - (N 0 0 + N 1 0) * e1 - (y 1 - x 1) * hK
  · rw [image_comp, hcore]
    have hKh : ∀ x, (extend h).trans K (toTorus x) = K (toTorus ((h : Body ≃ₜ Body) x)) := fun x =>
      congrArg K (extendFun_toTorus h x)
    rw [image_image, image_congr fun x _ => hKh x, ← image_image (fun x => K (toTorus x)), hhc,
      ← range_comp]
    exact congrArg range (funext hKβ)
  · show extendFun (i fe) (toTorus (e p)) = _
    rw [extendFun_toTorus]
    exact congrArg toTorus (hfe p)
  · show extendFun (i fe) x = x
    rcases lt_or_ge (level (coords x)) 0 with hl | hl
    · exact extendFun_of_neg _ hl
    · rw [← toTorus_ofTorus hl, extendFun_toTorus]
      exact congrArg toTorus (hfo _ fun ⟨p, hp⟩ => hx ⟨p, (congrArg toTorus hp).trans
        (toTorus_ofTorus hl)⟩)

end FurtherTheorems.MaximalMarkings.OneHoledTorus
