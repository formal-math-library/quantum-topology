/-
Two upright coupons side by side below one cap.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Loop.StraightCoupon
import Canon.Lemmas.LatticeConjectures.Skein.Loop.CurvesDiagram
import Canon.Lemmas.LatticeConjectures.Skein.Loop.NestedCaps
import Canon.Lemmas.LatticeConjectures.Skein.Loop.UprightDiagram
import Canon.Lemmas.RibbonGraph.PlanarDrawing
import Canon.Lemmas.Skein.SLnCounit.ValuesJuxtapose

/-!
# Two coupons below a cap

An upright coupon stands on each half of the bottom face of the cube, in the plane of the centres,
over straight legs from the points of the bottom, and one ribbon with one maximum of the height
joins the top bases of the two coupons. The diagram is the juxtaposition of the two coupons below
a cap, up to a change of heights, so that its value is the product of the colours of the coupons
followed by the cap.

## Main results

* `LatticeConjectures.Skein.exists_cutCoupon`: a coupon on one half of the bottom, up to a cut.
* `LatticeConjectures.Skein.exists_cutCap`: the cap over the cut.
* `LatticeConjectures.Skein.exists_fusedCap`: the two coupons below the cap, their figure and
  their value.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace LatticeConjectures.Skein

open RibbonGraphB Autonomous Autonomous.WordCat LatticeConjectures.Modular
open TangleB.RibbonCat (signedObj)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The comparison of the row of two single points with the product of their letters. -/
theorem evalObjTensor_comp_evalObjIso_pair {P₀ P₁ : Boundary V}
    {a₀ a₁ : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool} (h₀ : P₀.pts = {a₀}) (h₁ : P₁.pts = {a₁})
    (e : Autonomous.listObj signedObj (P₀.tensor P₁).colWord =
      signedObj (a₀.2.2.1, a₀.2.2.2) ⊗ (signedObj (a₁.2.2.1, a₁.2.2.2) ⊗ 𝟙_ V)) :
    (Boundary.evalObjTensor P₀ P₁).hom ≫ (P₀.tensor P₁).evalObjIso.hom ≫ eqToHom e =
      (eqToHom ((Boundary.evalObj_of_pts_eq_singleton' h₀).trans (Boundary.ptObj_eq_signedObj a₀))
          ⊗ₘ eqToHom ((Boundary.evalObj_of_pts_eq_singleton' h₁).trans
            (Boundary.ptObj_eq_signedObj a₁))) ≫
        signedObj (a₀.2.2.1, a₀.2.2.2) ◁ (ρ_ (signedObj (a₁.2.2.1, a₁.2.2.2))).inv := by
  have key : ∀ {T Q₀ Q₁ : V} {l₀ l₁ L : List (V × Bool)} {x y : V × Bool}
      (e₀ : l₀ = [x]) (e₁ : l₁ = [y]) (eL : L = l₀ ++ l₁)
      (e : Autonomous.listObj signedObj L = signedObj x ⊗ (signedObj y ⊗ 𝟙_ V))
      (t : Q₀ ⊗ Q₁ ⟶ T) (E : T ⟶ Autonomous.listObj signedObj L)
      (E₀ : Q₀ ⟶ Autonomous.listObj signedObj l₀) (E₁ : Q₁ ⟶ Autonomous.listObj signedObj l₁)
      (i₀ : Q₀ ⟶ signedObj x) (i₁ : Q₁ ⟶ signedObj y),
      t ≫ E ≫ (Autonomous.castIso signedObj eL).hom ≫ (Autonomous.appIso signedObj l₀ l₁).hom =
        E₀ ⊗ₘ E₁ →
      E₀ ≫ (Autonomous.castIso signedObj e₀).hom = i₀ ≫ (ρ_ _).inv →
      E₁ ≫ (Autonomous.castIso signedObj e₁).hom = i₁ ≫ (ρ_ _).inv →
      t ≫ E ≫ eqToHom e = (i₀ ⊗ₘ i₁) ≫ signedObj x ◁ (ρ_ (signedObj y)).inv := by
    intros T Q₀ Q₁ l₀ l₁ L x y e₀ e₁ eL e t E E₀ E₁ i₀ i₁ h h₀ h₁
    subst e₀ e₁ eL
    simp only [Autonomous.castIso_refl, Iso.refl_hom, Category.comp_id] at h h₀ h₁
    erw [Category.id_comp] at h
    rw [← cancel_mono (Autonomous.appIso signedObj [x] [y]).hom, Category.assoc, eqToHom_refl]
    erw [Category.comp_id]
    rw [h, h₀, h₁, ← tensorHom_comp_tensorHom, Category.assoc]
    congr 1
    simp only [Autonomous.appIso_cons, Autonomous.appIso_nil, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom]
    monoidal
  exact key (Boundary.colWord_of_pts_eq_singleton h₀) (Boundary.colWord_of_pts_eq_singleton h₁)
    (Boundary.colWord_tensor P₀ P₁) e _ _ _ _ _ _ (Boundary.evalObjIso_tensor P₀ P₁)
    (Boundary.evalObjIso_hom_of_pts_eq_singleton h₀)
    (Boundary.evalObjIso_hom_of_pts_eq_singleton h₁)

omit [RightRigidCategory V] in
/-- A cap after the comparison of a row of two letters is the cap after their product. -/
theorem pair_comp_cap {Q T L X Y I J : V} (t : Q ⟶ T) (E : T ⟶ L) (e : L = X ⊗ (Y ⊗ 𝟙_ V))
    (i : Q ⟶ X ⊗ Y) (c : X ⊗ Y ⟶ 𝟙_ V) (e' : 𝟙_ V = I) (r : I ⟶ J) (e'' : 𝟙_ V = J)
    (hT : t ≫ E ≫ eqToHom e = i ≫ X ◁ (ρ_ Y).inv) (hr : eqToHom e' ≫ r = eqToHom e'') :
    t ≫ E ≫ eqToHom e ≫ (X ◁ 𝟙 (Y ⊗ 𝟙_ V) ≫ (α_ X Y (𝟙_ V)).inv ≫ c ▷ 𝟙_ V ≫ (λ_ _).hom) ≫
        eqToHom e' ≫ r = i ≫ c ≫ eqToHom e'' := by
  rw [reassoc_of% hT, hr]
  subst e''
  simp only [eqToHom_refl, Category.comp_id, whiskerLeft_id, Category.id_comp]
  congr 1
  monoidal

/-- The comparison of a row without letters is an identification of objects. -/
theorem eqToHom_comp_tensorListIso_nil {L : List (V × Bool)} (hL : L = [])
    (e : 𝟙_ V = Autonomous.listObj signedObj L) {Z : V}
    (e₂ : tensorList (L.map signedObj) = Z) (e'' : 𝟙_ V = Z) :
    eqToHom e ≫ (tensorListIso signedObj L).inv ≫ eqToHom e₂ = eqToHom e'' := by
  subst hL
  change eqToHom e ≫ 𝟙 (𝟙_ V) ≫ eqToHom e₂ = _
  erw [Category.id_comp]
  exact eqToHom_trans e e₂

variable [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V}

/-- **One cap.** A curve of the plane of the centres with one nondegenerate maximum joins two
single points of the bottom; its diagram has the cap as value. -/
theorem exists_capDiagram (hθ : TensorCat.IsRibbon θ) {P₀ P₁ : Boundary V} {X : V} {d : Bool}
    {y₀ y₁ : ℝ} (hP₀ : P₀.pts = {((1 / 2, y₀), (1, 0), X, d)})
    (hP₁ : P₁.pts = {((1 / 2, y₁), (1, 0), X, !d)}) {δ : ℝ → ℝ × ℝ} (hδ : ContDiff ℝ ∞ δ)
    (hδ₀ : δ 0 = (y₀ / 2, 0)) (hδ₁ : δ 1 = ((1 + y₁) / 2, 0))
    (hmem : ∀ s ∈ Ioo (0 : ℝ) 1, δ s ∈ openSquare) (hinj : InjOn δ (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, deriv δ s ≠ 0) {m : ℝ}
    (hcrit : ∀ s ∈ Icc (0 : ℝ) 1, (deriv δ s).2 = 0 → s = m)
    (htop : iteratedDeriv 2 (fun s => (δ s).2) m < 0)
    (hflat₀ : ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ), (δ s).1 = y₀ / 2)
    (hflat₁ : ∀ᶠ s in 𝓝[Icc 0 1] (1 : ℝ), (δ s).1 = (1 + y₁) / 2)
    (cap : signedObj (X, d) ⊗ signedObj (X, !d) ⟶ 𝟙_ V)
    (hcap : ∃ ha : (X, d) = (X, !!d),
      eqToHom (congrArg signedObj ha) ▷ signedObj (X, !d) ≫
        (letterPairing θ (X, !d)).evaluation' = cap) :
    ∃ D : Diagram (P₀.tensor P₁) Boundary.empty,
      D.figure = curveFigure (fun s => ((1 / 2 : ℝ), δ s))
        (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward d) X ∧
      ∀ h h', D.presentedVal hθ h h' = (Boundary.evalObjTensor P₀ P₁).inv ≫
        (eqToHom ((Boundary.evalObj_of_pts_eq_singleton' hP₀).trans
            (Boundary.ptObj_eq_signedObj _)) ⊗ₘ
          eqToHom ((Boundary.evalObj_of_pts_eq_singleton' hP₁).trans
            (Boundary.ptObj_eq_signedObj _))) ≫
          cap ≫ eqToHom Boundary.evalObj_empty.symm := by
  set P : Bool → (ℝ × ℝ) × (ℝ × ℝ) × V × Bool := fun b =>
    bif b then ((1 / 2, (1 + y₁) / 2), (1, 0), X, !d) else ((1 / 2, y₀ / 2), (1, 0), X, d) with hPd
  have hl : (P₀.tensor P₁).pointList = ([false] ++ ([false].map (!·)).reverse).map P := by
    rw [Boundary.pointList_tensor, Boundary.pointList_of_pts_eq_singleton hP₀,
      Boundary.pointList_of_pts_eq_singleton hP₁]
    simp [hPd, Boundary.movePt, Block.lHalf, Block.rHalf, Block.app_rect, Block.lin_rect,
      Prod.ext_iff]
    constructor <;> ring
  have hpts : ∀ a, a ∈ (P₀.tensor P₁).pts ↔ ∃ b, a = P b := fun a => by
    rw [← Boundary.mem_pointList, hl]
    simp [Bool.exists_bool]
  let K : CurvesData (P₀.tensor P₁) (Boundary.empty : Boundary V) 1 :=
    { curve := fun _ s => (1 / 2, δ s)
      colour := fun _ => X
      dir := fun _ => d
      contDiff := fun _ => contDiff_const.prodMk hδ
      independent := fun _ s hs => by
        rw [PlanarCurves.deriv_inPlane hδ]
        exact PlanarCurves.linearIndependent_inPlane (hreg s hs)
      injective := fun i j s hs s' hs' h =>
        ⟨Subsingleton.elim _ _, hinj hs hs' (Prod.mk.inj h).2⟩
      mem_openCube := fun _ s hs => PlanarCurves.mk_mem_openCube (hmem s hs)
      free_end := fun _ e => by
        refine ⟨false, (P e).1, ?_, ?_, ?_⟩
        · cases e <;> simp [hPd, level, hδ₀, hδ₁]
        · cases e
          · simpa [hPd, level] using hflat₀
          · simpa [hPd, level] using hflat₁
        · refine (hpts _).2 ⟨e, ?_⟩
          cases e <;> cases d <;> simp [hPd]
      covered := fun top a ha => by
        cases top
        · obtain ⟨b, rfl⟩ := (hpts a).1 ha
          refine ⟨0, b, ?_⟩
          cases b <;> simp [hPd, level, hδ₀, hδ₁]
        · exact absurd ha (Set.notMem_empty a) }
  refine ⟨K.diagram, ?_, fun h h' => ?_⟩
  · rw [K.figure_diagram]
    exact le_antisymm (iSup_le fun _ => le_rfl) (le_iSup (fun i : Fin 1 => curveFigure (K.curve i)
      (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward (K.dir i)) (K.colour i)) 0)
  let capP : ∀ b : Bool, signedObj ((P b).2.2.1, (P b).2.2.2) ⊗
      signedObj ((P (!b)).2.2.1, (P (!b)).2.2.2) ⟶ 𝟙_ V := fun b =>
    match b with
    | false => cap
    | true => 0
  have hval := presentedVal_eq_nestedCaps hθ K.diagram rfl (fun _ => rfl) h h'
    (K.inCentrePlane_diagram fun _ _ _ => rfl)
    (fun _ s hs e => by
      rw [show deriv (K.diagram.strand _) s = ((0 : ℝ), deriv δ s) from
        PlanarCurves.deriv_inPlane hδ s] at e
      obtain rfl := hcrit s hs e
      exact htop)
    (fun _ s hs s' hs' e e' => by
      rw [show deriv (K.diagram.strand _) s = ((0 : ℝ), deriv δ s) from
        PlanarCurves.deriv_inPlane hδ s] at e
      rw [show deriv (K.diagram.strand _) s' = ((0 : ℝ), deriv δ s') from
        PlanarCurves.deriv_inPlane hδ s'] at e'
      rw [hcrit s hs e, hcrit s' hs' e'])
    P (!·) [false] hl Boundary.pointList_empty
    (fun a b hab _ _ _ _ _ => by
      have h2 : [a, b] = [false, true] := List.Sublist.eq_of_length (by simpa using hab) rfl
      simp only [List.cons.injEq, and_true] at h2
      simp [h2.1, h2.2])
    capP (fun a ha => by
      obtain rfl := List.mem_singleton.1 ha
      exact hcap)
  rw [hval, ← cancel_epi (Boundary.evalObjTensor P₀ P₁).hom, Iso.hom_inv_id_assoc]
  refine pair_comp_cap _ _ _ _ cap _ _ _ (evalObjTensor_comp_evalObjIso_pair hP₀ hP₁ ?_) ?_
  · rw [Boundary.colWord, hl]
    rfl
  simpa [Boundary.evalObjIso] using eqToHom_comp_tensorListIso_nil
    (L := (Boundary.empty : Boundary V).colWord)
    (by simp [Boundary.colWord, Boundary.pointList_empty]) _ _ _

omit [MonoidalCategory V] [RightRigidCategory V] [Preadditive V] [MonoidalPreadditive V]
  [BraidedCategory V] in
/-- An arrow determines a morphism with given ends up to the identification of the ends. -/
theorem eq_comp_eqToHom_of_arrow_eq {Q R R' : V} {f : Q ⟶ R'} {g : Q ⟶ R} (e : R = R')
    (h : Arrow.mk f = Arrow.mk g) : f = g ≫ eqToHom e := by
  subst e
  rw [eqToHom_refl, Category.comp_id]
  exact Arrow.mk_injective _ _ h

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] [Preadditive V]
  [MonoidalPreadditive V] [BraidedCategory V] in
/-- A height between `0` and `1` is moved to the middle by a change of heights that is the
identity near both faces. -/
theorem exists_cutChange {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    ∃ ψ φ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t, 0 < deriv ψ t) ∧ ψ 0 = 0 ∧ ψ 1 = 1 ∧
      ψ c = 1 / 2 ∧ ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
      (∀ᶠ t in 𝓝 0, φ t = t) ∧ (∀ᶠ t in 𝓝 1, φ t = t) ∧ ∀ t, φ (ψ t) = t := by
  obtain ⟨q, hq1, hq2⟩ : ∃ q, c < q ∧ q < min 1 (c + 1 / 2) :=
    exists_between (lt_min hc.2 (by linarith))
  obtain ⟨hq2, hq3⟩ := lt_min_iff.1 hq2
  obtain ⟨ψ, hψ, hψd, hψn0, hψn1, hψaff, -, hψs, hψ0, hψ1⟩ :=
    exists_height_profile (a := 1) (b := 1 / 2 - c) one_pos hc.1 hq1 hq2 (by norm_num)
      (by linarith)
  obtain ⟨φ, hφ, hφψ, -, hφd⟩ := exists_contDiff_inverse_of_deriv_pos hψ hψd hψs
  have hφn : ∀ t₀ : ℝ, (∀ᶠ t in 𝓝 t₀, ψ t = t) → ∀ᶠ t in 𝓝 t₀, φ t = t := fun t₀ h => by
    filter_upwards [h] with t ht
    conv_lhs => rw [← ht]
    exact hφψ t
  refine ⟨ψ, φ, hψ, hψd, hψ0, hψ1, ?_, hφ, hφd, hφn 0 hψn0, hφn 1 hψn1, hφψ⟩
  rw [(hψaff c ⟨le_rfl, hq1.le⟩).1]
  ring

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] [Preadditive V]
  [MonoidalPreadditive V] [BraidedCategory V] in
/-- A curve with one maximum of the height, vertical below a height over its two ends, passes
some lower height once on each side, and is vertical below it. -/
theorem exists_curveCut {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hplane : ∀ s ∈ Icc (0 : ℝ) 1, (γ s).1 = 1 / 2 ∧ (γ s).2.2 < 1) {y₀ y₁ h₁ : ℝ}
    (hγ₀ : (γ 0).2.2 = h₁) (hγ₁ : (γ 1).2.2 = h₁) (hh₁ : 0 < h₁) {m : ℝ}
    (hm : m ∈ Ioo (0 : ℝ) 1) (hup : ∀ s ∈ Ico 0 m, 0 < (deriv γ s).2.2)
    (hdown : ∀ s ∈ Ioc m 1, (deriv γ s).2.2 < 0) {η₀ : ℝ} (hη₀ : h₁ < η₀)
    (hleft : ∀ s ∈ Icc 0 m, (γ s).2.2 ≤ η₀ → (γ s).2.1 = y₀)
    (hright : ∀ s ∈ Icc m 1, (γ s).2.2 ≤ η₀ → (γ s).2.1 = y₁) :
    ∃ c s₀ s₁ : ℝ, c ∈ Ioo (0 : ℝ) 1 ∧ c < η₀ ∧ s₀ ∈ Ioo 0 m ∧ s₁ ∈ Ioo m 1 ∧
      (γ s₀).2.2 = c ∧ (γ s₁).2.2 = c ∧ (∀ s ∈ Icc 0 s₀, γ s = (1 / 2, y₀, (γ s).2.2)) ∧
      (∀ s ∈ Icc s₁ 1, γ s = (1 / 2, y₁, (γ s).2.2)) ∧ (∀ s ∈ Ioo s₀ s₁, c < (γ s).2.2) ∧
      (deriv γ m).2.2 = 0 ∧ (deriv γ m).1 = 0 := by
  have hγ' : Differentiable ℝ γ := hγ.differentiable (by simp)
  set z : ℝ → ℝ := fun s => (γ s).2.2 with hzdef
  have hzd : ∀ s, deriv z s = (deriv γ s).2.2 := fun s =>
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s
        (hγ' s).hasDerivAt).deriv
  have hzc : Continuous z := continuous_snd.comp (continuous_snd.comp hγ.continuous)
  have hmono : StrictMonoOn z (Icc 0 m) := strictMonoOn_of_deriv_pos (convex_Icc 0 m)
    hzc.continuousOn fun x hx => by
      rw [interior_Icc] at hx
      rw [hzd]
      exact hup x ⟨hx.1.le, hx.2⟩
  have hanti : StrictAntiOn z (Icc m 1) := strictAntiOn_of_deriv_neg (convex_Icc m 1)
    hzc.continuousOn fun x hx => by
      rw [interior_Icc] at hx
      rw [hzd]
      exact hdown x ⟨hx.1, hx.2.le⟩
  have hz0 : z 0 = h₁ := hγ₀
  have hz1 : z 1 = h₁ := hγ₁
  have hzm : h₁ < z m := hz0 ▸ hmono ⟨le_rfl, hm.1.le⟩ ⟨hm.1.le, le_rfl⟩ hm.1
  obtain ⟨c, hc1, hc2⟩ := exists_between (lt_min hη₀ hzm)
  obtain ⟨hcη, hcm⟩ := lt_min_iff.1 hc2
  obtain ⟨s₀, hs₀, hzs₀⟩ : ∃ s ∈ Ioo 0 m, z s = c :=
    intermediate_value_Ioo hm.1.le hzc.continuousOn ⟨hz0.symm ▸ hc1, hcm⟩
  obtain ⟨s₁, hs₁, hzs₁⟩ : ∃ s ∈ Ioo m 1, z s = c :=
    intermediate_value_Ioo' hm.2.le hzc.continuousOn ⟨hz1.symm ▸ hc1, hcm⟩
  refine ⟨c, s₀, s₁, ⟨hh₁.trans hc1, hcm.trans (hplane m ⟨hm.1.le, hm.2.le⟩).2⟩, hcη, hs₀,
    hs₁, hzs₀, hzs₁, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, ?_,
    apply_deriv_eq_zero_of_eqOn (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (b := 1 / 2) (hγ' m)
      ⟨hm.1.le, hm.2.le⟩ fun s hs => (hplane s hs).1⟩
  · have hsm : s ∈ Icc 0 m := ⟨hs.1, hs.2.trans hs₀.2.le⟩
    have h1 : z s ≤ c := hzs₀ ▸ hmono.monotoneOn hsm (Ioo_subset_Icc_self hs₀) hs.2
    exact Prod.ext (hplane s ⟨hs.1, hsm.2.trans hm.2.le⟩).1
      (Prod.ext (hleft s hsm (h1.trans hcη.le)) rfl)
  · have hsm : s ∈ Icc m 1 := ⟨hs₁.1.le.trans hs.1, hs.2⟩
    have h1 : z s ≤ c := hzs₁ ▸ hanti.antitoneOn (Ioo_subset_Icc_self hs₁) hsm hs.1
    exact Prod.ext (hplane s ⟨hm.1.le.trans hsm.1, hs.2⟩).1
      (Prod.ext (hright s hsm (h1.trans hcη.le)) rfl)
  · rcases le_total s m with h | h
    · exact hzs₀ ▸ hmono (Ioo_subset_Icc_self hs₀) ⟨hs₀.1.le.trans hs.1.le, h⟩ hs.1
    · exact hzs₁ ▸ hanti ⟨h, hs.2.le.trans hs₁.2.le⟩ (Ioo_subset_Icc_self hs₁) hs.2
  · rw [← hzd]
    refine IsLocalMax.deriv_eq_zero ?_
    filter_upwards [Icc_mem_nhds hm.1 hm.2] with x hx
    rcases le_total x m with h | h
    · exact hmono.monotoneOn ⟨hx.1, h⟩ ⟨hm.1.le, le_rfl⟩ h
    · exact hanti.antitoneOn ⟨le_rfl, hm.2.le⟩ ⟨h, hx.2⟩ h

/-- **A coupon on one half of the bottom, up to the cut.** With heights moved so that the cut
lies at the top, an upright coupon has in the half `e` of the cube the straight legs, the square
and a straight ribbon with heights `u` up to the cut; its value is its colour. -/
theorem exists_cutCoupon (hθ : TensorCat.IsRibbon θ) {A P : Boundary V} (hA : A.IsCentred)
    {X : V} {d : Bool} {e y c : ℝ} (hP : P.pts = {((1 / 2, 2 * y - e), (1, 0), X, d)})
    (p : A.evalObj ⟶ signedObj (X, d)) {ρ η u ψ φ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hη : ContDiff ℝ ∞ η) (hu : ContDiff ℝ ∞ u) (hψ : ContDiff ℝ ∞ ψ) (hφ : ContDiff ℝ ∞ φ)
    (hρd : ∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv ρ x) (hηd : ∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv η x)
    (hud : ∀ s ∈ Icc (0 : ℝ) 1, 0 < deriv u s) (hψd : ∀ t, 0 < deriv ψ t)
    (hψ0 : ψ 0 = 0) (hψc : ψ c = 1 / 2) (hφψ : ∀ t, φ (ψ t) = t) (hbase : 0 < η 0)
    (hρI : e / 2 < ρ 0 ∧ ρ 1 < (e + 1) / 2) (hu0 : u 0 = η 1) (hu1 : u 1 = c)
    (hwin : ∀ a ∈ A.pts, (e + a.1.2) / 2 ∈ Ioo (ρ 0) (ρ 1)) (hy : y ∈ Ioo (ρ 0) (ρ 1)) :
    ∃ D : Diagram A P,
      D.figure.map (fun x => (x.1, (e + x.2.1) / 2, φ (x.2.2 / 2))) =
        ((⨆ a ∈ A.pts, curveFigureOn (Icc 0 (η 0))
            (fun t => ((1 / 2 : ℝ), (e + a.1.2) / 2, t)) (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
            (outward a.2.2.2) a.2.2.1) ⊔
          curveFigure (fun s => ((1 / 2 : ℝ), y, u s)) (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
            (outward d) X) ⊔
          ((∅, {(unitSquare.domRestrict (fun q => ((1 / 2 : ℝ), ρ q.1, η q.2)),
            Arrow.mk p)}) : Figure V) ∧
      ∀ h, D.presentedVal hθ hA h = p ≫ eqToHom ((Boundary.ptObj_eq_signedObj _).symm.trans
        (Boundary.evalObj_of_pts_eq_singleton' hP).symm) := by
  have hψ' : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hpos : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → ∀ {s : ℝ}, 0 < deriv g s →
      0 < deriv (fun s => 2 * ψ (g s)) s := fun {g} hg {s} h =>
    lt_of_lt_of_eq (mul_pos two_pos (mul_pos (hψd _) h))
      (((hψ' (g s)).hasDerivAt.comp s
        ((hg.differentiable (by simp)) s).hasDerivAt).const_mul 2).deriv.symm
  have hlin : ∀ s, deriv (fun s => η 0 * s) s = η 0 := fun s => by simp
  have hρlin : ∀ x, deriv (fun x => 2 * ρ x - e) x = 2 * deriv ρ x := fun x =>
    ((((hρ.differentiable (by simp)) x).hasDerivAt.const_mul 2).sub_const e).deriv
  obtain ⟨D, c₀, Y, H, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    exists_uprightDiagram (P := P) hA hP p (f := fun s => 2 * ψ (η 0 * s))
      (g := fun s => 2 * ψ (u s)) (ρ := fun x => 2 * ρ x - e) (η := fun x => 2 * ψ (η x))
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (fun s _ => hpos (by fun_prop) (by rw [hlin]; exact hbase))
      (fun s hs => hpos hu (hud s hs))
      (fun x hx => by rw [hρlin]; exact mul_pos two_pos (hρd x hx))
      (fun x hx => hpos hη (hηd x hx)) ⟨by linarith [hρI.1], by linarith [hρI.2]⟩
      (by simp [hψ0]) (by simp) (by simp [hu0]) (by simp [hu1, hψc])
      (fun a ha => by have := hwin a ha; exact ⟨by linarith [this.1], by linarith [this.2]⟩)
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
  refine ⟨D, ?_, fun h => eq_comp_eqToHom_of_arrow_eq _
    ((arrow_presentedVal_of_straightCoupon hθ hA h D h1 h2 h3 h4 h5
      (ρ := fun x => 2 * ρ x - e) (η := fun x => 2 * ψ (η x))
      (strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1)
        (by fun_prop : Continuous fun x => 2 * ρ x - e).continuousOn
        fun x hx => by rw [hρlin]; exact mul_pos two_pos (hρd x (interior_subset hx)))
      h6).trans h7)⟩
  set G : ℝ × ℝ → ℝ × ℝ := fun x => ((e + x.1) / 2, φ (x.2 / 2)) with hG
  have hGd : Differentiable ℝ G := by
    have : Differentiable ℝ φ := hφ.differentiable (by simp)
    fun_prop
  have hline : ∀ (y₂ σ : ℝ) (W : V),
      (curveFigure (fun s => ((1 / 2 : ℝ), y₂, 2 * ψ (η 0 * s)))
          (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) σ W).map (fun x => (x.1, G x.2)) =
        curveFigureOn (Icc 0 (η 0)) (fun t => ((1 / 2 : ℝ), (e + y₂) / 2, t))
          (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) σ W := fun y₂ σ W => by
    rw [curveFigure, curveFigureOn_map_plane hGd (by fun_prop),
      show (fun s => ((1 / 2 : ℝ), G (y₂, 2 * ψ (η 0 * s)))) =
        fun s => ((fun t => ((1 / 2 : ℝ), (e + y₂) / 2, t)) (η 0 * s + 0)) from
          funext fun s => by simp [hG, hφψ],
      curveFigureOn_comp_affine_of_pos _ (fun t => ((1 / 2 : ℝ), (e + y₂) / 2, t))
        (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) σ W hbase 0, Set.image_affine_Icc' hbase]
    simp
  change D.figure.map (fun x => (x.1, G x.2)) = _
  rw [h8, Figure.map_sup, Figure.map_sup]
  congr 1
  · congr 1
    · rw [Figure.map_biSup]
      exact iSup_congr fun a => iSup_congr fun _ => hline a.1.2 _ _
    · have : Differentiable ℝ u := hu.differentiable (by simp)
      rw [curveFigure, curveFigureOn_map_plane hGd (by fun_prop), curveFigure]
      refine congrArg (fun γ => curveFigureOn (Icc (0 : ℝ) 1) γ _ _ _) (funext fun s => ?_)
      simp [hG, hφψ]
  · refine Prod.ext (image_empty _) ((image_singleton).trans ?_)
    refine congrArg singleton (Prod.ext (funext fun x => ?_) rfl)
    simp [Set.domRestrict, hG, hφψ]

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] [Preadditive V]
  [MonoidalPreadditive V] [BraidedCategory V] in
/-- A strictly increasing change of heights keeps a nondegenerate maximum of the height. -/
theorem iteratedDeriv_two_cut_neg {ψ z : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hz : ContDiff ℝ ∞ z)
    {m a b u : ℝ} (hψm : 0 < deriv ψ (z m)) (hzm : deriv z m = 0)
    (htop : iteratedDeriv 2 z m < 0) (ha : 0 < a) (hu : a * u + b = m) :
    iteratedDeriv 2 (fun u => 2 * ψ (z (a * u + b)) - 1) u < 0 := by
  have hw : ∀ u, HasDerivAt (fun u => a * u + b) a u := fun u => by
    simpa using ((hasDerivAt_id u).const_mul a).add_const b
  have h₀ : deriv (fun u => 2 * ψ (z (a * u + b)) - 1) = fun u =>
      2 * (deriv ψ (z (a * u + b)) * (deriv z (a * u + b) * a)) := funext fun u =>
    (((((hψ.differentiable (by simp)) (z (a * u + b))).hasDerivAt.comp u
      (((hz.differentiable (by simp)) (a * u + b)).hasDerivAt.comp u (hw u))).const_mul
        2).sub_const 1).deriv
  have h1 : HasDerivAt (fun u => deriv ψ (z (a * u + b)))
      (deriv (deriv ψ) (z (a * u + b)) * (deriv z (a * u + b) * a)) u :=
    HasDerivAt.comp (h₂ := deriv ψ) u
      ((contDiff_infty_iff_deriv.1 hψ).2.differentiable (by simp) (z (a * u + b))).hasDerivAt
      (((hz.differentiable (by simp)) (a * u + b)).hasDerivAt.comp u (hw u))
  have h2 : HasDerivAt (fun u => deriv z (a * u + b)) (deriv (deriv z) (a * u + b) * a) u :=
    HasDerivAt.comp (h₂ := deriv z) u
      ((contDiff_infty_iff_deriv.1 hz).2.differentiable (by simp) (a * u + b)).hasDerivAt (hw u)
  rw [iteratedDeriv_succ, iteratedDeriv_one] at htop ⊢
  rw [h₀]
  refine ((h1.fun_mul (h2.mul_const a)).const_mul (2 : ℝ)).deriv.trans_lt ?_
  rw [hu, hzm]
  have h3 : deriv ψ (z m) * (deriv (deriv z) m * a * a) < 0 :=
    mul_neg_of_pos_of_neg hψm (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos htop ha) ha)
  simp only [zero_mul, mul_zero, zero_add]
  linarith

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] [Preadditive V]
  [MonoidalPreadditive V] [BraidedCategory V] in
/-- Near a parameter where a curve is lower than `η₀`, on the side `S` where this makes it
vertical, it is vertical after an affine change of the parameter. -/
theorem eventually_vertical {γ : ℝ → ℝ × ℝ × ℝ} (hγ : Continuous γ) {η₀ y a b u₀ : ℝ}
    {S : Set ℝ} (hmaps : MapsTo (fun u => a * u + b) (Icc 0 1) (Icc 0 1))
    (hS : a * u₀ + b ∈ interior S) (hlow : (γ (a * u₀ + b)).2.2 < η₀)
    (h : ∀ s ∈ S ∩ Icc 0 1, (γ s).2.2 ≤ η₀ → (γ s).2.1 = y) :
    ∀ᶠ u in 𝓝[Icc 0 1] u₀, (γ (a * u + b)).2.1 = y := by
  have hcw : Continuous fun u : ℝ => a * u + b := by fun_prop
  have h1 : ∀ᶠ u in 𝓝 u₀, a * u + b ∈ S ∧ (γ (a * u + b)).2.2 < η₀ :=
    (hcw.continuousAt.eventually_mem (mem_interior_iff_mem_nhds.1 hS)).and
      ((continuous_snd.comp (continuous_snd.comp (hγ.comp hcw))).continuousAt.eventually_lt
        continuousAt_const hlow)
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with u hu hu'
  exact h _ ⟨hu.1, hmaps hu'⟩ hu.2.le

omit [MonoidalCategory V] [RightRigidCategory V] [Preadditive V] [MonoidalPreadditive V]
  [BraidedCategory V] in
/-- Moved back, the part of a curve of the plane above the cut is that part of the curve. -/
theorem map_curveFigure_cut {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) {s₀ s₁ : ℝ}
    (hs : s₀ < s₁) (hplane : ∀ s ∈ Icc s₀ s₁, (γ s).1 = 1 / 2) {ψ φ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hφ : ContDiff ℝ ∞ φ) (hφψ : ∀ t, φ (ψ t) = t) (σ : ℝ) (X : V) :
    (curveFigure (fun u => ((1 / 2 : ℝ), (γ ((s₁ - s₀) * u + s₀)).2.1,
          2 * ψ (γ ((s₁ - s₀) * u + s₀)).2.2 - 1))
        (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) σ X).map
        (fun x => (x.1, x.2.1, φ ((1 + x.2.2) / 2))) =
      curveFigureOn (Icc s₀ s₁) γ (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) σ X := by
  have hsd : 0 < s₁ - s₀ := sub_pos.2 hs
  have hγ' : Differentiable ℝ γ := hγ.differentiable (by simp)
  have hψ' : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hφ' : Differentiable ℝ φ := hφ.differentiable (by simp)
  rw [curveFigure]
  refine (curveFigureOn_map_plane (G := fun x : ℝ × ℝ => (x.1, φ ((1 + x.2) / 2)))
    (by fun_prop) (by fun_prop) _ _ _).trans ?_
  rw [
    show (fun u => ((1 / 2 : ℝ), (γ ((s₁ - s₀) * u + s₀)).2.1,
        φ ((1 + (2 * ψ (γ ((s₁ - s₀) * u + s₀)).2.2 - 1)) / 2))) =
      fun u => ((fun t => ((1 / 2 : ℝ), (γ t).2.1, (γ t).2.2)) ((s₁ - s₀) * u + s₀)) from
        funext fun u => by simp [hφψ],
    curveFigureOn_comp_affine_of_pos _ (fun t => ((1 / 2 : ℝ), (γ t).2.1, (γ t).2.2))
      (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) _ X hsd s₀, Set.image_affine_Icc' hsd]
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel]
  exact curveFigureOn_congr hs (by fun_prop) hγ'
    (fun s hs => show ((1 / 2 : ℝ), (γ s).2.1, (γ s).2.2) = γ s by rw [← hplane s hs])
    (fun _ _ => rfl) _ _

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] [Preadditive V]
  [MonoidalPreadditive V] [BraidedCategory V] in
/-- The velocity of the part of a curve above the cut, in the moved heights. -/
theorem deriv_cutCurve {γ : ℝ → ℝ × ℝ × ℝ} (hγ : Differentiable ℝ γ) {ψ : ℝ → ℝ}
    (hψ : Differentiable ℝ ψ) (a b u : ℝ) :
    deriv (fun u => ((γ (a * u + b)).2.1, 2 * ψ (γ (a * u + b)).2.2 - 1)) u =
      (a * (deriv γ (a * u + b)).2.1,
        2 * (deriv ψ (γ (a * u + b)).2.2 * (deriv (fun s => (γ s).2.2) (a * u + b) * a))) := by
  have hw : HasDerivAt (fun u => a * u + b) a u := by
    simpa using ((hasDerivAt_id u).const_mul a).add_const b
  have hz : Differentiable ℝ fun s => (γ s).2.2 := by fun_prop
  exact ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt u
      ((hγ (a * u + b)).hasDerivAt.scomp u hw)).prodMk
    ((((hψ (γ (a * u + b)).2.2).hasDerivAt.comp u
      ((hz (a * u + b)).hasDerivAt.comp u hw)).const_mul 2).sub_const 1)).deriv

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] [Preadditive V]
  [MonoidalPreadditive V] [BraidedCategory V] in
/-- The derivative of the height of a curve after an affine change of the parameter. -/
theorem deriv_height_comp_affine {γ : ℝ → ℝ × ℝ × ℝ} (hγ : Differentiable ℝ γ) (a b s : ℝ) :
    deriv (fun s => (γ (a * s + b)).2.2) s = a * (deriv γ (a * s + b)).2.2 := by
  rw [deriv_comp_affine (fun s => (γ s).2.2) a b s]
  exact congrArg (a * ·) (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt (a * s + b)
      (hγ (a * s + b)).hasDerivAt).deriv

/-- **The cap over the cut.** With heights moved so that the cut lies at the bottom, the part of
a curve with one maximum above the cut is a diagram with the cap as value. -/
theorem exists_cutCap (hθ : TensorCat.IsRibbon θ) {P₀ P₁ : Boundary V} {X : V} {d : Bool}
    {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hplane : ∀ s ∈ Icc (0 : ℝ) 1,
      (γ s).1 = 1 / 2 ∧ (γ s).2.1 ∈ Ioo (0 : ℝ) 1 ∧ (γ s).2.2 < 1)
    (hinj : InjOn γ (Icc 0 1)) {y₀ y₁ m : ℝ} (hreg : deriv γ m ≠ 0)
    (hup : ∀ s ∈ Ico 0 m, 0 < (deriv γ s).2.2) (hdown : ∀ s ∈ Ioc m 1, (deriv γ s).2.2 < 0)
    (hzm : (deriv γ m).2.2 = 0) (hxm : (deriv γ m).1 = 0)
    (htop : iteratedDeriv 2 (fun s => (γ s).2.2) m < 0) {η₀ : ℝ}
    (hleft : ∀ s ∈ Icc 0 m, (γ s).2.2 ≤ η₀ → (γ s).2.1 = y₀)
    (hright : ∀ s ∈ Icc m 1, (γ s).2.2 ≤ η₀ → (γ s).2.1 = y₁) {c s₀ s₁ : ℝ} (hc : c < η₀)
    (hs₀ : s₀ ∈ Ioo 0 m) (hs₁ : s₁ ∈ Ioo m 1) (hz₀ : (γ s₀).2.2 = c) (hz₁ : (γ s₁).2.2 = c)
    (habove : ∀ s ∈ Ioo s₀ s₁, c < (γ s).2.2)
    (hP₀ : P₀.pts = {((1 / 2, 2 * y₀ - 0), (1, 0), X, d)})
    (hP₁ : P₁.pts = {((1 / 2, 2 * y₁ - 1), (1, 0), X, !d)})
    {ψ φ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hφ : ContDiff ℝ ∞ φ) (hψd : ∀ t, 0 < deriv ψ t)
    (hψ1 : ψ 1 = 1) (hψc : ψ c = 1 / 2) (hφψ : ∀ t, φ (ψ t) = t)
    (cap : signedObj (X, d) ⊗ signedObj (X, !d) ⟶ 𝟙_ V)
    (hcap : ∃ ha : (X, d) = (X, !!d),
      eqToHom (congrArg signedObj ha) ▷ signedObj (X, !d) ≫
        (letterPairing θ (X, !d)).evaluation' = cap) :
    ∃ D : Diagram (P₀.tensor P₁) Boundary.empty,
      D.figure.map (fun x => (x.1, x.2.1, φ ((1 + x.2.2) / 2))) =
        curveFigureOn (Icc s₀ s₁) γ (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward d) X ∧
      ∀ h h', D.presentedVal hθ h h' = (Boundary.evalObjTensor P₀ P₁).inv ≫
        (eqToHom ((Boundary.evalObj_of_pts_eq_singleton' hP₀).trans
            (Boundary.ptObj_eq_signedObj _)) ⊗ₘ
          eqToHom ((Boundary.evalObj_of_pts_eq_singleton' hP₁).trans
            (Boundary.ptObj_eq_signedObj _))) ≫
          cap ≫ eqToHom Boundary.evalObj_empty.symm := by
  have hψm : StrictMono ψ := strictMono_of_deriv_pos hψd
  have hγ' : Differentiable ℝ γ := hγ.differentiable (by simp)
  set w : ℝ → ℝ := fun u => (s₁ - s₀) * u + s₀ with hw
  set z : ℝ → ℝ := fun s => (γ s).2.2 with hzdef
  have hzc : ContDiff ℝ ∞ z := contDiff_snd.comp (contDiff_snd.comp hγ)
  have hzd : deriv z = fun s => (deriv γ s).2.2 := funext fun s => by
    simpa [hzdef] using deriv_height_comp_affine hγ' 1 0 s
  have hsd : 0 < s₁ - s₀ := by linarith [hs₀.2, hs₁.1]
  have hwI : ∀ u ∈ Icc (0 : ℝ) 1, w u ∈ Icc s₀ s₁ ∧ w u ∈ Icc (0 : ℝ) 1 := fun u hu => by
    have h : w u ∈ Icc s₀ s₁ := by
      simpa [hw, Set.image_affine_Icc' hsd] using mem_image_of_mem w hu
    exact ⟨h, hs₀.1.le.trans h.1, h.2.trans hs₁.2.le⟩
  set δ : ℝ → ℝ × ℝ := fun u => ((γ (w u)).2.1, 2 * ψ (z (w u)) - 1) with hδd
  have hδ : ContDiff ℝ ∞ δ := by fun_prop
  have hδ' : ∀ u, deriv δ u = ((s₁ - s₀) * (deriv γ (w u)).2.1,
      2 * (deriv ψ (z (w u)) * (deriv z (w u) * (s₁ - s₀)))) := fun u =>
    deriv_cutCurve hγ' (hψ.differentiable (by simp)) (s₁ - s₀) s₀ u
  obtain ⟨um, hwum⟩ : ∃ u, w u = m := ⟨(m - s₀) / (s₁ - s₀), by
    simp only [hw]; field_simp; ring⟩
  have hcrit : ∀ u ∈ Icc (0 : ℝ) 1, (deriv δ u).2 = 0 → u = um := fun u hu h => by
    rw [hδ', hzd] at h
    have h1 : (deriv γ (w u)).2.2 = 0 := by
      simpa [(hψd _).ne', hsd.ne'] using h
    have h2 : w u = w um := by
      rw [hwum]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact (hup _ ⟨(hwI u hu).2.1, hlt⟩).ne' h1
      · exact (hdown _ ⟨hlt, (hwI u hu).2.2⟩).ne h1
    simpa [hw, hsd.ne'] using h2
  obtain ⟨D, hD, hval⟩ := exists_capDiagram hθ hP₀ hP₁ hδ
    (by simp [hδd, hw, hzdef, hz₀, hψc, hleft s₀ (Ioo_subset_Icc_self hs₀) (hz₀.le.trans hc.le)])
    (by simp [hδd, hw, hzdef, hz₁, hψc, hright s₁ (Ioo_subset_Icc_self hs₁) (hz₁.le.trans hc.le)])
    (fun u hu => by
      have hwo : w u ∈ Ioo s₀ s₁ := by
        have h1 := mul_pos hsd hu.1
        have h2 := mul_lt_mul_of_pos_left hu.2 hsd
        constructor <;> simp only [hw] <;> linarith
      have h1 : 1 / 2 < ψ (z (w u)) := hψc ▸ hψm (habove _ hwo)
      have hpl := hplane _ (hwI u (Ioo_subset_Icc_self hu)).2
      have h2 : ψ (z (w u)) < 1 := hψ1 ▸ hψm hpl.2.2
      exact ⟨hpl.2.1, show 0 < 2 * ψ (z (w u)) - 1 by linarith,
        show 2 * ψ (z (w u)) - 1 < 1 by linarith⟩)
    (fun u hu u' hu' h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have h3 : z (w u) = z (w u') := hψm.injective (by linarith)
      have h4 := hinj (hwI u hu).2 (hwI u' hu').2 (Prod.ext
        ((hplane _ (hwI u hu).2).1.trans (hplane _ (hwI u' hu').2).1.symm) (Prod.ext h1 h3))
      simpa [hw, hsd.ne'] using h4)
    (fun u hu h => by
      obtain rfl := hcrit u hu (by rw [h]; rfl)
      rw [hδ', hwum] at h
      obtain ⟨h1, -⟩ := Prod.mk_eq_zero.1 h
      exact hreg (Prod.ext hxm (Prod.ext ((mul_eq_zero.1 h1).resolve_left hsd.ne') hzm)))
    hcrit (iteratedDeriv_two_cut_neg hψ hzc (hψd _) (by rw [hzd]; exact hzm) htop hsd hwum)
    (by
      have := eventually_vertical hγ.continuous (S := Iio m) (u₀ := 0) (fun u hu => (hwI u hu).2)
        (by simpa [interior_Iio] using hs₀.2) (by simpa [hz₀] using hc)
        fun s hs => hleft s ⟨hs.2.1, le_of_lt hs.1⟩
      simpa [hδd, hw] using this)
    (by
      have := eventually_vertical hγ.continuous (S := Ioi m) (u₀ := 1) (fun u hu => (hwI u hu).2)
        (by simpa [interior_Ioi] using hs₁.1) (by simpa [hz₁] using hc)
        fun s hs => hright s ⟨le_of_lt hs.1, hs.2.2⟩
      simpa [hδd, hw] using this)
    cap hcap
  refine ⟨D, ?_, hval⟩
  rw [hD]
  exact map_curveFigure_cut hγ (sub_pos.1 hsd)
    (fun s hs => (hplane s ⟨hs₀.1.le.trans hs.1, hs.2.trans hs₁.2.le⟩).1) hψ hφ hφψ _ X

omit [MonoidalCategory V] [RightRigidCategory V] [Preadditive V] [MonoidalPreadditive V]
  [BraidedCategory V] in
/-- A curve that rises vertically at the start and descends vertically at the end is its middle
part between two vertical feet. -/
theorem curveFigure_eq_feet {γ : ℝ → ℝ × ℝ × ℝ} (hγ : Differentiable ℝ γ) {s₀ s₁ y₀ y₁ : ℝ}
    (hs₀ : 0 < s₀) (hs : s₀ ≤ s₁) (hs₁ : s₁ < 1)
    (hfoot₀ : ∀ s ∈ Icc 0 s₀, γ s = (1 / 2, y₀, (γ s).2.2))
    (hfoot₁ : ∀ s ∈ Icc s₁ 1, γ s = (1 / 2, y₁, (γ s).2.2)) (d : Bool) (X : V) :
    curveFigure γ (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward d) X =
      (curveFigure (fun s => ((1 / 2 : ℝ), y₀, (γ (s₀ * s + 0)).2.2))
          (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward d) X ⊔
        curveFigureOn (Icc s₀ s₁) γ (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward d) X) ⊔
        curveFigure (fun s => ((1 / 2 : ℝ), y₁, (γ (-(1 - s₁) * s + 1)).2.2))
          (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward (!d)) X := by
  have e₀ : curveFigure (fun s => ((1 / 2 : ℝ), y₀, (γ (s₀ * s + 0)).2.2))
        (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward d) X =
      curveFigureOn (Icc 0 s₀) γ (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward d) X := by
    rw [curveFigure, curveFigureOn_comp_affine_of_pos _
      (fun t => ((1 / 2 : ℝ), y₀, (γ t).2.2)) (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) _ X hs₀ 0,
      Set.image_affine_Icc' hs₀]
    simp only [mul_zero, add_zero, mul_one]
    exact curveFigureOn_congr hs₀ (by fun_prop) hγ
      (fun s hs => (hfoot₀ s hs).symm) (fun _ _ => rfl) _ _
  have e := curveFigure_comp_affine_rev hs₁ (fun t => ((1 / 2 : ℝ), y₁, (γ t).2.2))
    (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward (!d)) X
  rw [show -outward (!d) = outward d by cases d <;> simp [outward]] at e
  simp only [e₀, show ∀ s, -(1 - s₁) * s + 1 = 1 - (1 - s₁) * s from fun s => by ring]
  rw [e.trans (curveFigureOn_congr hs₁ (by fun_prop) hγ (fun s hs => (hfoot₁ s hs).symm)
    (fun _ _ => rfl) _ _), ← curveFigureOn_union, ← curveFigureOn_union,
    Icc_union_Icc_eq_Icc hs₀.le hs, Icc_union_Icc_eq_Icc (hs₀.le.trans hs) hs₁.le]
  rfl

omit [MonoidalCategory V] [RightRigidCategory V] [Preadditive V] [MonoidalPreadditive V]
  [BraidedCategory V] in
/-- Vertical lines over a juxtaposition of two rows are those over the two halves. -/
theorem iSup_curveFigureOn_tensor (A A' : Boundary V) (h₀ : ℝ) :
    (⨆ a ∈ (A.tensor A').pts, curveFigureOn (Icc 0 h₀)
          (fun t => ((1 / 2 : ℝ), a.1.2, t)) (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
          (outward a.2.2.2) a.2.2.1) =
      (⨆ a ∈ A.pts, curveFigureOn (Icc 0 h₀) (fun t => ((1 / 2 : ℝ), (0 + a.1.2) / 2, t))
          (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward a.2.2.2) a.2.2.1) ⊔
        ⨆ a ∈ A'.pts, curveFigureOn (Icc 0 h₀) (fun t => ((1 / 2 : ℝ), (1 + a.1.2) / 2, t))
          (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward a.2.2.2) a.2.2.1 := by
  change (⨆ a ∈ Boundary.movePt Block.lHalf '' A.pts ∪ Boundary.movePt Block.rHalf '' A'.pts,
    _) = _
  rw [iSup_union, iSup_image, iSup_image]
  have hl : ∀ a : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool,
      (Boundary.movePt Block.lHalf a).1.2 = (0 + a.1.2) / 2 ∧
        (Boundary.movePt Block.rHalf a).1.2 = (1 + a.1.2) / 2 := fun a => by
    constructor <;>
      (simp [Boundary.movePt, Block.lHalf, Block.rHalf, Block.app_rect]; ring)
  simp only [fun a => (hl a).1, fun a => (hl a).2]
  rfl

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The figure of two diagrams side by side below a third one, after a change of heights. -/
theorem figure_mapHeight_stack_halves {A₁ A₂ B₁ B₂ D : Boundary V} {F : Diagram A₁ B₁}
    {G : Diagram A₂ B₂} {T : Diagram (A₁.tensor A₂) (B₁.tensor B₂)} (hT : F.IsTensor G T)
    {K : Diagram (B₁.tensor B₂) D} {H : Diagram (A₁.tensor A₂) D} (hS : T.IsStack K H)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφd : ∀ t, 0 < deriv φ t) (h0 : φ 0 = 0) (h1 : φ 1 = 1) :
    (H.mapHeight hφ hφd h0 h1).figure =
      F.figure.map (fun x => (x.1, (0 + x.2.1) / 2, φ (x.2.2 / 2))) ⊔
          G.figure.map (fun x => (x.1, (1 + x.2.1) / 2, φ (x.2.2 / 2))) ⊔
        K.figure.map (fun x => (x.1, x.2.1, φ ((1 + x.2.2) / 2))) := by
  have hhm : Differentiable ℝ (heightMap φ) :=
    (contDiff_heightMap hφ).differentiable (by simp)
  have hsq : ∀ top, Differentiable ℝ (squeeze top) := fun top p =>
    (hasFDerivAt_squeeze top p).differentiableAt
  have htube : ∀ b : Block, Differentiable ℝ (Block.tube fun _ : ℝ => b) := fun b =>
    (Block.contDiff_tube contDiff_const).differentiable (by simp)
  have e0 : heightMap φ ∘ squeeze false ∘ Block.tube (fun _ => Block.lHalf) =
      fun x => (x.1, (0 + x.2.1) / 2, φ (x.2.2 / 2)) := funext fun x => by
    simp [heightMap, squeeze, level, Block.tube, Block.lHalf, Block.app_rect, div_eq_mul_inv,
      mul_comm]
  have e1 : heightMap φ ∘ squeeze false ∘ Block.tube (fun _ => Block.rHalf) =
      fun x => (x.1, (1 + x.2.1) / 2, φ (x.2.2 / 2)) := funext fun x => by
    simp [heightMap, squeeze, level, Block.tube, Block.rHalf, Block.app_rect]
    ring
  have ec : heightMap φ ∘ squeeze true = fun x => (x.1, x.2.1, φ ((1 + x.2.2) / 2)) :=
    funext fun x => by simp [heightMap, squeeze, level]
  rw [H.figure_mapHeight, show H.figure = T.figure.map (squeeze false) ⊔
      K.figure.map (squeeze true) from Prod.ext hS.1 hS.2, hT, Figure.map_sup, Figure.map_sup,
    Figure.map_sup, Figure.map_map (htube _) (hsq false),
    Figure.map_map ((hsq false).comp (htube _)) hhm, Figure.map_map (htube _) (hsq false),
    Figure.map_map ((hsq false).comp (htube _)) hhm, Figure.map_map (hsq true) hhm, e0, e1, ec]

/-- **Two coupons below a cap.** Over straight legs from the two halves of a centred row stand
two upright coupons, whose top bases are joined by a curve of the plane of the centres with one
nondegenerate maximum, vertical below some height over its ends. There is such a diagram, and its
value is the product of the colours of the coupons followed by the cap. -/
theorem exists_fusedCap (hθ : TensorCat.IsRibbon θ) {A A' : Boundary V} (hA : A.IsCentred)
    (hA' : A'.IsCentred) {X : V} {d : Bool} (p : A.evalObj ⟶ signedObj (X, d))
    (q : A'.evalObj ⟶ signedObj (X, !d)) (cap : signedObj (X, d) ⊗ signedObj (X, !d) ⟶ 𝟙_ V)
    (hcap : ∃ ha : (X, d) = (X, !!d),
      eqToHom (congrArg signedObj ha) ▷ signedObj (X, !d) ≫
        (letterPairing θ (X, !d)).evaluation' = cap)
    {ρ ρ' η : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρ' : ContDiff ℝ ∞ ρ') (hη : ContDiff ℝ ∞ η)
    (hρd : ∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv ρ x) (hρ'd : ∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv ρ' x)
    (hηd : ∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv η x) (hbase : 0 < η 0)
    (hρI : 0 < ρ 0 ∧ ρ 1 < 1 / 2) (hρ'I : 1 / 2 < ρ' 0 ∧ ρ' 1 < 1)
    (hwin : ∀ a ∈ A.pts, a.1.2 / 2 ∈ Ioo (ρ 0) (ρ 1))
    (hwin' : ∀ a ∈ A'.pts, (1 + a.1.2) / 2 ∈ Ioo (ρ' 0) (ρ' 1))
    {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hplane : ∀ s ∈ Icc (0 : ℝ) 1,
      (γ s).1 = 1 / 2 ∧ (γ s).2.1 ∈ Ioo (0 : ℝ) 1 ∧ (γ s).2.2 < 1)
    (hinj : InjOn γ (Icc 0 1)) {y₀ y₁ : ℝ} (hy₀ : y₀ ∈ Ioo (ρ 0) (ρ 1))
    (hy₁ : y₁ ∈ Ioo (ρ' 0) (ρ' 1)) (hγ₀ : γ 0 = (1 / 2, y₀, η 1))
    (hγ₁ : γ 1 = (1 / 2, y₁, η 1)) {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) (hreg : deriv γ m ≠ 0)
    (hup : ∀ s ∈ Ico 0 m, 0 < (deriv γ s).2.2) (hdown : ∀ s ∈ Ioc m 1, (deriv γ s).2.2 < 0)
    (htop : iteratedDeriv 2 (fun s => (γ s).2.2) m < 0) {η₀ : ℝ} (hη₀ : η 1 < η₀)
    (hleft : ∀ s ∈ Icc 0 m, (γ s).2.2 ≤ η₀ → (γ s).2.1 = y₀)
    (hright : ∀ s ∈ Icc m 1, (γ s).2.2 ≤ η₀ → (γ s).2.1 = y₁) :
    ∃ Λ : Diagram (A.tensor A') Boundary.empty,
      Λ.figure = ((⨆ a ∈ (A.tensor A').pts, curveFigureOn (Icc 0 (η 0))
            (fun t => ((1 / 2 : ℝ), a.1.2, t)) (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
            (outward a.2.2.2) a.2.2.1) ⊔
          ((∅, {(unitSquare.domRestrict (fun z => ((1 / 2 : ℝ), ρ z.1, η z.2)), Arrow.mk p),
            (unitSquare.domRestrict (fun z => ((1 / 2 : ℝ), ρ' z.1, η z.2)), Arrow.mk q)}) :
              Figure V)) ⊔
        curveFigure γ (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward d) X ∧
      ∀ h h', Λ.presentedVal hθ h h' = (Boundary.evalObjTensor A A').inv ≫ (p ⊗ₘ q) ≫ cap ≫
        eqToHom Boundary.evalObj_empty.symm := by
  have hη01 : η 0 < η 1 := strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1)
    hη.continuous.continuousOn (fun x hx => hηd x (interior_subset hx)) (by simp) (by simp)
    zero_lt_one
  obtain ⟨c, s₀, s₁, hc, hcη, hs₀, hs₁, hz₀, hz₁, hfoot₀, hfoot₁, habove, hzm, hxm⟩ :=
    exists_curveCut hγ (fun s hs => ⟨(hplane s hs).1, (hplane s hs).2.2⟩)
      (h₁ := η 1) (by rw [hγ₀]) (by rw [hγ₁]) (hbase.trans hη01) hm hup hdown hη₀ hleft hright
  obtain ⟨ψ, φ, hψ, hψd, hψ0, hψ1, hψc, hφ, hφd, hφn0, hφn1, hφψ⟩ := exists_cutChange hc
  have hy₀I : 2 * y₀ - 0 ∈ Ioo (0 : ℝ) 1 := by
    constructor <;> linarith [hρI.1, hρI.2, hy₀.1, hy₀.2]
  have hy₁I : 2 * y₁ - 1 ∈ Ioo (0 : ℝ) 1 := by
    constructor <;> linarith [hρ'I.1, hρ'I.2, hy₁.1, hy₁.2]
  let P₀ : Boundary V :=
    Boundary.point (1 / 2, 2 * y₀ - 0) ⟨⟨by norm_num, by norm_num⟩, hy₀I⟩ X d
  let P₁ : Boundary V :=
    Boundary.point (1 / 2, 2 * y₁ - 1) ⟨⟨by norm_num, by norm_num⟩, hy₁I⟩ X (!d)
  have hP₀ : P₀.pts = {((1 / 2, 2 * y₀ - 0), (1, 0), X, d)} := rfl
  have hP₁ : P₁.pts = {((1 / 2, 2 * y₁ - 1), (1, 0), X, !d)} := rfl
  have hP₀c : P₀.IsCentred := Boundary.isCentred_of_pts_eq_singleton hP₀
  have hP₁c : P₁.IsCentred := Boundary.isCentred_of_pts_eq_singleton hP₁
  have hγd : Differentiable ℝ γ := hγ.differentiable (by simp)
  obtain ⟨Dp, hp, hpv⟩ := exists_cutCoupon hθ hA hP₀ p hρ hη
    (u := fun s => (γ (s₀ * s + 0)).2.2) (by fun_prop) hψ hφ hρd hηd
    (fun s hs => by
      rw [deriv_height_comp_affine hγd]
      have h1 := mul_nonneg hs₀.1.le hs.1
      have h2 := mul_le_mul_of_nonneg_left hs.2 hs₀.1.le
      exact mul_pos hs₀.1 (hup _ ⟨by linarith, by linarith [hs₀.2]⟩))
    hψd hψ0 hψc hφψ hbase ⟨by linarith [hρI.1], by linarith [hρI.2]⟩ (by simp [hγ₀])
    (by simp [hz₀]) (fun a ha => by rw [zero_add]; exact hwin a ha) hy₀
  obtain ⟨Dq, hq, hqv⟩ := exists_cutCoupon hθ hA' hP₁ q hρ' hη
    (u := fun s => (γ (-(1 - s₁) * s + 1)).2.2) (by fun_prop) hψ hφ hρ'd hηd
    (fun s hs => by
      rw [deriv_height_comp_affine hγd]
      have hd : 0 ≤ 1 - s₁ := by linarith [hs₁.2]
      have h1 := mul_nonneg hd hs.1
      have h2 := mul_le_mul_of_nonneg_left hs.2 hd
      exact mul_pos_of_neg_of_neg (by linarith [hs₁.2])
        (hdown _ ⟨by linarith [hs₁.1], by linarith⟩))
    hψd hψ0 hψc hφψ hbase ⟨by linarith [hρ'I.1], by linarith [hρ'I.2]⟩ (by simp [hγ₁])
    (by simp [hz₁]) hwin' hy₁
  obtain ⟨Dc, hDc, hcv⟩ := exists_cutCap hθ hγ hplane hinj hreg hup hdown hzm hxm htop hleft
    hright hcη hs₀ hs₁ hz₀ hz₁ habove hP₀ hP₁ hψ hφ hψd hψ1 hψc hφψ cap hcap
  obtain ⟨D₁, hT⟩ := Dp.exists_isTensor Dq
  obtain ⟨H, hS⟩ := D₁.exists_isStack Dc
  refine ⟨H.mapHeight hφ hφd hφn0.self_of_nhds hφn1.self_of_nhds, ?_, fun h h' => ?_⟩
  swap
  · have : MonoidalLinear ℤ V :=
      ⟨fun X _ _ r f => (tensorLeft X).map_zsmul, fun r _ _ f X => (tensorRight X).map_zsmul⟩
    rw [← (Diagram.isotopic_of_map_height (D := H) hφ hφd hφn0 hφn1
        (H.figure_mapHeight hφ hφd hφn0.self_of_nhds hφn1.self_of_nhds)).presentedVal_eq hθ h h',
      hS.presentedVal_eq hθ h (hP₀c.tensor hP₁c) h',
      hT.presentedVal_eq ℤ hθ hA hP₀c hA' hP₁c, hcv, hpv, hqv]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← tensorHom_comp_tensorHom]
    rw [tensorHom_comp_tensorHom_assoc (eqToHom _), eqToHom_trans, eqToHom_trans, eqToHom_refl,
      eqToHom_refl, id_tensorHom_id, Category.id_comp]
  · rw [figure_mapHeight_stack_halves hT hS hφ hφd, hp, hq, hDc,
      curveFigure_eq_feet hγd hs₀.1 (hs₀.2.trans hs₁.1).le hs₁.2 hfoot₀ hfoot₁ d X,
      iSup_curveFigureOn_tensor,
      show ({(unitSquare.domRestrict (fun z => ((1 / 2 : ℝ), ρ z.1, η z.2)), Arrow.mk p),
        (unitSquare.domRestrict (fun z => ((1 / 2 : ℝ), ρ' z.1, η z.2)), Arrow.mk q)} :
        Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow V)) = {(unitSquare.domRestrict
          (fun z => ((1 / 2 : ℝ), ρ z.1, η z.2)), Arrow.mk p)} ∪
        {(unitSquare.domRestrict (fun z => ((1 / 2 : ℝ), ρ' z.1, η z.2)), Arrow.mk q)} from rfl,
      show ∀ S T : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow V),
          ((∅, S ∪ T) : Figure V) = (∅, S) ⊔ (∅, T) from fun S T =>
        Prod.ext (union_empty _).symm rfl]
    ac_rfl

end LatticeConjectures.Skein
