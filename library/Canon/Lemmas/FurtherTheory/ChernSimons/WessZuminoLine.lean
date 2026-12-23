/-
The Wess–Zumino–Witten lines of a surface with boundary are lines.
-/
import Canon.FurtherTheory.WessZuminoWitten
import Canon.Lemmas.ChernSimons.SectionFormula
import Canon.Lemmas.FurtherTheory.ChernSimons.BorderedIndex
import Canon.Lemmas.FurtherTheory.ChernSimons.BoundaryCycle
import Canon.Lemmas.FurtherTheory.ChernSimons.Caps
import Canon.Lemmas.FurtherTheory.ChernSimons.GaugeCocycle
import Canon.Lemmas.FurtherTheory.ChernSimons.Potential
import Canon.Lemmas.FurtherTheory.ChernSimons.SecondHomology
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.Gauge.TrivialisedProduct
import Canon.Lemmas.Geometry.Manifold.ChainStokes
import Canon.Lemmas.Manifold.CechDeRham.WedgeDifferential
import Canon.Lemmas.Manifold.Propagator.AntisymmetricPrimitive

/-!
# The Wess–Zumino–Witten lines are lines

If the form `-⅙ ⟨θ ∧ [θ ∧ θ]⟩` has integral periods, as it has for the form of a level, there is a
function on the two-chains of the group whose value on a boundary `∂c` is minus the integral of the
form over `c`. For a compact simply connected group its values on the images of a surface determine
the elements of the line up to a factor. The form is multiplicative up to the differential of
`⟨g⁻¹dg ∧ dh h⁻¹⟩`, so the products of elements of two lines are determined by one value.

## Main results

* `FurtherTheory.WessZuminoWitten.chainIntegral_eq_of_cycle`: integrals over a surface do not depend
  on the fundamental cycle.
* `FurtherTheory.WessZuminoWitten.pullback_mul_form`: the formula of Polyakov and Wiegmann.
* `FurtherTheory.WessZuminoWitten.line_apply_eq`: the values of an element of the line.
* `FurtherTheory.WessZuminoWitten.exists_line_apply_eq_one`,
  `FurtherTheory.WessZuminoWitten.line_ext`, `FurtherTheory.WessZuminoWitten.norm_line_apply`: the
  line is one-dimensional, with the modulus of the values as its norm.
* `FurtherTheory.WessZuminoWitten.isCocycle_of_apply`,
  `FurtherTheory.WessZuminoWitten.isProduct_of_apply`: cocycles and products are determined by one
  value.
-/

open Bundle MulOpposite Manifold ChernSimons LieGroup
open scoped Manifold ContDiff ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheory.WessZuminoWitten

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  (W : BorderedField I G)

omit [FiniteDimensional ℝ E] in
/-- The integral of a smooth two-form over the surface does not depend on the fundamental cycle. -/
theorem chainIntegral_eq_of_cycle {μ : (y : W.carrier) → TangentSpace W.IY y [⋀^Fin 2]→L[ℝ] ℝ}
    (hμ : IsSmoothForm W.IY μ) (y y' : SmoothFundamentalCycle W.orientation 2) :
    chainIntegral W.IY μ y.chain = chainIntegral W.IY μ y'.chain := by
  obtain ⟨i, rfl⟩ := BorderedField.exists_index_of_surface W y
  obtain ⟨i', rfl⟩ := BorderedField.exists_index_of_surface W y'
  obtain ⟨w, v, h, -⟩ := W.exists_relation i i'
  have h1 : extDeriv W.IY μ = 0 := form_eq_zero_of_finrank_lt (by rw [W.finrank_eq]; omega) _
  have h2 : pullback (𝓡 1) W.IY W.incl μ = 0 := form_eq_zero_of_finrank_lt (by simp) _
  have h3 := congrArg (chainIntegral W.IY μ) h
  rw [map_add, map_sub, ← chainIntegral_extDeriv_three hμ, h1, chainIntegral_zero,
    chainIntegral_pushChain, h2, chainIntegral_zero, add_zero] at h3
  exact (sub_eq_zero.1 h3.symm).symm

section Form

variable (P : LieGroup.InvariantQuadraticForm I G)
  {EY HY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {J : ModelWithCorners ℝ EY HY} {Y : Type} [TopologicalSpace Y] [ChartedSpace HY Y]

attribute [local instance] PrincipalBundle.rightMulAction in
/-- **The form of the lagrangian on a product**, the formula of Polyakov and Wiegmann. -/
theorem pullback_mul_form [IsManifold J ∞ Y] {g h : Y → G} (hg : ContMDiff J I ∞ g)
    (hh : ContMDiff J I ∞ h) :
    pullback J I (g * h) (form P) = pullback J I g (form P) +
      extDeriv J (gaugeForm P (pullback J I g (leftMaurerCartan I)) h) +
      pullback J I h (form P) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let Q := TrivialisedFields.product G Y
  have hQ : Q.IsSmooth J I (J.prod I) := TrivialisedFields.isSmooth_product I G J
  let τ : Q.E → G := Prod.snd
  have hτ : ContMDiff (J.prod I) I ∞ τ := contMDiff_snd
  let Θ : Q.connections I (J.prod I) hQ := ⟨PrincipalBundle.trivializationForm I (J.prod I) τ,
    PrincipalBundle.isConnection_trivializationForm hQ hτ fun _ _ => rfl⟩
  let r (k : Y → G) (y : Y) : Q.E := (y, k y)
  have hr : ∀ {k : Y → G}, ContMDiff J I ∞ k → ContMDiff J (J.prod I) ∞ (r k) := fun hk =>
    contMDiff_id.prodMk hk
  have hΘ : ∀ {k : Y → G} (hk : ContMDiff J I ∞ k),
      oneForm (fun y => Θ.1 (r k y) ∘L mfderiv J (J.prod I) (r k) y) =
        pullback J I k (leftMaurerCartan I) := fun {k} hk => by
    funext y
    refine ContinuousAlternatingMap.ext fun (v : Fin 1 → EY) => ?_
    obtain ⟨u, rfl⟩ : ∃ u, v = ![u] := ⟨v 0, funext fun i => by fin_cases i; rfl⟩
    have h1 := mfderiv_comp_apply_of_eq (g := τ) (f := r k) y
      (hτ.mdifferentiableAt (by simp)) ((hr hk).mdifferentiableAt (by simp)) rfl u
    exact (PrincipalBundle.trivializationForm_apply hτ _ _).trans
      (congrArg (mfderiv I I (fun h : G => (k y)⁻¹ * h) (k y)) h1.symm)
  have key := fun {k l : Y → G} (hk : ContMDiff J I ∞ k) (hl : ContMDiff J I ∞ l) =>
    PrincipalBundle.pullback_smul_chernSimonsForm P Θ (hr hk) hl
  have h1 : ∀ {k : Y → G}, ContMDiff J I ∞ k →
      pullback J (J.prod I) (r k) (Q.chernSimonsForm I (J.prod I) (k := 1) P Θ) =
        pullback J (J.prod I) (r fun _ => 1) (Q.chernSimonsForm I (J.prod I) (k := 1) P Θ) +
          pullback J I k (form P) := fun {k} hk => by
    have h := key (k := fun _ => 1) contMDiff_const hk
    rw [hΘ contMDiff_const, gaugeForm_maurerCartan_const, CechDeRham.extDeriv_zero, add_zero] at h
    refine Eq.trans (congrArg (fun f => pullback J (J.prod I) f _) (funext fun y => ?_)) h
    exact Prod.ext rfl (one_mul (k y)).symm
  have h2 := key hg hh
  rw [hΘ hg, h1 hg] at h2
  refine add_left_cancel ((h1 (hg.mul hh)).symm.trans (Eq.trans ?_ (h2.trans ?_)))
  · rfl
  · abel

end Form
section Data

variable [IsTopologicalGroup G] {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG]
  [MulAction G EG] {ξ : EG → BG} {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4}
  (D : UniversalData I G ξ lam)

/-- The universal Chern–Simons form pulled back by an orbit map is the form of the lagrangian. -/
theorem pullback_orbit_chernSimonsForm (e : D.bundle.E) :
    pullback I D.IP (fun g : G => op g • e) (D.bundle.chernSimonsForm I D.IP (k := 1) D.form
      ⟨D.connection, D.isConnection⟩) = form D.form := by
  refine (PrincipalBundle.pullback_smul_chernSimonsForm (IM := I) (r := fun _ : G => e) (h := id)
    D.form ⟨D.connection, D.isConnection⟩ contMDiff_const contMDiff_id).trans ?_
  rw [oneForm_comp_mfderiv_const, gaugeForm, wedgeOne_zero_left, CechDeRham.extDeriv_zero, add_zero,
    pullback_id, pullback_const, zero_add]

/-- The periods of the form of a level are integers. -/
instance : Fact (HasIntegralPeriods I (form D.form)) := by
  obtain ⟨e⟩ := D.nonempty_total
  have he : ContMDiff I D.IP ∞ fun g : G => op g • e :=
    D.isSmooth.contMDiff_smul.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨fun c hc => ?_⟩
  have h := D.cochain_pushChain_proj_eq_chernSimonsForm (c := pushChain he 3 c) (by
    rw [chainBoundary_pushChain, hc, map_zero])
  rw [chainIntegral_pushChain, pullback_orbit_chernSimonsForm, pushChain_pushChain,
    pushChain_congr (D.isSmooth.contMDiff_proj.comp he) contMDiff_const
      fun g => D.bundle.proj_smul (op g) e, D.cochain_pushChain_const] at h
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h.symm
  exact ⟨n, by rw [← hn, zsmul_eq_mul, mul_one]⟩

end Data

variable {P : LieGroup.InvariantQuadraticForm I G}

variable (P) in
/-- A function on the two-chains of the group whose value on a boundary `∂c` is minus the integral
of `-⅙ ⟨θ ∧ [θ ∧ θ]⟩` over `c`. -/
def IsGroupPotential (B : (SmoothSimplex I G 2 →₀ ℤ) →+ AddCircle (1 : ℝ)) : Prop :=
  ∀ c : SmoothSimplex I G 3 →₀ ℤ,
    B (chainBoundary 2 c) = -(chainIntegral I (form P) c : AddCircle (1 : ℝ))

variable (P) in
/-- There is such a function if the periods of the form are integers. -/
theorem exists_isGroupPotential [hP : Fact (HasIntegralPeriods I (form P))] :
    ∃ B, IsGroupPotential P B := by
  obtain ⟨B, hB⟩ := AddMonoidHom.exists_comp_eq_of_divisible
    (chainBoundary (I := I) (M := G) 2).toAddMonoidHom
    ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp
      (-(chainIntegral I (form P)).toAddMonoidHom)) fun c hc => by
    obtain ⟨n, hn⟩ := hP.out c hc
    show ((-chainIntegral I (form P) c : ℝ) : AddCircle (1 : ℝ)) = 0
    rw [hn, AddCircle.coe_eq_zero_iff]
    exact ⟨-n, by simp⟩
  exact ⟨B, fun c => (hB c).trans (AddCircle.coe_neg _)⟩

variable {W} {B : (SmoothSimplex I G 2 →₀ ℤ) →+ AddCircle (1 : ℝ)}

/-- The difference of the values at the images of a surface by two maps with the same boundary
values does not depend on the fundamental cycle. -/
theorem IsGroupPotential.sub_eq_of_cycle (hB : IsGroupPotential P B) {Γ₀ Γ₁ : W.carrier → G}
    (h₀ : ContMDiff W.IY I ∞ Γ₀) (h₁ : ContMDiff W.IY I ∞ Γ₁) (h : Γ₀ ∘ W.incl = Γ₁ ∘ W.incl)
    (y y' : SmoothFundamentalCycle W.orientation 2) :
    B (pushChain h₁ 2 y.chain) - B (pushChain h₀ 2 y.chain) =
      B (pushChain h₁ 2 y'.chain) - B (pushChain h₀ 2 y'.chain) := by
  obtain ⟨i, rfl⟩ := BorderedField.exists_index_of_surface W y
  obtain ⟨i', rfl⟩ := BorderedField.exists_index_of_surface W y'
  obtain ⟨w, v, hw, -⟩ := W.exists_relation i i'
  have h2 : ∀ {Γ : W.carrier → G} (hΓ : ContMDiff W.IY I ∞ Γ),
      B (pushChain hΓ 2 i'.surface.chain) - B (pushChain hΓ 2 i.surface.chain) =
        B (pushChain (hΓ.comp W.contMDiff_incl) 2 v) := fun {Γ} hΓ => by
    rw [← map_sub, ← map_sub, ← hw, map_add, map_add, ← chainBoundary_pushChain hΓ, hB,
      chainIntegral_pushChain, form_eq_zero_of_finrank_lt (by rw [W.finrank_eq]; omega)
        (pullback W.IY I Γ _), chainIntegral_zero, AddCircle.coe_zero, neg_zero, zero_add,
      pushChain_pushChain]
  have h3 := (h2 h₁).trans (Eq.trans
    (congrArg B (pushChain_congr _ _ (fun x => congrFun h.symm x) _ _)) (h2 h₀).symm)
  rw [sub_eq_sub_iff_add_eq_add] at h3 ⊢
  rw [add_comm, ← h3, add_comm]

/-- The number of the definition of the line. -/
theorem IsGroupPotential.phase_eq (hB : IsGroupPotential P B) {Γ₀ Γ₁ : W.carrier → G}
    {h₀ : ContMDiff W.IY I ∞ Γ₀} {h₁ : ContMDiff W.IY I ∞ Γ₁}
    {y : SmoothSimplex W.IY W.carrier 2 →₀ ℤ} {c : SmoothSimplex I G 3 →₀ ℤ}
    (hc : chainBoundary 2 c = pushChain h₀ 2 y - pushChain h₁ 2 y) :
    phase (chainIntegral I (form P) c) =
      AddCircle.toCircle (B (pushChain h₁ 2 y) - B (pushChain h₀ 2 y)) := by
  rw [phase, ← neg_neg (chainIntegral I (form P) c : AddCircle (1 : ℝ)), ← hB, hc, map_sub,
    neg_sub]

variable {γ : W.circles.carrier → G}

omit [FiniteDimensional ℝ E] in
/-- The images of a surface by two maps with the same boundary values differ by a cycle. -/
theorem chainBoundary_sub_eq_zero {Γ₀ Γ₁ : W.carrier → G} (h₀ : ContMDiff W.IY I ∞ Γ₀)
    (h₁ : ContMDiff W.IY I ∞ Γ₁) (h : Γ₀ ∘ W.incl = Γ₁ ∘ W.incl)
    (y : SmoothFundamentalCycle W.orientation 2) :
    chainBoundary 1 (pushChain h₀ 2 y.chain - pushChain h₁ 2 y.chain) = 0 := by
  obtain ⟨i, rfl⟩ := BorderedField.exists_index_of_surface W y
  rw [map_sub, chainBoundary_pushChain, chainBoundary_pushChain, i.chainBoundary_surface,
    pushChain_pushChain, pushChain_pushChain, sub_eq_zero]
  exact pushChain_congr _ _ (fun x => congrFun h x) _ _

variable [T2Space G] [CompactSpace G] [SimplyConnectedSpace G]

/-- **The values of an element of the line** at two extensions. -/
theorem line_apply_eq (hB : IsGroupPotential P B) (κ : line P W.orientation W.incl γ)
    (Γ₀ Γ₁ : Extension I W.IY W.incl γ) (y : SmoothFundamentalCycle W.orientation 2) :
    κ.1 Γ₁ = AddCircle.toCircle
      (B (pushChain Γ₁.2.1 2 y.chain) - B (pushChain Γ₀.2.1 2 y.chain)) * κ.1 Γ₀ := by
  obtain ⟨c, hc⟩ := SecondHomology.exists_chainBoundary_eq_of_simplyConnected _
    (chainBoundary_sub_eq_zero Γ₀.2.1 Γ₁.2.1 (Γ₀.2.2.trans Γ₁.2.2.symm) y)
  rw [← hB.phase_eq hc]
  exact κ.2 Γ₀ Γ₁ y c hc

/-- The values at the images of a surface by products of maps, for maps with given boundary
values. -/
theorem IsGroupPotential.mul_sub_mul (hB : IsGroupPotential P B) {g g' h h' : W.carrier → G}
    (hg : ContMDiff W.IY I ∞ g) (hg' : ContMDiff W.IY I ∞ g') (hh : ContMDiff W.IY I ∞ h)
    (hh' : ContMDiff W.IY I ∞ h') (eg : g ∘ W.incl = g' ∘ W.incl) (eh : h ∘ W.incl = h' ∘ W.incl)
    (y : SmoothFundamentalCycle W.orientation 2) :
    B (pushChain (hg.mul hh) 2 y.chain) - B (pushChain (hg'.mul hh') 2 y.chain) =
      (B (pushChain hg 2 y.chain) - B (pushChain hg' 2 y.chain)) +
        (B (pushChain hh 2 y.chain) - B (pushChain hh' 2 y.chain)) -
      ((chainIntegral W.IY (gaugeForm P (pullback W.IY I g (leftMaurerCartan I)) h) y.chain -
        chainIntegral W.IY (gaugeForm P (pullback W.IY I g' (leftMaurerCartan I)) h') y.chain :
          ℝ) : AddCircle (1 : ℝ)) := by
  have : SimplyConnectedSpace (G × G) := SimplyConnectedSpace.prod
  obtain ⟨i, rfl⟩ := BorderedField.exists_index_of_surface W y
  have hc : chainBoundary 1 (pushChain (hg.prodMk hh) 2 i.surface.chain -
      pushChain (hg'.prodMk hh') 2 i.surface.chain) = 0 := by
    rw [map_sub, chainBoundary_pushChain, chainBoundary_pushChain, i.chainBoundary_surface,
      pushChain_pushChain, pushChain_pushChain, sub_eq_zero]
    exact pushChain_congr _ _ (fun x => Prod.ext (congrFun eg x) (congrFun eh x)) _ _
  obtain ⟨C, hC⟩ := SecondHomology.exists_chainBoundary_eq_of_simplyConnected (I := I.prod I) _ hc
  have key : ∀ {f : G × G → G} (hf : ContMDiff (I.prod I) I ∞ f),
      B (pushChain (hf.comp (hg.prodMk hh)) 2 i.surface.chain) -
        B (pushChain (hf.comp (hg'.prodMk hh')) 2 i.surface.chain) =
          -(chainIntegral (I.prod I) (pullback (I.prod I) I f (form P)) C :
            AddCircle (1 : ℝ)) := fun {f} hf => by
    rw [← pushChain_pushChain (hg.prodMk hh) hf, ← pushChain_pushChain (hg'.prodMk hh') hf,
      ← map_sub, ← map_sub, ← hC, ← chainBoundary_pushChain hf, hB, chainIntegral_pushChain]
  have hθ : IsSmoothForm I (leftMaurerCartan I (G := G)) := isSmoothForm_maurerCartan
  have hω : IsSmoothForm I (form P) := isSmoothForm_form P
  have hσ := isSmoothForm_gaugeForm P (J := I.prod I) (g := Prod.snd)
    (hθ.pullback (contMDiff_fst (I := I) (J := I) (M := G) (N := G))) contMDiff_snd
  have hp : ∀ {k l : W.carrier → G} (hk : ContMDiff W.IY I ∞ k) (hl : ContMDiff W.IY I ∞ l),
      chainIntegral (I.prod I) (gaugeForm P (pullback (I.prod I) I Prod.fst
        (leftMaurerCartan I (G := G))) Prod.snd) (pushChain (hk.prodMk hl) 2 i.surface.chain) =
      chainIntegral W.IY (gaugeForm P (pullback W.IY I k (leftMaurerCartan I)) l)
        i.surface.chain := fun {k l} hk hl => by
    rw [chainIntegral_pushChain, pullback_gaugeForm P _
      (contMDiff_snd.mdifferentiable (n := ∞) (by simp))
      ((hk.prodMk hl).mdifferentiable (by simp)), ← pullback_comp
      (contMDiff_fst.mdifferentiable (n := ∞) (by simp)) ((hk.prodMk hl).mdifferentiable (by simp))]
    rfl
  have h1 := key (contMDiff_fst.mul contMDiff_snd)
  have h2 := key (contMDiff_fst (I := I) (J := I))
  have h3 := key (contMDiff_snd (I := I) (J := I))
  have h4 : chainIntegral (I.prod I) (pullback (I.prod I) I (Prod.fst * Prod.snd) (form P)) C =
      chainIntegral (I.prod I) (pullback (I.prod I) I Prod.fst (form P)) C +
        (chainIntegral W.IY (gaugeForm P (pullback W.IY I g (leftMaurerCartan I)) h)
            i.surface.chain -
          chainIntegral W.IY (gaugeForm P (pullback W.IY I g' (leftMaurerCartan I)) h')
            i.surface.chain) +
        chainIntegral (I.prod I) (pullback (I.prod I) I Prod.snd (form P)) C := by
    rw [pullback_mul_form P contMDiff_fst contMDiff_snd, chainIntegral_add
      ((hω.pullback contMDiff_fst).add hσ.extDeriv) (hω.pullback contMDiff_snd), chainIntegral_add
      (hω.pullback contMDiff_fst) hσ.extDeriv, chainIntegral_extDeriv_three hσ, hC, map_sub,
      hp hg hh, hp hg' hh']
  have h5 : ∀ (x z : AddCircle (1 : ℝ)) (a s b : ℝ), x = -(a : AddCircle (1 : ℝ)) →
      z = -(b : AddCircle (1 : ℝ)) → -((a + s + b : ℝ) : AddCircle (1 : ℝ)) = x + z - s := by
    rintro x z a s b rfl rfl
    rw [AddCircle.coe_add, AddCircle.coe_add]
    abel
  exact h1.trans ((congrArg (fun r : ℝ => -(r : AddCircle (1 : ℝ))) h4).trans (h5 _ _ _ _ _ h2 h3))

omit [T2Space G] [CompactSpace G] [SimplyConnectedSpace G] in
/-- The cocycle is determined by its value at the given map. -/
theorem isCocycle_of_apply {a : (y : W.carrier) → TangentSpace W.IY y [⋀^Fin 1]→L[ℝ] E}
    (ha : IsSmoothForm W.IY a) {g : W.carrier → G} (hg : ContMDiff W.IY I ∞ g)
    {κ : line P W.orientation W.incl (g ∘ W.incl)}
    (y : SmoothFundamentalCycle W.orientation 2)
    (h : κ.1 ⟨g, hg, rfl⟩ = phase (chainIntegral W.IY (gaugeForm P a g) y.chain)) :
    IsCocycle P a hg κ := fun Γ y' c hc => by
  rw [κ.2 ⟨g, hg, rfl⟩ Γ y' c hc, h,
    chainIntegral_eq_of_cycle W (isSmoothForm_gaugeForm P ha hg) y y', mul_comm]

variable [Fact (HasIntegralPeriods I (form P))]

/-- The values of an element of the line have the same modulus. -/
theorem norm_apply_eq_norm_apply (κ : line P W.orientation W.incl γ)
    (Γ₀ Γ₁ : Extension I W.IY W.incl γ) : ‖κ.1 Γ₁‖ = ‖κ.1 Γ₀‖ := by
  obtain ⟨B, hB⟩ := exists_isGroupPotential P
  obtain ⟨i⟩ := W.nonempty_index
  rw [line_apply_eq hB κ Γ₀ Γ₁ i.surface, norm_mul, Circle.norm_coe, one_mul]

/-- The norm of an element of the line is the modulus of any of its values. -/
theorem norm_line_apply (κ : line P W.orientation W.incl γ) (Γ : Extension I W.IY W.incl γ) :
    ‖κ.1 Γ‖ = ‖κ‖ :=
  le_antisymm (lp.norm_apply_le_norm ENNReal.top_ne_zero κ.1 Γ)
    (lp.norm_le_of_forall_le (norm_nonneg _) fun Γ' => (norm_apply_eq_norm_apply κ Γ Γ').le)

/-- An element of the line is determined by one value. -/
theorem line_ext {κ κ' : line P W.orientation W.incl γ} (Γ : Extension I W.IY W.incl γ)
    (h : κ.1 Γ = κ'.1 Γ) : κ = κ' := by
  obtain ⟨B, hB⟩ := exists_isGroupPotential P
  obtain ⟨i⟩ := W.nonempty_index
  refine Subtype.ext (lp.ext (funext fun Γ' => ?_))
  rw [line_apply_eq hB κ Γ Γ' i.surface, line_apply_eq hB κ' Γ Γ' i.surface, h]

variable (P) in
omit [T2Space G] [CompactSpace G] [SimplyConnectedSpace G] in
/-- The line has an element with value one at a given extension. -/
theorem exists_line_apply_eq_one (Γ : Extension I W.IY W.incl γ) :
    ∃ κ : line P W.orientation W.incl γ, κ.1 Γ = 1 := by
  obtain ⟨B, hB⟩ := exists_isGroupPotential P
  obtain ⟨i⟩ := W.nonempty_index
  let b (Γ' : Extension I W.IY W.incl γ) : AddCircle (1 : ℝ) :=
    B (pushChain Γ'.2.1 2 i.surface.chain)
  refine ⟨⟨⟨fun Γ' => (AddCircle.toCircle (b Γ' - b Γ) : ℂ), memℓp_infty ⟨1, ?_⟩⟩, ?_⟩, ?_⟩
  · rintro - ⟨Γ', rfl⟩
    exact (Circle.norm_coe _).le
  · intro Γ₀ Γ₁ y c hc
    show (AddCircle.toCircle (b Γ₁ - b Γ) : ℂ) = _ * (AddCircle.toCircle (b Γ₀ - b Γ) : ℂ)
    rw [hB.phase_eq hc, hB.sub_eq_of_cycle Γ₀.2.1 Γ₁.2.1 (Γ₀.2.2.trans Γ₁.2.2.symm) y i.surface,
      ← Circle.coe_mul, ← AddCircle.toCircle_add, sub_add_sub_cancel]
  · show (AddCircle.toCircle (b Γ - b Γ) : ℂ) = 1
    rw [sub_self, AddCircle.toCircle_zero, Circle.coe_one]

variable {γ₁ γ₂ : W.circles.carrier → G}

/-- **The product of elements of two lines** is determined by one pair of extensions and one
cycle. -/
theorem isProduct_of_apply {κ₁ : line P W.orientation W.incl γ₁}
    {κ₂ : line P W.orientation W.incl γ₂} {κ : line P W.orientation W.incl γ}
    (Γ₁ : Extension I W.IY W.incl γ₁) (Γ₂ : Extension I W.IY W.incl γ₂)
    (Γ : Extension I W.IY W.incl γ) (y : SmoothFundamentalCycle W.orientation 2)
    (hΓ : Γ.1 = Γ₁.1 * Γ₂.1)
    (h : κ.1 Γ = phase (-chainIntegral W.IY
      (gaugeForm P (pullback W.IY I Γ₁.1 (leftMaurerCartan I)) Γ₂.1) y.chain) *
        (κ₁.1 Γ₁ * κ₂.1 Γ₂)) :
    IsProduct P κ₁ κ₂ κ := by
  refine ⟨Γ.2.2.symm.trans ((congrArg (· ∘ W.incl) hΓ).trans (congrArg₂ (· * ·) Γ₁.2.2 Γ₂.2.2)),
    fun Γ₁' Γ₂' Γ' y' hΓ' => ?_⟩
  obtain ⟨B, hB⟩ := exists_isGroupPotential P
  have hθ : IsSmoothForm I (leftMaurerCartan I (G := G)) := isSmoothForm_maurerCartan
  have h1 := hB.mul_sub_mul Γ₁'.2.1 Γ₁.2.1 Γ₂'.2.1 Γ₂.2.1 (Γ₁'.2.2.trans Γ₁.2.2.symm)
    (Γ₂'.2.2.trans Γ₂.2.2.symm) y
  have h2 := isSmoothForm_gaugeForm P (hθ.pullback Γ₁'.2.1) Γ₂'.2.1
  rw [chainIntegral_eq_of_cycle W h2 y' y, line_apply_eq hB κ Γ Γ' y,
    line_apply_eq hB κ₁ Γ₁ Γ₁' y, line_apply_eq hB κ₂ Γ₂ Γ₂' y, h,
    pushChain_congr Γ'.2.1 (Γ₁'.2.1.mul Γ₂'.2.1) (congrFun hΓ'),
    pushChain_congr Γ.2.1 (Γ₁.2.1.mul Γ₂.2.1) (congrFun hΓ), h1]
  have key : ∀ (a b : AddCircle (1 : ℝ)) (s s' : ℝ) (k₁ k₂ : ℂ),
      (AddCircle.toCircle (a + b - ((s' - s : ℝ) : AddCircle (1 : ℝ))) : ℂ) *
        (phase (-s) * (k₁ * k₂)) =
          phase (-s') * (AddCircle.toCircle a * k₁ * (AddCircle.toCircle b * k₂)) := by
    intro a b s s' k₁ k₂
    have e : a + b - ((s' - s : ℝ) : AddCircle (1 : ℝ)) + ((-s : ℝ) : AddCircle (1 : ℝ)) =
        ((-s' : ℝ) : AddCircle (1 : ℝ)) + (a + b) := by
      rw [AddCircle.coe_sub, AddCircle.coe_neg, AddCircle.coe_neg]
      abel
    have e1 := congrArg (fun x => (AddCircle.toCircle x : ℂ)) e
    simp only [AddCircle.toCircle_add, Circle.coe_mul] at e1
    simp only [phase]
    linear_combination k₁ * k₂ * e1
  exact key _ _ _ _ _ _

end FurtherTheory.WessZuminoWitten
