/-
Maps that pull a connection back to a given one, and the forms on the bases of cylinders.
-/
import Canon.Lemmas.Gauge.BundleBase
import Canon.Lemmas.Gauge.ChernWeilPullback
import Canon.Lemmas.Geometry.Manifold.ChainIntegralPush
import Canon.Lemmas.Manifold.DeRhamHomotopy

/-!
# Classifying maps of connections and their cylinders

Let `P → B` be a smooth principal bundle with a connection `Θ`, `Ω` a four-form on `B` whose
pullback to `P` is the Chern–Weil form of `Θ`, and `Q → Y` a smooth principal bundle over a
manifold of dimension less than four with a form `A` that some equivariant map pulls back from
`Θ`.  A map of `X × Q` that pulls `Θ` back to `pr^* A` covers a map of `X × Y` along which `Ω`
pulls back to zero.

## Main results

* `PrincipalBundle.IsSmooth.exists_baseMap`: an equivariant map covers a smooth map of the bases.
* `PrincipalBundle.IsSmooth.exists_baseMap_prod`: the same for maps of `X × Q`.
* `PrincipalBundle.pullback_chernWeil_baseMap_eq_zero`: the vanishing.
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff Topology

universe u u'

set_option maxSynthPendingDepth 3

noncomputable section

/-- The pullback of a one-form by a composite is the pullback of the pullback. -/
theorem comp_mfderiv_comp
    {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
    {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN]
    {IN : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
    {EK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] {HK : Type*} [TopologicalSpace HK]
    {IK : ModelWithCorners ℝ EK HK} {K : Type*} [TopologicalSpace K] [ChartedSpace HK K]
    {V : Type*} [AddCommMonoid V] [TopologicalSpace V] [Module ℝ V]
    {g : N → K} (hg : MDifferentiable IN IK g) {f : M → N} (hf : MDifferentiable IM IN f)
    (Θ : ∀ y : K, TangentSpace IK y →L[ℝ] V) (x : M) :
    Θ ((g ∘ f) x) ∘L mfderiv IM IK (g ∘ f) x =
      (Θ (g (f x)) ∘L mfderiv IN IK g (f x)) ∘L mfderiv IM IN f x := by
  rw [mfderiv_comp x (hg (f x)) (hf x)]
  rfl

namespace PrincipalBundle

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type*} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  [IsManifold IB ∞ B] {P : PrincipalBundle.{u} G B} [ChartedSpace HP P.E] [IsManifold IP ∞ P.E]
  {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] {HY : Type*} [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]
  [IsManifold IY ∞ Y]
  {EQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type*} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{u'} G Y} [ChartedSpace HQ Q.E]
  [IsManifold IQ ∞ Q.E]
  {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold IX ∞ X]

/-- A smooth equivariant map of smooth principal bundles covers a smooth map of the bases. -/
theorem IsSmooth.exists_baseMap (hQ : Q.IsSmooth IY I IQ) (hP : P.IsSmooth IB I IP)
    {F : Q.E → P.E} (hF : ContMDiff IQ IP ∞ F)
    (hFg : ∀ (g : G) (q : Q.E), F (op g • q) = op g • F q) :
    ∃ f : Y → B, ContMDiff IY IB ∞ f ∧ ∀ q, f (Q.proj q) = P.proj (F q) := by
  choose s hs using Q.surjective_proj
  have hf : ∀ q, P.proj (F (s (Q.proj q))) = P.proj (F q) := by
    intro q
    obtain ⟨g, hg⟩ := Q.exists_smul_eq (hs (Q.proj q)).symm
    rw [← hg, hFg, P.proj_smul]
  refine ⟨fun b => P.proj (F (s b)), hQ.contMDiff_of_comp_proj ?_, hf⟩
  exact (hP.contMDiff_proj.comp hF).congr hf

omit [IsManifold IX ∞ X] in
/-- The product of a manifold with a smooth principal bundle has smooth local sections through
every point, so a smooth equivariant map of it covers a smooth map of the bases. -/
theorem IsSmooth.exists_baseMap_prod (hQ : Q.IsSmooth IY I IQ) (hP : P.IsSmooth IB I IP)
    {K : X × Q.E → P.E} (hK : ContMDiff (IX.prod IQ) IP ∞ K)
    (hKg : ∀ (g : G) (x : X) (q : Q.E), K (x, op g • q) = op g • K (x, q)) :
    ∃ k : X × Y → B, ContMDiff (IX.prod IY) IB ∞ k ∧
      ∀ x q, k (x, Q.proj q) = P.proj (K (x, q)) := by
  choose s hs using Q.surjective_proj
  have hf : ∀ x q, P.proj (K (x, s (Q.proj q))) = P.proj (K (x, q)) := by
    intro x q
    obtain ⟨g, hg⟩ := Q.exists_smul_eq (hs (Q.proj q)).symm
    rw [← hg, hKg, P.proj_smul]
  refine ⟨fun z => P.proj (K (z.1, s z.2)), fun z => ?_, hf⟩
  obtain ⟨U, t, hU, hz, ht, -, htU⟩ := hQ.exists_section (s z.2)
  rw [hs z.2] at hz
  refine ((hP.contMDiff_proj.comp hK).contMDiffAt.comp z
    (contMDiffAt_fst.prodMk (((ht.contMDiffAt (hU.mem_nhds hz))).comp z contMDiffAt_snd))
    ).congr_of_eventuallyEq ?_
  filter_upwards [(continuous_snd.tendsto z).eventually (hU.mem_nhds hz)] with r hr
  have := hf r.1 (t r.2)
  rw [htU r.2 hr] at this
  exact this

omit [IsManifold IX ∞ X] in
/-- A form on `X × Y` vanishes when its pullback to `X × Q` does. -/
theorem IsSmooth.eq_zero_of_pullback_prod (hQ : Q.IsSmooth IY I IQ) {n : ℕ}
    {η : (z : X × Y) → TangentSpace (IX.prod IY) z [⋀^Fin n]→L[ℝ] ℝ}
    (h : Manifold.pullback (IX.prod IQ) (IX.prod IY) (Prod.map id Q.proj) η = 0) : η = 0 := by
  refine Manifold.eq_zero_of_pullback_eq_zero (I := IX.prod IQ)
    (Function.surjective_id.prodMap Q.surjective_proj) (fun p v => ?_) h
  obtain ⟨U, t, hU, hp, ht, htp, htU⟩ := hQ.exists_section p.2
  have hsec : ContMDiffAt (IX.prod IY) (IX.prod IQ) ∞ (Prod.map id t)
      (Prod.map id Q.proj p) :=
    ContMDiffAt.prodMap' contMDiffAt_id (ht.contMDiffAt (hU.mem_nhds hp))
  refine ⟨mfderiv (IX.prod IY) (IX.prod IQ) (Prod.map id t) (Prod.map id Q.proj p) v, ?_⟩
  have h1 := mfderiv_comp_apply_of_eq (g := Prod.map (id : X → X) Q.proj)
    (f := Prod.map (id : X → X) t) (y := p) (Prod.map id Q.proj p)
    ((contMDiff_id.prodMap hQ.contMDiff_proj).mdifferentiableAt (by simp))
    (hsec.mdifferentiableAt (by simp)) (Prod.ext rfl htp) v
  have h2 : (Prod.map (id : X → X) Q.proj ∘ Prod.map (id : X → X) t) =ᶠ[𝓝 (Prod.map id Q.proj p)]
      id := by
    filter_upwards [(continuous_snd.tendsto (Prod.map id Q.proj p)).eventually (hU.mem_nhds hp)]
      with r hr
    exact Prod.ext rfl (htU r.2 hr)
  rw [h2.mfderiv_eq, mfderiv_id] at h1
  exact h1.symm

variable [LieGroup I ∞ G] [FiniteDimensional ℝ E] {p : ℕ} {pol : LieGroup.invariantForms I G p}
  {Θ : ∀ x : P.E, TangentSpace IP x →L[ℝ] GroupLieAlgebra I G}
  {A : ∀ x : Q.E, TangentSpace IQ x →L[ℝ] GroupLieAlgebra I G}
  {Ω : (b : B) → TangentSpace IB b [⋀^Fin (2 * p)]→L[ℝ] ℝ}

/-- Along the base of a map of `X × Q` that pulls `Θ` back to `pr^* A` the form `Ω` pulls back to
zero, when some map of `Q` pulls `Θ` back to `A` and the base of `Q` has dimension less than the
degree of `Ω`. -/
theorem pullback_chernWeil_baseMap_eq_zero [FiniteDimensional ℝ EY]
    (hdim : Module.finrank ℝ EY < 2 * p) (hP : P.IsSmooth IB I IP) (hQ : Q.IsSmooth IY I IQ)
    (hΘ : P.IsConnection I IP hP Θ)
    (hΩ : Manifold.pullback IP IB P.proj Ω = LieGroup.invariantForms.chernWeilForm I IP pol Θ)
    {F : Q.E → P.E} (hF : ContMDiff IQ IP ∞ F)
    (hFg : ∀ (g : G) (q : Q.E), F (op g • q) = op g • F q)
    (hFA : ∀ q, Θ (F q) ∘L mfderiv IQ IP F q = A q)
    {K : X × Q.E → P.E} (hK : ContMDiff (IX.prod IQ) IP ∞ K)
    (hKA : ∀ z, Θ (K z) ∘L mfderiv (IX.prod IQ) IP K z =
      A z.2 ∘L mfderiv (IX.prod IQ) IQ Prod.snd z)
    {k : X × Y → B} (hk : ContMDiff (IX.prod IY) IB ∞ k)
    (hkK : ∀ x q, k (x, Q.proj q) = P.proj (K (x, q))) :
    Manifold.pullback (IX.prod IY) IB k Ω = 0 := by
  have hd := fun x => differentiableWithinAt_formInChart_of_mem_connections (hP := hP)
    (Θ := Θ) hΘ x
  obtain ⟨f, hf, hfF⟩ := hQ.exists_baseMap hP hF hFg
  have hcomp : ∀ z : X × Q.E, Θ (K z) ∘L mfderiv (IX.prod IQ) IP K z =
      Θ ((F ∘ Prod.snd) z) ∘L mfderiv (IX.prod IQ) IP (F ∘ Prod.snd) z := by
    intro z
    rw [hKA z, comp_mfderiv_comp (hF.mdifferentiable (by simp))
      (contMDiff_snd.mdifferentiable (n := ∞) (by simp)), hFA]
  refine hQ.eq_zero_of_pullback_prod ?_
  have e1 : Manifold.pullback (IX.prod IQ) IB (P.proj ∘ K) Ω =
      Manifold.pullback (IX.prod IQ) IB (P.proj ∘ (F ∘ Prod.snd)) Ω := by
    have h := LieGroup.pullback_chernWeilForm_eq_of_comp_mfderiv_eq hK (hF.comp contMDiff_snd)
      pol hd (funext hcomp)
    rw [← hΩ] at h
    rw [Manifold.pullback_comp (hP.contMDiff_proj.mdifferentiable (by simp))
        (hK.mdifferentiable (by simp)),
      Manifold.pullback_comp (hP.contMDiff_proj.mdifferentiable (by simp))
        ((hF.comp contMDiff_snd).mdifferentiable (by simp))]
    exact h
  have e2 : P.proj ∘ (F ∘ Prod.snd) = f ∘ (Q.proj ∘ (Prod.snd : X × Q.E → Q.E)) :=
    funext fun z => (hfF z.2).symm
  have hkc : P.proj ∘ K = k ∘ Prod.map id Q.proj := funext fun z => (hkK z.1 z.2).symm
  rw [e2, hkc, Manifold.pullback_comp (hk.mdifferentiable (by simp))
      ((contMDiff_id.prodMap hQ.contMDiff_proj).mdifferentiable (by simp)),
    Manifold.pullback_comp (g := f) (hf.mdifferentiable (by simp))
      ((hQ.contMDiff_proj.comp contMDiff_snd).mdifferentiable (by simp)),
    Manifold.form_eq_zero_of_finrank_lt (I := IY) hdim (Manifold.pullback IY IB f Ω),
    Manifold.pullback_zero] at e1
  exact e1

end PrincipalBundle
