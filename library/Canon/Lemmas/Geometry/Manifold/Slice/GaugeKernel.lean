/-
Kernels on the quotient by a gauge group.
-/
import Canon.Lemmas.Geometry.Manifold.Slice.GaugeDescent

/-!
# Kernels on a gauge quotient

Let `q : N → M` present a finite-dimensional manifold as the orbit space of the gauge group `Ω`,
let `ev` be trivial on `Ω` and suppose that every vector of the kernel of its differential at one
is the velocity of a curve in `Ω`. Then the kernels of the differentials of `q` and of the
invariant consist of the directions of these vectors, and a form on `M` that pulls back to
`α + Ψ^*ε` with `α` weakly nondegenerate has no nonzero kernel vector that is killed by the
differential of the induced map.

## Main results

* `Manifold.IsGaugeQuotient.mfderiv_eq_zero_iff`: the kernel of `dq`.
* `Manifold.IsGaugeCover.exists_mfderiv_smul_eq`: the kernel of `d hol`.
* `Manifold.IsGaugeQuotient.eq_zero_of_kernel`: minimal degeneracy.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {EL : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL] {HL : Type*} [TopologicalSpace HL]
  {IL : ModelWithCorners ℝ EL HL}
  {L : Type*} [TopologicalSpace L] [ChartedSpace HL L] [Group L] [LieGroup IL ∞ L]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MulAction L V]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] {HG : Type*} [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G] [ChartedSpace HG G]
  {ι : Type*} {Ω : Subgroup L} {hol : V → G} {U : ι → Set G} {σ : ι → G → V} {g : ι → V → L}
  {EK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  {HK : Type*} [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace HK G'] [One G'] {ev : L → G'}

omit [LieGroup IL ∞ L] in
/-- A curve in the kernel of a map has velocity in the kernel of its differential. -/
theorem mfderiv_apply_eq_zero_of_eventually {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] {c : P → L} {x₀ : P}
    (hev : MDifferentiableAt IL IK ev 1) (hΩ : ∀ u ∈ Ω, ev u = 1)
    (hc : MDifferentiableAt IP IL c x₀) (hc₁ : c x₀ = 1) (hcΩ : ∀ᶠ x in 𝓝 x₀, c x ∈ Ω)
    (w : TangentSpace IP x₀) : mfderiv IL IK ev 1 (mfderiv IP IL c x₀ w) = 0 := by
  have h1 := mfderiv_comp_apply_of_eq (g := ev) (f := c) x₀ hev hc hc₁ w
  have h2 : ev ∘ c =ᶠ[𝓝 x₀] fun _ => (1 : G') := hcΩ.mono fun x hx => hΩ _ hx
  rw [h2.mfderiv_eq, mfderiv_const] at h1
  exact h1.symm.trans rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MulAction L N]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M]
  {Ψ : N → V} {q : N → M} {Φ : M → G}
  (hev : MDifferentiableAt IL IK ev 1) (hΩ : ∀ u ∈ Ω, ev u = 1)
  (hcurve : ∀ ξ : TangentSpace IL (1 : L), mfderiv IL IK ev 1 ξ = 0 →
    ∃ c : ℝ → L, MDifferentiableAt 𝓘(ℝ) IL c 0 ∧ c 0 = 1 ∧ (∀ᶠ t in 𝓝 0, c t ∈ Ω) ∧
      mfderiv 𝓘(ℝ) IL c 0 (1 : ℝ) = ξ)

namespace IsGaugeQuotient

variable (hQ : IsGaugeQuotient IL I Ω hol Ψ q Φ) (h : IsGaugeCover IL IG Ω hol U σ g)
  (hq : ContMDiff I J ∞ q) (hd : ∀ z, Surjective (mfderiv I J q z))
include hev hΩ hcurve hQ h hq hd

/-- **The kernel of the differential of the projection.** -/
theorem mfderiv_eq_zero_iff (z : N) (u : TangentSpace I z) :
    mfderiv I J q z u = 0 ↔ ∃ ξ : TangentSpace IL (1 : L),
      mfderiv IL IK ev 1 ξ = 0 ∧ mfderiv IL I (fun k : L => k • z) 1 ξ = u := by
  refine ⟨fun hu => ?_, fun ⟨ξ, hξ, he⟩ => ?_⟩
  · obtain ⟨c, hcd, hc₁, hcΩ, hcv⟩ :=
      hQ.exists_generator hq h (hQ.exists_section h hq hd) (v := u) hu
    exact ⟨_, mfderiv_apply_eq_zero_of_eventually hev hΩ hcd hc₁ hcΩ u, hcv⟩
  · obtain ⟨c, hcd, hc₁, hcΩ, hcv⟩ := hcurve ξ hξ
    rw [← he, ← hcv]
    exact hQ.mfderiv_smul_curve_eq_zero hq hcd hc₁ hcΩ z _

end IsGaugeQuotient

include hev hΩ in
/-- **The kernel of the differential of the invariant.** -/
theorem IsGaugeCover.exists_mfderiv_smul_eq (h : IsGaugeCover IL IG Ω hol U σ g)
    (hV : ContMDiff (IL.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞ fun x : L × V => x.1 • x.2)
    {a β : V} (hβ : mfderiv 𝓘(ℝ, V) IG hol a β = 0) :
    ∃ ξ : TangentSpace IL (1 : L), mfderiv IL IK ev 1 ξ = 0 ∧
      mfderiv IL 𝓘(ℝ, V) (fun k : L => k • a) 1 ξ = β := by
  obtain ⟨i, hi⟩ := h.exists_mem (hol a)
  set c : V → L := fun b => g i b * (g i a)⁻¹
  have hUa : hol ⁻¹' U i ∈ 𝓝 a :=
    ((h.isOpen i).preimage h.contMDiff_hol.continuous).mem_nhds hi
  have hgd : MDifferentiableAt 𝓘(ℝ, V) IL (g i) a :=
    ((h.contMDiffOn_gauge i).contMDiffAt hUa).mdifferentiableAt (by simp)
  have hcd : MDifferentiableAt 𝓘(ℝ, V) IL c a :=
    ((((h.contMDiffOn_gauge i).mul contMDiffOn_const).contMDiffAt hUa)).mdifferentiableAt (by simp)
  have hc₁ : c a = 1 := mul_inv_cancel _
  have hcΩ : ∀ᶠ b in 𝓝 a, c b ∈ Ω := eventually_of_mem hUa fun b hb =>
    mul_mem (h.gauge_mem i b hb) (inv_mem (h.gauge_mem i a hi))
  refine ⟨_, mfderiv_apply_eq_zero_of_eventually hev hΩ hcd hc₁ hcΩ β, ?_⟩
  have hold : MDifferentiableAt 𝓘(ℝ, V) IG hol a :=
    (h.contMDiff_hol.mdifferentiable (by simp)) a
  have hsd : MDifferentiableAt IG 𝓘(ℝ, V) (σ i) (hol a) :=
    ((h.contMDiffOn_section i).contMDiffAt ((h.isOpen i).mem_nhds hi)).mdifferentiableAt (by simp)
  set act : L × V → V := fun x => x.1 • x.2
  have had : ∀ x, MDifferentiableAt (IL.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) act x := fun x =>
    (hV.mdifferentiable (by simp)) x
  have hid : act ∘ (fun b => (g i b, σ i (hol b))) =ᶠ[𝓝 a] id :=
    eventually_of_mem hUa fun b hb => h.gauge_smul i b hb
  have hcst : act ∘ (fun b => (g i b, σ i (hol a))) = (fun k : L => k • a) ∘ c := funext fun b => by
    show g i b • σ i (hol a) = (g i b * (g i a)⁻¹) • a
    rw [mul_smul, h.inv_gauge_smul hi]
  have hact : MDifferentiableAt IL 𝓘(ℝ, V) (fun k : L => k • a) 1 :=
    ((hV.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp)) 1
  have hσd : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (fun b => σ i (hol b)) a := hsd.comp a hold
  have hσ0 : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun b => σ i (hol b)) a β = 0 :=
    (mfderiv_comp_apply a hsd hold β).trans
      ((congrArg (mfderiv IG 𝓘(ℝ, V) (σ i) (hol a)) hβ).trans (map_zero _))
  have h1 := mfderiv_comp_apply a (had _) (hgd.prodMk hσd) β
  have h2 := mfderiv_comp_apply a (had _) (hgd.prodMk (mdifferentiableAt_const (c := σ i (hol a))))
    β
  have h3 := mfderiv_comp_apply_of_eq (g := fun k : L => k • a) (f := c) a hact hcd hc₁ β
  rw [hid.mfderiv_eq, mfderiv_id, hgd.mfderiv_prod hσd] at h1
  rw [hcst, hgd.mfderiv_prod mdifferentiableAt_const, mfderiv_const] at h2
  refine h3.symm.trans (h2.trans (Eq.trans ?_ h1.symm))
  exact congrArg (mfderiv (IL.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) act (g i a, σ i (hol a)))
    (Prod.ext rfl hσ0.symm)

namespace IsGaugeQuotient

variable (hQ : IsGaugeQuotient IL I Ω hol Ψ q Φ) (h : IsGaugeCover IL IG Ω hol U σ g)
  (hq : ContMDiff I J ∞ q) (hd : ∀ z, Surjective (mfderiv I J q z))
include hev hΩ hcurve hQ h hq hd

/-- **Minimal degeneracy.** For a weakly nondegenerate `α`, a form `η` with `q^*η = α + Ψ^*ε` has
no nonzero kernel vector killed by `dΦ`. -/
theorem eq_zero_of_kernel
    (hV : ContMDiff (IL.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞ fun x : L × V => x.1 • x.2)
    (hΦ : MDifferentiable J IG Φ)
    {α : (z : N) → TangentSpace I z [⋀^Fin 2]→L[ℝ] ℝ}
    (hαn : ∀ z u, (∀ w, α z ![u, w] = 0) → u = 0)
    {ε : (a : V) → TangentSpace 𝓘(ℝ, V) a [⋀^Fin 2]→L[ℝ] ℝ}
    {η : (m : M) → TangentSpace J m [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : pullback I J q η = α + pullback I 𝓘(ℝ, V) Ψ ε) {m : M} {x : TangentSpace J m}
    (hx : ∀ y, η m ![x, y] = 0) (hΦx : mfderiv J IG Φ m x = 0) : x = 0 := by
  obtain ⟨z, rfl⟩ := hQ.isOpenQuotientMap.surjective m
  have hΨd : MDifferentiableAt I 𝓘(ℝ, V) Ψ z := (hQ.contMDiff.mdifferentiable (by simp)) z
  have hact : MDifferentiableAt IL I (fun k : L => k • z) 1 :=
    ((hQ.contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp)) 1
  have hΦc : ∀ u, mfderiv J IG Φ (q z) (mfderiv I J q z u) =
      mfderiv 𝓘(ℝ, V) IG hol (Ψ z) (mfderiv I 𝓘(ℝ, V) Ψ z u) := fun u => by
    have h1 := mfderiv_comp_apply z (hΦ (q z)) ((hq.mdifferentiable (by simp)) z) u
    have h2 := mfderiv_comp_apply z ((h.contMDiff_hol.mdifferentiable (by simp)) (Ψ z)) hΨd u
    rw [show Φ ∘ q = hol ∘ Ψ from funext hQ.map_apply] at h1
    exact h1.symm.trans h2
  obtain ⟨u, rfl⟩ := hd z x
  obtain ⟨ξ, hξ, hξu⟩ := h.exists_mfderiv_smul_eq hev hΩ hV
    ((hΦc u).symm.trans hΦx)
  set v : TangentSpace I z := mfderiv IL I (fun k : L => k • z) 1 ξ
  have hv : mfderiv I J q z v = 0 :=
    (hQ.mfderiv_eq_zero_iff hev hΩ hcurve h hq hd z v).2 ⟨ξ, hξ, rfl⟩
  have hΨv : mfderiv I 𝓘(ℝ, V) Ψ z v = mfderiv I 𝓘(ℝ, V) Ψ z u := by
    have hsame : mfderiv I 𝓘(ℝ, V) Ψ z v =
        mfderiv IL 𝓘(ℝ, V) (fun k : L => k • Ψ z) 1 ξ := by
      obtain ⟨c, hcd, hc₁, hcΩ, hcv⟩ := hcurve ξ hξ
      have hactV : MDifferentiableAt IL 𝓘(ℝ, V) (fun k : L => k • Ψ z) 1 :=
        ((hV.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp)) 1
      have e1 := mfderiv_comp_apply_of_eq (g := fun k : L => k • Ψ z) (f := c) 0 hactV hcd hc₁
        (1 : ℝ)
      have e2 := mfderiv_comp_apply_of_eq (g := fun k : L => k • z) (f := c) 0 hact hcd hc₁ (1 : ℝ)
      have hcomp : MDifferentiableAt 𝓘(ℝ) I ((fun k : L => k • z) ∘ c) 0 :=
        (hc₁.symm ▸ hact : MDifferentiableAt IL I (fun k : L => k • z) (c 0)).comp 0 hcd
      have e3 := mfderiv_comp_apply_of_eq (g := Ψ) (f := (fun k : L => k • z) ∘ c) 0 hΨd hcomp
        (show c 0 • z = z by rw [hc₁, one_smul]) (1 : ℝ)
      have hev' : Ψ ∘ ((fun k : L => k • z) ∘ c) =ᶠ[𝓝 0] (fun k : L => k • Ψ z) ∘ c :=
        hcΩ.mono fun t ht => hQ.map_smul _ ht z
      rw [hev'.mfderiv_eq] at e3
      rw [hcv] at e1 e2
      exact (congrArg (mfderiv I 𝓘(ℝ, V) Ψ z) e2.symm).trans (e3.symm.trans e1)
    exact hsame.trans hξu
  have hnd : u - v = 0 := hαn z _ fun w => by
    have h1 := congrArg (fun β : (z : N) → TangentSpace I z [⋀^Fin 2]→L[ℝ] ℝ => β z ![u - v, w]) hη
    simp only [pullback_apply, Pi.add_apply, ContinuousAlternatingMap.add_apply] at h1
    have e1 : (fun i => mfderiv I J q z (![u - v, w] i)) =
        ![mfderiv I J q z (u - v), mfderiv I J q z w] := funext fun i => by fin_cases i <;> rfl
    have e2 : (fun i => mfderiv I 𝓘(ℝ, V) Ψ z (![u - v, w] i)) =
        ![mfderiv I 𝓘(ℝ, V) Ψ z (u - v), mfderiv I 𝓘(ℝ, V) Ψ z w] :=
      funext fun i => by fin_cases i <;> rfl
    rw [e1, e2] at h1
    rw [map_sub, map_sub, hv, sub_zero, hΨv, sub_self, hx,
      (ε (Ψ z)).map_coord_zero (m := ![(0 : TangentSpace 𝓘(ℝ, V) (Ψ z)), _]) 0 rfl, add_zero] at h1
    exact h1.symm
  rw [sub_eq_zero.1 hnd]
  exact hv

end IsGaugeQuotient

end Manifold
