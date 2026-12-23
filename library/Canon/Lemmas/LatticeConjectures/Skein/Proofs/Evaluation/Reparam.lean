/-
Loose data with the squares parametrised anew.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Basic
import Canon.Bridge.Proofs.CGP.Graph.Transition
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Squares parametrised anew

Replacing each square of loose data by a smooth immersed square that is the same coupon gives
loose data with the same image figure.

## Main results

* `LatticeConjectures.Skein.isLoose_reparam`: the data stay loose.
* `LatticeConjectures.Skein.image_shapeFigure_reparam`: their image figure does not change.
-/

open CategoryTheory MonoidalCategory Set Function RibbonGraphB
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace LatticeConjectures.Skein

/-- A map of the square into itself that keeps a base on its level moves into the square there. -/
theorem snd_apply_nonneg_of_base (top : Bool) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    {σ : ℝ × ℝ → ℝ × ℝ} {A : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hA : HasFDerivAt σ A (x, level top))
    (hI : ∀ q ∈ unitSquare, (σ q).2 ∈ Icc (0 : ℝ) 1)
    (hlev : (σ (x, level top)).2 = level top) : 0 ≤ (A (0, 1)).2 := by
  have hpmem : ((x, level top) : ℝ × ℝ) ∈ unitSquare :=
    ⟨Ioo_subset_Icc_self hx, level_mem_Icc top⟩
  have hsnd : HasFDerivWithinAt (fun q => (σ q).2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp A) unitSquare (x, level top) :=
    (hasFDerivAt_snd.comp _ hA).hasFDerivWithinAt
  have hconv : Convex ℝ unitSquare := (convex_Icc 0 1).prod (convex_Icc 0 1)
  cases top
  · have hmin : IsLocalMinOn (fun q => (σ q).2) unitSquare (x, level false) :=
      eventually_nhdsWithin_of_forall fun q hq => by
        change (σ (x, level false)).2 ≤ (σ q).2
        rw [hlev]
        exact (hI q hq).1
    have hy : ((0, 1) : ℝ × ℝ) ∈ posTangentConeAt unitSquare (x, level false) :=
      mem_posTangentConeAt_of_segment_subset (hconv.segment_subset hpmem (by
        simp [unitSquare, level, hx.1.le, hx.2.le]))
    simpa using hmin.hasFDerivWithinAt_nonneg hsnd hy
  · have hmax : IsLocalMaxOn (fun q => (σ q).2) unitSquare (x, level true) :=
      eventually_nhdsWithin_of_forall fun q hq => by
        change (σ q).2 ≤ (σ (x, level true)).2
        rw [hlev]
        exact (hI q hq).2
    have hy : ((0, -1) : ℝ × ℝ) ∈ posTangentConeAt unitSquare (x, level true) :=
      mem_posTangentConeAt_of_segment_subset (hconv.segment_subset hpmem (by
        simp [unitSquare, level, hx.1.le, hx.2.le]))
    have h := hmax.hasFDerivWithinAt_nonpos hsnd hy
    rw [show ((0, -1) : ℝ × ℝ) = -(0, 1) by simp, map_neg] at h
    simpa using h

/-- **The transition between two parametrisations at a point of a base** has differential with
positive diagonal and no component from the base into the square. -/
theorem exists_transition_coeff {κ κ' : ℝ × ℝ → ℝ × ℝ × ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hκ' : ContDiff ℝ ∞ κ') (hinj : InjOn κ unitSquare)
    (hd : ∀ p ∈ unitSquare, Function.Injective (fderiv ℝ κ p))
    (hd' : ∀ p ∈ unitSquare, Function.Injective (fderiv ℝ κ' p))
    {ρ : unitSquare ≃ₜ unitSquare}
    (hρ : ∀ q : unitSquare, κ' q = κ (ρ q))
    (hb : ∀ q : unitSquare, ((ρ q : ℝ × ℝ).2 = 0 ↔ (q : ℝ × ℝ).2 = 0) ∧
      ((ρ q : ℝ × ℝ).2 = 1 ↔ (q : ℝ × ℝ).2 = 1))
    (hm : ∀ q q' : unitSquare, (q : ℝ × ℝ).2 = (q' : ℝ × ℝ).2 →
      (q : ℝ × ℝ).2 = 0 ∨ (q : ℝ × ℝ).2 = 1 →
        (q : ℝ × ℝ).1 ≤ (q' : ℝ × ℝ).1 → (ρ q : ℝ × ℝ).1 ≤ (ρ q' : ℝ × ℝ).1)
    (top : Bool) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∃ α > (0 : ℝ), ∃ β : ℝ, ∃ γ > (0 : ℝ),
      fderiv ℝ κ' (x, level top) (1, 0) =
        α • fderiv ℝ κ ((ρ (basePoint top x) : ℝ × ℝ)) (1, 0) ∧
      fderiv ℝ κ' (x, level top) (0, 1) =
        β • fderiv ℝ κ ((ρ (basePoint top x) : ℝ × ℝ)) (1, 0) +
          γ • fderiv ℝ κ ((ρ (basePoint top x) : ℝ × ℝ)) (0, 1) := by
  obtain ⟨L, hL, hLκ⟩ := exists_leftInverse_square hκ hinj hd
  set σ : ℝ × ℝ → ℝ × ℝ := fun p => L (κ' p) with hσ
  have hσs : ContDiff ℝ ∞ σ := hL.comp hκ'
  have hσρ : ∀ q : unitSquare, σ q = ρ q := fun q => by
    simp only [hσ, hρ]
    exact hLκ _ (ρ q).2
  have hor : level top = 0 ∨ level top = 1 := by cases top <;> simp [level]
  have hσbase : ∀ y ∈ Icc (0 : ℝ) 1, (σ (y, level top)).2 = level top := fun y hy => by
    rw [← basePoint_coe hy, hσρ]
    cases top
    · exact (hb _).1.2 rfl
    · exact (hb _).2.2 rfl
  set p : ℝ × ℝ := (x, level top) with hp
  have hpmem : p ∈ unitSquare := ⟨Ioo_subset_Icc_self hx, level_mem_Icc top⟩
  have hσp : σ p = (ρ (basePoint top x) : ℝ × ℝ) := by
    rw [← hσρ, basePoint_coe (Ioo_subset_Icc_self hx)]
  have hkey : fderiv ℝ κ' p = (fderiv ℝ κ (σ p)).comp (fderiv ℝ σ p) := by
    have h := Exists.fderiv_eq_of_eqOn_square (g := κ ∘ σ) (hκ'.differentiable (by simp))
      ((hκ.comp hσs).differentiable (by simp)) (fun q hq => by
        change κ' q = κ (σ q)
        rw [show q = ((⟨q, hq⟩ : unitSquare) : ℝ × ℝ) from rfl, hσρ, hρ]) hpmem
    rw [h, fderiv_comp p (hκ.differentiable (by simp) _) (hσs.differentiable (by simp) p)]
  set A := fderiv ℝ σ p with hA
  have hd₁ : HasFDerivAt σ A p := (hσs.differentiable (by simp) p).hasFDerivAt
  have hcurve : HasDerivAt (fun y : ℝ => ((y, level top) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x (level top))
  have hline : HasDerivAt (fun y => σ (y, level top)) (A (1, 0)) x :=
    HasFDerivAt.comp_hasDerivAt (l := σ) x hd₁ hcurve
  have hnh : Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have h10s : (A (1, 0)).2 = 0 := by
    have h2 : HasDerivAt (fun y => (σ (y, level top)).2) (A (1, 0)).2 x :=
      HasFDerivAt.comp_hasDerivAt (l := (Prod.snd : ℝ × ℝ → ℝ)) x hasFDerivAt_snd hline
    exact h2.unique ((hasDerivAt_const x (level top)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem hnh hσbase))
  have h10f : 0 ≤ (A (1, 0)).1 := by
    have h1 : HasDerivAt (fun y => (σ (y, level top)).1) (A (1, 0)).1 x :=
      HasFDerivAt.comp_hasDerivAt (l := (Prod.fst : ℝ × ℝ → ℝ)) x hasFDerivAt_fst hline
    have hmono : MonotoneOn (fun y => (σ (y, level top)).1) (Icc 0 1) := fun a ha b hb' hab => by
      change (σ (a, level top)).1 ≤ (σ (b, level top)).1
      rw [← basePoint_coe (top := top) ha, ← basePoint_coe (top := top) hb', hσρ, hσρ]
      refine hm _ _ rfl hor ?_
      rw [basePoint_coe ha, basePoint_coe hb']
      exact hab
    rw [← h1.deriv, ← derivWithin_of_mem_nhds hnh]
    exact hmono.derivWithin_nonneg
  have hAinj : Function.Injective A := by
    have h := hd' p hpmem
    rw [hkey, ContinuousLinearMap.coe_comp] at h
    exact Function.Injective.of_comp h
  have h10 : 0 < (A (1, 0)).1 := by
    refine lt_of_le_of_ne h10f fun h => ?_
    have h0 : A (1, 0) = A 0 := by
      rw [map_zero]
      exact Prod.ext h.symm h10s
    simpa using hAinj h0
  have h01n : (A (0, 1)).2 ≠ 0 := fun h => by
    have h0 : A (-((A (0, 1)).1 / (A (1, 0)).1), 1) = A 0 := by
      rw [map_zero, show ((-((A (0, 1)).1 / (A (1, 0)).1), 1) : ℝ × ℝ) =
        (-((A (0, 1)).1 / (A (1, 0)).1)) • (1, 0) + (0, 1) by simp, map_add, map_smul]
      refine Prod.ext ?_ (by simp [h10s, h])
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero]
      field_simp [h10.ne']
      ring
    simpa using hAinj h0
  have h01 : 0 < (A (0, 1)).2 := by
    refine lt_of_le_of_ne ?_ h01n.symm
    refine snd_apply_nonneg_of_base top hx hd₁ (fun q hq => ?_)
      (hσbase x (Ioo_subset_Icc_self hx))
    rw [show q = ((⟨q, hq⟩ : unitSquare) : ℝ × ℝ) from rfl, hσρ]
    exact (ρ _).2.2
  refine ⟨_, h10, (A (0, 1)).1, _, h01, ?_, ?_⟩ <;> rw [← hσp, hkey]
  · rw [ContinuousLinearMap.comp_apply, ← map_smul]
    congr 1
    exact Prod.ext (by simp) (by simp [h10s])
  · rw [ContinuousLinearMap.comp_apply, ← map_smul, ← map_smul, ← map_add]
    congr 1
    exact Prod.ext (by simp) (by simp)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Shape C}

/-- The data with the squares `Q`. -/
abbrev reparam (S : Shape C) (Q : Fin S.graph.coupons → ℝ × ℝ → ℝ × ℝ × ℝ) : Shape C :=
  Shape.mk S.graph S.colouring S.strand S.framing Q

variable {Q : Fin S.graph.coupons → ℝ × ℝ → ℝ × ℝ × ℝ}

/-- **Loose data with squares parametrised anew are loose.** -/
theorem isLoose_reparam (hS : S.IsLoose) (hQ : ∀ c, ContDiff ℝ ∞ (Q c))
    (himm : ∀ c, ∀ q ∈ unitSquare, Function.Injective (fderiv ℝ (Q c) q))
    (hsame : ∀ c, IsSameCoupon (unitSquare.domRestrict (S.plaque c))
      (unitSquare.domRestrict (Q c))) :
    (reparam S Q).IsLoose := by
  choose ρ hρ hb hm using hsame
  have hρ' : ∀ c (q : unitSquare), Q c q = S.plaque c (ρ c q) := fun c q => hρ c q
  have hlev : ∀ c top (q : unitSquare), (q : ℝ × ℝ).2 = level top →
      (ρ c q : ℝ × ℝ).2 = level top := by
    intro c top q hq
    cases top
    · exact (hb c q).1.2 hq
    · exact (hb c q).2.2 hq
  refine ⟨hS.closed, hS.strand_contDiff, hS.framing_contDiff, hQ, hS.framing_independent, himm,
    hS.annular_periodic, hS.strand_injective, fun c c' q hq q' hq' e => ?_,
    fun r c s hs q hq e => ?_, fun c top => ?_⟩
  · have e' : S.plaque c (ρ c ⟨q, hq⟩) = S.plaque c' (ρ c' ⟨q', hq'⟩) := by
      rw [← hρ' c ⟨q, hq⟩, ← hρ' c' ⟨q', hq'⟩]
      exact e
    obtain ⟨rfl, h⟩ := hS.plaque_injective c c' _ (ρ c _).2 _ (ρ c' _).2 e'
    exact ⟨rfl, congrArg Subtype.val ((ρ c).injective (Subtype.ext h))⟩
  · obtain ⟨b, top, hb', hs', h2⟩ := hS.strand_plaque r c s hs _ (ρ c ⟨q, hq⟩).2
      (e.trans (hρ' c ⟨q, hq⟩))
    refine ⟨b, top, hb', hs', ?_⟩
    cases top
    · exact (hb c ⟨q, hq⟩).1.1 h2
    · exact (hb c ⟨q, hq⟩).2.1 h2
  obtain ⟨xs, hsort, hmem, hlegs⟩ := hS.legs_attached c top
  set g : ℝ → ℝ := fun x => ((ρ c).symm (basePoint top x) : ℝ × ℝ).1 with hg
  have hglev : ∀ x, ((ρ c).symm (basePoint top x) : ℝ × ℝ).2 = level top := fun x => by
    have h := hb c ((ρ c).symm (basePoint top x))
    rw [(ρ c).apply_symm_apply] at h
    cases top
    · exact h.1.1 rfl
    · exact h.2.1 rfl
  have hgpt : ∀ x, basePoint top (g x) = (ρ c).symm (basePoint top x) := fun x =>
    Subtype.ext ((basePoint_coe ((ρ c).symm _).2.1).trans (Prod.ext rfl (hglev x).symm))
  have hor : level top = 0 ∨ level top = 1 := by cases top <;> simp [level]
  have hfg : ∀ x ∈ Icc (0 : ℝ) 1, (ρ c (basePoint top (g x)) : ℝ × ℝ) = (x, level top) :=
    fun x hx => by rw [hgpt, (ρ c).apply_symm_apply, basePoint_coe hx]
  have hgI : ∀ x ∈ Ioo (0 : ℝ) 1, g x ∈ Ioo (0 : ℝ) 1 := fun x hx => by
    have hgx : g x ∈ Icc (0 : ℝ) 1 := ((ρ c).symm (basePoint top x)).2.1
    have hne : g x ≠ 0 ∧ g x ≠ 1 := by
      constructor <;> intro h <;>
        have hfix := coupon_reparam_corner (hb c) (hm c) (basePoint top (g x))
          (by rw [basePoint_coe hgx]; simp [h]) (by rw [basePoint_coe hgx]; exact hor) <;>
        have h2 := congrArg (fun q : unitSquare => (q : ℝ × ℝ).1) hfix <;>
        simp only [hfg x (Ioo_subset_Icc_self hx), basePoint_coe hgx] at h2 <;>
        rw [h] at h2 <;> linarith [hx.1, hx.2]
    exact ⟨lt_of_le_of_ne hgx.1 hne.1.symm, lt_of_le_of_ne hgx.2 hne.2⟩
  refine ⟨xs.map g, ?_, ?_, ?_⟩
  · refine List.Pairwise.sortedLT (List.pairwise_map.2 ?_)
    refine hsort.pairwise.imp_of_mem fun {a b} ha hb' hab => ?_
    by_contra h
    have ha' := Ioo_subset_Icc_self (hmem a ha)
    have hb'' := Ioo_subset_Icc_self (hmem b hb')
    have hle := hm c (basePoint top (g b)) (basePoint top (g a)) rfl hor (by
      rw [basePoint_coe (Ioo_subset_Icc_self (hgI b (hmem b hb'))),
        basePoint_coe (Ioo_subset_Icc_self (hgI a (hmem a ha)))]
      exact not_lt.1 h)
    rw [hfg a ha', hfg b hb''] at hle
    exact absurd hle (not_le.2 hab)
  · simp only [List.mem_map]
    rintro _ ⟨x, hx, rfl⟩
    exact hgI x (hmem x hx)
  rw [List.forall₂_map_right_iff]
  change List.Forall₂ _ (S.graph.legs c top) xs
  generalize S.graph.legs c top = ls at hlegs ⊢
  induction hlegs with
  | nil => exact List.Forall₂.nil
  | @cons b x l l' h _ ih =>
    refine List.Forall₂.cons ?_ (ih (List.Pairwise.of_cons hsort.pairwise).sortedLT
      fun y hy => hmem y (List.mem_cons_of_mem _ hy))
    have hx := hmem x List.mem_cons_self
    obtain ⟨α, hα, β, γ, hγ, e10, e01⟩ := exists_transition_coeff (hS.plaque_contDiff c) (hQ c)
      (fun q hq q' hq' e => (hS.plaque_injective c c q hq q' hq' e).2) (hS.plaque_immersion c)
      (himm c) (hρ' c) (hb c) (hm c) top (hgI x hx)
    rw [hfg x (Ioo_subset_Icc_self hx)] at e10 e01
    obtain ⟨h1, ⟨a, b', hb', h2⟩, h3⟩ := h
    refine ⟨?_, ⟨(a - b' * outward top * (β / γ)) / α, b' / γ, div_pos hb' hγ, ?_⟩, ?_⟩
    · have hbp : Q c (g x, level top) = S.plaque c (x, level top) := by
        rw [← basePoint_coe (top := top) (Ioo_subset_Icc_self (hgI x hx)), hρ' c,
          hfg x (Ioo_subset_Icc_self hx)]
      exact h1.trans hbp.symm
    · change _ = _ • fderiv ℝ (Q c) (g x, level top) (1, 0) + _ • fderiv ℝ (Q c) _ (0, 1)
      rw [h2, e10, e01, smul_add, smul_smul, smul_smul, smul_smul, ← add_assoc, ← add_smul]
      congr 2
      · field_simp [hα.ne', hγ.ne']
        ring
      · field_simp [hγ.ne']
    · change 0 < det3 (fderiv ℝ (Q c) (g x, level top) (1, 0))
        (fderiv ℝ (Q c) (g x, level top) (0, 1)) _
      rw [e10, e01]
      refine lt_of_lt_of_eq (mul_pos (mul_pos hα hγ) h3) ?_
      simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring

/-- The image of the figure does not change. -/
theorem image_shapeFigure_reparam {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (ψ : ℝ × ℝ × ℝ → M)
    (hsame : ∀ c, IsSameCoupon (unitSquare.domRestrict (S.plaque c))
      (unitSquare.domRestrict (Q c))) :
    Figure.image I ψ (shapeFigure (reparam S Q)) = Figure.image I ψ (shapeFigure S) := by
  refine Prod.ext rfl (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨c, rfl⟩, hcol, h⟩
    exact ⟨_, ⟨c, rfl⟩, hcol, ((hsame c).comp_left ψ).trans h⟩
  · rintro ⟨_, ⟨c, rfl⟩, hcol, h⟩
    exact ⟨_, ⟨c, rfl⟩, hcol, ((hsame c).symm.comp_left ψ).trans h⟩

end LatticeConjectures.Skein
