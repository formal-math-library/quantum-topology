/-
Functions without jumps out of the tunnels but across one curve at the meridian.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.EndClassTest
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Stab.ModelTurns
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductFamilies
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedProductLenses

/-!
# One value out of the tunnels

If a curve at the meridian with the cores of the tunnels does not disconnect the surface, then
out of the halved bands of the tunnels a function that is constant on the regions of families of
small waves and jumps at the meridian across that curve alone has one value.

## Main results

* `KnotFloer.SurgeryFormula.isPreconnected_outside`: the surface without the bands and the curve.
* `KnotFloer.SurgeryFormula.eq_on_outside`: the one value.
* `KnotFloer.SurgeryFormula.eq_zero_of_outside`: a function whose jump on the curve is constant.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 FloerAnalysis FurtherProofs.RationalSurgery.FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer
  HeegaardFloer.CurveFamily

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} {F : WindingFrame S (t + 1)}
  {γ : Circle → S}

/-- The closed inner halves of the halved bands of the tunnels. -/
def innerTunnels (F : WindingFrame S (t + 1)) : Set S :=
  ⋃ j : Tunnel F, tunnelBand F j '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))

/-- The waves of a family lie in them. -/
theorem waveFamily_mem_inner {v : ℝ × ℝ} (hv : |v.1| + |v.2| ≤ 1 / 4) (γ : Circle → S)
    {j : Fin (t + 1)} (hj : j ≠ F.μ) (u : Circle) : waveFamily F v γ j u ∈ innerTunnels F := by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  refine mem_iUnion.2 ⟨⟨j, hj⟩, (s, 2 * Isotopy.wave v s), ⟨trivial, ?_⟩, ?_⟩
  · have := abs_le.1 ((Isotopy.abs_wave_le v s).trans hv)
    exact ⟨by simp only; linarith [this.1], by simp only; linarith [this.2]⟩
  · rw [waveFamily_exp v γ hj, tunnelBand]
    simp

variable [RiemannSurface S]

omit [RiemannSurface S] in
/-- A point out of the halved bands is out of their inner halves. -/
theorem notMem_inner {x : S} (hx : ∀ j, j ≠ F.μ → ∀ p : ℝ × ℝ, |p.2| < 1 → tunnelBand F j p ≠ x) :
    x ∉ innerTunnels F := fun h => by
  obtain ⟨j, p, ⟨-, hp⟩, e⟩ := mem_iUnion.1 h
  exact hx j j.2 p ((abs_le.2 hp).trans_lt (by norm_num)) e

/-- **The surface without the inner halves and the curve is open and preconnected.** -/
theorem isPreconnected_outside (hγ : Continuous γ) (hoff : MissesTunnels F γ)
    (hX : IsPreconnected (circleSet (waveFamily F 0 γ))ᶜ) {p : S} (hp : p ∉ range γ)
    (hp' : ∀ j, j ≠ F.μ → ∀ x : ℝ × ℝ, |x.2| < 1 → tunnelBand F j x ≠ p) :
    IsOpen (innerTunnels F ∪ range γ)ᶜ ∧ IsPreconnected (innerTunnels F ∪ range γ)ᶜ := by
  classical
  have := F.isOfType.compactSpace
  have hb : ∀ j, Isotopy.IsBand (tunnelBand F j) := isBandFamily_tunnelBand.isBand
  refine ⟨((isClosed_iUnion_of_finite fun j : Tunnel F => (hb j).isClosed_image_middle).union
    (isCompact_range hγ).isClosed).isOpen_compl, ?_⟩
  set e := (Fintype.equivFin (Tunnel F)).symm
  set G : Fin (Fintype.card (Tunnel F)) → ℝ × ℝ → S := fun i => tunnelBand F (e i)
  have hd : ∀ i l (x y : ℝ × ℝ), |x.2| < 1 → |y.2| < 1 → G i x = G l y → i = l :=
    fun i l x y hx hy h => e.injective
      (Subtype.ext ((isBandFamily_tunnelBand (F := F)).eq_of_apply_eq _ _ x y hx hy h))
  have hD : ∀ i (x : ℝ × ℝ), |x.2| < 1 → G i x ∉ range γ := by
    rintro i x hx ⟨u, hu⟩
    refine hoff _ (e i).2 (x.1, x.2 / 2) ?_ u hu.symm
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    linarith
  set B : ℝ → Set S := fun a => ((⋃ i, G i '' {x | |x.2| < a}) ∪ range γ)ᶜ
  have hcores : IsPreconnected ((⋃ i, range fun s => G i (s, 0)) ∪ range γ)ᶜ := by
    convert hX using 2
    ext x
    simp only [circleSet, mem_union, mem_iUnion]
    constructor
    · rintro (⟨i, s, rfl⟩ | ⟨u, rfl⟩)
      · refine ⟨(e i).1, Circle.exp s, ?_⟩
        rw [waveFamily_exp 0 γ (e i).2]
        simp [G, tunnelBand, Isotopy.wave]
      · exact ⟨F.μ, u, by rw [waveFamily_self]⟩
    · rintro ⟨j, u, rfl⟩
      rcases eq_or_ne j F.μ with rfl | hj
      · exact Or.inr ⟨u, by rw [waveFamily_self]⟩
      · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
        refine Or.inl ⟨e.symm ⟨j, hj⟩, s, ?_⟩
        simp [G, waveFamily_exp 0 γ hj, tunnelBand, Isotopy.wave]
  -- the open strips a little wider than the inner halves
  have hmem : ∀ a : Ioo (1 / 2 : ℝ) 1, p ∈ B a := fun a h => by
    rcases h with h | h
    · obtain ⟨i, x, hx, hxe⟩ := mem_iUnion.1 h
      exact hp' _ (e i).2 x (lt_trans (show |x.2| < a.1 from hx) a.2.2) hxe
    · exact hp h
  have heq : (innerTunnels F ∪ range γ)ᶜ = ⋃ a : Ioo (1 / 2 : ℝ) 1, B a := by
    refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun a => compl_subset_compl.2 ?_)
    · by_cases h1 : ∀ i (y : ℝ × ℝ), |y.2| < 1 → G i y ≠ x
      · refine mem_iUnion.2 ⟨⟨3 / 4, by norm_num, by norm_num⟩, fun h => hx (Or.inr ?_)⟩
        rcases h with h | h
        · obtain ⟨i, y, hy, hye⟩ := mem_iUnion.1 h
          exact absurd hye (h1 i y (lt_trans (show |y.2| < 3 / 4 from hy) (by norm_num)))
        · exact h
      · push Not at h1
        obtain ⟨i, y, hy, rfl⟩ := h1
        have hy2 : 1 / 2 < |y.2| := lt_of_not_ge fun h => hx (Or.inl
          (mem_iUnion.2 ⟨e i, y, ⟨trivial, abs_le.1 h⟩, rfl⟩))
        refine mem_iUnion.2 ⟨⟨|y.2|, hy2, hy⟩, fun h => hx (Or.inr ?_)⟩
        rcases h with h | h
        · obtain ⟨l, z, hz, hze⟩ := mem_iUnion.1 h
          replace hz : |z.2| < |y.2| := hz
          obtain rfl := hd l i z y (hz.trans hy) hy hze
          rw [((hb _).injective z y (hz.trans hy) hy hze).1] at hz
          exact absurd hz (lt_irrefl _)
        · exact h
    · rintro x (h | h)
      · obtain ⟨j, y, ⟨-, hy⟩, rfl⟩ := mem_iUnion.1 h
        refine Or.inl (mem_iUnion.2 ⟨e.symm j, y, (abs_le.2 hy).trans_lt a.2.1, ?_⟩)
        simp [G]
      · exact Or.inr h
  rw [heq]
  exact isPreconnected_iUnion ⟨p, mem_iInter.2 hmem⟩ fun a =>
    isPreconnected_diff_strips (fun i => hb _) hd hD (by linarith [a.2.1]) a.2.2 hcores

variable {ι : Type*} [Finite ι] {C : ι → Fin (t + 1) → Circle → S} {g : S → ℤ} {Z : Set S}

/-- **One value out of the tunnels.** -/
theorem eq_on_outside (hC : ∀ i, IsCurveFamily (C i))
    (hin : ∀ i k, k ≠ F.μ → ∀ u, C i k u ∈ innerTunnels F) (hZ : Z.Finite)
    (hCZ : ∀ i i', i ≠ i' → circleSet (C i) ∩ circleSet (C i') ⊆ Z)
    (hg : ∀ u ∈ (⋃ i, circleSet (C i))ᶜ,
      ∀ u' ∈ connectedComponentIn (⋃ i, circleSet (C i))ᶜ u, g u' = g u)
    (hγ : Continuous γ) (hoff : MissesTunnels F γ)
    (hX : IsPreconnected (circleSet (waveFamily F 0 γ))ᶜ)
    (hjump : ∀ i θ, C i F.μ (Circle.exp θ) ∉ range γ → C i F.μ (Circle.exp θ) ∉ Z →
      HasJump g (C i F.μ) θ 0) {p p' : S}
    (hp : ∀ j, j ≠ F.μ → ∀ x : ℝ × ℝ, |x.2| < 1 → tunnelBand F j x ≠ p)
    (hpγ : p ∉ range γ) (hpC : p ∉ (⋃ i, circleSet (C i)) ∪ Z)
    (hp' : ∀ j, j ≠ F.μ → ∀ x : ℝ × ℝ, |x.2| < 1 → tunnelBand F j x ≠ p')
    (hpγ' : p' ∉ range γ) (hpC' : p' ∉ (⋃ i, circleSet (C i)) ∪ Z) : g p = g p' := by
  obtain ⟨ho, hc⟩ := isPreconnected_outside hγ hoff hX hpγ hp
  refine HS.eq_of_hasJump_zero_on hC hZ hCZ hg ho hc (fun i k θ hK hnZ => ?_)
    (fun h => h.elim (notMem_inner hp) hpγ) hpC (fun h => h.elim (notMem_inner hp') hpγ') hpC'
  rcases eq_or_ne k F.μ with rfl | hk
  · exact hjump i θ (fun h => hK (Or.inr h)) hnZ
  · exact absurd (Or.inl (hin i k hk _)) hK

/-- **A constant jump across the curve is zero.**  If at the meridian the function jumps across no
curve but that of the family `i₀`, its jump there at an angle off the other families is zero. -/
theorem eq_zero_of_outside (hC : ∀ i, IsCurveFamily (C i))
    (hin : ∀ i k, k ≠ F.μ → ∀ u, C i k u ∈ innerTunnels F) (hZ : Z.Finite)
    (hCZ : ∀ i i', i ≠ i' → circleSet (C i) ∩ circleSet (C i') ⊆ Z)
    (hg : ∀ u ∈ (⋃ i, circleSet (C i))ᶜ,
      ∀ u' ∈ connectedComponentIn (⋃ i, circleSet (C i))ᶜ u, g u' = g u)
    {i₀ i₁ : ι} (hne : i₁ ≠ i₀) (hoff : MissesTunnels F (C i₀ F.μ))
    (hX : IsPreconnected (circleSet (waveFamily F 0 (C i₀ F.μ)))ᶜ)
    (hjump : ∀ i, i ≠ i₀ → ∀ θ, C i F.μ (Circle.exp θ) ∉ Z → HasJump g (C i F.μ) θ 0)
    {θ : ℝ} (hθZ : C i₀ F.μ (Circle.exp θ) ∉ Z)
    (hθ : ∀ i, i ≠ i₀ → ∀ j, C i₀ F.μ (Circle.exp θ) ∉ range (C i j)) {m : ℤ}
    (hm : HasJump g (C i₀ F.μ) θ m) : m = 0 := by
  classical
  have := F.isOfType.compactSpace
  set γ₀ := C i₀ F.μ with hγ₀
  -- the closed halved bands
  set B : Set S := ⋃ j : Tunnel F, tunnelBand F j '' (Icc 0 (2 * π) ×ˢ Icc (-1 : ℝ) 1)
  have hb : ∀ j, Isotopy.IsBand (tunnelBand F j) := isBandFamily_tunnelBand.isBand
  have hBc : IsClosed B := isClosed_iUnion_of_finite fun j : Tunnel F =>
    ((isCompact_Icc.prod isCompact_Icc).image (hb j).contMDiff.continuous).isClosed
  have hnear : ∀ᶠ y in 𝓝 (γ₀ (Circle.exp θ)),
      (∀ j, j ≠ F.μ → ∀ x : ℝ × ℝ, |x.2| < 1 → tunnelBand F j x ≠ y) ∧ y ∉ Z := by
    filter_upwards [hBc.isOpen_compl.mem_nhds (fun h => by
      obtain ⟨j, x, ⟨-, hx⟩, e⟩ := mem_iUnion.1 h
      refine hoff j j.2 (x.1, x.2 / 2) ?_ (Circle.exp θ) e
      rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      linarith [abs_le.2 hx]), hZ.isClosed.isOpen_compl.mem_nhds hθZ] with y hy hyZ
    refine ⟨fun j hj x hx e => hy ?_, hyZ⟩
    obtain ⟨r, hr, he⟩ := Periodic.exists_mem_Ico₀ (f := fun s => tunnelBand F j (s, x.2))
      (fun s => (hb j).periodic s x.2) Real.two_pi_pos x.1
    exact mem_iUnion.2 ⟨⟨j, hj⟩, (r, x.2), ⟨Ico_subset_Icc_self hr, abs_le.1 hx.le⟩,
      he.symm.trans e⟩
  have hev : ∀ i, i ≠ i₀ → ∀ᶠ ε : ℝ in 𝓝[>] 0,
      sidePoint γ₀ θ ε ∈ offCurves (range ∘ C i₀) (range ∘ C i) ∧
        sidePoint γ₀ θ (-ε) ∈ offCurves (range ∘ C i₀) (range ∘ C i) := fun i hi =>
    Stab.eventually_sidePoint_mem_offCurves (hC i₀) (hC i) (hθ i hi)
  have hside := tendsto_sidePoint γ₀ θ
  have h1 := (hside.eventually hnear).filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have h2 := ((hside.comp ((continuous_neg.tendsto' (0 : ℝ) 0 neg_zero))).eventually hnear
    ).filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have h3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, i ≠ i₀ →
      sidePoint γ₀ θ ε ∈ offCurves (range ∘ C i₀) (range ∘ C i) ∧
        sidePoint γ₀ θ (-ε) ∈ offCurves (range ∘ C i₀) (range ∘ C i) :=
    eventually_all.2 fun i => by
      by_cases hi : i = i₀
      · exact Eventually.of_forall fun _ h => absurd hi h
      · exact (hev i hi).mono fun _ h _ => h
  obtain ⟨ε, hε, ⟨hT, hZ₁⟩, ⟨hT', hZ₂⟩, hoffs⟩ := (hm.and (h1.and (h2.and h3))).exists
  simp only [comp_apply] at hT' hZ₂
  have hU : ∀ y, (∀ i, i ≠ i₀ → y ∈ offCurves (range ∘ C i₀) (range ∘ C i)) → y ∉ Z →
      y ∉ range γ₀ ∧ y ∉ (⋃ i, circleSet (C i)) ∪ Z := by
    intro y hy hyZ
    have hy₀ : y ∉ circleSet (C i₀) := fun h => hy i₁ hne (Or.inl h)
    refine ⟨fun h => hy₀ (mem_iUnion.2 ⟨_, h⟩), fun h => h.elim (fun h => ?_) hyZ⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    by_cases e : i = i₀
    · exact hy₀ (e ▸ hi)
    · exact hy i e (Or.inr hi)
  obtain ⟨ha, hb'⟩ := hU _ (fun i hi => (hoffs i hi).1) hZ₁
  obtain ⟨hc, hd⟩ := hU _ (fun i hi => (hoffs i hi).2) hZ₂
  have := eq_on_outside hC hin hZ hCZ hg ((hC i₀).continuous F.μ) hoff hX
    (fun i φ hφ hφZ => hjump i (fun e => hφ (by subst e; exact mem_range_self _)) φ hφZ)
    hT ha hb' hT' hc hd
  rw [← hε, this, sub_self]

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
