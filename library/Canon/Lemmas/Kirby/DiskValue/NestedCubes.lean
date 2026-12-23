/-
Contents of cubes inside another cube.
-/
import Canon.Lemmas.Kirby.DiskValue.LevelWindow
import Canon.Lemmas.Kirby.DiskValue.Parts
import Canon.Lemmas.Kirby.DiskValue.RingedMotion

/-!
# Cubes inside a box

A diagram of strands has windows, and some of their contents are replaced.  This is read in a box
that contains one of the windows.

## Main results

* `Kirby.DiskValue.IsWindow.exists_inner`: a window inside a box.
* `Kirby.DiskValue.exists_ringed`: rings in place of some of the disks.
* `Kirby.DiskValue.meetsIn_of_figure_eq`: the new contents of a box.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB TangleB
open Kirby.KirbyTangleCat FurtherNotions FurtherNotions.KirbyPlug FurtherNotions.KirbyPlug.Enlargement
open FurtherNotions.CubeReplace FurtherNotions.KirbyValue
open scoped ContDiff Topology

universe w v u

noncomputable section

namespace Kirby.DiskValue

section Figures

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {T R U : Figure C} {Δ : Set (ℝ × ℝ × ℝ)} {Z : Boundary C} {Ω Φ Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The interior of a box. -/
theorem mem_image_cornerBox_openCube {p q z : ℝ × ℝ × ℝ} (h₁ : z.1 ∈ Ioo p.1 q.1)
    (h₂ : z.2.1 ∈ Ioo p.2.1 q.2.1) (h₃ : z.2.2 ∈ Ioo p.2.2 q.2.2) :
    z ∈ cornerBox p q '' openCube := by
  have key : ∀ {a b t : ℝ}, t ∈ Ioo a b → (t - a) / (b - a) ∈ Ioo 0 1 ∧
      a + (b - a) * ((t - a) / (b - a)) = t := fun {a b t} h => by
    have h' : 0 < b - a := sub_pos.2 (h.1.trans h.2)
    exact ⟨⟨div_pos (sub_pos.2 h.1) h', (div_lt_one h').2 (sub_lt_sub_right h.2 _)⟩, by
      rw [mul_div_cancel₀ _ h'.ne', add_sub_cancel]⟩
  exact ⟨((z.1 - p.1) / (q.1 - p.1), (z.2.1 - p.2.1) / (q.2.1 - p.2.1),
    (z.2.2 - p.2.2) / (q.2.2 - p.2.2)), ⟨⟨(key h₁).1, (key h₂).1⟩, (key h₃).1⟩,
    Prod.ext (key h₁).2 (Prod.ext (key h₂).2 (key h₃).2)⟩

/-- Diagrams stand upright in a window. -/
theorem IsWindow.fderiv_plaque_pos (hΩ : IsWindow T Δ Ω Z) {A B : Boundary C} (F : Diagram A B)
    (c : Fin F.graph.coupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    0 < (fderiv ℝ (fun q => Ω (F.plaque c q)) q (0, 1)).2.2 := by
  obtain ⟨l, r, hr, hlr⟩ := hΩ.level
  have h := (F.plaque_contDiff c).differentiable (by simp)
  rw [fderiv_height (f := fun q => Ω (F.plaque c q)) (g := F.plaque c)
    (((hΩ.contDiff.differentiable (by simp)).comp h) q) (h q) (.of_forall fun p => hlr _)]
  exact mul_pos hr (F.plaque_upward c q hq)

/-- **A window inside a box**, read in the box. -/
theorem IsWindow.exists_inner (hΩ : IsWindow T Δ Ω Z) {p q : ℝ × ℝ × ℝ} (h₁ : p.1 < q.1)
    (h₂ : p.2.1 < q.2.1) (h₃ : p.2.2 < q.2.2) {A B : Boundary C} {U : Diagram A B}
    (hU : MeetsIn T (cornerBox p q) U.figure)
    (hsub : MapsTo Ω (Icc 0 1) (cornerBox p q '' openCube)) :
    ∃ ψ Δ', cornerBox p q ∘ ψ = Ω ∧ IsWindow U.figure Δ' ψ Z := by
  have h₁' := sub_pos.2 h₁
  have h₂' := sub_pos.2 h₂
  have h₃' := sub_pos.2 h₃
  set p' : ℝ × ℝ × ℝ := -p / (q - p) with hp'
  set q' : ℝ × ℝ × ℝ := (1 - p) / (q - p) with hq'
  have hpq (u) : cornerBox p' q' u = (u - p) / (q - p) := by
    simp only [hp', hq', cornerBox, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_mul,
      Prod.snd_mul, Prod.fst_sub, Prod.snd_sub, Prod.fst_div, Prod.snd_div, Prod.fst_neg,
      Prod.snd_neg, Prod.fst_one, Prod.snd_one]
    exact ⟨by ring, by ring, by ring⟩
  have hleft (u) : cornerBox p' q' (cornerBox p q u) = u := by
    rw [hpq, cornerBox, add_sub_cancel_left]
    simp only [Prod.ext_iff, Prod.fst_mul, Prod.snd_mul, Prod.fst_sub, Prod.snd_sub, Prod.fst_div,
      Prod.snd_div]
    exact ⟨mul_div_cancel_left₀ _ h₁'.ne', mul_div_cancel_left₀ _ h₂'.ne',
      mul_div_cancel_left₀ _ h₃'.ne'⟩
  have hright (u) : cornerBox p q (cornerBox p' q' u) = u := by
    rw [hpq, cornerBox]
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_mul, Prod.snd_mul,
      Prod.fst_sub, Prod.snd_sub, Prod.fst_div, Prod.snd_div]
    exact ⟨by rw [mul_div_cancel₀ _ h₁'.ne', add_sub_cancel],
      by rw [mul_div_cancel₀ _ h₂'.ne', add_sub_cancel],
      by rw [mul_div_cancel₀ _ h₃'.ne', add_sub_cancel]⟩
  have hlt : p'.1 < q'.1 ∧ p'.2.1 < q'.2.1 ∧ p'.2.2 < q'.2.2 :=
    ⟨div_lt_div_of_pos_right (by simp) h₁', div_lt_div_of_pos_right (by simp) h₂',
      div_lt_div_of_pos_right (by simp) h₃'⟩
  obtain ⟨l, r, hr, hlr⟩ := hΩ.level
  obtain ⟨ρ, hρ, -, hZ⟩ := hΩ.disk
  have hd (p q : ℝ × ℝ × ℝ) : Differentiable ℝ (cornerBox p q) :=
    (contDiff_cornerBox p q).differentiable (by simp)
  refine ⟨cornerBox p' q' ∘ Ω, _, funext fun x => hright _,
    (contDiff_cornerBox _ _).comp hΩ.contDiff,
    (injective_cornerBox hlt.1 hlt.2.1 hlt.2.2).comp_injOn hΩ.injOn, fun x hx => ?_, fun x hx => ?_,
    ⟨(l - p.2.2) / (q.2.2 - p.2.2), r / (q.2.2 - p.2.2), div_pos hr h₃', fun x => ?_⟩,
    hΩ.isCentred, hU.inner (hd _ _) (hΩ.contDiff.differentiable (by simp)) (hd _ _) hΩ.meetsIn ?_
      (fun x _ => .of_forall hleft) U.mem_Icc_of_mem_figure, ρ, hρ, rfl, hZ⟩
  · obtain ⟨y, hy, hxy⟩ := hsub hx
    rwa [Function.comp_apply, ← hxy, hleft]
  · rw [fderiv_comp x (hd _ _ _) (hΩ.contDiff.differentiable (by simp) _)]
    simp only [ContinuousLinearMap.comp_apply]
    rw [det3_map]
    exact mul_pos (det_cornerBox hlt.1 hlt.2.1 hlt.2.2 _) (hΩ.det_pos x hx)
  · rw [Function.comp_apply, hpq, Prod.snd_div, Prod.snd_div, Prod.snd_sub, Prod.snd_sub,
      Prod.snd_sub, Prod.snd_sub, hlr]
    ring
  · rintro _ ⟨x, hx, rfl⟩
    exact image_mono openCube_subset_Icc (hsub hx)

/-- **New contents inside a box.**  The contents of disjoint cubes of a figure are replaced.  A box
contains one of these cubes and does not meet the other ones.  Then only the contents of this cube
are replaced in the box. -/
theorem meetsIn_of_figure_eq {ι : Type*} {φ : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {X Y : ι → Boundary C}
    {F : ∀ k, Diagram (X k) (Y k)}
    (hR : R = outside (⋃ k, φ k '' Icc 0 1) T ⊔ ⨆ k, (F k).figure.map (φ k)) (i : ι)
    (hT : MeetsIn T Φ U) (hi : Φ ∘ Ψ = φ i)
    (hne : ∀ k, k ≠ i → Disjoint (φ k '' Icc 0 1) (Φ '' Icc 0 1)) (hinj : InjOn Φ (Icc 0 1))
    (hΨ : MapsTo Ψ (Icc 0 1) (Icc 0 1)) (hΦd : Differentiable ℝ Φ) (hΨd : Differentiable ℝ Ψ)
    (hU : (∀ z ∈ U.1, z.1 ∈ Icc (0 : ℝ × ℝ × ℝ) 1) ∧
      ∀ w ∈ U.2, ∀ q, w.1 q ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    MeetsIn R Φ (outside (Ψ '' Icc 0 1) U ⊔ (F i).figure.map Ψ) := by
  have hsub : φ i '' Icc 0 1 ⊆ Φ '' Icc 0 1 := by
    rw [← hi, image_comp]
    exact image_mono hΨ.image_subset
  have h0 : (0, 0) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
  rw [MeetsIn, Figure.map_sup, Figure.map_map hΨd hΦd, hi, ← outside_map hinj hΨ.image_subset hU,
    ← image_comp, hi, hR]
  constructor
  · simp only [Prod.fst_sup, Prod.fst_iSup, sup_eq_union, iSup_eq_iUnion, outside, ← hT.1]
    refine Set.ext fun z => ⟨?_, ?_⟩
    · rintro ⟨⟨hz, hz'⟩ | hz, hzΦ⟩
      · exact Or.inl ⟨⟨hz, hzΦ⟩, fun h => hz' (mem_iUnion.2 ⟨i, h⟩)⟩
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hz
        obtain rfl | hki := eq_or_ne k i
        exacts [Or.inr hk, absurd hzΦ (disjoint_left.1 (hne k hki) ((map_subset _ _).1 z hk))]
    · rintro (⟨⟨hz, hzΦ⟩, hz'⟩ | hz)
      · refine ⟨Or.inl ⟨hz, fun h => ?_⟩, hzΦ⟩
        obtain ⟨k, hk⟩ := mem_iUnion.1 h
        obtain rfl | hki := eq_or_ne k i
        exacts [hz' hk, disjoint_left.1 (hne k hki) hk hzΦ]
      · exact ⟨Or.inr (mem_iUnion.2 ⟨i, hz⟩), hsub ((map_subset _ _).1 z hz)⟩
  · simp only [Prod.snd_sup, Prod.snd_iSup, sup_eq_union, iSup_eq_iUnion, outside, ← hT.2]
    refine Set.ext fun w => ⟨?_, ?_⟩
    · rintro ⟨⟨hw, hw'⟩ | hw, hwΦ⟩
      · exact Or.inl ⟨⟨hw, hwΦ⟩, hw'.mono_right (subset_iUnion (φ · '' Icc 0 1) i)⟩
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hw
        obtain rfl | hki := eq_or_ne k i
        · exact Or.inr hk
        · obtain ⟨p, hp, hp'⟩ := hwΦ
          exact absurd hp' (disjoint_left.1 (hne k hki) ((map_subset _ _).2 w hk hp))
    · rintro (⟨⟨hw, hwΦ⟩, hw'⟩ | hw)
      · refine ⟨Or.inl ⟨hw, disjoint_iUnion_right.2 fun k => ?_⟩, hwΦ⟩
        obtain rfl | hki := eq_or_ne k i
        · exact hw'
        · obtain ⟨e, he, rfl⟩ := hT.2.subset ⟨hw, hwΦ⟩
          refine (hne k hki).symm.mono_left ?_
          rintro _ ⟨q, rfl⟩
          exact ⟨_, hU.2 e he q, rfl⟩
      · exact ⟨Or.inr (mem_iUnion.2 ⟨i, hw⟩), w.1 ⟨_, h0⟩, ⟨_, rfl⟩,
          hsub ((map_subset _ _).2 w hw ⟨_, rfl⟩)⟩

/-- When the contents of some cubes are replaced, the part outside a set depends only on the cubes
that do not lie in the set. -/
theorem outside_eq_of_figure_eq {ι : Type*} {φ : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {X Y : ι → Boundary C}
    {F : ∀ k, Diagram (X k) (Y k)} {J J' : Set ι} {R' : Figure C} {K : Set (ℝ × ℝ × ℝ)}
    (hR : R = outside (⋃ k : J, φ k '' Icc 0 1) T ⊔ ⨆ k : J, (F k).figure.map (φ k))
    (hR' : R' = outside (⋃ k : J', φ k '' Icc 0 1) T ⊔ ⨆ k : J', (F k).figure.map (φ k))
    (h : ∀ k, ¬φ k '' Icc 0 1 ⊆ K → (k ∈ J ↔ k ∈ J')) : outside K R = outside K R' := by
  have h0 : (0, 0) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
  have key : ∀ {J J' : Set ι}, (∀ k, ¬φ k '' Icc 0 1 ⊆ K → (k ∈ J ↔ k ∈ J')) →
      outside K (outside (⋃ k : J, φ k '' Icc 0 1) T ⊔ ⨆ k : J, (F k).figure.map (φ k)) ≤
        outside K (outside (⋃ k : J', φ k '' Icc 0 1) T ⊔ ⨆ k : J', (F k).figure.map (φ k)) := by
    intro J J' h
    constructor
    · rintro z ⟨hz, hzK⟩
      refine ⟨?_, hzK⟩
      simp only [Prod.fst_sup, Prod.fst_iSup, sup_eq_union, iSup_eq_iUnion, outside] at hz ⊢
      obtain ⟨hz, hz'⟩ | hz := hz
      · refine Or.inl ⟨hz, fun h1 => ?_⟩
        obtain ⟨⟨k, hk⟩, h2⟩ := mem_iUnion.1 h1
        exact hz' (mem_iUnion.2 ⟨⟨k, (h k fun h3 => hzK (h3 h2)).2 hk⟩, h2⟩)
      · obtain ⟨⟨k, hk⟩, h2⟩ := mem_iUnion.1 hz
        exact Or.inr (mem_iUnion.2
          ⟨⟨k, (h k fun h3 => hzK (h3 ((map_subset _ _).1 z h2))).1 hk⟩, h2⟩)
    · rintro w ⟨hw, hwK⟩
      refine ⟨?_, hwK⟩
      simp only [Prod.snd_sup, Prod.snd_iSup, sup_eq_union, iSup_eq_iUnion, outside] at hw ⊢
      obtain ⟨hw, hw'⟩ | hw := hw
      · refine Or.inl ⟨hw, disjoint_iUnion_right.2 fun k => ?_⟩
        by_cases h3 : φ k '' Icc 0 1 ⊆ K
        · exact hwK.mono_right h3
        · exact disjoint_iUnion_right.1 hw' ⟨k, (h k h3).2 k.2⟩
      · obtain ⟨⟨k, hk⟩, h2⟩ := mem_iUnion.1 hw
        refine Or.inr (mem_iUnion.2 ⟨⟨k, (h k fun h3 => ?_).1 hk⟩, h2⟩)
        exact disjoint_left.1 hwK ⟨⟨_, h0⟩, rfl⟩ (h3 ((map_subset _ _).2 w h2 ⟨_, rfl⟩))
  rw [hR, hR']
  exact (key h).antisymm (key fun k hk => (h k hk).symm)

end Figures

attribute [local instance] KirbyValue.rightRigidCategory strandPairing

variable {E : Enlargement.{w} kirbyRings} {A B : Boundary E.Obj} {D : Diagram A B}

/-- **Rings in place of some of the disks.**  Every disk of a diagram of strands has a window, and
these are disjoint.  In the windows of some of the disks, diagrams with the values of rings take the
place of the strands. -/
theorem exists_ringed (hA : A.IsCentred) (hB : B.IsCentred) (hD : D.graph.coupons = 0)
    (hc : IsColoured ⟨strand⟩ D) {ι : Type} [Finite ι] {Δ : ι → Set (ℝ × ℝ × ℝ)}
    {Ω : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {Z : ι → Boundary E.Obj}
    (hΩ : ∀ k, IsWindow D.figure (Δ k) (Ω k) (Z k))
    (hdisj : Pairwise fun k l => Disjoint (Ω k '' Icc 0 1) (Ω l '' Icc 0 1)) :
    ∃ F : ∀ k, Diagram (Z k) (Z k),
      (∀ k, (F k).presentedVal (E.isRibbon_twistIso isRibbon_twist) (hΩ k).isCentred
        (hΩ k).isCentred = E.rings.ring (Z k).evalObj) ∧
      ∀ J : Set ι, ∃ R : Diagram A B, IsRinged D R (Δ '' J) ∧
        R.figure = outside (⋃ k : J, Ω k '' Icc 0 1) D.figure ⊔
          ⨆ k : J, (F k).figure.map (Ω k) := by
  choose F hF _ using fun k => exists_upright_coupon (E.isRibbon_twistIso isRibbon_twist)
    (hΩ k).isCentred (E.rings.ring (Z k).evalObj)
  refine ⟨F, hF, fun J => ?_⟩
  have hdisj' : Pairwise fun k l : J => Disjoint (Ω k '' Icc 0 1) (Ω l '' Icc 0 1) := fun k l h =>
    hdisj (Subtype.coe_ne_coe.2 h)
  obtain ⟨R, hR, -⟩ := exists_contents_replaced (E.isRibbon_twistIso isRibbon_twist)
    (fun k : J => (hΩ k).contDiff) (fun k => (hΩ k).injOn) (fun k => (hΩ k).mem_openCube)
    (fun k => (hΩ k).det_pos) hdisj' hA hB (fun k => (hΩ k).isCentred) (fun k => (hΩ k).isCentred) D
    (fun k => (Z k).cylinderDiagram) (fun k => F k) (fun k => by
      rw [Boundary.figure_cylinderDiagram]
      exact (hΩ k).meetsIn) fun k c q hq => (hΩ k).fderiv_plaque_pos (F k) c hq
  obtain ⟨h1, h2⟩ := outside_and_meetsIn_of_figure_eq hdisj' hR
  exact ⟨R, isRinged_of_finite hD hc (fun k : J => Δ k) (fun k => Ω k) (fun k => Z k) (fun k => F k)
    (image_eq_range _ _) hdisj' h1 fun k => ⟨h2 k, hΩ k, hF k⟩, hR⟩

end Kirby.DiskValue

end
