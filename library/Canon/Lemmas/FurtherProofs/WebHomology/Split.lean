/-
A web is visible if the two parts of it on both sides of a sphere are.
-/
import Canon.Lemmas.FurtherProofs.TightWeb.Assembly
import Canon.Lemmas.FurtherProofs.TightWeb.HopfSphere
import Canon.Lemmas.FurtherProofs.TightWeb.SplitPlace
import Canon.Lemmas.FurtherProofs.WebHomology.BifoldUnion
import Canon.Lemmas.FurtherProofs.WebHomology.HopfBifold
import Canon.Lemmas.FurtherProofs.WebHomology.SplitHomology

/-!
# Split webs

A web in the three-sphere misses a sphere.  It is moved so that its two parts lie on both sides of
the middle torus, and then it has homology if both parts have.

## Main result

* `FurtherProofs.WebHomology.isVisible_of_split`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Metric Function

noncomputable section

namespace FurtherProofs.WebHomology

open Orbifold Orbifold.OrbifoldSpace TightWeb
open InstantonWeb (ThreeSphere)
open SeibergWitten.TorsionSide.Unknot (norm_sq_add_norm_sq)

private theorem abs_torusHeight {x : ThreeSphere} (hx : x ∈ hopfLink) : |torusHeight x| = 1 := by
  have h1 : ‖(sphereMap x).1‖ ^ 2 + ‖(sphereMap x).2‖ ^ 2 = 1 := norm_sq_add_norm_sq x
  have h2 : (sphereMap x).1 = 0 ∨ (sphereMap x).2 = 0 := TightWeb.mem_hopfLink_iff.1 hx
  obtain h | h := h2 <;> rw [torusHeight, h, norm_zero] <;> rw [h, norm_zero] at h1
  · rw [abs_eq zero_le_one]
    exact .inr (by linarith)
  · rw [abs_eq zero_le_one]
    exact .inl (by linarith)

private theorem IsGreatBall.preimage_hopfLink {N : Type} [TopologicalSpace N]
    [ChartedSpace Space N] {K : Set ThreeSphere} {φ : OpenPartialHomeomorph ThreeSphere Space}
    (hφ : IsGreatBall K φ) (a : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ ThreeSphere) : a ⁻¹' hopfLink =
      (a.toHomeomorph.toOpenPartialHomeomorph.trans φ).symm '' InstantonWeb.hopfLink 1 := by
  rw [← hφ.image_hopfLink]
  ext x
  refine ⟨fun ⟨y, hy, hyx⟩ => ⟨y, hy, ?_⟩, fun ⟨y, hy, hyx⟩ => ⟨y, hy, ?_⟩⟩
  · show a.symm (φ.symm y) = x
    rw [hyx, a.symm_apply_apply]
  · rw [← hyx]
    exact (a.apply_symm_apply _).symm

/-- The bundle of a visible web over the union of two orbifolds. -/
private theorem exists_isBifold {N₁ N₂ : Type} [TopologicalSpace N₁] [ChartedSpace Space N₁]
    [IsManifold (𝓡 3) ∞ N₁] [OrbifoldSpace (𝓡 3) N₁] [TopologicalSpace N₂] [ChartedSpace Space N₂]
    [IsManifold (𝓡 3) ∞ N₂] [OrbifoldSpace (𝓡 3) N₂] (g₁ : N₁ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ ThreeSphere)
    (g₂ : N₂ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ ThreeSphere) {K₁ V₁ K₂ V₂ K V : Set ThreeSphere}
    (h₁ : IsBifold (g₁ ⁻¹' K₁) (g₁ ⁻¹' V₁)) (h₂ : IsBifold (g₂ ⁻¹' K₂) (g₂ ⁻¹' V₂)) {δ : ℝ}
    (hδ : 0 < δ) (hK₁ : ∀ x ∈ K₁, δ ≤ |torusHeight x|) (hK₂ : ∀ x ∈ K₂, δ ≤ |torusHeight x|)
    (hK : ∀ x, x ∈ K ∪ hopfLink ↔ torusHeight x < δ ∧ x ∈ K₁ ∨ -δ < torusHeight x ∧ x ∈ K₂)
    (hV : ∀ x, x ∈ V ↔ torusHeight x < δ ∧ x ∈ V₁ ∨ -δ < torusHeight x ∧ x ∈ V₂)
    (h : IsVisible (Manifold.sphereOrientation 3) K V)
    {φ : OpenPartialHomeomorph ThreeSphere Space} (hφ : IsGreatBall K φ) :
    ∃ (A : Type) (_ : TopologicalSpace A) (_ : ChartedSpace Space A) (_ : IsManifold (𝓡 3) ∞ A)
      (_ : OrbifoldSpace (𝓡 3) A) (a : A ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ ThreeSphere)
      (o : Manifold.Orientation (𝓡 3) A), o.Preserves (Manifold.sphereOrientation 3) a ∧
      IsBifold (a ⁻¹' (K ∪ hopfLink)) (a ⁻¹' V) ∧
      (∀ x, torusHeight (a x) < δ →
        IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) (fun x => g₁.symm (a x)) x) ∧
      (∀ x, -δ < torusHeight (a x) →
        IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) (fun x => g₂.symm (a x)) x) ∧
      ∃ (T : MetricFrame (𝓡 3) A 3) (F : QuaternionBundle T), T.IsOver o ∧
        (∀ x, a x ∈ K \ V → F.toMetricBundle.IsTwistedAt x) ∧
        IsMarked F (a.toHomeomorph.toOpenPartialHomeomorph.trans φ) ∧ HasHomology F := by
  have hc := continuous_torusHeight
  have h0 : torusHeight (hopfCollar (1, 0)) = 0 := by simp [torusHeight_hopfCollar]
  have hd {K₁ : Set ThreeSphere} (h : ∀ x ∈ K₁, δ ≤ |torusHeight x|) :
      Disjoint ({x | torusHeight x < δ} ∩ {x | -δ < torusHeight x}) K₁ :=
    disjoint_left.2 fun x hx hx' => (abs_lt.2 ⟨hx.2, hx.1⟩).not_ge (h x hx')
  obtain ⟨A, _, _, _, _, a, hA, ha, ha'⟩ := exists_isBifold_union (Manifold.sphereOrientation 3)
    g₁ g₂ h₁ h₂ (isOpen_lt hc continuous_const) (isOpen_lt continuous_const hc)
    (eq_univ_of_forall fun x => or_iff_not_imp_left.2 fun hx => (neg_lt_zero.2 hδ).trans
      (hδ.trans_le (not_lt.1 hx))) ⟨_, (h0.trans_lt hδ :)⟩
    ⟨_, ((neg_lt_zero.2 hδ).trans_eq h0.symm :)⟩ (hd hK₁) (hd hK₂)
  have e1 : {x | torusHeight x < δ} ∩ K₁ ∪ {x | -δ < torusHeight x} ∩ K₂ = K ∪ hopfLink :=
    ext fun x => (hK x).symm
  have e2 : {x | torusHeight x < δ} ∩ V₁ ∪ {x | -δ < torusHeight x} ∩ V₂ = V :=
    ext fun x => (hV x).symm
  rw [e1, e2] at hA
  let o : Manifold.Orientation (𝓡 3) A := (Manifold.sphereOrientation 3).comap a
    (a.contMDiff.of_le (by simp)) fun x => (a.isLocalDiffeomorph x).bijective_mfderiv (by simp)
  have ho : o.Preserves (Manifold.sphereOrientation 3) a :=
    Manifold.Orientation.preserves_comap _ _ _ _
  refine ⟨A, _, _, inferInstance, _, a, o, ho, hA, ha, ha', ?_⟩
  set φ' := a.toHomeomorph.toOpenPartialHomeomorph.trans φ
  have ht : closedBall 0 1 ⊆ φ'.target := fun x hx => ⟨hφ.closedBall_subset hx, mem_univ _⟩
  have e3 : a ⁻¹' (K ∪ hopfLink) = a ⁻¹' K ∪ φ'.symm '' InstantonWeb.hopfLink 1 := by
    rw [preimage_union, hφ.preimage_hopfLink]
  rw [e3] at hA
  have h1 : IsVisibleAt (Manifold.sphereOrientation 3) K V φ := @h φ hφ.toIsHopfBall
  obtain ⟨T, F, hT, hF, hm, hF'⟩ := h1.of_diffeomorph a ho ht hφ.closedBall_subset
    (fun x _ => a.apply_symm_apply _) hA
  exact ⟨T, F, hT, fun x hx => hF x hx, hm, hF'⟩

/-- The union of two visible webs on both sides of the middle torus has homology. -/
private theorem exists_hasHomology_union {N : Type} [TopologicalSpace N] [ChartedSpace Space N]
    [IsManifold (𝓡 3) ∞ N] [OrbifoldSpace (𝓡 3) N] {o : Manifold.Orientation (𝓡 3) N}
    (d : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ ThreeSphere) (hd : o.Preserves (Manifold.sphereOrientation 3) d)
    {K₁ V₁ K₂ V₂ : Set ThreeSphere} (hV : (V₁ ∪ V₂).Finite) (hV₁ : V₁ ⊆ K₁) (hV₂ : V₂ ⊆ K₂)
    (hN : IsBifold (d ⁻¹' (K₁ ∪ K₂ ∪ hopfLink)) (d ⁻¹' (V₁ ∪ V₂))) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ ≤ 1) (hK₁ : ∀ x ∈ K₁, torusHeight x ≤ -δ) (hK₂ : ∀ x ∈ K₂, δ ≤ torusHeight x)
    {φ φ₁ φ₂ : OpenPartialHomeomorph ThreeSphere Space} (hφ : IsGreatBall (K₁ ∪ K₂) φ)
    (hφ₁ : IsGreatBall K₁ φ₁) (hφ₂ : IsGreatBall K₂ φ₂)
    (hφφ₁ : ∀ x, x ∈ unitPart φ ∨ -δ < torusHeight x → x ∈ unitPart φ₁)
    (hφφ₂ : ∀ x, x ∈ unitPart φ ∨ torusHeight x < δ → x ∈ unitPart φ₂)
    (h₁ : IsVisible (Manifold.sphereOrientation 3) K₁ V₁)
    (h₂ : IsVisible (Manifold.sphereOrientation 3) K₂ V₂) :
    ∃ (T : MetricFrame (𝓡 3) N 3) (F : QuaternionBundle T), T.IsOver o ∧
      (∀ x, d x ∈ (K₁ ∪ K₂) \ (V₁ ∪ V₂) → F.toMetricBundle.IsTwistedAt x) ∧
      IsMarked F (d.toHomeomorph.toOpenPartialHomeomorph.trans φ) ∧ HasHomology F := by
  obtain ⟨_, T₀, F₀, U₀, h₀, -, -⟩ := exists_isHopfSphere
  let r : ThreeSphere ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ ThreeSphere := .refl (𝓡 3) ThreeSphere ∞
  have hE : IsBifold (r ⁻¹' hopfLink) (r ⁻¹' ∅) := by
    have h := h₀.isHopfOver.isHopfSpace.isBifold h₀.isHopfOver.isHopfMap
    rwa [← (ext fun _ => TightWeb.mem_hopfLink_iff :
      hopfLink = {x | (sphereMap x).1 = 0 ∨ (sphereMap x).2 = 0})] at h
  have hLδ (x) (hx : x ∈ hopfLink) : δ ≤ |torusHeight x| := hδ'.trans_eq (abs_torusHeight hx).symm
  have hKδ (x) (hx : x ∈ K₁ ∪ K₂ ∪ hopfLink) : δ ≤ |torusHeight x| := by
    obtain (hx | hx) | hx := hx
    · exact le_abs.2 (.inr (le_neg_of_le_neg (hK₁ x hx)))
    · exact le_abs.2 (.inl (hK₂ x hx))
    · exact hLδ x hx
  have hδ₀ (x : ThreeSphere) : torusHeight x < δ ∨ -δ < torusHeight x :=
    or_iff_not_imp_left.2 fun hx => (neg_lt_zero.2 hδ).trans (hδ.trans_le (not_lt.1 hx))
  have hl (x) (hx : x ∈ K₁) : torusHeight x < δ :=
    (hK₁ x hx).trans_lt ((neg_lt_zero.2 hδ).trans hδ)
  have hl' (x) (hx : x ∈ K₂) : -δ < torusHeight x :=
    ((neg_lt_zero.2 hδ).trans hδ).trans_le (hK₂ x hx)
  obtain ⟨A, _, _, _, _, a, oA, hao, hA, ha, ha', TA, FA, hTA, hFA, hmA, hFA'⟩ :=
    exists_isBifold d r hN hE hδ hKδ hLδ (K := K₁) (V := V₁) (fun x => by
      have h1 := hδ₀ x
      have h2 := hl x
      have h3 := fun h : x ∈ K₂ => (hK₂ x h).not_gt
      simp only [mem_union]
      tauto) (fun x => by
      have h2 := fun h : x ∈ V₁ => hl x (hV₁ h)
      have h3 := fun h : x ∈ V₂ => (hK₂ x (hV₂ h)).not_gt
      simp only [mem_union, mem_empty_iff_false]
      tauto) h₁ hφ₁
  obtain ⟨B, _, _, _, _, b, oB, hbo, hB, hb, hb', TB, FB, hTB, hFB, hmB, hFB'⟩ :=
    exists_isBifold r d hE hN hδ hLδ hKδ (K := K₂) (V := V₂) (fun x => by
      have h1 := hδ₀ x
      have h2 := hl' x
      have h3 := fun h : x ∈ K₁ => (hK₁ x h).not_gt
      simp only [mem_union]
      tauto) (fun x => by
      have h2 := fun h : x ∈ V₂ => hl' x (hV₂ h)
      have h3 := fun h : x ∈ V₁ => (hK₁ x (hV₁ h)).not_gt
      simp only [mem_union, mem_empty_iff_false]
      tauto) h₂ hφ₂
  obtain ⟨T, F, hT, htA, htB, hF, hF'⟩ := exists_hasHomology_of_isMarked h₀ a b d hao hbo hd hA hB
    hN hV hV₁ hV₂ hδ ha ha' hb hb' hφ hφ₁ hφ₂ hφφ₁ hφφ₂ hTA hmA hFA' hTB hmB hFB'
  refine ⟨T, F, hT, ?_, hF, hF'⟩
  rintro x ⟨hx | hx, hxV⟩
  · have h1 := htA (a.symm (d x))
    simp only [a.apply_symm_apply, d.symm_apply_apply] at h1
    exact h1 ((hK₁ _ hx).trans_lt (neg_lt_zero.2 hδ)) (hFA _ (by
      rw [a.apply_symm_apply]
      exact ⟨hx, fun h => hxV (.inl h)⟩))
  · have h1 := htB (b.symm (d x))
    simp only [b.apply_symm_apply, d.symm_apply_apply] at h1
    exact h1 (hδ.trans_le (hK₂ _ hx)) (hFB _ (by
      rw [b.apply_symm_apply]
      exact ⟨hx, fun h => hxV (.inr h)⟩))

/-- Balls for a Hopf link are carried along diffeomorphisms. -/
private theorem IsHopfBall.comp {N N' : Type} [TopologicalSpace N] [ChartedSpace Space N]
    [IsManifold (𝓡 3) ∞ N] [TopologicalSpace N'] [ChartedSpace Space N'] [IsManifold (𝓡 3) ∞ N']
    {o : Manifold.Orientation (𝓡 3) N} {o' : Manifold.Orientation (𝓡 3) N'} {K : Set N'}
    {φ : OpenPartialHomeomorph N' Space} (h : IsHopfBall o' K φ) (g : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N')
    (hg : o.Preserves o' g) :
    IsHopfBall o (g ⁻¹' K) (g.toHomeomorph.toOpenPartialHomeomorph.trans φ) where
  contMDiffOn := h.contMDiffOn.comp g.contMDiff.contMDiffOn fun x hx => hx.2
  contMDiffOn_symm := g.symm.contMDiff.comp_contMDiffOn (h.contMDiffOn_symm.mono inter_subset_left)
  preservesAt {x} hx := by
    have h1 := h.contMDiffOn_symm.contMDiffAt (φ.open_target.mem_nhds hx.1)
    exact .of_comp_left (hg _) ((h.preservesAt hx.1).congr_of_eventuallyEq
      (.of_forall fun y => (g.apply_symm_apply (φ.symm y)).symm))
        (g.contMDiff.mdifferentiableAt (by simp))
        ((g.symm.contMDiff.contMDiffAt.comp x h1).mdifferentiableAt (by simp))
  closedBall_subset x hx := ⟨h.closedBall_subset hx, mem_univ _⟩
  disjoint := disjoint_left.2 fun x ⟨y, hy, hyx⟩ hx => disjoint_left.1 h.disjoint
    (mem_image_of_mem _ hy) (by
      rw [← hyx] at hx
      exact (g.apply_symm_apply _ : g (g.symm (φ.symm y)) = φ.symm y) ▸ hx)

/-- Visible webs are carried along diffeomorphisms. -/
private theorem IsVisible.comp {N N' : Type} [TopologicalSpace N] [ChartedSpace Space N]
    [IsManifold (𝓡 3) ∞ N] [TopologicalSpace N'] [ChartedSpace Space N'] [IsManifold (𝓡 3) ∞ N']
    {o : Manifold.Orientation (𝓡 3) N} {o' : Manifold.Orientation (𝓡 3) N'} {K V : Set N'}
    (h : IsVisible o' K V) (g : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N') (hg : o.Preserves o' g)
    (hg' : o'.Preserves o g.symm) : IsVisible o (g ⁻¹' K) (g ⁻¹' V) := fun φ hφ => by
  have h1 : IsHopfBall o' K (g.symm.toHomeomorph.toOpenPartialHomeomorph.trans φ) := by
    have h2 := hφ.comp g.symm hg'
    rwa [← preimage_comp, (funext g.apply_symm_apply : g ∘ g.symm = id), preimage_id] at h2
  have h2 : IsVisibleAt o' K V _ := @h _ h1
  have h3 : IsVisibleAt o (g ⁻¹' K) (g ⁻¹' V) φ :=
    h2.of_diffeomorph g hg hφ.closedBall_subset h1.closedBall_subset fun x _ => rfl
  exact @h3

private theorem IsGreatBall.mono {K K' : Set ThreeSphere}
    {φ : OpenPartialHomeomorph ThreeSphere Space} (h : IsGreatBall K φ) (hK : K' ⊆ K) :
    IsGreatBall K' φ :=
  { h with disjoint := h.disjoint.mono_right hK }

private theorem preserves_symm {N N' : Type} [TopologicalSpace N] [ChartedSpace Space N]
    [IsManifold (𝓡 3) ∞ N] [TopologicalSpace N'] [ChartedSpace Space N'] [IsManifold (𝓡 3) ∞ N']
    {o : Manifold.Orientation (𝓡 3) N} {o' : Manifold.Orientation (𝓡 3) N'}
    {g : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N'} (hg : o.Preserves o' g) : o'.Preserves o g.symm := fun y =>
  .of_comp_left (hg _) ((o'.preservesAt_id y).congr_of_eventuallyEq
    (.of_forall fun y => (g.apply_symm_apply y).symm)) (g.contMDiff.mdifferentiableAt (by simp))
      (g.symm.contMDiff.mdifferentiableAt (by simp))

/-- **Split webs** are visible if both parts are. -/
theorem isVisible_of_split {K V : Set ThreeSphere} (hw : IsWeb K V)
    {Φ : OpenPartialHomeomorph ThreeSphere Space} (hΦ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ Φ.source)
    (hΦ' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ.symm Φ.target) (ht : Φ.target = univ)
    (hd : Disjoint (Φ.symm '' sphere 0 1) K)
    (h₁ : IsVisible (Manifold.sphereOrientation 3) (K ∩ Φ.symm '' ball 0 1)
      (V ∩ Φ.symm '' ball 0 1))
    (h₂ : IsVisible (Manifold.sphereOrientation 3) (K ∩ (Φ.symm '' closedBall 0 1)ᶜ)
      (V ∩ (Φ.symm '' closedBall 0 1)ᶜ)) : IsVisible (Manifold.sphereOrientation 3) K V := by
  -- the balls of the great circles
  have hc := continuous_torusHeight
  have hs : Continuous fun t : ℝ => hopfCollar (1, t) := by
    refine (((Real.continuous_exp.pow 2).add_const 1).sqrt.inv₀ fun t => ?_).smul ?_ |>.subtype_mk _
    · exact (Real.sqrt_pos.2 (show 0 < Real.exp t ^ 2 + 1 by positivity)).ne'
    · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i <;> simp <;> fun_prop
  have hL (t : ℝ) : hopfCollar (1, t) ∉ hopfLink := fun h => by
    have h1 := abs_torusHeight h
    rw [torusHeight_hopfCollar] at h1
    exact (Real.abs_tanh_lt_one t).ne h1
  obtain ⟨φ, O, hO, hφ, -⟩ := exists_isGreatBall (hL 0) Filter.univ_mem
  obtain ⟨t, ht0, ht1, ht2⟩ : ∃ t > 0, hopfCollar (1, t) ∈ interior O ∧
      hopfCollar (1, -t) ∈ interior O := by
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 (hs.continuousAt (x := 0) (interior_mem_nhds.2 hO))
    refine ⟨ε / 2, half_pos hε, h ?_, h ?_⟩ <;>
      simpa [abs_of_pos hε] using hε
  obtain ⟨h3, h4⟩ : 0 < torusHeight (hopfCollar (1, t)) ∧
      torusHeight (hopfCollar (1, -t)) = -torusHeight (hopfCollar (1, t)) := by
    rw [torusHeight_hopfCollar, torusHeight_hopfCollar, Real.tanh_neg, Real.tanh_eq_sinh_div_cosh]
    exact ⟨div_pos (Real.sinh_pos_iff.2 ht0) (Real.cosh_pos t), rfl⟩
  set δ := torusHeight (hopfCollar (1, t)) / 2 with hδdef
  have hδ : 0 < δ := half_pos h3
  have hδ' : δ ≤ 1 := by
    rw [hδdef, torusHeight_hopfCollar]
    linarith [Real.tanh_lt_one t]
  have hδt : torusHeight (hopfCollar (1, -t)) < -δ := by
    rw [h4]
    exact neg_lt_neg (half_lt_self h3)
  let O₁ : Set ThreeSphere := interior O ∩ {x | torusHeight x < -δ}
  let O₂ : Set ThreeSphere := interior O ∩ {x | δ < torusHeight x}
  have hO₁ : IsOpen O₁ := isOpen_interior.inter (isOpen_lt hc continuous_const)
  have hO₂ : IsOpen O₂ := isOpen_interior.inter (isOpen_lt continuous_const hc)
  have hp₁ : hopfCollar (1, -t) ∈ O₁ := ⟨ht2, hδt⟩
  have hp₂ : hopfCollar (1, t) ∈ O₂ := ⟨ht1, half_lt_self h3⟩
  obtain ⟨φ₁, Q₁, hQ₁, hφ₁, hφO₁⟩ := exists_isGreatBall (hL _) (hO₁.mem_nhds hp₁)
  obtain ⟨φ₂, Q₂, hQ₂, hφ₂, hφO₂⟩ := exists_isGreatBall (hL _) (hO₂.mem_nhds hp₂)
  -- the web is moved
  obtain ⟨g, hg, hg₁, hg₂⟩ := exists_diffeomorph_of_split hw.isClosed hΦ hΦ' ht hd
    (hO₁.inter isOpen_interior) ⟨_, hp₁, mem_interior_iff_mem_nhds.2 hQ₁⟩
    (hO₂.inter isOpen_interior) ⟨_, hp₂, mem_interior_iff_mem_nhds.2 hQ₂⟩
    (disjoint_left.2 fun x hx hx' => by
      have h1 : torusHeight x < -δ := hx.1.2
      have h2 : δ < torusHeight x := hx'.1.2
      linarith)
  have hg' := preserves_symm hg
  set K₁ := K ∩ Φ.symm '' ball 0 1
  set K₂ := K ∩ (Φ.symm '' closedBall 0 1)ᶜ
  set V₁ := V ∩ Φ.symm '' ball 0 1
  set V₂ := V ∩ (Φ.symm '' closedBall 0 1)ᶜ
  have hVK := hw.vertices_subset
  have hpart (x) (hx : x ∈ K) : x ∈ Φ.symm '' ball 0 1 ∨ x ∈ (Φ.symm '' closedBall 0 1)ᶜ := by
    rw [mem_compl_iff, ← ball_union_sphere, image_union, mem_union, not_or]
    by_cases h : x ∈ Φ.symm '' ball 0 1
    · exact .inl h
    · exact .inr ⟨h, disjoint_right.1 hd hx⟩
  have hK : K₁ ∪ K₂ = K := ext fun x => by
    have := hpart x
    simp only [K₁, K₂, mem_union, mem_inter_iff]
    tauto
  have hV : V₁ ∪ V₂ = V := ext fun x => by
    have := fun h => hpart x (hVK h)
    simp only [V₁, V₂, mem_union, mem_inter_iff]
    tauto
  have hsymm (S : Set ThreeSphere) : g.symm ⁻¹' S = g '' S :=
    (g.toEquiv.image_eq_preimage_symm S).symm
  have hgO : g '' K ⊆ O := by
    rw [← hK, image_union]
    exact union_subset (fun x hx => interior_subset (hg₁ hx).1.1)
      fun x hx => interior_subset (hg₂ hx).1.1
  have hgO' : K ⊆ g ⁻¹' O := image_subset_iff.1 hgO
  have := connectedSpace_threeSphere
  have hφg : IsHopfBall (Manifold.sphereOrientation 3) K
      (g.toHomeomorph.toOpenPartialHomeomorph.trans φ) :=
    { hφ.toIsHopfBall.comp g hg with
      disjoint := (hφ.toIsHopfBall.comp g hg).disjoint.mono_right hgO' }
  refine IsVisibleAt.isVisible hw hφg ?_
  intro _ hX
  have h5 := exists_hasHomology_union g hg (K₁ := g '' K₁) (V₁ := g '' V₁) (K₂ := g '' K₂)
    (V₂ := g '' V₂)
    (by rw [← image_union, hV]; exact hw.finite_vertices.image g)
    (image_mono (inter_subset_inter_left _ hVK)) (image_mono (inter_subset_inter_left _ hVK))
    ?_ hδ hδ' ?_ ?_ (hφ.mono ?_) (hφ₁.mono ?_) (hφ₂.mono ?_) ?_ ?_ ?_ ?_
  · obtain ⟨T, F, hT, hF, hm, hF'⟩ := h5
    refine ⟨T, F, hT, fun x hx => hF x ?_, hm, hF'⟩
    rw [← image_union, ← image_union, hK, hV]
    exact ⟨mem_image_of_mem _ hx.1, fun ⟨y, hy, hyx⟩ => hx.2 (g.injective hyx ▸ hy)⟩
  · have h6 (S : Set ThreeSphere) : g ⁻¹' (g '' S) = S := preimage_image_eq S g.injective
    rwa [← image_union, ← image_union, hK, hV, preimage_union, hφ.preimage_hopfLink, h6, h6]
  · rintro _ ⟨x, hx, rfl⟩
    exact (hg₁ (mem_image_of_mem _ hx)).1.2.le
  · rintro _ ⟨x, hx, rfl⟩
    exact (hg₂ (mem_image_of_mem _ hx)).1.2.le
  · rwa [← image_union, hK]
  · exact hg₁.trans (inter_subset_right.trans interior_subset)
  · exact hg₂.trans (inter_subset_right.trans interior_subset)
  · refine fun x hx => hφO₁ x fun hx' => hx.elim (fun h => ?_) fun h => (h.trans hx'.2).false
    exact disjoint_left.1 hφ.disjoint ⟨φ x, ball_subset_closedBall h.2, φ.left_inv h.1⟩
      (interior_subset hx'.1)
  · refine fun x hx => hφO₂ x fun hx' => hx.elim (fun h => ?_) fun h => (h.trans hx'.2).false
    exact disjoint_left.1 hφ.disjoint ⟨φ x, ball_subset_closedBall h.2, φ.left_inv h.1⟩
      (interior_subset hx'.1)
  · rw [← hsymm, ← hsymm]
    exact h₁.comp g.symm hg' hg
  · rw [← hsymm, ← hsymm]
    exact h₂.comp g.symm hg' hg

end FurtherProofs.WebHomology
