/-
Moves with compact support transferred from one chart of space to another.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Inverse
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Removal.Moves
import Canon.Lemmas.RibbonGraph.InManifoldMap

/-!
# Transfer of moves between charts

A move of space with compact support in the part of a chart that a second chart covers is the
expression in the first chart of a move of space in the second one: the two move loose data that
draw the same figure to loose data that draw the same figure.

## Main results

* `LatticeConjectures.Removal.exists_transferMove`: the move in the second chart.
-/

open CategoryTheory MonoidalCategory Set Function Filter RibbonGraphB RibbonGraphB.Exists
open LatticeConjectures.Skein
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace LatticeConjectures.Removal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- The change from one chart of space to another is smooth on the common part. -/
theorem contDiffOn_chartChange {ψ ψ' : ℝ × ℝ × ℝ → M} {N N' : Set (ℝ × ℝ × ℝ)}
    (hψ : IsSpaceChart o ψ N) (hψ' : IsSpaceChart o ψ' N') :
    IsOpen (N ∩ ψ ⁻¹' (ψ' '' N')) ∧
      ContDiffOn ℝ ∞ (invFunOn ψ' N' ∘ ψ) (N ∩ ψ ⁻¹' (ψ' '' N')) :=
  ⟨hψ.contMDiffOn.continuousOn.isOpen_inter_preimage hψ.isOpen hψ'.inverse.1,
    contMDiffOn_iff_contDiffOn.1 (hψ'.inverse.2.comp (hψ.contMDiffOn.mono inter_subset_left)
      inter_subset_right)⟩

/-- A map of space with a differentiable left inverse has injective differentials. -/
theorem injective_fderiv_of_leftInverse {g h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {x : ℝ × ℝ × ℝ}
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h (g x))
    (he : h ∘ g =ᶠ[𝓝 x] id) : Injective (fderiv ℝ g x) := by
  intro a b hab
  have h1 := congrArg (fderiv ℝ h (g x)) hab
  have h2 : ∀ v, fderiv ℝ h (g x) (fderiv ℝ g x v) = v := fun v => by
    rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp x hh hg, he.fderiv_eq, fderiv_id]
    rfl
  rwa [h2, h2] at h1

/-- A move with compact support in an open set, carried by a diffeomorphism of open sets of space
and extended by the identity, is a move. -/
theorem isMove_conjugate {V V' : Set (ℝ × ℝ × ℝ)} (hV : IsOpen V) (hV' : IsOpen V')
    {g h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hg : ContDiffOn ℝ ∞ g V) (hh : ContDiffOn ℝ ∞ h V')
    (hgV' : MapsTo g V V') (hhV' : MapsTo h V' V) (hgh : ∀ y ∈ V', g (h y) = y)
    (hhg : ∀ x ∈ V, h (g x) = x) {G : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hG : IsMove G)
    (hGV : ∀ τ s, MapsTo (G τ s) V V) {B : Set (ℝ × ℝ × ℝ)} (hB : IsCompact B) (hBN : B ⊆ V)
    (hfix : ∀ τ s, ∀ x ∉ B, G τ s x = x) {R : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hR : ∀ τ s, ∀ y ∈ V', R τ s y = g (G τ s (h y))) (hR' : ∀ τ s, ∀ y ∉ V', R τ s y = y) :
    IsMove R ∧ (∀ τ s, ∀ y ∉ g '' B, R τ s y = y) ∧ ∀ τ s, ∀ y ∈ V', R τ s y ∈ V' := by
  have hBc : IsCompact (g '' B) := hB.image_of_continuousOn (hg.continuousOn.mono hBN)
  have hout : ∀ τ s, ∀ y ∉ g '' B, R τ s y = y := by
    intro τ s y hy
    by_cases hyV : y ∈ V'
    · rw [hR τ s y hyV,
        hfix τ s _ fun hB' => hy ⟨_, hB', hgh y hyV⟩, hgh y hyV]
    · exact hR' τ s y hyV
  have hRin : ∀ τ s, ∀ y ∈ V', R τ s y ∈ V' := fun τ s y hy => by
    rw [hR τ s y hy]
    exact hgV' (hGV τ s (hhV' hy))
  refine ⟨?_, hout, hRin⟩
  refine ⟨contDiff_iff_contDiffAt.2 fun p => ?_, fun τ hτ s y => ?_, fun τ s y y' he => ?_,
    fun τ s y => ?_⟩
  · by_cases hp : p.2.2 ∈ V'
    · have hev : (fun p : ℝ × ℝ × (ℝ × ℝ × ℝ) => R p.1 p.2.1 p.2.2) =ᶠ[𝓝 p]
          fun p => g (G p.1 p.2.1 (h p.2.2)) := by
        filter_upwards [(hV'.preimage continuous_snd.snd).mem_nhds hp] with q hq
        exact hR _ _ _ hq
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      have hh' : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × (ℝ × ℝ × ℝ) => h p.2.2) p :=
        ContDiffAt.comp (g := h) p (hh.contDiffAt (hV'.mem_nhds hp)) contDiffAt_snd.snd
      have hG' : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × (ℝ × ℝ × ℝ) => G p.1 p.2.1 (h p.2.2)) p :=
        ContDiffAt.comp (g := fun q : ℝ × ℝ × (ℝ × ℝ × ℝ) => G q.1 q.2.1 q.2.2) p
          hG.contDiff.contDiffAt (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk hh'))
      exact ContDiffAt.comp (g := g) p (hg.contDiffAt (hV.mem_nhds (hGV _ _ (hhV' hp)))) hG'
    · refine contDiffAt_snd.snd.congr_of_eventuallyEq ?_
      have hne : p.2.2 ∉ g '' B := fun hb => hp (hgV'.image_subset (image_mono hBN hb))
      filter_upwards [(hBc.isClosed.isOpen_compl.preimage continuous_snd.snd).mem_nhds hne]
        with q hq
      exact hout _ _ _ hq
  · by_cases hy : y ∈ V'
    · rw [hR τ s y hy, hG.eq_id τ hτ, hgh y hy]
    · exact hR' τ s y hy
  · by_cases hy : y ∈ V'
    · by_cases hy' : y' ∈ V'
      · rw [hR τ s y hy, hR τ s y' hy'] at he
        have h1 := congrArg h he
        rw [hhg _ (hGV τ s (hhV' hy)), hhg _ (hGV τ s (hhV' hy'))] at h1
        rw [← hgh y hy, ← hgh y' hy', hG.injective τ s h1]
      · have h' := hRin τ s y hy
        rw [he, hR' τ s y' hy'] at h'
        exact absurd h' hy'
    · by_cases hy' : y' ∈ V'
      · have h' := hRin τ s y' hy'
        rw [← he, hR' τ s y hy] at h'
        exact absurd h' hy
      · rwa [hR' τ s y hy, hR' τ s y' hy'] at he
  · by_cases hy : y ∈ V'
    · have hev : R τ s =ᶠ[𝓝 y] fun z => g (G τ s (h z)) :=
        eventually_of_mem (hV'.mem_nhds hy) fun z hz => hR τ s z hz
      have hdh : DifferentiableAt ℝ h y :=
        (hh.contDiffAt (hV'.mem_nhds hy)).differentiableAt (by simp)
      have hdg : ∀ x ∈ V, DifferentiableAt ℝ g x := fun x hx =>
        (hg.contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)
      have hdh' : ∀ x ∈ V, DifferentiableAt ℝ h (g x) := fun x hx =>
        (hh.contDiffAt (hV'.mem_nhds (hgV' hx))).differentiableAt (by simp)
      rw [hev.fderiv_eq]
      intro a b hab
      rw [show (fun z => g (G τ s (h z))) = g ∘ (G τ s ∘ h) from rfl,
        fderiv_comp (f := G τ s ∘ h) y (hdg _ (hGV τ s (hhV' hy)))
          ((hG.differentiableAt τ s (h y)).comp y hdh),
        fderiv_comp y (hG.differentiableAt τ s (h y)) hdh] at hab
      simp only [ContinuousLinearMap.comp_apply, Function.comp_apply] at hab
      have inj_g := injective_fderiv_of_leftInverse (hdg _ (hGV τ s (hhV' hy)))
        (hdh' _ (hGV τ s (hhV' hy)))
        (eventually_of_mem (hV.mem_nhds (hGV τ s (hhV' hy))) fun x hx => hhg x hx)
      exact injective_fderiv_of_leftInverse hdh (hdg _ (hhV' hy))
        (eventually_of_mem (hV'.mem_nhds hy) fun z hz => hgh z hz)
        (hG.immersion τ s _ (inj_g hab))
    · have hne : y ∉ g '' B := fun hb => hy (hgV'.image_subset (image_mono hBN hb))
      have hev : R τ s =ᶠ[𝓝 y] id :=
        eventually_of_mem (hBc.isClosed.isOpen_compl.mem_nhds hne) fun z hz => hout τ s z hz
      rw [hev.fderiv_eq, fderiv_id]
      exact injective_id

/-- **Transfer of a move.** A move of space with compact support in the part of the first chart
that the second one covers has a counterpart with compact support in the second chart, and data
with the same figure in the manifold are moved by the two to data with the same figure. -/
theorem exists_transferMove {ψ ψ' : ℝ × ℝ × ℝ → M} {N N' : Set (ℝ × ℝ × ℝ)}
    (hψ : IsSpaceChart o ψ N) (hψ' : IsSpaceChart o ψ' N')
    {G : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hG : IsMove G) {B : Set (ℝ × ℝ × ℝ)} (hB : IsCompact B)
    (hBN : B ⊆ N ∩ ψ ⁻¹' (ψ' '' N')) (hfix : ∀ τ s, ∀ x ∉ B, G τ s x = x) :
    ∃ R B', IsMove R ∧ IsCompact B' ∧ B' ⊆ N' ∧ ψ' '' B' = ψ '' B ∧
      (∀ τ s, ∀ y ∉ B', R τ s y = y) ∧
      ∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S S' : Shape C},
        S.IsLoose → S'.IsLoose → shapePoints S ⊆ N → shapePoints S' ⊆ N' →
        Figure.image I ψ (shapeFigure S) = Figure.image I ψ' (shapeFigure S') →
        ∀ τ s, Figure.image I ψ (shapeFigure (S.move (G τ s))) =
          Figure.image I ψ' (shapeFigure (S'.move (R τ s))) := by
  classical
  obtain ⟨hV, hg⟩ := contDiffOn_chartChange hψ hψ'
  obtain ⟨hV', hh⟩ := contDiffOn_chartChange hψ' hψ
  set V := N ∩ ψ ⁻¹' (ψ' '' N')
  set V' := N' ∩ ψ' ⁻¹' (ψ '' N)
  set g := invFunOn ψ' N' ∘ ψ with hgdef
  set h := invFunOn ψ N ∘ ψ' with hhdef
  have hgV : ∀ x ∈ V, g x ∈ N' ∧ ψ' (g x) = ψ x := fun x hx =>
    ⟨invFunOn_mem hx.2, invFunOn_eq hx.2⟩
  have hhV : ∀ y ∈ V', h y ∈ N ∧ ψ (h y) = ψ' y := fun y hy =>
    ⟨invFunOn_mem hy.2, invFunOn_eq hy.2⟩
  have hhV' : MapsTo h V' V := fun y hy =>
    ⟨(hhV y hy).1, show ψ (h y) ∈ _ by rw [(hhV y hy).2]; exact mem_image_of_mem _ hy.1⟩
  have hgV' : MapsTo g V V' := fun x hx =>
    ⟨(hgV x hx).1, show ψ' (g x) ∈ _ by rw [(hgV x hx).2]; exact mem_image_of_mem _ hx.1⟩
  have hgh : ∀ y ∈ V', g (h y) = y := fun y hy =>
    hψ'.injOn (hgV _ (hhV' hy)).1 hy.1 ((hgV _ (hhV' hy)).2.trans (hhV y hy).2)
  have hhg : ∀ x ∈ V, h (g x) = x := fun x hx =>
    hψ.injOn (hhV _ (hgV' hx)).1 hx.1 ((hhV _ (hgV' hx)).2.trans (hgV x hx).2)
  have hGV : ∀ τ s, MapsTo (G τ s) V V := fun τ s x hx =>
    mem_of_isMove hG (fun z hz => hfix τ s z fun hzB => hz (hBN hzB)) hx
  let R : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun τ s y =>
    if y ∈ V' then g (G τ s (h y)) else y
  have hBc : IsCompact (g '' B) := hB.image_of_continuousOn (hg.continuousOn.mono hBN)
  obtain ⟨hRmove, hout, hRin⟩ :=
    isMove_conjugate hV hV' hg hh hgV' hhV' hgh hhg hG hGV hB hBN hfix
      (R := R) (fun τ s y hy => if_pos hy) fun τ s y hy => if_neg hy
  refine ⟨R, g '' B, hRmove, hBc, (image_mono hBN).trans ((hgV'.image_subset).trans
    inter_subset_left), ?_, hout, ?_⟩
  · rw [image_image]
    exact image_congr fun x hx => (hgV x (hBN hx)).2
  intro C _ _ _ S S' hS hS' hN hN' he τ s
  set Φ := fun m => ψ (G τ s (invFunOn ψ N m)) with hΦ
  have hmaps : MapsTo (G τ s) N N := fun x hx =>
    mem_of_isMove hG (fun z hz => hfix τ s z fun hzB => hz (hBN hzB).1) hx
  obtain ⟨hNo, hinv⟩ := hψ.inverse
  have hΦd : ∀ m ∈ ψ '' N, MDifferentiableAt I I Φ m := fun m hm =>
    (hψ.mdifferentiableAt (hmaps (invFunOn_mem hm))).comp m
      ((hG.differentiableAt τ s _).mdifferentiableAt.comp m
        ((hinv.contMDiffAt (hNo.mem_nhds hm)).mdifferentiableAt (by simp)))
  have hS'N : ∀ p ∈ shapePoints S', ψ' p ∈ ψ '' N := fun p hp => by
    have e : ψ '' shapePoints S = ψ' '' shapePoints S' := by
      rw [shapePoints_eq_figure, shapePoints_eq_figure,
        ← Figure.image_fst_union_iUnion_range (I := I),
        ← Figure.image_fst_union_iUnion_range (I := I), he]
    exact image_mono hN (e ▸ mem_image_of_mem ψ' hp)
  have hne' : ∀ p ∈ shapePoints S', p ∈ V' := fun p hp => ⟨hN' hp, hS'N p hp⟩
  have h1 : ∀ p ∈ shapePoints S, Φ ∘ ψ =ᶠ[𝓝 p] ψ ∘ G τ s := fun p hp =>
    eventually_of_mem (hψ.isOpen.mem_nhds (hN hp)) fun x hx => by
      simp only [Function.comp_apply, hΦ, hψ.injOn.leftInvOn_invFunOn hx]
  have h2 : ∀ p ∈ shapePoints S', Φ ∘ ψ' =ᶠ[𝓝 p] ψ' ∘ R τ s := fun p hp =>
    eventually_of_mem (hV'.mem_nhds (hne' p hp)) fun y hy => by
      simp only [Function.comp_apply, hΦ, show R τ s y = g (G τ s (h y)) from if_pos hy,
        (hgV _ (hGV τ s (hhV' hy))).2]
      rfl
  rw [image_shapeFigure_move_eq hS (fun p hp => hψ.mdifferentiableAt (hmaps (hN hp)))
      (fun p _ => hG.differentiableAt τ s p) (fun p hp => (h1 p hp).symm),
    image_shapeFigure_move_eq hS'
      (fun p hp => hψ'.mdifferentiableAt (hRin τ s p (hne' p hp)).1)
      (fun p _ => hRmove.differentiableAt τ s p) (fun p hp => (h2 p hp).symm),
    Figure.image_comp ψ Φ (shapeFigure S)
      (fun z hz => hψ.mdifferentiableAt (hN (fst_mem_shapePoints hz)))
      (fun z hz => hΦd _ (mem_image_of_mem ψ (hN (fst_mem_shapePoints hz)))),
    Figure.image_comp ψ' Φ (shapeFigure S')
      (fun z hz => hψ'.mdifferentiableAt (hN' (fst_mem_shapePoints hz)))
      (fun z hz => hΦd _ (hS'N _ (fst_mem_shapePoints hz))), he]

end LatticeConjectures.Removal
