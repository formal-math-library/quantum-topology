/-
Cutting a page along graphs in the strips of an arc basis.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.PageCut
import Canon.Lemmas.FloerApplications.Contact.Diagram.Strips
import Canon.Lemmas.FloerApplications.Contact.StripMove
import Mathlib.Topology.LocalAtTarget

/-!
# Cuts along graphs

A cut of a closed page along the middle lines of strips gives a cut along graphs in the strips.
The page off the arcs of a cut is an open disc.

## Main results

* `FurtherProofs.ContactClass.exists_graphCut`: the cut along graphs.
* `FurtherProofs.ContactClass.nonempty_homeomorph_ball`: the page off the arcs.
-/

open Set Function Filter Topology Metric FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] {κ : Type*}

/-- **The page off the arcs of a cut is an open disc.** -/
theorem nonempty_homeomorph_ball [T2Space M] {B : Set M} {π : M → ℂ} {Q : ℂ → M}
    {a : κ × Bool → ℝ → ℂ} {α : κ → ℝ → M} (h : IsPageCut B π Q a α) :
    Nonempty (↥(({q | π q = -1} \ B) \ ⋃ i, α i '' Icc (-1) 1) ≃ₜ ball (0 : ℂ) 1) := by
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1,
      (Q z ∈ ({q | π q = -1} \ B) \ ⋃ i, α i '' Icc (-1) 1 ↔ z ∈ ball (0 : ℂ) 1) := by
    intro z hz
    constructor
    · rintro ⟨⟨-, hB⟩, hα⟩
      rw [h.mem_iff hz] at hB
      rw [mem_ball_zero_iff]
      refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz) fun h1 => ?_
      push Not at hB
      obtain ⟨⟨i, b⟩, s, hs, rfl⟩ := hB h1
      exact hα (mem_iUnion.2 ⟨i, s, Ioo_subset_Icc_self hs,
        (h.apply_side i b s (Ioo_subset_Icc_self hs)).symm⟩)
    · intro h1
      have h1' := (mem_ball_zero_iff.1 h1).ne
      have hB : Q z ∉ B := fun hB => h1' ((h.mem_iff hz).1 hB).1
      refine ⟨⟨(h.image_eq.le (mem_image_of_mem Q hz)).resolve_left hB, hB⟩, fun hα => ?_⟩
      obtain ⟨i, s, hs, he⟩ := mem_iUnion.1 hα
      obtain ⟨b, rfl⟩ := h.exists_eq_side hz hs he.symm
      exact h1' (h.norm_side _ s hs)
  set W := ({q | π q = -1} \ B) \ ⋃ i, α i '' Icc (-1) 1
  let f : closedBall (0 : ℂ) 1 → M := fun z => Q z
  have hc : Continuous f :=
    h.continuousOn.comp_continuous continuous_subtype_val fun z => z.2
  have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : ℂ) 1)
  have hbij : Bijective (W.restrictPreimage f) := by
    refine ⟨fun z w e => ?_, fun x => ?_⟩
    · refine Subtype.ext (Subtype.ext ?_)
      rcases h.eq_or_of_apply_eq z.1.2 w.1.2 (congrArg Subtype.val e) with e' | ⟨i, b, s, hs, e', -⟩
      · exact e'
      · have h1 := mem_ball_zero_iff.1 ((hmem _ z.1.2).1 z.2)
        rw [e', h.norm_side _ s hs] at h1
        exact absurd h1 (lt_irrefl _)
    · obtain ⟨z, hz, hzx⟩ := h.image_eq.ge (Or.inr x.2.1.1)
      exact ⟨⟨⟨z, hz⟩, show Q z ∈ W from hzx ▸ x.2⟩, Subtype.ext hzx⟩
  let e := (Equiv.ofBijective _ hbij).toHomeomorphOfContinuousClosed hc.restrictPreimage
    (hc.isClosedMap.restrictPreimage W)
  exact ⟨e.symm.trans
    { toFun := fun z => ⟨z.1, (hmem _ z.1.2).1 z.2⟩
      invFun := fun z =>
        ⟨⟨z, ball_subset_closedBall z.2⟩, (hmem _ (ball_subset_closedBall z.2)).2 z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {π : M → ℂ} {T : Knot.Tube L} {δ : ℝ} {F : κ → ℝ × ℝ → M}

/-- The ends of a strip and nothing else of it lie in the binding. -/
theorem strip_mem_binding_iff (h : IsStripSystem π T δ F) (i : κ) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    F i p ∈ (⋃ j, range (L j)) ↔ p.1 = 0 ∨ p.1 = 1 := by
  constructor
  · intro hB
    by_contra! hne
    exact (h.mem_page i p ⟨⟨lt_of_le_of_ne hp.1.1 hne.1.symm, lt_of_le_of_ne hp.1.2 hne.2⟩,
      hp.2⟩).2 hB
  · rintro (h0 | h1)
    · obtain ⟨j, t, c, k, -, -, -, hF⟩ := h.exists_end_zero i
      rw [show p = (0, p.2) from Prod.ext h0 rfl, hF 0 ⟨le_rfl, h.pos.le⟩ _ hp.2]
      exact mem_iUnion.2 ⟨j, t - c * p.2, (T.core j _).symm.trans (by simp)⟩
    · obtain ⟨j, t, c, k, -, -, -, hF⟩ := h.exists_end_one i
      rw [show p = (1, p.2) from Prod.ext h1 rfl, hF 1 ⟨by linarith [h.pos], le_rfl⟩ _ hp.2]
      exact mem_iUnion.2 ⟨j, t + c * p.2, (T.core j _).symm.trans (by simp)⟩

open BandedDisc (stripBox)

/-- **Cutting along graphs.**  A cut of the closed page along the middle lines of strips that are
open in it gives a cut along the graphs of small continuous functions. -/
theorem exists_graphCut [T2Space M] [Finite κ] (h : IsStripSystem π T δ F) {Q : ℂ → M}
    {a : κ × Bool → ℝ → ℂ}
    (hQ : IsPageCut (⋃ i, range (L i)) π Q a fun i σ => F i ((σ + 1) / 2, 0))
    (hO : ∀ i, ∃ O, IsOpen O ∧ O ∩ ((⋃ i, range (L i)) ∪ {q | π q = -1}) =
      F i '' (Icc 0 1 ×ˢ Ioo (-1) 1))
    {g : κ → ℝ → ℝ} (hg : ∀ i, Continuous (g i)) (hg2 : ∀ i x, |g i x| < 1 / 2) :
    ∃ Q', IsPageCut (⋃ i, range (L i)) π Q' a
      fun i σ => F i ((σ + 1) / 2, g i ((σ + 1) / 2)) := by
  classical
  set B := ⋃ i, range (L i)
  let P := ↥(B ∪ {q | π q = -1})
  have hbox : ∀ {p : ℝ × ℝ}, p ∈ stripBox → (p.1, p.2 / 2) ∈ Icc (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 :=
    fun hp => ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hsub : Icc (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    prod_mono_right Ioo_subset_Icc_self
  have hmem : ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, F i p ∈ B ∪ {q | π q = -1} := by
    intro i p hp
    obtain ⟨O, -, hO⟩ := hO i
    exact (hO.ge (mem_image_of_mem _ hp)).2
  obtain ⟨x₀⟩ : Nonempty P := ⟨⟨Q 0, hQ.image_eq.le (mem_image_of_mem Q (by simp))⟩⟩
  let S : κ → ℝ × ℝ → P := fun i p =>
    if hp : F i (p.1, p.2 / 2) ∈ B ∪ {q | π q = -1} then ⟨_, hp⟩ else x₀
  have hS : ∀ i, ∀ p ∈ stripBox, (S i p : M) = F i (p.1, p.2 / 2) := fun i p hp => by
    simp only [S, dif_pos (hmem i _ (hbox hp))]
  have himage : ∀ i, S i '' stripBox = Subtype.val ⁻¹' (F i '' (Icc 0 1 ×ˢ Ioo (-1) 1)) := by
    refine fun i => Set.ext fun y => ⟨?_, ?_⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, hbox hp, (hS i p hp).symm⟩
    · rintro ⟨p, hp, hpy⟩
      have hp' : (p.1, 2 * p.2) ∈ stripBox :=
        ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
      refine ⟨_, hp', Subtype.ext ((hS i _ hp').trans ?_)⟩
      rw [← hpy, mul_div_cancel_left₀ _ two_ne_zero]
  let H : κ → P → ℝ × ℝ := fun i y =>
    ((invFunOn (F i) (Icc 0 1 ×ˢ Icc (-1) 1) y).1, 2 * (invFunOn (F i) (Icc 0 1 ×ˢ Icc (-1) 1) y).2)
  have hinv : ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      invFunOn (F i) (Icc 0 1 ×ˢ Icc (-1) 1) (F i p) = p := fun i p hp =>
    (h.injOn i).leftInvOn_invFunOn hp
  have hinvc : ∀ i, ContinuousOn (invFunOn (F i) (Icc 0 1 ×ˢ Icc (-1) 1))
      (F i '' (Icc 0 1 ×ˢ Icc (-1) 1)) := fun i =>
    BandedDisc.continuousOn_image_of_comp (isCompact_Icc.prod isCompact_Icc) (h.continuousOn i)
      (continuousOn_id.congr fun p hp => hinv i p hp)
  have hγ : ∀ i x, |2 * g i x| < 1 := fun i x => by
    rw [abs_mul, abs_two]
    linarith [hg2 i x]
  have hcross : ∀ i, ∀ p ∈ stripBox, crossMove (fun x => 2 * g i x) p ∈ stripBox := fun i p hp =>
    (image_crossMove (continuous_const.mul (hg i)) (hγ i)).le (mem_image_of_mem _ hp)
  obtain ⟨K, hKc, hKb, hKS, hKoff⟩ := exists_stripMove (S := S) (H := H) (γ := fun i x => 2 * g i x)
    (fun i => by
      rw [IsEmbedding.subtypeVal.continuousOn_iff]
      refine ContinuousOn.congr (f := fun p : ℝ × ℝ => F i (p.1, p.2 / 2)) ?_ fun p hp => hS i p hp
      exact (h.continuousOn i).comp (by fun_prop) fun p hp => hsub (hbox hp))
    (fun i => by
      obtain ⟨O, hOo, hO⟩ := hO i
      rw [himage, ← hO, preimage_inter, Subtype.coe_preimage_self, inter_univ]
      exact hOo.preimage continuous_subtype_val)
    (fun i => by
      have h1 : ContinuousOn (fun y : P => invFunOn (F i) (Icc 0 1 ×ˢ Icc (-1) 1) y)
          (S i '' stripBox) := (hinvc i).comp continuous_subtype_val.continuousOn fun y hy => by
        rw [himage] at hy
        exact image_mono hsub hy
      exact h1.fst.prodMk (continuousOn_const.mul h1.snd))
    (fun i p hp => by
      simp only [H, hS i p hp, hinv i _ (hsub (hbox hp))]
      exact Prod.ext rfl (mul_div_cancel₀ _ two_ne_zero))
    (fun i j hij => by
      show Disjoint (S i '' stripBox) (S j '' stripBox)
      rw [himage, himage]
      exact ((h.disjoint hij).mono (image_mono hsub) (image_mono hsub)).preimage _)
    (fun i => continuous_const.mul (hg i))
    hγ
  have hKB : ∀ y : P, (K y : M) ∈ B ↔ (y : M) ∈ B := by
    intro y
    by_cases hy : ∃ i, y ∈ S i '' stripBox
    · obtain ⟨i, p, hp, rfl⟩ := hy
      have hp' := hcross i p hp
      rw [hKS i p hp, hS i _ hp', hS i p hp, strip_mem_binding_iff h i (hsub (hbox hp')),
        strip_mem_binding_iff h i (hsub (hbox hp))]
      rfl
    · push Not at hy
      rw [hKoff y hy]
  have hQm : ∀ z ∈ closedBall (0 : ℂ) 1, Q z ∈ B ∪ {q | π q = -1} := fun z hz =>
    hQ.image_eq.le (mem_image_of_mem Q hz)
  let Q' : ℂ → M := fun z => if hz : Q z ∈ B ∪ {q | π q = -1} then K ⟨Q z, hz⟩ else Q z
  have hQ' : ∀ z (hz : z ∈ closedBall (0 : ℂ) 1), Q' z = K ⟨Q z, hQm z hz⟩ := fun z hz =>
    dif_pos (hQm z hz)
  refine ⟨Q', ⟨?_, ?_, hQ.continuousOn_side, hQ.injOn_side, hQ.norm_side, hQ.disjoint_side,
    fun i b s hs => ?_, fun {x y} hx hy e => ?_, fun {x} hx => ?_⟩⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr (f := fun z : closedBall (0 : ℂ) 1 => (K ⟨Q z, hQm z z.2⟩ : M)) ?_
      fun z => (hQ' z z.2).symm
    exact continuous_subtype_val.comp (hKc.comp ((hQ.continuousOn.comp_continuous
      continuous_subtype_val fun z => z.2).subtype_mk _))
  · refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨z, hz, rfl⟩
      rw [hQ' z hz]
      exact (K _).2
    · obtain ⟨y, hy⟩ := hKb.2 ⟨x, hx⟩
      obtain ⟨z, hz, hzy⟩ := hQ.image_eq.ge y.2
      refine ⟨z, hz, ?_⟩
      rw [hQ' z hz, show (⟨Q z, hQm z hz⟩ : P) = y from Subtype.ext hzy, hy]
  · have hs' : ((s + 1) / 2, (0 : ℝ)) ∈ stripBox :=
      ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, by norm_num⟩
    have hp' := hcross i _ hs'
    have hz := hQ.side_mem_closedBall (i, b) hs
    rw [hQ' _ hz, show (⟨Q (a (i, b) s), hQm _ hz⟩ : P) = S i ((s + 1) / 2, 0) from
      Subtype.ext ((hQ.apply_side i b s hs).trans (by rw [hS i _ hs', zero_div])), hKS i _ hs',
      hS i _ hp']
    simp [crossMove]
  · rw [hQ' x hx, hQ' y hy] at e
    exact hQ.eq_or_of_apply_eq hx hy (congrArg Subtype.val (hKb.1 (Subtype.ext e)))
  · rw [hQ' x hx, hKB]
    exact hQ.mem_iff hx

end FurtherProofs.ContactClass
