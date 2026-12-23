/-
A map of the projective plane into a manifold with the same diagram, region by region.
-/
import Canon.Lemmas.HandleCalculus.ProjectiveTrisection.DiagramOf
import Canon.Lemmas.HandleCalculus.ProjectiveTrisection.TorusExtension

/-!
# Comparison with a manifold that has the diagram

The surfaces are identified by the two tubes.  The curve of each colour bounds a disc on both
sides, so the identification extends over each solid torus; the three regions are balls, so it
extends over them, with no new point over the surface.

* `HandleCalculus.ProjectiveTrisection.exists_comparison`.
-/

open Set Metric Function Topology
open scoped Real ContDiff Manifold
open Manifold (FlatTorus)
open Kirby (ProjectivePlane)

noncomputable section

namespace HandleCalculus.ProjectiveTrisection

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M]

/-- A function of the source of a closed embedding is one on its range. -/
theorem exists_continuousOn_comp_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty Y] {j : Y → X} (hj : IsEmbedding j) {g : Y → M} (hg : Continuous g) :
    ∃ F : X → M, ContinuousOn F (range j) ∧ ∀ y, F (j y) = g y := by
  refine ⟨g ∘ invFun j, ?_, fun y => congrArg g (leftInverse_invFun hj.injective y)⟩
  refine hg.comp_continuousOn ?_
  rw [continuousOn_iff_continuous_domRestrict, hj.continuous_iff]
  exact continuous_subtype_val.congr fun x => (invFun_eq x.2).symm

/-- Three functions which agree where their closed domains meet are one. -/
theorem exists_glue {X : Type*} [TopologicalSpace X] {K : Fin 3 → Set X}
    (hK : ∀ c, IsClosed (K c)) {g : Fin 3 → X → M} (hg : ∀ c, ContinuousOn (g c) (K c))
    (hag : ∀ c d, c ≠ d → EqOn (g c) (g d) (K c ∩ K d)) :
    ∃ F : X → M, ContinuousOn F (⋃ c, K c) ∧ ∀ c, EqOn F (g c) (K c) := by
  classical
  let F : X → M := fun x => if h : ∃ c, x ∈ K c then g h.choose x else g 0 x
  have hF : ∀ c, EqOn F (g c) (K c) := fun c x hx => by
    have h : ∃ c, x ∈ K c := ⟨c, hx⟩
    rw [show F x = _ from dif_pos h]
    rcases eq_or_ne h.choose c with e | e
    · rw [e]
    · exact hag _ _ e ⟨h.choose_spec, hx⟩
  exact ⟨F, (locallyFinite_of_finite K).continuousOn_iUnion hK fun c => (hg c).congr (hF c), hF⟩

omit [TopologicalSpace M] in
/-- Two different faces meet in the common part of all three regions. -/
theorem mem_all_of_mem_faces {c d : Fin 3} (h : c ≠ d) {P : Fin 3 → Set M} {y : M}
    (hc : y ∈ P (c + 2) ∩ P c) (hd : y ∈ P (d + 2) ∩ P d) (l : Fin 3) : y ∈ P l := by
  obtain rfl | rfl | rfl | rfl :=
    (by decide : ∀ c d l : Fin 3, c ≠ d → l = c + 2 ∨ l = c ∨ l = d + 2 ∨ l = d) c d l h
  exacts [hc.1, hc.2, hd.1, hd.2]

/-- The points of all three regions are those of the torus of equal weights. -/
theorem forall_mem_piece_iff (p : ProjectivePlane) :
    (∀ c, p ∈ piece c) ↔ ∃ x, tube (x, 0) = p := by
  rw [← mem_iInter, iInter_piece]
  refine ⟨?_, fun ⟨x, h⟩ => ⟨(x, 0), ⟨trivial, rfl⟩, h⟩⟩
  rintro ⟨⟨x, w⟩, ⟨-, hw : w = 0⟩, rfl⟩
  exact ⟨x, by rw [hw]⟩

variable {Φ : FlatTorus 2 × E2 → M} {P : Fin 3 → Set M}

/-- The identification of the surfaces extends over each solid torus. -/
theorem exists_face_map (hΦ : Continuous Φ) (htriple : ∀ y, (∀ c, y ∈ P c) ↔ ∃ x, Φ (x, 0) = y)
    (c : Fin 3)
    (hh : ∃ h : ↥(P (c + 2) ∩ P c) ≃ₜ Manifold3.handlebody 1,
      ∀ x : ↥(P (c + 2) ∩ P c), (x : M) ∈ P (c + 1) ↔
        (h x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody 1))
    (hF : ∃ F : closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ P (c + 2) ∩ P c ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
        F z = Φ (Trisection.TorusDiagram.curves c 0 u, 0)) :
    ∃ g : closedBall (0 : ℂ) 1 × Circle → M, Continuous g ∧ (∀ q, g q ∈ P (c + 2) ∩ P c) ∧
      (∀ q, g q ∈ P (c + 1) ↔ ‖(q.1 : ℂ)‖ = 1) ∧
      ∀ q x, facePoint c q = tube (x, 0) → g q = Φ (x, 0) := by
  obtain ⟨h, hh⟩ := hh
  obtain ⟨e, he⟩ := Manifold3.exists_homeomorph_handlebody_one
  obtain ⟨F, hFe, hFr, hFb⟩ := hF
  obtain ⟨turn, b, htc, hti, htn, htb⟩ := exists_meridian c 0
  set κ := h.trans e with hκdef
  have hκ : ∀ y : ↥(P (c + 2) ∩ P c), (y : M) ∈ P (c + 1) ↔ ‖((κ y).1 : ℂ)‖ = 1 := fun y =>
    (hh y).trans (he (h y))
  -- the torus read on the boundary of the source
  let t₀ : FlatTorus 2 → ProjectivePlane := fun x => tube (x, 0)
  have ht₀ : IsEmbedding t₀ :=
    ((isOpenEmbedding_tube.continuous.comp (Continuous.prodMk_left 0)).isClosedEmbedding
      fun x x' hx => congrArg Prod.fst (injective_tube hx)).isEmbedding
  let bd : Circle × Circle → closedBall (0 : ℂ) 1 × Circle := fun p =>
    (⟨p.1, mem_closedBall_zero_iff.2 p.1.norm_coe.le⟩, p.2)
  have hbd : Continuous bd :=
    ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd
  have hex : ∀ p, ∃ x, t₀ x = facePoint c (bd p) := fun p =>
    (forall_mem_piece_iff _).1 fun l => by
      obtain ⟨h2, h0⟩ := (range_facePoint c).le (mem_range_self (bd p))
      obtain rfl | rfl | rfl :=
        (by decide : ∀ c l : Fin 3, l = c + 2 ∨ l = c ∨ l = c + 1) c l
      exacts [h2, h0, (facePoint_mem_piece_succ_iff c (bd p)).2 p.1.norm_coe]
  choose s hs using hex
  have hsc : Continuous s := by
    rw [ht₀.continuous_iff]
    exact ((continuous_facePoint c).comp hbd).congr fun p => (hs p).symm
  have hΦm : ∀ x, Φ (x, 0) ∈ P (c + 2) ∩ P c := fun x =>
    ⟨(htriple _).2 ⟨x, rfl⟩ _, (htriple _).2 ⟨x, rfl⟩ _⟩
  let γ : Circle × Circle → closedBall (0 : ℂ) 1 × Circle := fun p => κ ⟨Φ (s p, 0), hΦm _⟩
  have hγ : Continuous γ :=
    κ.continuous.comp ((hΦ.comp (hsc.prodMk continuous_const)).subtype_mk _)
  have hγn : ∀ p, ‖((γ p).1 : ℂ)‖ = 1 := fun p => (hκ _).1 ((htriple _).2 ⟨_, rfl⟩ _)
  -- the first circle bounds a disc
  let L : closedBall (0 : ℂ) 1 → Circle := fun z =>
    (κ ⟨F (turn z), hFr (mem_range_self _)⟩).2
  have hL : Continuous L :=
    continuous_snd.comp (κ.continuous.comp ((hFe.continuous.comp htc).subtype_mk _))
  have hLb : ∀ u : Circle, L ⟨u, mem_closedBall_zero_iff.2 u.norm_coe.le⟩ = (γ (u, b)).2 := by
    intro u
    set z : closedBall (0 : ℂ) 1 := ⟨u, mem_closedBall_zero_iff.2 u.norm_coe.le⟩
    let v : Circle := ⟨turn z, mem_sphere_zero_iff_norm.2 ((htn z).trans u.norm_coe)⟩
    have hv : s (u, b) = Trisection.TorusDiagram.curves c 0 v := ht₀.injective (by
      rw [hs]
      show facePoint c (z, b) = tube (Trisection.TorusDiagram.curves c 0 v, 0)
      rw [← htb (turn z) v rfl, hti z])
    show (κ ⟨F (turn z), _⟩).2 = (κ ⟨Φ (s (u, b), 0), _⟩).2
    congr 3
    rw [hFb (turn z) v rfl, hv]
  obtain ⟨ψ, hψc, hψ⟩ := exists_real_lift (continuous_snd.comp hγ) b hL hLb
  -- the extension
  have hto : Continuous fun p : sphere (0 : ℂ) 1 × Circle =>
      ((⟨p.1, p.1.2⟩ : Circle), p.2) :=
    ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd
  obtain ⟨G, hGc, hGb, hGn, -⟩ :=
    exists_radial_extension ((continuous_subtype_val.comp (continuous_fst.comp hγ)).comp hto)
  obtain ⟨Ψ, hΨc, hΨb, -, -⟩ := exists_radial_extension (hψc.comp hto)
  have hG1 : ∀ q, ‖G q‖ = ‖(q.1 : ℂ)‖ := fun q => by
    rw [hGn 1 (fun p => hγn _) q, mul_one]
  let K : closedBall (0 : ℂ) 1 × Circle → closedBall (0 : ℂ) 1 × Circle := fun q =>
    (⟨G q, mem_closedBall_zero_iff.2 ((hG1 q).trans_le (mem_closedBall_zero_iff.1 q.1.2))⟩,
      (γ (1, q.2)).2 * Circle.exp (Ψ q))
  have hK : Continuous K :=
    (hGc.subtype_mk _).prodMk (((continuous_snd.comp hγ).comp
      (continuous_const.prodMk continuous_snd)).mul (Circle.exp.continuous.comp hΨc))
  refine ⟨fun q => (κ.symm (K q) : M),
    continuous_subtype_val.comp (κ.symm.continuous.comp hK), fun q => (κ.symm (K q)).2,
    fun q => ?_, fun q x hx => ?_⟩
  · rw [hκ, Homeomorph.apply_symm_apply]
    exact Iff.of_eq (congrArg (· = 1) (hG1 q))
  · have hn : ‖(q.1 : ℂ)‖ = 1 := (facePoint_mem_piece_succ_iff c q).1
      ((forall_mem_piece_iff _).2 ⟨x, hx.symm⟩ _)
    obtain ⟨⟨z, hz⟩, v⟩ := q
    let u : Circle := ⟨z, mem_sphere_zero_iff_norm.2 hn⟩
    obtain rfl : s (u, v) = x := ht₀.injective ((hs (u, v)).trans hx)
    have hKγ : K (⟨z, hz⟩, v) = γ (u, v) := by
      refine Prod.ext (Subtype.ext ?_) ?_
      · exact hGb ⟨z, u.2⟩ v
      · show (γ (1, v)).2 * Circle.exp (Ψ (⟨z, hz⟩, v)) = (γ (u, v)).2
        rw [show Ψ (⟨z, hz⟩, v) = ψ (u, v) from hΨb ⟨z, u.2⟩ v]
        exact (hψ u v).symm
    show (κ.symm (K (⟨z, hz⟩, v)) : M) = _
    rw [hKγ, Homeomorph.symm_apply_apply]

/-- **The identification of the surfaces extends to the projective plane**, sending each region
into the corresponding one and no other point to the surface. -/
theorem exists_comparison [T2Space M] (hΦ : Continuous Φ)
    (htriple : ∀ y, (∀ c, y ∈ P c) ↔ ∃ x, Φ (x, 0) = y)
    (hball : ∀ c, ∃ (f : E4 → M) (e : FlatTorus 2 → E4), ContinuousOn f (closedBall 0 1) ∧
      InjOn f (closedBall 0 1) ∧ f '' closedBall 0 1 = P c ∧
      ∀ x, e x ∈ sphere (0 : E4) 1 ∧ f (e x) = Φ (x, 0))
    (hface : ∀ c, ∃ h : ↥(P (c + 2) ∩ P c) ≃ₜ Manifold3.handlebody 1,
      ∀ x : ↥(P (c + 2) ∩ P c), (x : M) ∈ P (c + 1) ↔
        (h x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody 1))
    (hdisc : ∀ c, ∃ F : closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ P (c + 2) ∩ P c ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
        F z = Φ (Trisection.TorusDiagram.curves c 0 u, 0)) :
    ∃ E : C(ProjectivePlane, M), (∀ x, E (tube (x, 0)) = Φ (x, 0)) ∧
      (∀ p, (∃ x, Φ (x, 0) = E p) → ∃ x, tube (x, 0) = p) ∧ ∀ c, MapsTo E (piece c) (P c) := by
  -- on the faces
  have hne : Nonempty (closedBall (0 : ℂ) 1 × Circle) := ⟨(⟨0, by simp⟩, 1)⟩
  choose g hgc hgm hgf hgb using fun c => exists_face_map hΦ htriple c (hface c) (hdisc c)
  have hfp : ∀ c, IsClosedEmbedding (facePoint c) := fun c =>
    (continuous_facePoint c).isClosedEmbedding (injective_facePoint c)
  choose gt hgtc hgt using fun c => exists_continuousOn_comp_eq (hfp c).isEmbedding (hgc c)
  obtain ⟨B, hBc, hB⟩ := exists_glue (fun c => (hfp c).isClosed_range) hgtc fun c d hcd p hp => by
    obtain ⟨⟨q, rfl⟩, q', hq'⟩ := hp
    obtain ⟨x, hx⟩ := (forall_mem_piece_iff _).1 (mem_all_of_mem_faces hcd
      ((range_facePoint c).le (mem_range_self q))
      (hq' ▸ (range_facePoint d).le (mem_range_self q')))
    rw [hgt c, hgb c q x hx.symm, ← hq', hgt d, hgb d q' x (hq'.trans hx.symm)]
  -- the cones
  have hside : ∀ c (y : sphere (0 : ℂ × ℂ) 1), ∃ d, piecePoint c y ∈ range (facePoint d) ∧
      P (d + 2) ∩ P d ⊆ P c := fun c y => by
    have hy := mem_sphere_zero_iff_norm.1 y.2
    obtain ⟨h0, h1, h2⟩ := piecePoint_mem_piece_iff c y.1
    have hm := h0.2 (max_le_iff.1 hy.le)
    rcases le_total ‖(y : ℂ × ℂ).2‖ ‖(y : ℂ × ℂ).1‖ with h | h
    · refine ⟨c, (range_facePoint c).ge ⟨h2.2 ⟨?_, h⟩, hm⟩, inter_subset_right⟩
      exact hy.ge.trans (max_le le_rfl h)
    · have e : c + 1 + 2 = c := by rw [add_assoc]; simp [show (1 : Fin 3) + 2 = 0 from rfl]
      refine ⟨c + 1, (range_facePoint (c + 1)).ge ⟨by rwa [e], h1.2 ⟨?_, h⟩⟩, ?_⟩
      · exact hy.ge.trans (max_le h le_rfl)
      · rw [e]; exact inter_subset_left
  have hcone : ∀ c, ∃ F : ProjectivePlane → M, ContinuousOn F (piece c) ∧
      MapsTo F (piece c) (P c) ∧
      (∀ y : sphere (0 : ℂ × ℂ) 1, F (piecePoint c y) = B (piecePoint c y)) ∧
      ∀ y : closedBall (0 : ℂ × ℂ) 1, ‖(y : ℂ × ℂ)‖ < 1 → ∀ x, F (piecePoint c y) ≠ Φ (x, 0) := by
    intro c
    obtain ⟨f, e, hfc, hfi, hfim, hfe⟩ := hball c
    have hfcl : IsEmbedding fun a : closedBall (0 : E4) 1 => f a :=
      ((continuousOn_iff_continuous_domRestrict.1 hfc).isClosedEmbedding
        fun a a' h => Subtype.ext (hfi a.2 a'.2 h)).isEmbedding
    have hBm : ∀ p : sphere (0 : ℂ × ℂ) 1 × Unit,
        ∃ a : closedBall (0 : E4) 1, f a = B (piecePoint c p.1) := fun p => by
      obtain ⟨d, ⟨q, hq⟩, hd⟩ := hside c p.1
      obtain ⟨a, ha, h⟩ := hfim.ge (hd (hgm d q))
      exact ⟨⟨a, ha⟩, h.trans (by rw [← hq, hB d (mem_range_self q), hgt])⟩
    choose β hβ using hBm
    have hβc : Continuous β := by
      rw [hfcl.continuous_iff]
      refine Continuous.congr ?_ fun p => (hβ p).symm
      refine hBc.comp_continuous ((continuous_piecePoint c).comp
        (continuous_subtype_val.comp continuous_fst)) fun p => ?_
      obtain ⟨d, hd, -⟩ := hside c p.1
      exact mem_iUnion.2 ⟨d, hd⟩
    obtain ⟨G, hGc, hGb, -, hGn⟩ := exists_radial_extension (continuous_subtype_val.comp hβc)
    have hGle : ∀ q, ‖G q‖ ≤ ‖(q.1 : ℂ × ℂ)‖ := fun q =>
      (hGn 1 (fun p => mem_closedBall_zero_iff.1 (β p).2) q).trans_eq (mul_one _)
    have hGm : ∀ q, G q ∈ closedBall (0 : E4) 1 := fun q =>
      mem_closedBall_zero_iff.2 ((hGle q).trans (mem_closedBall_zero_iff.1 q.1.2))
    have : Nonempty (closedBall (0 : ℂ × ℂ) 1) := ⟨⟨0, by simp⟩⟩
    have hj : IsEmbedding fun y : closedBall (0 : ℂ × ℂ) 1 => piecePoint c y :=
      (((continuous_piecePoint c).comp continuous_subtype_val).isClosedEmbedding
        ((injective_piecePoint c).comp Subtype.val_injective)).isEmbedding
    obtain ⟨F, hFc, hF⟩ := exists_continuousOn_comp_eq hj
      (hfc.comp_continuous (hGc.comp (continuous_id.prodMk continuous_const))
        fun y => hGm (y, ()))
    have hr : piece c = range fun y : closedBall (0 : ℂ × ℂ) 1 => piecePoint c y :=
      (piece_eq_image c).trans (image_eq_range _ _)
    refine ⟨F, hr ▸ hFc, fun p hp => ?_, fun y => ?_, fun y hy x h => ?_⟩
    · obtain ⟨y, rfl⟩ := hr.le hp
      rw [hF]
      exact hfim.le (mem_image_of_mem _ (hGm _))
    · refine (hF ⟨y, sphere_subset_closedBall y.2⟩).trans ?_
      exact (congrArg f (hGb y ())).trans (hβ (y, ()))
    · rw [hF] at h
      have := hfi (hGm _) (sphere_subset_closedBall (hfe x).1) (h.trans (hfe x).2.symm)
      have h1 := (hGle (y, ())).trans_lt hy
      rw [show G (y, ()) = e x from this, norm_eq_of_mem_sphere ⟨e x, (hfe x).1⟩] at h1
      exact lt_irrefl _ h1
  choose Fc hFcc hFcm hFcb hFct using hcone
  have hnorm : ∀ c p, p ∈ piece c → ∀ d, d ≠ c → p ∈ piece d →
      ∃ y : sphere (0 : ℂ × ℂ) 1, piecePoint c y = p := by
    intro c p hp d hd hpd
    obtain ⟨y, hy, rfl⟩ := (piece_eq_image c).le hp
    obtain ⟨-, h1, h2⟩ := piecePoint_mem_piece_iff c y
    refine ⟨⟨y, mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hy) ?_)⟩, rfl⟩
    obtain rfl | rfl := (by decide : ∀ c d : Fin 3, d ≠ c → d = c + 1 ∨ d = c + 2) c d hd
    · exact (h1.1 hpd).1.trans (le_max_right _ _)
    · exact (h2.1 hpd).1.trans (le_max_left _ _)
  obtain ⟨E, hEc, hE⟩ := exists_glue isClosed_piece hFcc fun c d hcd p hp => by
    obtain ⟨y, hy⟩ := hnorm c p hp.1 d hcd.symm hp.2
    obtain ⟨y', hy'⟩ := hnorm d p hp.2 c hcd hp.1
    rw [← hy, hFcb, hy, ← hy', hFcb, hy']
  rw [iUnion_piece, continuousOn_univ] at hEc
  refine ⟨⟨E, hEc⟩, fun x => ?_, fun p hp => ?_, fun c => (hFcm c).congr (hE c).symm⟩
  · have hx := (forall_mem_piece_iff _).2 ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hnorm 0 _ (hx 0) 1 (by decide) (hx 1)
    obtain ⟨d, ⟨q, hq⟩, -⟩ := hside 0 y
    show E _ = _
    rw [hE 0 (hx 0), ← hy, hFcb, ← hq, hB d (mem_range_self q), hgt,
      hgb d q x (hq.trans hy)]
  · obtain ⟨x, hx⟩ := hp
    obtain ⟨c, hc⟩ := mem_iUnion.1 (iUnion_piece.ge (mem_univ p))
    obtain ⟨y, hy, rfl⟩ := (piece_eq_image c).le hc
    change Φ (x, 0) = E _ at hx
    rw [hE c hc] at hx
    rcases (mem_closedBall_zero_iff.1 hy).lt_or_eq with hlt | heq
    · exact absurd hx.symm (hFct c ⟨y, hy⟩ hlt x)
    · obtain ⟨d, ⟨q, hq⟩, -⟩ := hside c ⟨y, mem_sphere_zero_iff_norm.2 heq⟩
      change facePoint d q = piecePoint c y at hq
      rw [hFcb c ⟨y, mem_sphere_zero_iff_norm.2 heq⟩] at hx
      change Φ (x, 0) = B (piecePoint c y) at hx
      rw [← hq, hB d (mem_range_self q), hgt] at hx
      rw [← hq]
      refine (forall_mem_piece_iff _).1 fun l => ?_
      obtain ⟨h2, h0⟩ := (range_facePoint d).le (mem_range_self q)
      obtain rfl | rfl | rfl :=
        (by decide : ∀ c l : Fin 3, l = c + 2 ∨ l = c ∨ l = c + 1) d l
      exacts [h2, h0, (facePoint_mem_piece_succ_iff d q).2
        ((hgf d q).1 ((htriple _).2 ⟨x, hx⟩ _))]

end HandleCalculus.ProjectiveTrisection

end
