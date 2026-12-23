/-
Arcs of a page with connected complement cut the page into a disc.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.PageCut
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.CrossStrips
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.CutDisc
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.CutMap
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.PlaneStrips
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.Proofs.PageHeight

/-!
# Arcs with connected complement cut a page

In the double of the page the height is changed so that the strips get gaps about their middle
lines.  What is left is a closed disc, and stretching the strips closes the gaps: this is the map
that cuts the page.

## Main results

* `FurtherProofs.ContactClass.exists_isPageCut_of_isPreconnected`: the cut.
-/

open Set Function Filter Topology Metric AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open FarFloer.Contact

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L}

/-- **Arcs with connected complement cut a page**: a system of `2 g + n - 1` strips whose middle
lines do not separate the page of genus `g` with `n` boundary circles is a basis of arcs. -/
theorem exists_isPageCut_of_isPreconnected (o : Manifold.Orientation (𝓡 3) M)
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    {d g : ℕ} {F : Fin d → ℝ × ℝ → M} {δ : ℝ} (hF : IsStripSystem π T δ F)
    (hg : Surface.IsOfType ↥((⋃ i, range (L i)) ∪ {q | π q = -1}) g n 0) (hd : d + 1 = 2 * g + n)
    (hc : IsPreconnected (openPage L π \ ⋃ i, F i '' (Icc 0 1 ×ˢ {0}))) :
    ∃ (Q : ℂ → M) (a : Fin d × Bool → ℝ → ℂ),
      IsPageCut (⋃ i, range (L i)) π Q a (fun i σ => F i ((σ + 1) / 2, 0)) := by
  obtain ⟨X, _, _, _, _, _, oX, ι, h, hem, hι, hrange, hh, hreg, hnn, hz, hr, hlift⟩ :=
    exists_pageHeight o hsm hπ
  obtain ⟨e, he, heF⟩ := exists_planeStrips hF hπ hι hrange hnn hz hr
    fun hg => contMDiffOn_univ.1 (hlift hg.contMDiffOn)
  obtain ⟨H, w, hH, hHreg, hwc, hw, hoff, hHnn, hHpos⟩ := he.exists_cutHeight hh hreg
  obtain ⟨θ, hθc, hθR, hθs, hθi, hθpos, hθz⟩ := he.exists_cutMap hwc hw hoff hHnn hHpos
  set V := {y | 0 < h y} \ ⋃ i, e i '' (Icc 0 1 ×ˢ {0}) with hV
  have hP : ι '' {y | 0 ≤ h y} = (⋃ i, range (L i)) ∪ {q | π q = -1} := by
    ext q
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hnn y).1 hy
    · intro hq
      obtain ⟨y, rfl⟩ := hrange.ge (show q ∈ {q | q ∈ (⋃ i, range (L i)) ∨ π q = 1 ∨ π q = -1} from
        hq.imp id Or.inr)
      exact ⟨y, (hnn y).2 hq, rfl⟩
  have hVmem : ∀ y, y ∈ V ↔ 0 < h y ∧ ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, e i (s, 0) ≠ y := fun y => by
    refine and_congr_right fun _ => ⟨fun hy i s hs hsy =>
      hy (mem_iUnion.2 ⟨i, (s, 0), ⟨hs, rfl⟩, hsy⟩), fun hy hy' => ?_⟩
    obtain ⟨i, ⟨s, u⟩, ⟨hs, hu⟩, hsy⟩ := mem_iUnion.1 hy'
    obtain rfl : u = 0 := hu
    exact hy i s hs hsy
  have hVc : IsPreconnected V := by
    rw [← hem.isInducing.isPreconnected_image]
    convert hc using 1
    rw [hV, image_sdiff hem.injective, image_iUnion]
    congr 1
    · ext q
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hB : ι y ∉ ⋃ i, range (L i) := fun hB => (show 0 < h y from hy).ne' ((hz y).2 hB)
        exact ⟨((hnn y).1 (le_of_lt hy)).resolve_left hB, hB⟩
      · intro hq
        obtain ⟨y, hy, rfl⟩ := hP.ge (Or.inr hq.1)
        exact ⟨y, lt_of_le_of_ne hy fun h => hq.2 ((hz y).1 h.symm), rfl⟩
    · refine iUnion_congr fun i => ?_
      rw [image_image]
      refine image_congr fun p hp => ?_
      obtain ⟨s, u⟩ := p
      obtain rfl : u = 0 := hp.2
      exact heF i s hp.1
  have hχ : eulerCharacteristic V = 1 := by
    rw [he.eulerCharacteristic_compl oX hh hreg
      (hg.of_homeomorph ((hem.homeomorphImage _).trans (Homeomorph.setCongr hP)).symm)]
    have := congrArg (Nat.cast : ℕ → ℤ) hd
    push_cast at this
    linarith
  obtain ⟨D, hD⟩ := exists_superlevel_homeomorph_closedBall oX hH hHreg hVc hχ hθc
    (fun x hx y hy hxy => by
      rcases hθi x y (le_of_lt hx) (le_of_lt hy) hxy with h | ⟨i, s, hs, u, hu, rfl, -⟩
      · exact h
      · exact absurd (hθs i s u hu).symm (((hθpos _ (le_of_lt hx)).1 hx).2 i s hs))
    (by
      ext v
      rw [hVmem]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (hθpos x (le_of_lt hx)).1 hx
      · intro hv
        obtain ⟨x, hx, rfl⟩ := hθR.ge (le_of_lt hv.1)
        exact ⟨x, (hθpos x hx).2 hv, rfl⟩)
    fun y hy hyV => ((hθpos y hy.ge).2 ((hVmem _).1 hyV)).ne' hy
  -- the sides
  let ε : Bool → ℝ := fun b => bif b then 1 else -1
  have hε : ∀ b i s, |ε b * w i s| = w i s := fun b i s => by
    cases b <;> simp [ε, abs_of_pos (hw i s).1]
  have hεe : ∀ i s u, |u| = w i s → ∃ b, u = ε b * w i s := fun i s u hu => by
    rcases eq_or_eq_neg_of_abs_eq hu with h | h
    · exact ⟨true, by simp [ε, h]⟩
    · exact ⟨false, by simp [ε, h]⟩
  let S : Fin d × Bool → Icc (0 : ℝ) 1 → {y | 0 ≤ H y} := fun p s =>
    ⟨e p.1 (s, ε p.2 * w p.1 s), (hHnn _ _ _).2 ⟨s.2, (hε _ _ _).ge⟩⟩
  have hSc : ∀ p, Continuous (S p) := fun p =>
    ((he.isLocalDiffeomorph p.1).contMDiff.continuous.comp (continuous_subtype_val.prodMk
      (continuous_const.mul ((hwc p.1).comp continuous_subtype_val)))).subtype_mk _
  have hSi : ∀ {p q s t}, S p s = S q t → p = q ∧ s = t := fun {p q s t} h => by
    obtain ⟨i, b⟩ := p
    obtain ⟨j, b'⟩ := q
    obtain ⟨h1, h2⟩ := he.eq_of_apply_eq (congrArg Subtype.val h)
    obtain rfl : i = j := h1
    obtain ⟨h3, h4⟩ := Prod.mk.inj h2
    obtain rfl : s = t := Subtype.ext h3
    have h5 : ε b = ε b' := mul_right_cancel₀ (hw i s).1.ne' h4
    refine ⟨?_, rfl⟩
    cases b <;> cases b' <;> first | rfl | (norm_num [ε] at h5)
  let t : ℝ → Icc (0 : ℝ) 1 := fun σ => projIcc 0 1 zero_le_one ((σ + 1) / 2)
  have htc : Continuous t :=
    continuous_projIcc.comp ((continuous_id.add continuous_const).div_const 2)
  have ht : ∀ σ ∈ Icc (-1 : ℝ) 1, (t σ : ℝ) = (σ + 1) / 2 := fun σ hσ =>
    congrArg Subtype.val (projIcc_of_mem zero_le_one
      (⟨by linarith [hσ.1], by linarith [hσ.2]⟩ : (σ + 1) / 2 ∈ Icc (0 : ℝ) 1))
  let a : Fin d × Bool → ℝ → ℂ := fun p σ => D.symm (S p (t σ))
  let Q : ℂ → M := extend (Subtype.val : closedBall (0 : ℂ) 1 → ℂ) (fun x => ι (θ (D x)))
    fun _ => Classical.arbitrary M
  have hQ : ∀ x : closedBall (0 : ℂ) 1, Q x = ι (θ (D x)) := fun x =>
    Subtype.val_injective.extend_apply _ _ x
  -- a point of a side
  have hside : ∀ (x : closedBall (0 : ℂ) 1) i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ b,
      (D x : X) = e i (s, ε b * w i s) → (x : ℂ) = a (i, b) (2 * s - 1) := fun x i s hs b hx => by
    have h1 : t (2 * s - 1) = ⟨s, hs⟩ := Subtype.ext ((ht _ ⟨by linarith [hs.1],
      by linarith [hs.2]⟩).trans (by ring))
    refine congrArg Subtype.val ((D.symm_apply_eq.2 (Subtype.ext ?_)).symm)
    simp only [S, h1, hx]
  refine ⟨Q, a, ⟨?_, ?_, fun p => ?_, fun p σ hσ τ hτ h => ?_, fun p σ _ => ?_, fun p q hpq => ?_,
    fun i b σ hσ => ?_, fun {x y} hx hy hxy => ?_, fun {x} hx => ?_⟩⟩
  · exact continuousOn_iff_continuous_domRestrict.2 ((hem.continuous.comp
      ((continuousOn_iff_continuous_domRestrict.1 hθc).comp D.continuous)).congr
        fun x => (hQ x).symm)
  · rw [← hP, ← hθR]
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨_, (D ⟨x, hx⟩).2, rfl⟩, (hQ ⟨x, hx⟩).symm⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨D.symm ⟨y, hy⟩, (D.symm ⟨y, hy⟩).2, by rw [hQ, D.apply_symm_apply]⟩
  · exact (continuous_subtype_val.comp
      (D.symm.continuous.comp ((hSc p).comp htc))).continuousOn
  · have h1 := congrArg Subtype.val (hSi (D.symm.injective (Subtype.ext h))).2
    rw [ht σ hσ, ht τ hτ] at h1
    linarith
  · refine (hD _).1 ?_
    rw [D.apply_symm_apply]
    exact le_antisymm (not_lt.1 fun h => ((hHpos _ _ _).1 h).2.ne' (hε _ _ _)) (S p (t σ)).2
  · refine disjoint_left.2 ?_
    rintro _ ⟨σ, -, rfl⟩ ⟨τ, -, h⟩
    exact hpq (hSi (D.symm.injective (Subtype.ext h))).1.symm
  · show Q (D.symm (S (i, b) (t σ))) = _
    rw [hQ, D.apply_symm_apply, hθs i _ _ (hε b i _), heF i _ (t σ).2, ht σ hσ]
  · have h1 := hem.injective ((hQ ⟨x, hx⟩).symm.trans (hxy.trans (hQ ⟨y, hy⟩)))
    rcases hθi _ _ (D ⟨x, hx⟩).2 (D ⟨y, hy⟩).2 h1 with h | ⟨i, s, hs, u, hu, h2, h3⟩
    · exact Or.inl (congrArg Subtype.val (D.injective (Subtype.ext h)))
    · obtain ⟨b, rfl⟩ := hεe i s u hu
      refine Or.inr ⟨i, b, 2 * s - 1, ⟨by linarith [hs.1], by linarith [hs.2]⟩,
        hside ⟨x, hx⟩ i s hs b h2, hside ⟨y, hy⟩ i s hs (!b) (h3.trans ?_)⟩
      cases b <;> simp [ε]
  · rw [hQ ⟨x, hx⟩, ← hz, hθz _ (D ⟨x, hx⟩).2, hD]
    refine and_congr_right fun _ => ⟨fun h p => ?_, fun h i s hs u hu hx' => ?_⟩
    · rintro ⟨σ, hσ, hσx⟩
      have h1 : S p (t σ) = D ⟨x, hx⟩ := D.symm_apply_eq.1 (Subtype.ext hσx)
      refine h p.1 (t σ) ?_ _ (hε p.2 _ _) (congrArg Subtype.val h1)
      rw [ht σ (Ioo_subset_Icc_self hσ)]
      exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    · obtain ⟨b, rfl⟩ := hεe i s u hu
      exact h (i, b) ⟨2 * s - 1, ⟨by linarith [hs.1], by linarith [hs.2]⟩,
        (hside ⟨x, hx⟩ i s (Ioo_subset_Icc_self hs) b hx'.symm).symm⟩

end FurtherProofs.ContactClass
