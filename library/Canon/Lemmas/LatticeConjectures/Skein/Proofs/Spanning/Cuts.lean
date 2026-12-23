/-
Loose data of the core brought into straight position over every edge.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.Push
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.Straighten

/-!
# Straight cuts over the edges

Every ribbon graph in the core of a thickened graph is isotopic in the core to one that runs over
the middle of every edge along straight parallel lines through prescribed points, framed to the
top sheet, and lies otherwise in the pieces of the vertices.

## Main results

* `LatticeConjectures.Skein.exists_edgeMotion`: motions along an edge.
* `LatticeConjectures.Skein.exists_stretched`: straight position stretched along an edge.
* `LatticeConjectures.Skein.exists_straightCuts`: straight position over all edges.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set Function Filter RibbonGraphB
open RibbonGraphB.Exists
open scoped ContDiff Manifold Topology

universe v w u

noncomputable section

namespace LatticeConjectures.Skein

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F} {C : Type w} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {G : ThickGraph Γ} {S : Shape C} {e : E}

/-- A diffeomorphism of the line, moved to from the identity, that is the identity near the ends
of the unit interval and stretches a short middle interval over `[1 / 32, 31 / 32]`. -/
theorem exists_stretchProfile {t₀ η : ℝ} (hη : 0 < η)
    (hI : Icc (t₀ - η) (t₀ + η) ⊆ Ioo (1 / 4 : ℝ) (3 / 4)) :
    ∃ φ : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (uncurry φ) ∧ (∀ t, φ 0 t = t) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, StrictMono (φ s) ∧ ∀ t, 0 < deriv (φ s) t) ∧
      (∀ s, ∀ t ∉ Ioo (1 / 60 : ℝ) (59 / 60), φ s t = t) ∧
      φ 1 (t₀ - η) < 1 / 32 ∧ 31 / 32 < φ 1 (t₀ + η) := by
  have hlo := hI (left_mem_Icc.2 (by linarith))
  have hhi := hI (right_mem_Icc.2 (by linarith))
  set st : ℝ → ℝ := fun t =>
    1 / 50 + 48 / 50 * Real.smoothTransition ((t - (t₀ - η)) / (2 * η)) with hst
  have hstc : ContDiff ℝ ∞ st := contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))
  have hstm : Monotone st := fun a b hab => by
    have := Real.smoothTransition.monotone
      ((div_le_div_iff_of_pos_right (show (0 : ℝ) < 2 * η by linarith)).2
        (sub_le_sub_right hab (t₀ - η)))
    simp only [hst]
    linarith
  obtain ⟨φ, hφ, hφ0, hφm, hφout, hφ1⟩ := exists_profile (l := 1 / 60) (l' := 1 / 51)
    (r' := 50 / 51) (r := 59 / 60) (by norm_num) (by norm_num) hstc hstm
    (fun t ht => by
      have := Real.smoothTransition.nonneg ((t - (t₀ - η)) / (2 * η))
      simp only [hst]
      linarith [ht.2])
    (fun t ht => by
      have := Real.smoothTransition.le_one ((t - (t₀ - η)) / (2 * η))
      simp only [hst]
      linarith [ht.1])
    (κ := 1 / 100) ⟨by norm_num, by norm_num⟩
  have hA : φ 1 (t₀ - η) < 1 / 32 := by
    rw [hφ1 _ ⟨by linarith [hlo.1], by linarith [hlo.2]⟩]
    simp only [hst, sub_self, zero_div, Real.smoothTransition.zero]
    linarith [hlo.2]
  have hB : 31 / 32 < φ 1 (t₀ + η) := by
    rw [hφ1 _ ⟨by linarith [hhi.1], by linarith [hhi.2]⟩]
    simp only [hst]
    rw [show (t₀ + η - (t₀ - η)) / (2 * η) = 1 by field_simp; ring, Real.smoothTransition.one]
    linarith [hhi.1]
  exact ⟨φ, hφ, hφ0, hφm, hφout, hA, hB⟩

/-- The part of an edge where stretching takes place. -/
def stretchDom : Set (ℝ × ℝ × ℝ) :=
  Ioo (1 / 63) (62 / 63) ×ˢ crossSection

/-- Stretching takes place in the core of the edge. -/
theorem stretchDom_subset : stretchDom ⊆ bandCoreDom :=
  prod_mono (Ioo_subset_Ioo (by norm_num) (by norm_num)) Subset.rfl

/-- **Moving along an edge**: a motion of the coordinate along the edge, the identity near its
ends, is realised on the data by a family supported over the edge. -/
theorem exists_edgeMotion (hS : S.IsLoose) (hsub : shapePoints S ⊆ G.trimmedCore) {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ (uncurry φ)) (hφ0 : ∀ t, φ 0 t = t)
    (hφm : ∀ s ∈ Icc (0 : ℝ) 1, StrictMono (φ s) ∧ ∀ t, 0 < deriv (φ s) t)
    (hφout : ∀ s, ∀ t ∉ Ioo (1 / 60 : ℝ) (59 / 60), φ s t = t) :
    ∃ R, Manifold.IsSupportedFamily (G.bandMap e '' stretchDom) R ∧
      ∀ p ∈ stretchDom, G.bandMap e p ∈ shapePoints S → (φ 1 p.1, p.2) ∈ bandDom ∧
        R 1 (G.bandMap e p) = G.bandMap e (φ 1 p.1, p.2) ∧
        ∀ v, fderiv ℝ (R 1) (G.bandMap e p) (fderiv ℝ (G.bandMap e) p v) =
          fderiv ℝ (G.bandMap e) (φ 1 p.1, p.2) (deriv (φ 1) p.1 * v.1, v.2) := by
  set O : Set (ℝ × ℝ × ℝ) := stretchDom with hOdef
  have hOo : IsOpen O := isOpen_Ioo.prod isOpen_crossSection
  have hOcore : O ⊆ bandCoreDom := stretchDom_subset
  have hOd : O ⊆ bandDom := hOcore.trans bandCoreDom_subset
  set X : Set (ℝ × ℝ × ℝ) := Icc (1 / 64) (63 / 64) ×ˢ closedSection
  have hXd : X ⊆ bandDom := Icc_prod_closedSection_subset (by norm_num) (by norm_num)
  set K : Set (ℝ × ℝ × ℝ) := X ∩ G.bandMap e ⁻¹' shapePoints S with hK
  have hKc : IsCompact K := (isCompact_Icc_prod_closedSection _ _).of_isClosed_subset
    (((G.bandMap_positive e).contDiffOn.continuousOn.mono hXd).preimage_isClosed_of_isClosed
      (isCompact_Icc_prod_closedSection _ _).isClosed (isCompact_shapePoints hS).isClosed)
    inter_subset_left
  have hOK : ∀ p ∈ O, G.bandMap e p ∈ shapePoints S → p ∈ K := fun p hp hx =>
    ⟨⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, crossSection_subset_closedSection hp.2⟩, hx⟩
  set f : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun s p => (φ s p.1, p.2) with hf
  have hfc : ContDiff ℝ ∞ (uncurry f) :=
    (hφ.comp (contDiff_fst.prodMk contDiff_snd.fst)).prodMk contDiff_snd.snd
  have hfd : ∀ s p, HasFDerivAt (f s) ((deriv (φ s) p.1 •
      ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    fun s p => (((hφ.comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) p.1).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have hrange : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (1 / 60 : ℝ) (59 / 60),
      φ s t ∈ Icc (1 / 60 : ℝ) (59 / 60) := fun s hs t ht => by
    refine ⟨?_, ?_⟩
    · rw [← hφout s (1 / 60) fun h => lt_irrefl _ h.1]
      exact (hφm s hs).1.monotone ht.1
    · rw [← hφout s (59 / 60) fun h => lt_irrefl _ h.2]
      exact (hφm s hs).1.monotone ht.2
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ1, -, hev⟩ := Manifold.exists_supportedFamily_extending
    (O := O) (V := {p | p.1 < 1 / 60} ∪ {p | 59 / 60 < p.1}) hKc isOpen_univ (subset_univ _)
    (f := f) hfc.contDiffOn (fun p _ => by simp [hf, hφ0]) hOo
    ((isOpen_lt continuous_fst continuous_const).union
      (isOpen_lt continuous_const continuous_fst))
    (fun s p hp => by
      have : φ s p.1 = p.1 := hφout s _ fun h =>
        hp.1.elim (fun h' => (lt_asymm h.1 h').elim) fun h' => (lt_asymm h.2 h').elim
      simp [hf, this])
    (fun s hs p _ p' _ he => by
      simp only [hf, Prod.mk.injEq] at he
      exact Prod.ext ((hφm s hs).1.injective he.1) he.2)
    (fun s hs p _ => by
      rw [(hfd s p).fderiv]
      refine bijective_iff_has_inverse.2 ⟨fun w => (w.1 / deriv (φ s) p.1, w.2),
        fun w => ?_, fun w => ?_⟩
      · simp [(ne_of_gt ((hφm s hs).2 p.1) : deriv (φ s) p.1 ≠ 0)]
      · simp [(ne_of_gt ((hφm s hs).2 p.1) : deriv (φ s) p.1 ≠ 0), mul_div_cancel₀])
    (fun s hs p hp => by
      by_cases ht : p.1 ∈ Icc (1 / 60 : ℝ) (59 / 60)
      · obtain ⟨h1, h2⟩ := hrange s hs _ ht
        exact Or.inl ⟨⟨show (1 / 63 : ℝ) < φ s p.1 by linarith,
          show φ s p.1 < 62 / 63 by linarith⟩, (G.mem_bandCoreDom_of_mem_trimmedCore (hXd hp.1)
            hp.1.1 (hsub hp.2)).2⟩
      · rcases not_and_or.1 ht with h | h
        exacts [Or.inr (Or.inl (not_le.1 h)), Or.inr (Or.inr (not_le.1 h))])
  obtain ⟨R, hR, hRB⟩ := G.exists_bandFamily e hOo hOd hΘ
  have hval : ∀ p ∈ K, Θ 1 p = f 1 p := fun p hp => by rw [hev.self_of_nhdsSet p hp 1, hτ1]
  refine ⟨R, hR, fun p hp hx => ?_⟩
  have hd1 : (φ 1 p.1, p.2) ∈ bandDom := by
    have h := hOd (hΘ.mapsTo 1 hp)
    rwa [hval p (hOK p hp hx)] at h
  have hconj : R 1 ∘ G.bandMap e =ᶠ[𝓝 p] G.bandMap e ∘ f 1 := by
    filter_upwards [eventually_nhdsSet_iff_forall.1 hev p (hOK p hp hx), hOo.mem_nhds hp]
      with x hx' hxO
    simp only [Function.comp_apply, hRB 1 x hxO, hx' 1, hτ1]
  refine ⟨hd1, by rw [hRB 1 p hp, hval p (hOK p hp hx)], fun v => ?_⟩
  rw [G.fderiv_bandMap_conj (hOd hp) hd1 ((hR.contDiff 1).differentiable (by simp) _)
    (hfd 1 _).differentiableAt hconj v, (hfd 1 _).fderiv]
  rfl

/-- **Stretching** straight position over a short interval to the whole middle of the edge. -/
theorem exists_stretched (hS : S.IsLoose) (hsub : shapePoints S ⊆ G.trimmedCore) {t₀ η : ℝ}
    (hη : 0 < η) (hI : Icc (t₀ - η) (t₀ + η) ⊆ Ioo (1 / 4 : ℝ) (3 / 4)) {P : Set (ℝ × ℝ)}
    (h : IsStraightOn G e (Icc (t₀ - η) (t₀ + η)) P S) (hP : P ⊆ crossSection) :
    ∃ R, Manifold.IsSupportedFamily (G.bandMap e '' bandCoreDom) R ∧
      IsStraightOn G e (Icc (1 / 32) (31 / 32)) P (S.move (R 1)) := by
  obtain ⟨φ, hφ, hφ0, hφm, hφout, hA, hB⟩ := exists_stretchProfile hη hI
  obtain ⟨R, hR, hRp⟩ := exists_edgeMotion (e := e) hS hsub hφ hφ0 hφm hφout
  have hmono := (hφm 1 (right_mem_Icc.2 zero_le_one)).1
  have hback : ∀ t, φ 1 t ∈ Icc (1 / 32 : ℝ) (31 / 32) → t ∈ Icc (t₀ - η) (t₀ + η) := fun t ht =>
    ⟨(hmono.le_iff_le).1 (by linarith [ht.1]), (hmono.le_iff_le).1 (by linarith [ht.2])⟩
  have hOd : stretchDom ⊆ bandDom := stretchDom_subset.trans bandCoreDom_subset
  have hJO : ∀ q ∈ Icc (1 / 32 : ℝ) (31 / 32) ×ˢ crossSection, q ∈ stretchDom := fun q hq =>
    ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩
  have hpre : ∀ x ∈ shapePoints S, ∀ q ∈ Icc (1 / 32 : ℝ) (31 / 32) ×ˢ crossSection,
      R 1 x = G.bandMap e q → ∃ t ∈ Icc (t₀ - η) (t₀ + η), φ 1 t = q.1 ∧ (t, q.2) ∈ stretchDom ∧
        x = G.bandMap e (t, q.2) := by
    intro x hx q hq he
    obtain ⟨p, hp, rfl⟩ : x ∈ G.bandMap e '' stretchDom :=
      (hR.mem_iff 1 x).1 (he ▸ mem_image_of_mem _ (hJO q hq))
    obtain ⟨hd, hRe, -⟩ := hRp p hp hx
    obtain ⟨h1, h2⟩ := Prod.mk.inj
      ((G.bandMap_positive e).injOn hd (hOd (hJO q hq)) (hRe.symm.trans he))
    have hpe : (p.1, q.2) = p := Prod.ext rfl h2.symm
    exact ⟨p.1, hback _ (h1.symm ▸ hq.1), h1, hpe.symm ▸ hp, by rw [hpe]⟩
  refine ⟨R, hR.mono (image_mono stretchDom_subset), fun c y hy hm => ?_, ?_,
    fun r s hs q hq he => ?_⟩
  · obtain ⟨q, hq, he⟩ := hm
    obtain ⟨t, ht, -, -, hx⟩ := hpre _ (plaque_mem_shapePoints (S := S) c hy) q hq he.symm
    exact h.plaque_notMem c y hy ⟨(t, q.2), ⟨ht, hq.2⟩, hx.symm⟩
  · rw [shapePoints_move]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨x, hx, rfl⟩, q, hq, he⟩
      obtain ⟨t, ht, -, htO, hxe⟩ := hpre x hx q hq he.symm
      obtain ⟨p, hp, hpe⟩ := h.inter_eq.subset ⟨hx, ⟨(t, q.2), ⟨ht, hq.2⟩, hxe.symm⟩⟩
      have hpd : p ∈ bandDom := Icc_prod_closedSection_subset (a := 1 / 4) (b := 3 / 4)
        (by norm_num) (by norm_num) ⟨Ioo_subset_Icc_self (hI hp.1),
          crossSection_subset_closedSection (hP hp.2)⟩
      obtain rfl := (G.bandMap_positive e).injOn hpd (hOd htO) (hpe.trans hxe)
      exact ⟨q, ⟨hq.1, hp.2⟩, he⟩
    · rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
      obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc (show t₀ - η ≤ t₀ + η by linarith)
        ((hφ.comp (contDiff_const.prodMk contDiff_id)).continuous.continuousOn)
        (show q.1 ∈ Icc (φ 1 (t₀ - η)) (φ 1 (t₀ + η)) from
          ⟨by linarith [hq1.1], by linarith [hq1.2]⟩)
      have htO : (t, q.2) ∈ stretchDom :=
        ⟨⟨by linarith [(hI ht).1], by linarith [(hI ht).2]⟩, hP hq2⟩
      have hx : G.bandMap e (t, q.2) ∈ shapePoints S :=
        (h.inter_eq.superset (mem_image_of_mem _ (⟨ht, hq2⟩ : (t, q.2) ∈ _ ×ˢ P))).1
      refine ⟨⟨_, hx, ?_⟩, mem_image_of_mem _ ⟨hq1, hP hq2⟩⟩
      rw [(hRp _ htO hx).2.1]
      exact congrArg (G.bandMap e) (Prod.ext hteq rfl)
  · have he' : R 1 (S.strand r s) = G.bandMap e q := he
    obtain ⟨t, ht, hteq, htO, hx⟩ := hpre _ (strand_mem_shapePoints (S := S) r hs) q hq he'
    obtain ⟨a, b, c, ha, hb, h1, h2⟩ := h.strand_eq r s hs (t, q.2) ⟨ht, hq.2⟩ hx
    have hpush := (hRp _ htO (hx ▸ strand_mem_shapePoints (S := S) r hs)).2.2
    rw [show (φ 1 t, q.2) = q from Prod.ext hteq rfl] at hpush
    refine ⟨deriv (φ 1) t * a, b, deriv (φ 1) t * c,
      mul_ne_zero (ne_of_gt ((hφm 1 (right_mem_Icc.2 zero_le_one)).2 t)) ha, hb, ?_, ?_⟩
    · rw [show deriv (fun s => R 1 (S.strand r s)) s = _ from
        deriv_comp_space ((hR.contDiff 1).differentiable (by simp) _)
          ((hS.strand_contDiff r).differentiable (by simp) s), h1, hx, hpush]
    · change fderiv ℝ (R 1) (S.strand r s) (S.framing r s) = _
      rw [h2, hx, hpush]

/-- A family supported over one edge fixes the other edges. -/
theorem eventuallyEq_id_of_bandFamily {a : E} (hne : a ≠ e)
    {R : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hR : Manifold.IsSupportedFamily (G.bandMap a '' bandCoreDom) R) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ bandDom) : R 1 =ᶠ[𝓝 (G.bandMap e q)] id := by
  filter_upwards [((G.bandMap_positive e).isOpen_image isOpen_bandDom isOpen_bandDom
    Subset.rfl).mem_nhds (mem_image_of_mem _ hq)] with x hx
  exact hR.eq_of_notMem 1 fun hxa =>
    disjoint_left.1 (G.bandMap_disjoint hne) (image_mono bandCoreDom_subset hxa) hx

variable {T : InManifold C (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)}

/-- **Straight cuts.** Every ribbon graph of the core is isotopic in the core to one that runs
over the middle of each edge along straight lines through prescribed points, framed to the top
sheet, and lies otherwise in the vertex pieces. -/
theorem exists_straightCuts (G : ThickGraph Γ) (hT : T.support ⊆ G.core)
    (pos : E → ∀ n, Fin n → ℝ × ℝ) (hinj : ∀ e n, Function.Injective (pos e n))
    (hmem : ∀ e n i, pos e n i ∈ crossSection) :
    ∃ T' S, IsLooseIsotopic G.core T T' ∧ IsSpaceShape G.core T' S ∧
      (∀ e, ∃ n, IsStraightOn G e (Icc (1 / 32) (31 / 32)) (range (pos e n)) S) ∧
      shapePoints S ⊆ (⋃ v, G.vertexMap v '' (vertexCoreDom ∩ {p | p.2.1 < 9 / 8})) ∪
        ⋃ e, G.bandMap e '' (Icc (1 / 32) (31 / 32) ×ˢ crossSection) := by
  classical
  have : Finite E := Finite.of_surjective _ Γ.edge_surjective
  have := Fintype.ofFinite E
  obtain ⟨S₀, hS₀⟩ := exists_isSpaceShape (C := C) hT
  obtain ⟨T₁, S₁, hT₁, hS₁⟩ := hS₀.exists_pushed
  -- levels that miss the centres, then the squares
  have hlev : ∀ e : E, ∃ t ∈ Ioo (1 / 4 : ℝ) (3 / 4), ∀ c,
      (bandInv (G.bandMap e) (S₁.plaque c mid)).1 ≠ t := fun e => by
    obtain ⟨t, ht, htn⟩ := ((Ioo_infinite (show (1 / 4 : ℝ) < 3 / 4 by norm_num)).sdiff
      (finite_range fun c => (bandInv (G.bandMap e) (S₁.plaque c mid)).1)).nonempty
    exact ⟨t, ht, fun c hc => htn ⟨c, hc⟩⟩
  choose lev hlev hcentre using hlev
  have hlevd : ∀ e, ({lev e} : Set ℝ) ×ˢ closedSection ⊆ bandDom := fun e =>
    (prod_mono (singleton_subset_iff.2 (Ioo_subset_Icc_self (hlev e))) Subset.rfl).trans
      (Icc_prod_closedSection_subset (by norm_num) (by norm_num))
  set A : Set (ℝ × ℝ × ℝ) := ⋃ e, G.bandMap e '' ({lev e} ×ˢ closedSection)
  have hAc : IsCompact A := isCompact_iUnion fun e =>
    (isCompact_singleton.prod (isCompact_Icc.prod isCompact_Icc)).image_of_continuousOn
      ((G.bandMap_positive e).contDiffOn.continuousOn.mono (hlevd e))
  have hmid : ∀ c, S₁.plaque c mid ∉ A := fun c h => by
    obtain ⟨e, q, hq, he⟩ := mem_iUnion.1 h
    exact hcentre e c (by rw [← he, bandInv_apply (G.bandMap_positive e) (hlevd e hq)]; exact hq.1)
  obtain ⟨T₂, S₂, hT₂, hS₂, hsq⟩ := hS₁.exists_shrunk G.isOpen_trimmedCore hAc hmid
  suffices key : ∀ s : Finset E, ∃ T' S, IsLooseIsotopic G.trimmedCore T₂ T' ∧
      IsSpaceShape G.trimmedCore T' S ∧
      (∀ e ∈ s, ∃ n, IsStraightOn G e (Icc (1 / 32) (31 / 32)) (range (pos e n)) S) ∧
      ∀ e ∉ s, ∀ c, ∀ q ∈ unitSquare,
        S.plaque c q ∉ G.bandMap e '' ({lev e} ×ˢ closedSection) by
    obtain ⟨T', S, hT', hS, hstr, -⟩ := key Finset.univ
    exact ⟨T', S, hT₁.trans _ _ _
        (IsLooseIsotopic.mono (hT₂.trans _ _ _ hT') G.trimmedCore_subset_core),
      ⟨hS.isLoose, hS.subset.trans G.trimmedCore_subset_core, hS.figure_eq⟩,
      fun e => hstr e (Finset.mem_univ e), hS.subset.trans G.trimmedCore_subset_pieces⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨T₂, S₂, .refl _, hS₂, by simp,
      fun e _ c q hq hm => hsq c q hq (mem_iUnion.2 ⟨e, hm⟩)⟩
  | insert a s ha ih =>
    obtain ⟨T₃, S₃, hT₃, hS₃, hdone, hfree⟩ := ih
    obtain ⟨t, ht⟩ :=
      exists_regularLevel (G.bandMap_positive a) hS₃.isLoose (hlev a) (hfree a ha)
    obtain ⟨n, R, η, hη, hI, hR, hstr⟩ :=
      exists_straightened hS₃.isLoose hS₃.subset ht (pos a) (hinj a) (hmem a)
    have hband : G.bandMap a '' bandCoreDom ⊆ G.trimmedCore := fun x ⟨q, hq, he⟩ =>
      he ▸ G.bandMap_mem_trimmedCore hq
    obtain ⟨T₄, hT₄, hS₄⟩ := hS₃.exists_movedFamily hR hband
    obtain ⟨R', hR', hstr'⟩ := exists_stretched hS₄.isLoose hS₄.subset hη hI hstr
      (range_subset_iff.2 (hmem a n))
    obtain ⟨T₅, hT₅, hS₅⟩ := hS₄.exists_movedFamily hR' hband
    refine ⟨T₅, _, hT₃.trans _ _ _ (hT₄.trans _ _ _ hT₅), hS₅, fun e he => ?_,
      fun e he c q hq => ?_⟩
    · by_cases hea : e = a
      · subst hea
        exact ⟨n, hstr'⟩
      · obtain ⟨k, hk⟩ := hdone e ((Finset.mem_insert.1 he).resolve_left hea)
        have step : ∀ {R : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {S' : Shape C}, S'.IsLoose →
            Manifold.IsSupportedFamily (G.bandMap a '' bandCoreDom) R →
            IsStraightOn G e (Icc (1 / 32) (31 / 32)) (range (pos e k)) S' →
            IsStraightOn G e (Icc (1 / 32) (31 / 32)) (range (pos e k)) (S'.move (R 1)) := by
          intro R S' hS' hR hk
          have hd : Icc (1 / 32 : ℝ) (31 / 32) ×ˢ crossSection ⊆ bandDom :=
            (prod_mono Subset.rfl crossSection_subset_closedSection).trans
              (Icc_prod_closedSection_subset (by norm_num) (by norm_num))
          refine hk.move hS' ((hR.contDiff 1).differentiable (by simp)) ?_ fun x _ hm => ?_
          · rintro _ ⟨q, hq, rfl⟩
            exact eventuallyEq_id_of_bandFamily (Ne.symm hea) hR (hd hq)
          · have hx : x ∉ G.bandMap a '' bandCoreDom := fun hxa =>
              disjoint_left.1 (G.bandMap_disjoint (Ne.symm hea))
                (image_mono bandCoreDom_subset (hR.mapsTo 1 hxa)) (image_mono hd hm)
            rwa [hR.eq_of_notMem 1 hx] at hm
        exact ⟨k, step hS₄.isLoose hR' (step hS₃.isLoose hR hk)⟩
    · simp only [Finset.mem_insert, not_or] at he
      have hfix : ∀ {R : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ},
          Manifold.IsSupportedFamily (G.bandMap a '' bandCoreDom) R → ∀ x,
          R 1 x ∈ G.bandMap e '' ({lev e} ×ˢ closedSection) →
          x ∈ G.bandMap e '' ({lev e} ×ˢ closedSection) := by
        intro R hR x hm
        have hx : x ∉ G.bandMap a '' bandCoreDom := fun hxa =>
          disjoint_left.1 (G.bandMap_disjoint (Ne.symm he.1))
            (image_mono bandCoreDom_subset (hR.mapsTo 1 hxa)) (image_mono (hlevd e) hm)
        rwa [hR.eq_of_notMem 1 hx] at hm
      exact fun hm => hfree e he.2 c q hq (hfix hR _ (hfix hR' _ hm))

end LatticeConjectures.Skein
