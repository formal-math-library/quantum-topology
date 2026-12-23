/-
The Euler characteristic of a slab of levels and of the cobordism that runs through it.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.SmoothCurves
import Canon.Lemmas.Knot.Cobordism.SurfaceAtlas
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Band
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Profile
import Canon.Lemmas.Manifold.CircleProdEuler
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.SingularHomology.EulerHandles
import Mathlib.Order.Monotone.Union

/-!
# Euler characteristics of slabs

The surface of the cobordism of a rested path of heights is, by the products near its two regular
ends, homeomorphic to the part of the levels between the ends.  Regular levels are circles, and
give collars to the parts on either side of them.

## Main results

* `LevelFamily.IsRegular.exists_isHomologyFinite_levelSet`: levels have characteristic zero.
* `LevelFamily.exists_isHomologyFinite_timeSlab`: a path at rest gives characteristic zero.
* `LevelFamily.eulerCharacteristic_slab`: a slab and its cobordism have one characteristic.
* `LevelFamily.IsRegular.exists_collar`: collars.
-/

open Set Filter Topology Function AlgebraicTopology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Lasagna.GlTwo.LevelFamily

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {W : LevelFamily (P × ℝ)} {p : P}

/-- A regular level has the homology type of finitely many circles. -/
theorem IsRegular.exists_isHomologyFinite_levelSet {Q : Type*} [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] {W : LevelFamily Q} {q : Q} (hq : W.IsRegular q) :
    CompactSpace (W.levelSet q) ∧
      ∃ N, IsHomologyFinite (W.levelSet q) N ∧ eulerCharacteristic (W.levelSet q) = 0 := by
  obtain ⟨L, hL⟩ := exists_isLevelLink hq
  obtain ⟨e₀⟩ := L.2.nonempty_homeomorph_carrier
  let e : Circle × Fin L.1 ≃ₜ W.levelSet q :=
    ((Homeomorph.prodComm _ _).trans e₀).trans (Homeomorph.setCongr hL.1)
  have hfin : IsHomologyFinite (Fin L.1) (1 + L.1) :=
    (((isHomologyFinite_of_contractibleSpace (X := PUnit.{1})).fin_prod L.1).1).of_homeomorph
      (Homeomorph.prodPUnit _)
  obtain ⟨h1, h2⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero hfin
  exact ⟨e.compactSpace, _, h1.of_homeomorph e,
    (eulerCharacteristic_eq_of_homeomorph e).symm.trans h2⟩

/-- The levels along the path of heights `h` over `p`, at the times of the unit interval. -/
def timeSlab (W : LevelFamily (P × ℝ)) (p : P) (h : ℝ → ℝ) : Set (R3 × ℝ) :=
  {z | pathPoint (fun t => (p, h t)) z ∈ W.carrier} ∩ {z | 0 ≤ z.2 ∧ z.2 ≤ 1}

theorem isCompact_timeSlab {h : ℝ → ℝ} (hh : Continuous h)
    (hdom : ∀ t ∈ Icc (0 : ℝ) 1, (p, h t) ∈ W.dom) : IsCompact (W.timeSlab p h) := by
  have hK := W.proper' ((fun t => (p, h t)) '' Icc 0 1) (image_subset_iff.2 hdom)
    (isCompact_Icc.image (continuous_const.prodMk hh))
  have hset : W.timeSlab p h = pathPoint (fun t => (p, h t)) ⁻¹'
      (W.carrier ∩ ((fun t => (p, h t)) '' Icc 0 1) ×ˢ univ) ∩ univ ×ˢ Icc 0 1 := by
    ext ⟨x, t⟩
    exact ⟨fun h => ⟨⟨h.1, ⟨t, h.2, rfl⟩, trivial⟩, trivial, h.2⟩, fun h => ⟨h.1.1, h.2.2⟩⟩
  rw [hset]
  refine ((hK.image continuous_snd).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset
    ((hK.isClosed.preimage (((continuous_const.prodMk (hh.comp continuous_snd)).prodMk
      continuous_fst))).inter (isClosed_univ.prod isClosed_Icc)) ?_
  rintro ⟨x, t⟩ ⟨hx, -, htI⟩
  exact ⟨⟨_, hx, rfl⟩, htI⟩

/-- Along a path at rest the levels are a product with the interval. -/
theorem exists_isHomologyFinite_timeSlab {a : ℝ} (hr : W.IsRegular (p, a)) :
    ∃ N, IsHomologyFinite (W.timeSlab p fun _ => a) N ∧
      eulerCharacteristic (W.timeSlab p fun _ => a) = 0 := by
  obtain ⟨-, N, hN, h0⟩ := hr.exists_isHomologyFinite_levelSet
  let e : W.levelSet (p, a) × Icc (0 : ℝ) 1 ≃ₜ W.timeSlab p fun _ => a :=
    { toFun := fun y => ⟨(y.1.1, y.2.1), y.1.2, y.2.2⟩
      invFun := fun z => (⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      continuous_invFun := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _) }
  have : ContractibleSpace (Icc (0 : ℝ) 1) :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
  obtain ⟨h1, h2⟩ := hN.prod_of_contractibleSpace (Y := Icc (0 : ℝ) 1)
  exact ⟨N, h1.of_homeomorph e, (eulerCharacteristic_eq_of_homeomorph e).symm.trans (h2.trans h0)⟩

/-- Two paths of heights that differ only inside a band give homeomorphic slabs. -/
theorem nonempty_homeomorph_of_band {h h' : ℝ → ℝ} (hh : Continuous h) (hh' : Continuous h')
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, (p, h t) ∈ W.dom) (hd' : ∀ t ∈ Icc (0 : ℝ) 1, (p, h' t) ∈ W.dom)
    {a δ : ℝ} (e : W.between p (a - δ) (a + δ) ≃ₜ W.levelSet (p, a) × Icc (a - δ) (a + δ))
    (he : ∀ z, ((e z).2 : ℝ) = z.1.2) {K K' : Set ℝ} (hK : IsClosed K) (hK' : IsClosed K')
    (hKK' : K ∪ K' = univ) (heq : ∀ t ∈ K', t ∈ Icc (0 : ℝ) 1 → h t = h' t)
    (hband : ∀ t ∈ K, t ∈ Icc (0 : ℝ) 1 →
      h t ∈ Icc (a - δ) (a + δ) ∧ h' t ∈ Icc (a - δ) (a + δ)) :
    Nonempty (W.timeSlab p h ≃ₜ W.timeSlab p h') := by
  classical
  -- the band carries the levels of any of its heights to those of any other
  let G : R3 × ℝ × ℝ → R3 := fun c =>
    if hc : (c.1, c.2.1) ∈ W.between p (a - δ) (a + δ) ∧ c.2.2 ∈ Icc (a - δ) (a + δ) then
      (e.symm ((e ⟨(c.1, c.2.1), hc.1⟩).1, ⟨c.2.2, hc.2⟩)).1.1
    else c.1
  set D := {c : R3 × ℝ × ℝ |
    (c.1, c.2.1) ∈ W.between p (a - δ) (a + δ) ∧ c.2.2 ∈ Icc (a - δ) (a + δ)}
  have hG : ∀ c : R3 × ℝ × ℝ, ∀ hc : c ∈ D, (G c, c.2.2) =
      (e.symm ((e ⟨(c.1, c.2.1), hc.1⟩).1, ⟨c.2.2, hc.2⟩)).1 := fun c hc => by
    refine Prod.ext (by simp only [G]; rw [dif_pos (show _ ∧ _ from hc)]) ?_
    rw [← he, Homeomorph.apply_symm_apply]
  have hGc : ContinuousOn G D := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have hc : Continuous fun c : D => (e.symm ((e ⟨(c.1.1, c.1.2.1), c.2.1⟩).1,
        ⟨c.1.2.2, c.2.2⟩)).1.1 := by fun_prop
    exact hc.congr fun c => (congrArg Prod.fst (hG c.1 c.2)).symm
  have hGD : ∀ c ∈ D, (G c, c.2.2) ∈ W.between p (a - δ) (a + δ) := fun c hc =>
    hG c hc ▸ Subtype.prop _
  have hGG : ∀ c : R3 × ℝ × ℝ, c ∈ D → G (G c, c.2.2, c.2.1) = c.1 := by
    rintro ⟨x, s, s'⟩ hc
    have hc' : (G (x, s, s'), s', s) ∈ D := ⟨hGD _ hc, hc.1.2⟩
    have e' := congrArg Prod.fst (hG _ hc')
    simp only at e'
    rw [e']
    have e₁ : (⟨(G (x, s, s'), s'), hc'.1⟩ : W.between p (a - δ) (a + δ)) =
        e.symm ((e ⟨(x, s), hc.1⟩).1, ⟨s', hc.2⟩) := Subtype.ext (hG _ hc)
    rw [e₁, Homeomorph.apply_symm_apply]
    have e₂ : ((e ⟨(x, s), hc.1⟩).1, (⟨s, hc.1.2⟩ : Icc (a - δ) (a + δ))) = e ⟨(x, s), hc.1⟩ :=
      Prod.ext rfl (Subtype.ext (he ⟨(x, s), hc.1⟩).symm)
    rw [e₂, Homeomorph.symm_apply_apply]
  have hGid : ∀ x s, (x, s) ∈ W.between p (a - δ) (a + δ) → G (x, s, s) = x := fun x s hx => by
    have e' := congrArg Prod.fst (hG (x, s, s) ⟨hx, hx.2⟩)
    simp only at e'
    rw [e', show ((e ⟨(x, s), hx⟩).1, (⟨s, hx.2⟩ : Icc (a - δ) (a + δ))) = e ⟨(x, s), hx⟩ from
      Prod.ext rfl (Subtype.ext (he ⟨(x, s), hx⟩).symm), Homeomorph.symm_apply_apply]
  -- the change of the slab
  let F : (ℝ → ℝ) → (ℝ → ℝ) → R3 × ℝ → R3 × ℝ := fun f f' z =>
    (if z.2 ∈ K then G (z.1, f z.2, f' z.2) else z.1, z.2)
  have hF : ∀ {f f' : ℝ → ℝ}, Continuous f → Continuous f' →
      (∀ t ∈ Icc (0 : ℝ) 1, (p, f t) ∈ W.dom) →
      (∀ t ∈ K', t ∈ Icc (0 : ℝ) 1 → f t = f' t) →
      (∀ t ∈ K, t ∈ Icc (0 : ℝ) 1 → f t ∈ Icc (a - δ) (a + δ) ∧ f' t ∈ Icc (a - δ) (a + δ)) →
      MapsTo (F f f') (W.timeSlab p f) (W.timeSlab p f') ∧
        ContinuousOn (F f f') (W.timeSlab p f) ∧
        ∀ z ∈ W.timeSlab p f, F f' f (F f f' z) = z := by
    intro f f' hf hf' hfd hff' hfb
    have hD : ∀ z ∈ W.timeSlab p f, z.2 ∈ K → (z.1, f z.2, f' z.2) ∈ D := fun z hz hK =>
      ⟨⟨hz.1, (hfb _ hK hz.2).1⟩, (hfb _ hK hz.2).2⟩
    have hout : ∀ z ∈ W.timeSlab p f, z.2 ∈ K' → F f f' z = z := fun z hz hK' => by
      by_cases hzK : z.2 ∈ K
      · simp only [F, if_pos hzK, ← hff' _ hK' hz.2]
        exact Prod.ext (hGid _ _ (hD z hz hzK).1) rfl
      · simp only [F, if_neg hzK]
    refine ⟨fun z hz => ?_, ?_, fun z hz => ?_⟩
    · by_cases hzK : z.2 ∈ K
      · refine ⟨?_, hz.2⟩
        have := (hGD _ (hD z hz hzK)).1
        simpa [F, if_pos hzK, pathPoint] using this
      · have hK' : z.2 ∈ K' := ((Set.ext_iff.1 hKK' z.2).2 trivial).resolve_left hzK
        rw [hout z hz hK']
        exact ⟨by simpa [pathPoint, hff' _ hK' hz.2] using hz.1, hz.2⟩
    · have e' : W.timeSlab p f = W.timeSlab p f ∩ Prod.snd ⁻¹' K ∪
          W.timeSlab p f ∩ Prod.snd ⁻¹' K' := by
        rw [← inter_union_distrib_left, ← preimage_union, hKK', preimage_univ, inter_univ]
      rw [e']
      refine ContinuousOn.union_of_isClosed ?_ ?_ ?_ ?_
      · refine ((hGc.comp (continuous_fst.prodMk ((hf.comp continuous_snd).prodMk
          (hf'.comp continuous_snd))).continuousOn fun z hz => hD z hz.1 hz.2).prodMk
            continuous_snd.continuousOn).congr fun z hz => ?_
        simp only [F, if_pos (show z.2 ∈ K from hz.2)]
        rfl
      · exact continuousOn_id.congr fun z hz => hout z hz.1 hz.2
      · exact (isCompact_timeSlab hf hfd).isClosed.inter (hK.preimage continuous_snd)
      · exact (isCompact_timeSlab hf hfd).isClosed.inter (hK'.preimage continuous_snd)
    · by_cases hzK : z.2 ∈ K
      · simp only [F, if_pos hzK]
        exact Prod.ext (hGG _ (hD z hz hzK)) rfl
      · simp only [F, if_neg hzK]
  obtain ⟨hm, hc, hl⟩ := hF hh hh' hd heq hband
  obtain ⟨hm', hc', hl'⟩ := hF hh' hh hd' (fun t ht ht' => (heq t ht ht').symm)
    fun t ht ht' => (hband t ht ht').symm
  exact ⟨{ toFun := fun z => ⟨F h h' z.1, hm z.2⟩
           invFun := fun z => ⟨F h' h z.1, hm' z.2⟩
           left_inv := fun z => Subtype.ext (hl _ z.2)
           right_inv := fun z => Subtype.ext (hl' _ z.2)
           continuous_toFun := (continuousOn_iff_continuous_domRestrict.1 hc).subtype_mk _
           continuous_invFun := (continuousOn_iff_continuous_domRestrict.1 hc').subtype_mk _ }⟩

/-- A strictly increasing path of heights gives the levels between its ends. -/
theorem nonempty_homeomorph_between {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hmono : StrictMonoOn σ (Icc 0 1)) (hdom : ∀ t ∈ Icc (0 : ℝ) 1, (p, σ t) ∈ W.dom) :
    Nonempty (W.timeSlab p σ ≃ₜ W.between p (σ 0) (σ 1)) := by
  have hmem : ∀ z : W.timeSlab p σ, (z.1.1, σ z.1.2) ∈ W.between p (σ 0) (σ 1) := fun z =>
    ⟨z.2.1, hmono.monotoneOn (left_mem_Icc.2 zero_le_one) z.2.2 z.2.2.1,
      hmono.monotoneOn z.2.2 (right_mem_Icc.2 zero_le_one) z.2.2.2⟩
  let F : W.timeSlab p σ → W.between p (σ 0) (σ 1) := fun z => ⟨_, hmem z⟩
  have hF : Continuous F := ((continuous_fst.comp continuous_subtype_val).prodMk
    (hσ.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  have hbij : Bijective F := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, t⟩, hz⟩ ⟨⟨x', t'⟩, hz'⟩ e
      have e' : (x, σ t) = (x', σ t') := congrArg Subtype.val e
      obtain rfl : x = x' := congrArg Prod.fst e'
      obtain rfl : t = t' := hmono.injOn hz.2 hz'.2 (congrArg Prod.snd e')
      rfl
    · rintro ⟨⟨x, s⟩, hx, hs⟩
      obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc zero_le_one hσ.continuousOn hs
      exact ⟨⟨(x, t), hx, ht⟩, rfl⟩
  have : CompactSpace (W.timeSlab p σ) :=
    isCompact_iff_compactSpace.1 (isCompact_timeSlab hσ hdom)
  exact ⟨hF.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hbij)⟩

/-- The straight rested run of heights from `a` to `b`. -/
theorem exists_timeSlab_homeomorph_between {a b : ℝ} (hab : a < b) (ha : W.IsRegular (p, a))
    (hb : W.IsRegular (p, b)) (hdom : ∀ s ∈ Icc a b, (p, s) ∈ W.dom) :
    Nonempty ((W.timeSlab p fun t => a + restProfile t * (b - a)) ≃ₜ W.between p a b) := by
  classical
  set h : ℝ → ℝ := fun t => a + restProfile t * (b - a)
  have hc : Continuous h :=
    continuous_const.add (contDiff_restProfile.continuous.mul continuous_const)
  have hh0 : h 0 = a := by simp [h, restProfile_of_le (show (0 : ℝ) ≤ 1 / 8 by norm_num)]
  have hh1 : h 1 = b := by simp [h, restProfile_of_ge (show (7 / 8 : ℝ) ≤ 1 by norm_num)]
  have hrange : ∀ t, h t ∈ Icc a b := fun t => by
    obtain ⟨h1, h2⟩ := restProfile_mem_Icc t
    constructor <;> nlinarith
  have hmono : StrictMonoOn h (Icc (1 / 8) (7 / 8)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn fun t ht => ?_
    rw [interior_Icc] at ht
    simp only [h]
    rw [deriv_const_add, deriv_mul_const (contDiff_restProfile.differentiable (by simp) t)]
    exact mul_pos (deriv_restProfile_pos ht.1 ht.2) (sub_pos.2 hab)
  obtain ⟨δa, hδa, -, ea, hea, -⟩ := ha.exists_band
  obtain ⟨δb, hδb, -, eb, heb, -⟩ := hb.exists_band
  have h18 : h (1 / 8) = a := by
    show a + _ = a
    rw [restProfile_of_le le_rfl]
    ring
  have h78 : h (7 / 8) = b := by
    show a + _ = b
    rw [restProfile_of_ge le_rfl]
    ring
  obtain ⟨c, hc18, hc12, hca⟩ : ∃ c, 1 / 8 < c ∧ c < 1 / 2 ∧ h c ≤ a + δa := by
    have hev : ∀ᶠ t in 𝓝[>] (1 / 8 : ℝ), h t ≤ a + δa :=
      nhdsWithin_le_nhds ((hc.tendsto' _ _ h18).eventually (Iic_mem_nhds (by linarith)))
    obtain ⟨c, hc', h'⟩ :=
      (hev.and (Ioo_mem_nhdsGT (show (1 / 8 : ℝ) < 1 / 2 by norm_num))).exists
    exact ⟨c, h'.1, h'.2, hc'⟩
  obtain ⟨d, hd12, hd78, hdb⟩ : ∃ d, 1 / 2 < d ∧ d < 7 / 8 ∧ b - δb ≤ h d := by
    have hev : ∀ᶠ t in 𝓝[<] (7 / 8 : ℝ), b - δb ≤ h t :=
      nhdsWithin_le_nhds ((hc.tendsto' _ _ h78).eventually (Ici_mem_nhds (by linarith)))
    obtain ⟨d, hd', h'⟩ :=
      (hev.and (Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 7 / 8 by norm_num))).exists
    exact ⟨d, h'.1, h'.2, hd'⟩
  have hc' : c ∈ Icc (1 / 8 : ℝ) (7 / 8) := ⟨hc18.le, by linarith⟩
  have hd' : d ∈ Icc (1 / 8 : ℝ) (7 / 8) := ⟨by linarith, hd78.le⟩
  have hac : a < h c := h18 ▸ hmono ⟨le_rfl, by norm_num⟩ hc' hc18
  have hdb' : h d < b := h78 ▸ hmono hd' ⟨by norm_num, le_rfl⟩ hd78
  -- straighten the first rest, then the second
  set σ₁ : ℝ → ℝ := fun t => if t ≤ c then a + t / c * (h c - a) else h t
  set σ : ℝ → ℝ := fun t => if d ≤ t then h d + (t - d) / (1 - d) * (b - h d) else σ₁ t
  have hσ₁c : Continuous σ₁ := by
    refine Continuous.if_le (by fun_prop) hc continuous_id continuous_const fun t ht => ?_
    have ht' : t = c := ht
    rw [ht', div_self (by linarith : c ≠ 0)]
    ring
  have hσc : Continuous σ := by
    refine Continuous.if_le (by fun_prop) hσ₁c continuous_const continuous_id fun t ht => ?_
    have ht' : d = t := ht
    simp only [σ₁, ← ht', if_neg (show ¬ d ≤ c by linarith), sub_self, zero_div, zero_mul,
      add_zero]
  have hσ₁r : ∀ t ∈ Icc (0 : ℝ) 1, σ₁ t ∈ Icc a b := fun t ht => by
    simp only [σ₁]
    split_ifs with h'
    · have h1 : t / c ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg ht.1 (by linarith), (div_le_one (by linarith)).2 h'⟩
      constructor <;> nlinarith [h1.1, h1.2, (hrange c).2]
    · exact hrange t
  have hσr : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Icc a b := fun t ht => by
    simp only [σ]
    split_ifs with h'
    · have h1 : (t - d) / (1 - d) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) (by linarith),
          (div_le_one (by linarith)).2 (by linarith [ht.2])⟩
      constructor <;> nlinarith [h1.1, h1.2, (hrange d).1]
    · exact hσ₁r t ht
  have hσmono : StrictMonoOn σ (Icc 0 1) := by
    have hlin1 : StrictMonoOn σ (Icc 0 c) := fun t ht t' ht' hlt => by
      simp only [σ, σ₁, if_neg (show ¬ d ≤ t by linarith [ht.2]),
        if_neg (show ¬ d ≤ t' by linarith [ht'.2]), if_pos ht.2, if_pos ht'.2]
      have h2 : t / c < t' / c := div_lt_div_of_pos_right hlt (by linarith)
      nlinarith
    have hmid : StrictMonoOn σ (Icc c d) := by
      refine (hmono.mono (Icc_subset_Icc hc'.1 hd'.2)).congr fun t ht => ?_
      rcases ht.2.eq_or_lt with rfl | htd
      · simp [σ]
      · rcases ht.1.eq_or_lt with rfl | hct
        · simp [σ, σ₁, htd.not_ge, div_self (show c ≠ 0 by linarith)]
        · simp [σ, σ₁, htd.not_ge, hct.not_ge]
    have hlin2 : StrictMonoOn σ (Icc d 1) := fun t ht t' ht' hlt => by
      simp only [σ, if_pos ht.1, if_pos ht'.1]
      have h2 : (t - d) / (1 - d) < (t' - d) / (1 - d) :=
        div_lt_div_of_pos_right (by linarith) (by linarith)
      nlinarith
    have h02 : StrictMonoOn σ (Icc 0 d) := by
      have := hlin1.union hmid (isGreatest_Icc (show 0 ≤ c by linarith))
        (isLeast_Icc (show c ≤ d by linarith))
      rwa [Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at this
    have := h02.union hlin2 (isGreatest_Icc (show 0 ≤ d by linarith))
      (isLeast_Icc (show d ≤ 1 by linarith))
    rwa [Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at this
  have hle : ∀ t ≤ c, t ∈ Icc (0 : ℝ) 1 → h t ≤ h c := fun t ht _ => by
    rcases le_total t (1 / 8) with h' | h'
    · simp only [h, restProfile_of_le h', zero_mul, add_zero]
      exact hac.le
    · exact hmono.monotoneOn ⟨h', by linarith⟩ hc' ht
  have hge : ∀ t, d ≤ t → h d ≤ h t := fun t ht => by
    rcases le_total (7 / 8) t with h' | h'
    · simp only [h, restProfile_of_ge h', one_mul]
      linarith [(hrange d).2]
    · exact hmono.monotoneOn hd' ⟨by linarith, h'⟩ ht
  obtain ⟨e₁⟩ := nonempty_homeomorph_of_band hc hσ₁c (fun t _ => hdom _ (hrange t))
    (fun t ht => hdom _ (hσ₁r t ht)) ea hea (K := Iic c) (K' := Ici c) isClosed_Iic isClosed_Ici
    Iic_union_Ici (fun t ht _ => by
      rcases (show c ≤ t from ht).eq_or_lt with rfl | hlt
      · simp [σ₁, div_self (show c ≠ 0 by linarith)]
      · simp [σ₁, hlt.not_ge]) fun t ht ht' => by
      refine ⟨⟨by linarith [(hrange t).1], (hle t ht ht').trans hca⟩,
        ⟨by linarith [(hσ₁r t ht').1], ?_⟩⟩
      simp only [σ₁, if_pos (show t ≤ c from ht)]
      have h1 : t / c ≤ 1 := (div_le_one (by linarith)).2 ht
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hac.le)]
  obtain ⟨e₂⟩ := nonempty_homeomorph_of_band hσ₁c hσc (fun t ht => hdom _ (hσ₁r t ht))
    (fun t ht => hdom _ (hσr t ht)) eb heb (K := Ici d) (K' := Iic d) isClosed_Ici isClosed_Iic
    Ici_union_Iic (fun t ht _ => by
      rcases (show t ≤ d from ht).eq_or_lt with rfl | hlt
      · simp [σ, σ₁, show ¬ t ≤ c by linarith]
      · simp [σ, hlt.not_ge]) fun t ht ht' => by
      refine ⟨⟨?_, by linarith [(hσ₁r t ht').2]⟩, ⟨?_, by linarith [(hσr t ht').2]⟩⟩
      · simp only [σ₁, if_neg (show ¬ t ≤ c by linarith [show d ≤ t from ht])]
        exact hdb.trans (hge t ht)
      · simp only [σ, if_pos (show d ≤ t from ht)]
        have h1 : 0 ≤ (t - d) / (1 - d) :=
          div_nonneg (by linarith [show d ≤ t from ht]) (by linarith)
        nlinarith [mul_nonneg h1 (sub_nonneg.2 hdb'.le)]
  obtain ⟨e₃⟩ := nonempty_homeomorph_between hσc hσmono fun t ht => hdom _ (hσr t ht)
  have hσ0 : σ 0 = a := by
    simp [σ, σ₁, show ¬ d ≤ 0 by linarith, show (0 : ℝ) ≤ c by linarith]
  have hσ1 : σ 1 = b := by
    simp [σ, show d ≤ 1 by linarith, div_self (show 1 - d ≠ 0 by linarith)]
  exact ⟨((e₁.trans e₂).trans e₃).trans (Homeomorph.setCongr (by rw [hσ0, hσ1]))⟩

/-- The levels between equal heights have characteristic zero. -/
theorem exists_isHomologyFinite_between_self {a : ℝ} (hr : W.IsRegular (p, a)) :
    ∃ N, IsHomologyFinite (W.between p a a) N ∧ eulerCharacteristic (W.between p a a) = 0 := by
  obtain ⟨-, N, hN, hN0⟩ := hr.exists_isHomologyFinite_levelSet
  have hlev : ∀ z : W.between p a a, z.1.1 ∈ W.levelSet (p, a) := fun z => by
    obtain ⟨h, h1, h2⟩ := z.2
    have e : z.1.2 = a := le_antisymm h2 h1
    simpa [pathPoint, levelSet, e] using h
  let e : W.levelSet (p, a) ≃ₜ W.between p a a :=
    { toFun := fun x => ⟨(x.1, a), x.2, left_mem_Icc.2 le_rfl⟩
      invFun := fun z => ⟨z.1.1, hlev z⟩
      left_inv := fun _ => rfl
      right_inv := fun z => Subtype.ext (Prod.ext rfl (le_antisymm z.2.2.1 z.2.2.2))
      continuous_toFun := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
      continuous_invFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _ }
  exact ⟨N, hN.of_homeomorph e, (eulerCharacteristic_eq_of_homeomorph e).symm.trans hN0⟩

/-- **A slab and its cobordism have one Euler characteristic.** -/
theorem eulerCharacteristic_slab {a b : ℝ} (hab : a ≤ b) (ha : W.IsRegular (p, a))
    (hb : W.IsRegular (p, b)) (hdom : ∀ s ∈ Icc a b, (p, s) ∈ W.dom) {L M : SpaceLink}
    {S : Knot.LinkCobordism L.2 M.2}
    (hS : W.IsPathCobordism (fun t => (p, a + restProfile t * (b - a))) S) :
    (∃ N, IsHomologyFinite (W.between p a b) N) ∧
      eulerCharacteristic S.surface = eulerCharacteristic (W.between p a b) := by
  have hsurf : S.surface = W.timeSlab p fun t => a + restProfile t * (b - a) := by
    rw [Knot.LinkCobordism.surface, hS.1]
    rfl
  rcases hab.eq_or_lt with rfl | hlt
  · obtain ⟨N, hN, hN0⟩ := exists_isHomologyFinite_between_self ha
    obtain ⟨N', hN', h0⟩ := exists_isHomologyFinite_timeSlab ha
    refine ⟨⟨N, hN⟩, ?_⟩
    rw [hsurf, hN0, show (fun t => a + restProfile t * (a - a)) = fun _ => a by funext t; simp]
    exact h0
  · obtain ⟨e⟩ := exists_timeSlab_homeomorph_between hlt ha hb hdom
    let e' : S.surface ≃ₜ W.between p a b := (Homeomorph.setCongr hsurf).trans e
    obtain ⟨cs, -⟩ := S.exists_chartedSpace
    have : CompactSpace S.surface := isCompact_iff_compactSpace.1 S.isCompact'
    obtain ⟨N, hN⟩ := @exists_isHomologyFinite_of_compactSpace _ _ _ _ _ (𝓡∂ 2) S.surface _ cs _ _
    exact ⟨⟨N, hN.of_homeomorph e'⟩, eulerCharacteristic_eq_of_homeomorph e'⟩

/-- **Collars at regular heights.**  A set that near a regular height is the part of the levels on
one side of it has a collar over the level. -/
theorem IsRegular.exists_collar {a σ ε : ℝ} (hr : W.IsRegular (p, a)) (hσ : σ * σ = 1)
    (hε : 0 < ε) {C : Set (R3 × ℝ)}
    (hC : ∀ z : R3 × ℝ, |z.2 - a| < ε →
      (z ∈ C ↔ pathPoint (Prod.mk p) z ∈ W.carrier ∧ 0 ≤ σ * (z.2 - a))) :
    ∃ c : EuclideanHalfSpace 1 × W.levelSet (p, a) → C,
      IsOpenEmbedding c ∧ ∀ y, (c (halfLineMk 0, y) : R3 × ℝ) = (y.1, a) := by
  obtain ⟨δ, hδ, -, e, he, hea⟩ := hr.exists_band
  set μ := min ε δ
  have hμ : 0 < μ := lt_min hε hδ
  have hσ' : |σ| = 1 := by
    rcases mul_self_eq_one_iff.1 hσ with h | h <;> simp [h]
  -- the coordinate of the collar is squeezed into the band
  have hu : ∀ r : ℝ, 0 ≤ r → μ * (r / (1 + r)) ∈ Ico 0 μ := fun r hr' => by
    refine ⟨mul_nonneg hμ.le (div_nonneg hr' (by linarith)), ?_⟩
    have : r / (1 + r) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    nlinarith
  have habs : ∀ r : ℝ, 0 ≤ r → |a + σ * (μ * (r / (1 + r))) - a| < μ := fun r hr' => by
    rw [add_sub_cancel_left, abs_mul, hσ', one_mul, abs_of_nonneg (hu r hr').1]
    exact (hu r hr').2
  have hband : ∀ s : ℝ, |s - a| < μ → s ∈ Icc (a - δ) (a + δ) := fun s hs => by
    obtain ⟨h1, h2⟩ := abs_lt.1 hs
    constructor <;> linarith [min_le_right ε δ]
  set O : Set C := {z | |z.1.2 - a| < μ}
  have hO : IsOpen O :=
    isOpen_lt (((continuous_snd.comp continuous_subtype_val).sub continuous_const).abs)
      continuous_const
  let hgt : EuclideanHalfSpace 1 → ℝ := fun r =>
    a + σ * (μ * (halfLineCoord r / (1 + halfLineCoord r)))
  let pt : EuclideanHalfSpace 1 × W.levelSet (p, a) → W.between p (a - δ) (a + δ) := fun q =>
    e.symm (q.2, ⟨hgt q.1, hband _ (habs _ (halfLineCoord_nonneg q.1))⟩)
  have hpt : ∀ q, (pt q).1.2 = hgt q.1 := fun q => by
    rw [← he, Homeomorph.apply_symm_apply]
  have hptC : ∀ q, (pt q).1 ∈ C ∧ |(pt q).1.2 - a| < μ := fun q => by
    have h1 : |(pt q).1.2 - a| < μ := by rw [hpt]; exact habs _ (halfLineCoord_nonneg q.1)
    refine ⟨(hC _ (h1.trans_le (min_le_left _ _))).2 ⟨(pt q).2.1, ?_⟩, h1⟩
    rw [hpt]
    simp only [hgt, add_sub_cancel_left, ← mul_assoc, hσ, one_mul]
    exact (hu _ (halfLineCoord_nonneg q.1)).1
  have hgc : Continuous hgt :=
    continuous_const.add (continuous_const.mul (continuous_const.mul
      (continuous_halfLineCoord.div (continuous_const.add continuous_halfLineCoord)
        fun r => by linarith [halfLineCoord_nonneg r])))
  have hptc : Continuous pt :=
    e.symm.continuous.comp (continuous_snd.prodMk ((hgc.comp continuous_fst).subtype_mk _))
  have hback : ∀ z : O, z.1.1 ∈ W.between p (a - δ) (a + δ) ∧ 0 ≤ σ * (z.1.1.2 - a) := fun z =>
    ⟨⟨((hC _ (z.2.trans_le (min_le_left _ _))).1 z.1.2).1, hband _ z.2⟩,
      ((hC _ (z.2.trans_le (min_le_left _ _))).1 z.1.2).2⟩
  have hlt : ∀ z : O, σ * (z.1.1.2 - a) < μ := fun z => by
    refine lt_of_le_of_lt (le_abs_self _) ?_
    rw [abs_mul, hσ', one_mul]
    exact z.2
  let f : EuclideanHalfSpace 1 × W.levelSet (p, a) ≃ₜ O :=
    { toFun := fun q => ⟨⟨(pt q).1, (hptC q).1⟩, (hptC q).2⟩
      invFun := fun z => (halfLineMk (σ * (z.1.1.2 - a) / (μ - σ * (z.1.1.2 - a))),
        (e ⟨z.1.1, (hback z).1⟩).1)
      left_inv := fun q => by
        refine Prod.ext ?_ ?_
        · have hr := halfLineCoord_nonneg q.1
          show halfLineMk _ = q.1
          conv_rhs => rw [← halfLineMk_coord q.1]
          congr 1
          rw [hpt]
          simp only [hgt, add_sub_cancel_left, ← mul_assoc, hσ, one_mul]
          field_simp
          ring
        · show (e ⟨(pt q).1, _⟩).1 = q.2
          simp only [Subtype.coe_eta, pt, Homeomorph.apply_symm_apply]
      right_inv := fun z => by
        apply Subtype.ext
        apply Subtype.ext
        show (pt _).1 = z.1.1
        rw [show z.1.1 = (e.symm (e ⟨z.1.1, (hback z).1⟩)).1 by
          rw [Homeomorph.symm_apply_apply]]
        refine congrArg (fun y => (e.symm y).1) (Prod.ext rfl (Subtype.ext ?_))
        rw [he]
        have h0 := (hback z).2
        have h1 := hlt z
        simp only [hgt, halfLineCoord_mk_of_nonneg (div_nonneg h0 (sub_pos.2 h1).le)]
        have hs : σ * (σ * (z.1.1.2 - a)) = z.1.1.2 - a := by rw [← mul_assoc, hσ, one_mul]
        have key : ∀ u : ℝ, u < μ → μ * (u / (μ - u) / (1 + u / (μ - u))) = u := fun u hu' => by
          rw [one_add_div (sub_pos.2 hu').ne', div_div_div_cancel_right₀ (sub_pos.2 hu').ne',
            sub_add_cancel, mul_div_cancel₀ _ hμ.ne']
        rw [key _ h1]
        linear_combination hs
      continuous_toFun :=
        ((continuous_subtype_val.comp hptc).subtype_mk _).subtype_mk _
      continuous_invFun := by
        refine Continuous.prodMk (continuous_halfLineMk.comp
          (Continuous.div (by fun_prop) (by fun_prop) fun z => (sub_pos.2 (hlt z)).ne')) ?_
        exact continuous_fst.comp (e.continuous.comp
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)) }
  refine ⟨fun q => (f q).1, hO.isOpenEmbedding_subtypeVal.comp f.isOpenEmbedding, fun y => ?_⟩
  show (pt (halfLineMk 0, y)).1 = (y.1, a)
  have hs : (pt (halfLineMk 0, y)).1.2 = a := by
    simp [hpt, hgt, halfLineCoord_mk_of_nonneg (le_refl (0 : ℝ))]
  refine Prod.ext ?_ hs
  rw [← hea _ hs]
  simp [pt]

end Lasagna.GlTwo.LevelFamily

end
