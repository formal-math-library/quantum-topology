/-
The compression of a thickened ribbon graph into a thin neighbourhood of its surface.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Ambient
import Canon.Lemmas.LatticeConjectures.Skein.Model.CompressionProfile
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.Core
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.StateShape
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Realisation.ChartPush
import Canon.Lemmas.RibbonGraph.DiagramMap

/-!
# The compression of a thickened ribbon graph

For `0 < ε ≤ 1` the profiles of `CompressionProfile` agree on the overlaps of the charts of a
drawing and so give one motion of the drawn region: a smooth family of embeddings that keep the
orientation, from the identity at the time `0`. It keeps the boxes around the legs, in particular
the core. For `ε ≤ 1 / 4` it carries the region into the core at the time `1`, at height below
`ε` over the surface and, in the middle of a band, at distance below `ε` from the middle line.

## Main definitions

* `LatticeConjectures.Skein.ThickGraph.compress`: the motion.

## Main results

* `LatticeConjectures.Skein.ThickGraph.compress_vertexMap`,
  `LatticeConjectures.Skein.ThickGraph.compress_bandMap`: the motion in the charts.
* `LatticeConjectures.Skein.ThickGraph.isPositiveMap_compress`,
  `LatticeConjectures.Skein.ThickGraph.isEmbeddingFamily_compress`: a smooth family of
  embeddings.
* `LatticeConjectures.Skein.ThickGraph.mapsTo_compress_core`,
  `LatticeConjectures.Skein.ThickGraph.mapsTo_compress_one`: where it leads.
-/

open CombinatorialMapB Set Function RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

namespace LatticeConjectures.Skein

universe u

/-- A positive factor at most one keeps each centred interval. -/
theorem mul_mem_Ioo {k z c : ℝ} (hk₀ : 0 < k) (hk : k ≤ 1) (hz : z ∈ Ioo (-c) c) :
    k * z ∈ Ioo (-c) c := by
  have hc : 0 ≤ c := by linarith [hz.1, hz.2]
  constructor <;>
    nlinarith [mul_lt_mul_of_pos_left hz.1 hk₀, mul_lt_mul_of_pos_left hz.2 hk₀,
      mul_le_mul_of_nonneg_right hk hc]

/-- The compression of a vertex chart keeps each box around the origin that contains the legs. -/
theorem vertexShrink_mem {ε a b b' c : ℝ} (h₀ : 0 < ε) (hε : ε ≤ 1) (ha : 1 ≤ a) (hb : 0 ≤ b)
    (hb' : 0 ≤ b') {p : ℝ × ℝ × ℝ} (hp : p ∈ Ioo (-a) a ×ˢ Ioo (-b) b' ×ˢ Ioo (-c) c) (t : ℝ) :
    vertexShrink ε t p ∈ Ioo (-a) a ×ˢ Ioo (-b) b' ×ˢ Ioo (-c) c :=
  ⟨pullAcross_mem h₀ hε ha hp.1 t, pullHeight_mem hb hb' hp.2.1 t,
    mul_mem_Ioo (flattenFactor_pos h₀ hε t) (flattenFactor_mem hε t).2 hp.2.2⟩

/-- The compression of an edge chart keeps each box around the middle line. -/
theorem bandShrink_mem {ε w c : ℝ} (h₀ : 0 < ε) (hε : ε ≤ 1) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-w) w ×ˢ Ioo (-c) c) (t : ℝ) :
    bandShrink ε t q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-w) w ×ˢ Ioo (-c) c :=
  ⟨hq.1, mul_mem_Ioo (gatherFactor_pos h₀ hε t) (gatherFactor_mem hε t).2 hq.2.1,
    mul_mem_Ioo (flattenFactor_pos h₀ hε t) (flattenFactor_mem hε t).2 hq.2.2⟩

/-- The compression of a vertex chart keeps the chart domain. -/
theorem vertexShrink_mem_vertexDom {ε : ℝ} (h₀ : 0 < ε) (hε : ε ≤ 1) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ vertexDom) (t : ℝ) : vertexShrink ε t p ∈ vertexDom :=
  vertexShrink_mem h₀ hε one_le_two zero_le_one zero_le_two hp t

/-- The compression of an edge chart keeps the chart domain. -/
theorem bandShrink_mem_bandDom {ε : ℝ} (h₀ : 0 < ε) (hε : ε ≤ 1) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ bandDom) (t : ℝ) : bandShrink ε t q ∈ bandDom :=
  bandShrink_mem h₀ hε hq t

/-- At the time `1` an edge chart is squeezed by `ε` across and over the surface. -/
theorem bandShrink_one (ε : ℝ) (q : ℝ × ℝ × ℝ) :
    bandShrink ε 1 q = (q.1, ε * q.2.1, ε * q.2.2) := by
  simp [bandShrink, (shrinkTimes_one ε).1, (shrinkTimes_one ε).2.2]

/-- A map given in a chart by a smooth family of maps of its domain is smooth in the time and
the point. -/
theorem contDiffAt_of_chart {φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {W : Set (ℝ × ℝ × ℝ)}
    {S F : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hφ : IsPositiveMap φ W) (hW : IsOpen W)
    (hS : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℝ => S q.1 q.2) (hSW : ∀ t, MapsTo (S t) W W)
    (hF : ∀ t, ∀ p ∈ W, F t (φ p) = φ (S t p)) (t : ℝ) {p : ℝ × ℝ × ℝ} (hp : p ∈ W) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℝ => F q.1 q.2) (t, φ p) := by
  obtain ⟨hopen, hinv⟩ := (hφ.isSpaceChart hW).inverse
  rw [contMDiffOn_iff_contDiffOn] at hinv
  have hi : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℝ => (q.1, invFunOn φ W q.2)) (t, φ p) :=
    contDiffAt_fst.prodMk ((hinv.contDiffAt (hopen.mem_nhds (mem_image_of_mem _ hp))).comp
      (t, φ p) contDiffAt_snd)
  have hp' : invFunOn φ W (φ p) = p := hφ.injOn.leftInvOn_invFunOn hp
  have hφ' : ContDiffAt ℝ ∞ φ (S t (invFunOn φ W (φ p))) := by
    rw [hp']
    exact hφ.contDiffOn.contDiffAt (hW.mem_nhds (hSW t hp))
  refine (ContDiffAt.comp (g := φ) (t, φ p) hφ'
    ((hS.contDiffAt).comp (t, φ p) hi)).congr_of_eventuallyEq ?_
  filter_upwards [(hopen.preimage continuous_snd).mem_nhds (x := (t, φ p))
    (mem_image_of_mem _ hp)] with q hq
  obtain ⟨r, hr, hrq⟩ := hq
  simp only [comp_apply, ← hrq, hφ.injOn.leftInvOn_invFunOn hr, hF _ r hr]

/-- A map given in a chart by an orientation-keeping map of its domain keeps the orientation. -/
theorem det3_pos_of_chart {φ S F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {W : Set (ℝ × ℝ × ℝ)}
    (hφ : IsPositiveMap φ W) (hW : IsOpen W) (hS : ContDiff ℝ ∞ S) (hSW : MapsTo S W W)
    (hF : ∀ p ∈ W, F (φ p) = φ (S p)) {p : ℝ × ℝ × ℝ} (hp : p ∈ W)
    (hd : DifferentiableAt ℝ F (φ p))
    (hdet : 0 < det3 (fderiv ℝ S p (1, 0, 0)) (fderiv ℝ S p (0, 1, 0))
      (fderiv ℝ S p (0, 0, 1))) :
    0 < det3 (fderiv ℝ F (φ p) (1, 0, 0)) (fderiv ℝ F (φ p) (0, 1, 0))
      (fderiv ℝ F (φ p) (0, 0, 1)) := by
  have hφd : ∀ r ∈ W, DifferentiableAt ℝ φ r := fun r hr =>
    (hφ.contDiffOn.contDiffAt (hW.mem_nhds hr)).differentiableAt (by simp)
  have he : (fderiv ℝ F (φ p)).comp (fderiv ℝ φ p) =
      (fderiv ℝ φ (S p)).comp (fderiv ℝ S p) := by
    rw [← fderiv_comp p hd (hφd p hp),
      ← fderiv_comp p (hφd _ (hSW hp)) ((hS.differentiable (by simp)) p)]
    exact Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hW.mem_nhds hp) hF)
  have h := det3_map (fderiv ℝ F (φ p)) (fderiv ℝ φ p (1, 0, 0)) (fderiv ℝ φ p (0, 1, 0))
    (fderiv ℝ φ p (0, 0, 1))
  simp only [← ContinuousLinearMap.comp_apply, he] at h
  simp only [ContinuousLinearMap.comp_apply] at h
  rw [det3_map] at h
  have hpos := mul_pos (hφ.det_pos _ (hSW hp)) hdet
  rw [h] at hpos
  exact pos_of_mul_pos_left hpos (hφ.det_pos p hp).le

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F}

namespace ThickGraph

variable (G : ThickGraph Γ)

open scoped Classical in
/-- The compression of the region towards the surface, with final factor `ε`. Outside the
region it is the identity. -/
def compress (ε t : ℝ) (y : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if ∃ e, y ∈ G.bandMap e '' bandDom then chartPush G.bandMap bandDom (bandShrink ε t) y
  else chartPush G.vertexMap vertexDom (vertexShrink ε t) y

/-- The charts of the vertices form a family of charts. -/
theorem isChartFamily_vertexMap :
    IsChartFamily (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) G.vertexMap
      vertexDom :=
  ⟨fun v => (G.vertexMap_positive v).isSpaceChart Skein.isOpen_vertexDom, G.vertexMap_disjoint⟩

/-- The charts of the edges form a family of charts. -/
theorem isChartFamily_bandMap :
    IsChartFamily (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) G.bandMap
      bandDom :=
  ⟨fun e => (G.bandMap_positive e).isSpaceChart Skein.isOpen_bandDom, G.bandMap_disjoint⟩

/-- The coordinates at the start of a band are those of a vertex chart. -/
theorem start_mem_vertexDom {q : ℝ × ℝ × ℝ} (hq : q ∈ bandDom) (ht : q.1 < 1 / 4) (d : D) :
    ((legPosition Γ G.base d - q.2.1 / 4, 1 + 4 * q.1, q.2.2) : ℝ × ℝ × ℝ) ∈ vertexDom := by
  obtain ⟨h₁, h₂⟩ := legPosition_mem Γ G.base d
  obtain ⟨⟨h₃, -⟩, ⟨h₄, h₅⟩, h₆⟩ := hq
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, h₆⟩

/-- The coordinates at the end of a band are those of a vertex chart. -/
theorem end_mem_vertexDom {q : ℝ × ℝ × ℝ} (hq : q ∈ bandDom) (ht : 3 / 4 < q.1) (d : D) :
    ((legPosition Γ G.base d + q.2.1 / 4, 1 + 4 * (1 - q.1), q.2.2) : ℝ × ℝ × ℝ) ∈
      vertexDom := by
  obtain ⟨h₁, h₂⟩ := legPosition_mem Γ G.base d
  obtain ⟨⟨-, h₃⟩, ⟨h₄, h₅⟩, h₆⟩ := hq
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, h₆⟩

/-- In the chart of an edge the motion is the compression of that chart. -/
theorem compress_bandMap (ε t : ℝ) (e : E) {q : ℝ × ℝ × ℝ} (hq : q ∈ bandDom) :
    G.compress ε t (G.bandMap e q) = G.bandMap e (bandShrink ε t q) := by
  rw [compress, if_pos ⟨e, mem_image_of_mem _ hq⟩, chartPush_apply G.isChartFamily_bandMap _ e hq]

/-- In the chart of a vertex the motion is the compression of that chart. -/
theorem compress_vertexMap {ε : ℝ} (h₀ : 0 < ε) (hε : ε ≤ 1) (t : ℝ) (v : V) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ vertexDom) :
    G.compress ε t (G.vertexMap v p) = G.vertexMap v (vertexShrink ε t p) := by
  by_cases h : ∃ e, G.vertexMap v p ∈ G.bandMap e '' bandDom
  · obtain ⟨e, q, hq, hqp⟩ := h
    rw [← hqp, G.compress_bandMap ε t e hq]
    have hc : ∀ d : D, legPosition Γ G.base d = 1 ∨ legPosition Γ G.base d = 0 ∨
        legPosition Γ G.base d = -1 := fun d => by
      unfold legPosition
      split_ifs <;> simp
    have hu : |q.2.1 / 4| ≤ 1 / 4 := abs_le.2 ⟨by linarith [hq.2.1.1], by linarith [hq.2.1.2]⟩
    rcases G.overlap e q hq v p hp hqp with ⟨ht, rfl⟩ | ⟨ht, rfl⟩
    · have hp' := (G.vertexMap_positive _).injOn (G.start_mem_vertexDom hq ht _) hp
        ((G.bandMap_start e q hq ht).symm.trans hqp)
      rw [G.bandMap_start e _ (bandShrink_mem_bandDom h₀ hε hq t) ht, ← hp']
      congr 1
      simp only [vertexShrink, bandShrink]
      rw [pullHeight_eq_self (hc (G.tail e)) (by rw [sub_sub_cancel_left, abs_neg]; exact hu)
          (by linarith [hq.1.1]), pullAcross_near (hc (G.tail e))
          (by rw [sub_sub_cancel_left, abs_neg]; linarith)]
      ext <;> ring
    · have hp' := (G.vertexMap_positive _).injOn (G.end_mem_vertexDom hq ht _) hp
        ((G.bandMap_end e q hq ht).symm.trans hqp)
      rw [G.bandMap_end e _ (bandShrink_mem_bandDom h₀ hε hq t) ht, ← hp']
      congr 1
      simp only [vertexShrink, bandShrink]
      rw [pullHeight_eq_self (hc (Γ.flip (G.tail e))) (by rwa [add_sub_cancel_left])
          (by linarith [hq.1.2]), pullAcross_near (hc (Γ.flip (G.tail e)))
          (by rw [add_sub_cancel_left]; linarith)]
      ext <;> ring
  · rw [compress, if_neg h, chartPush_apply G.isChartFamily_vertexMap _ v hp]

/-- At the time `0` nothing moves. -/
theorem compress_zero (ε : ℝ) (y : ℝ × ℝ × ℝ) : G.compress ε 0 y = y := by
  rw [compress, funext (bandShrink_zero ε), funext (vertexShrink_zero ε)]
  simp only [chartPush]
  split_ifs with h h₁
  exacts [invFunOn_eq h.choose_spec, invFunOn_eq h₁.choose_spec, rfl]

/-- The motion keeps the union of the images of invariant parts of the chart domains. -/
theorem mapsTo_compress {ε : ℝ} (h₀ : 0 < ε) (hε : ε ≤ 1) {A B : Set (ℝ × ℝ × ℝ)}
    (hA : A ⊆ vertexDom) (hB : B ⊆ bandDom) {t : ℝ} (hA' : MapsTo (vertexShrink ε t) A A)
    (hB' : MapsTo (bandShrink ε t) B B) :
    MapsTo (G.compress ε t) ((⋃ v, G.vertexMap v '' A) ∪ ⋃ e, G.bandMap e '' B)
      ((⋃ v, G.vertexMap v '' A) ∪ ⋃ e, G.bandMap e '' B) := by
  rintro y (hy | hy) <;> obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hy
  · rw [G.compress_vertexMap h₀ hε t i (hA hp)]
    exact Or.inl (mem_iUnion.2 ⟨i, mem_image_of_mem _ (hA' hp)⟩)
  · rw [G.compress_bandMap ε t i (hB hp)]
    exact Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ (hB' hp)⟩)

/-- The motion keeps the core. -/
theorem mapsTo_compress_core {ε : ℝ} (h₀ : 0 < ε) (hε : ε ≤ 1) (t : ℝ) :
    MapsTo (G.compress ε t) G.core G.core :=
  G.mapsTo_compress h₀ hε vertexCoreDom_subset bandCoreDom_subset
    (fun _ hp => vertexShrink_mem h₀ hε (by norm_num) (by norm_num) (by norm_num) hp t)
    fun _ hq => bandShrink_mem h₀ hε hq t

/-- The motion is injective on the region. -/
theorem injOn_compress {ε : ℝ} (h₀ : 0 < ε) (hε : ε ≤ 1) (t : ℝ) :
    InjOn (G.compress ε t) G.region := by
  have hvv : ∀ (v w : V) (p r : ℝ × ℝ × ℝ), p ∈ vertexDom → r ∈ vertexDom →
      G.compress ε t (G.vertexMap v p) = G.compress ε t (G.vertexMap w r) →
      G.vertexMap v p = G.vertexMap w r := fun v w p r hp hr h => by
    rw [G.compress_vertexMap h₀ hε t v hp, G.compress_vertexMap h₀ hε t w hr] at h
    obtain ⟨rfl, h'⟩ := G.vertexMap_inj (vertexShrink_mem_vertexDom h₀ hε hp t)
      (vertexShrink_mem_vertexDom h₀ hε hr t) h
    rw [injective_vertexShrink h₀ hε t h']
  have hbv : ∀ (e : E) (v : V) (q p : ℝ × ℝ × ℝ), q ∈ bandDom → p ∈ vertexDom →
      G.compress ε t (G.bandMap e q) = G.compress ε t (G.vertexMap v p) →
      G.bandMap e q = G.vertexMap v p := fun e v q p hq hp h => by
    have h' := h
    rw [G.compress_bandMap ε t e hq, G.compress_vertexMap h₀ hε t v hp] at h'
    rcases G.overlap e _ (bandShrink_mem_bandDom h₀ hε hq t) v _
      (vertexShrink_mem_vertexDom h₀ hε hp t) h' with ⟨ht, -⟩ | ⟨ht, -⟩
    · rw [G.bandMap_start e q hq ht] at h ⊢
      exact hvv _ _ _ _ (G.start_mem_vertexDom hq ht _) hp h
    · rw [G.bandMap_end e q hq ht] at h ⊢
      exact hvv _ _ _ _ (G.end_mem_vertexDom hq ht _) hp h
  intro y hy y' hy' h
  rcases hy with hy | hy <;> rcases hy' with hy' | hy' <;>
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hy <;>
      obtain ⟨j, r, hr, rfl⟩ := mem_iUnion.1 hy'
  · exact hvv i j p r hp hr h
  · exact (hbv j i r p hr hp h.symm).symm
  · exact hbv i j p r hp hr h
  · rw [G.compress_bandMap ε t i hp, G.compress_bandMap ε t j hr] at h
    obtain rfl : i = j := by
      by_contra hne
      exact Set.disjoint_left.1 (G.bandMap_disjoint hne)
        (mem_image_of_mem _ (bandShrink_mem_bandDom h₀ hε hp t))
        (h ▸ mem_image_of_mem _ (bandShrink_mem_bandDom h₀ hε hr t))
    rw [injective_bandShrink h₀ hε t ((G.bandMap_positive i).injOn
      (bandShrink_mem_bandDom h₀ hε hp t) (bandShrink_mem_bandDom h₀ hε hr t) h)]

/-- The motion is smooth in the time and the point at the points of the region. -/
theorem contDiffAt_compress {ε : ℝ} (h₀ : 0 < ε) (hε : ε ≤ 1) (t : ℝ) {y : ℝ × ℝ × ℝ}
    (hy : y ∈ G.region) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℝ => G.compress ε q.1 q.2) (t, y) := by
  rcases hy with hy | hy <;> obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hy
  · exact contDiffAt_of_chart (G.vertexMap_positive i) Skein.isOpen_vertexDom
      (contDiff_vertexShrink ε) (fun s _ hr => vertexShrink_mem_vertexDom h₀ hε hr s)
      (fun s _ hr => G.compress_vertexMap h₀ hε s i hr) t hp
  · exact contDiffAt_of_chart (G.bandMap_positive i) Skein.isOpen_bandDom
      (contDiff_bandShrink ε) (fun s _ hr => bandShrink_mem_bandDom h₀ hε hr s)
      (fun s _ hr => G.compress_bandMap ε s i hr) t hp

/-- Each stage of the motion is a positive map of the region. -/
theorem isPositiveMap_compress {ε : ℝ} (h₀ : 0 < ε) (hε : ε ≤ 1) (t : ℝ) :
    IsPositiveMap (G.compress ε t) G.region := by
  have hsm : ∀ y ∈ G.region, ContDiffAt ℝ ∞ (G.compress ε t) y := fun y hy =>
    (G.contDiffAt_compress h₀ hε t hy).comp y (contDiffAt_const.prodMk contDiffAt_id)
  refine ⟨fun y hy => (hsm y hy).contDiffWithinAt, G.injOn_compress h₀ hε t, fun y hy => ?_⟩
  have hd := (hsm y hy).differentiableAt (by simp)
  rcases hy with hy | hy <;> obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hy
  · exact det3_pos_of_chart (G.vertexMap_positive i) Skein.isOpen_vertexDom
      ((contDiff_vertexShrink ε).comp (contDiff_const.prodMk contDiff_id))
      (fun _ hr => vertexShrink_mem_vertexDom h₀ hε hr t)
      (fun _ hr => G.compress_vertexMap h₀ hε t i hr) hp hd
      (det3_fderiv_vertexShrink_pos h₀ hε t p)
  · exact det3_pos_of_chart (G.bandMap_positive i) Skein.isOpen_bandDom
      ((contDiff_bandShrink ε).comp (contDiff_const.prodMk contDiff_id))
      (fun _ hr => bandShrink_mem_bandDom h₀ hε hr t)
      (fun _ hr => G.compress_bandMap ε t i hr) hp hd
      (det3_fderiv_bandShrink_pos h₀ hε t p)

/-- The motion is a family of embeddings of the region into space. -/
theorem isEmbeddingFamily_compress {ε : ℝ} (h₀ : 0 < ε) (hε : ε ≤ 1) :
    IsEmbeddingFamily (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) G.region
      (G.compress ε) where
  isOpen := G.isOpen_region
  zero y _ := G.compress_zero ε y
  contMDiffAt t _ y hy :=
    ((G.contDiffAt_compress h₀ hε t hy).contMDiffAt).comp (t, y)
      (contMDiffAt_fst.prodMk_space contMDiffAt_snd)
  injOn t _ := G.injOn_compress h₀ hε t
  preservesAt t _ y hy :=
    preservesAt_space_of_det3_pos ((G.isPositiveMap_compress h₀ hε t).det_pos y hy)

/-- At the time `1` the height over the surface is below `ε`. -/
theorem abs_height_lt_of_compress_one {ε : ℝ} (h₀ : 0 < ε) (hε : ε ≤ 1) {y : ℝ × ℝ × ℝ}
    (hy : y ∈ G.region) {v : V} {p : ℝ × ℝ × ℝ} (hp : p ∈ vertexDom)
    (h : G.compress ε 1 y = G.vertexMap v p) : |p.2.2| < ε := by
  have hz : ∀ z : ℝ, z ∈ Ioo (-1 : ℝ) 1 → |ε * z| < ε := fun z hz => by
    rw [abs_mul, abs_of_pos h₀]
    exact mul_lt_of_lt_one_right h₀ (abs_lt.2 hz)
  rcases hy with hy | hy <;> obtain ⟨i, r, hr, rfl⟩ := mem_iUnion.1 hy
  · rw [G.compress_vertexMap h₀ hε 1 i hr] at h
    rw [← (G.vertexMap_inj (vertexShrink_mem_vertexDom h₀ hε hr 1) hp h).2, vertexShrink,
      (shrinkTimes_one ε).1]
    exact hz _ hr.2.2
  · rw [G.compress_bandMap ε 1 i hr] at h
    have hr' := bandShrink_mem_bandDom h₀ hε hr 1
    rcases G.overlap i _ hr' v p hp h with ⟨ht, -⟩ | ⟨ht, -⟩
    · rw [G.bandMap_start i _ hr' ht] at h
      rw [← (G.vertexMap_inj (G.start_mem_vertexDom hr' ht _) hp h).2, bandShrink_one]
      exact hz _ hr.2.2
    · rw [G.bandMap_end i _ hr' ht] at h
      rw [← (G.vertexMap_inj (G.end_mem_vertexDom hr' ht _) hp h).2, bandShrink_one]
      exact hz _ hr.2.2

/-- At the time `1` the middle of each band is reached only within `ε` of its middle line. -/
theorem abs_lt_of_compress_one {ε : ℝ} (h₀ : 0 < ε) (hε : ε ≤ 1) {y : ℝ × ℝ × ℝ}
    (hy : y ∈ G.region) {e : E} {q : ℝ × ℝ × ℝ} (hq : q ∈ bandDom)
    (hq₁ : q.1 ∈ Icc (1 / 4 : ℝ) (3 / 4)) (h : G.compress ε 1 y = G.bandMap e q) :
    |q.2.1| < ε ∧ |q.2.2| < ε := by
  rcases hy with hy | hy <;> obtain ⟨i, r, hr, rfl⟩ := mem_iUnion.1 hy
  · rw [G.compress_vertexMap h₀ hε 1 i hr] at h
    rcases G.overlap e q hq i _ (vertexShrink_mem_vertexDom h₀ hε hr 1) h.symm with
      ⟨ht, -⟩ | ⟨ht, -⟩ <;> linarith [hq₁.1, hq₁.2]
  · rw [G.compress_bandMap ε 1 i hr] at h
    have hr' := bandShrink_mem_bandDom h₀ hε hr 1
    obtain rfl : i = e := by
      by_contra hne
      exact Set.disjoint_left.1 (G.bandMap_disjoint hne) (mem_image_of_mem _ hr')
        (h ▸ mem_image_of_mem _ hq)
    rw [← (G.bandMap_positive i).injOn hr' hq h, bandShrink_one]
    simp only [abs_mul, abs_of_pos h₀]
    exact ⟨mul_lt_of_lt_one_right h₀ (abs_lt.2 hr.2.1),
      mul_lt_of_lt_one_right h₀ (abs_lt.2 hr.2.2)⟩

/-- At the time `1` the whole region lies in the core. -/
theorem mapsTo_compress_one (hΓ : Γ.IsTrivalent) {ε : ℝ} (h₀ : 0 < ε) (hε : ε ≤ 1 / 4) :
    MapsTo (G.compress ε 1) G.region G.core := by
  have hε₁ : ε ≤ 1 := hε.trans (by norm_num)
  have hz : ∀ z : ℝ, z ∈ Ioo (-1 : ℝ) 1 → ε * z ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) := fun z hz =>
    ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩
  rintro y (hy | hy) <;> obtain ⟨v, p, hp, rfl⟩ := mem_iUnion.1 hy
  swap
  · rw [G.compress_bandMap ε 1 v hp, bandShrink_one]
    exact G.bandMap_mem_core ⟨hp.1, ⟨by linarith [(hz _ hp.2.1).1], by linarith [(hz _ hp.2.1).2]⟩,
      hz _ hp.2.2⟩
  rw [G.compress_vertexMap h₀ hε₁ 1 v hp]
  have hz' : (vertexShrink ε 1 p).2.2 ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) := by
    simpa [vertexShrink, (shrinkTimes_one ε).1] using hz _ hp.2.2
  rcases lt_or_ge (vertexShrink ε 1 p).2.1 (5 / 4) with hy' | hy'
  · exact G.vertexMap_mem_core
      ⟨pullAcross_one_mem h₀ (by linarith) hp.1, ⟨neg_half_lt_pullHeight hp.2.1.1, hy'⟩, hz'⟩
  obtain ⟨c, hc, hxc⟩ := exists_leg_of_columnWeight_ne_one fun hw =>
    (pullHeight_lt_top hw hp.2.1.2).not_ge hy'
  have hx' : (vertexShrink ε 1 p).1 - c = ε * (p.1 - c) := by
    simp [vertexShrink, pullAcross_near hc (hxc.le.trans (by norm_num)),
      (shrinkTimes_one ε).2.2]
  have hu : |(vertexShrink ε 1 p).1 - c| < 3 / 16 := by
    rw [hx', abs_mul, abs_of_pos h₀]
    nlinarith [abs_nonneg (p.1 - c)]
  obtain ⟨d, hdv, hd⟩ : ∃ d, Γ.vert d = v ∧ legPosition Γ G.base d = c := by
    obtain ⟨h₁, h₂, h₃⟩ := G.legPosition_values hΓ v
    rcases hc with rfl | rfl | rfl
    exacts [⟨_, G.vert_base v, h₁⟩, ⟨_, by rw [Γ.vert_rot_apply, G.vert_base], h₂⟩,
      ⟨_, by rw [Γ.vert_rot_apply, Γ.vert_rot_apply, G.vert_base], h₃⟩]
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hu
  have hy₂ : (vertexShrink ε 1 p).2.1 < 2 := (vertexShrink_mem_vertexDom h₀ hε₁ hp 1).2.1.2
  set w := vertexShrink ε 1 p
  rcases (Γ.edge_eq_iff (G.tail (Γ.edge d)) d).1 (G.edge_tail _) with hd' | hd'
  · have hq : (((w.2.1 - 1) / 4, -4 * (w.1 - c), w.2.2) : ℝ × ℝ × ℝ) ∈ bandCoreDom :=
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hz'⟩
    have he : G.bandMap (Γ.edge d) ((w.2.1 - 1) / 4, -4 * (w.1 - c), w.2.2) =
        G.vertexMap v w := by
      rw [G.bandMap_start _ _ (bandCoreDom_subset hq) (show (w.2.1 - 1) / 4 < 1 / 4 by linarith),
        ← hd', hd, hdv]
      congr 1
      ext <;> ring
    exact he ▸ G.bandMap_mem_core hq
  · have hq : ((1 - (w.2.1 - 1) / 4, 4 * (w.1 - c), w.2.2) : ℝ × ℝ × ℝ) ∈ bandCoreDom :=
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hz'⟩
    have he : G.bandMap (Γ.edge d) (1 - (w.2.1 - 1) / 4, 4 * (w.1 - c), w.2.2) =
        G.vertexMap v w := by
      rw [G.bandMap_end _ _ (bandCoreDom_subset hq)
        (show 3 / 4 < 1 - (w.2.1 - 1) / 4 by linarith), ← hd', hd, hdv]
      congr 1
      ext <;> ring
    exact he ▸ G.bandMap_mem_core hq

end ThickGraph

end LatticeConjectures.Skein
