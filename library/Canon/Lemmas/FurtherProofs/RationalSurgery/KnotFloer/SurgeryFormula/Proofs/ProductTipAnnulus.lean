/-
The annulus between the finger and the meridian.
-/
import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.FloerAnalysis.HS.LocalPicture
import Canon.Lemmas.Manifold.CircleProdEuler
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductTipCycle

/-!
# The annulus between the finger and the meridian

Between the second curve of the move and the meridian lies an open annulus in the band.  The
finger adds to it the strip that it sweeps and cuts out its tip.  Over the span of the finger the
change is, on every line across, a change of two ends of intervals, so what is left is again an
open annulus.

## Main definitions

* `KnotFloer.SurgeryFormula.bend`: a piecewise linear change of one end of an interval.
* `KnotFloer.SurgeryFormula.belowCore`: the annulus in the band.
* `KnotFloer.SurgeryFormula.fingerAnnulus`: the annulus of the finger.

## Main results

* `KnotFloer.SurgeryFormula.belowCore_spec`: the annulus in the band.
* `KnotFloer.SurgeryFormula.IsFingerPush.fingerAnnulus_mem_regions`: the annulus of the finger is
  a region of Euler characteristic zero.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer AlgebraicTopology
open FloerAnalysis.Isotopy (IsBand wave abs_wave_le)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- The change of the interval below `c` to that below `d` that fixes what is below `a` and is
linear from there on. -/
def bend (a c d y : ℝ) : ℝ :=
  if y ≤ a then y else a + (y - a) * ((d - a) / (c - a))

/-- Below `c` it is inverted by the reverse change, and it keeps both sides of `a`. -/
theorem bend_spec {a c d y : ℝ} (hc : a < c) (hd : a < d) (hy : y < c) :
    bend a c d y < d ∧ bend a d c (bend a c d y) = y ∧ (y ≤ a → bend a c d y = y) ∧
      (a < y → a < bend a c d y) := by
  by_cases h : y ≤ a
  · have e : bend a c d y = y := if_pos h
    rw [e]
    exact ⟨h.trans_lt hd, if_pos h, fun _ => rfl, fun h' => absurd h h'.not_ge⟩
  have hya : a < y := not_le.1 h
  have hlt : a < bend a c d y := by
    rw [bend, if_neg h]
    nlinarith [div_pos (sub_pos.2 hd) (sub_pos.2 hc)]
  refine ⟨?_, ?_, fun h' => absurd h' h, fun _ => hlt⟩
  · rw [bend, if_neg h, ← sub_pos]
    have : d - (a + (y - a) * ((d - a) / (c - a))) = (c - y) * ((d - a) / (c - a)) := by
      field_simp [(sub_pos.2 hc).ne']
      ring
    rw [this]
    exact mul_pos (sub_pos.2 hy) (div_pos (sub_pos.2 hd) (sub_pos.2 hc))
  · have h2 : ¬bend a c d y ≤ a := hlt.not_ge
    rw [bend, if_neg h2, bend, if_neg h]
    field_simp [(sub_pos.2 hc).ne', (sub_pos.2 hd).ne']
    ring

/-- Without a change of the end it is the identity. -/
theorem bend_self {a c y : ℝ} (hc : a < c) : bend a c c y = y := by
  rw [bend, div_self (sub_pos.2 hc).ne']
  split_ifs <;> ring

/-- It is continuous in all its arguments. -/
theorem continuous_bend {X : Type*} [TopologicalSpace X] {a : ℝ} {c d y : X → ℝ}
    (hc : Continuous c) (hd : Continuous d) (hy : Continuous y) (hca : ∀ x, c x ≠ a) :
    Continuous fun x => bend a (c x) (d x) (y x) :=
  Continuous.if_le hy
    (continuous_const.add ((hy.sub continuous_const).mul
      ((hd.sub continuous_const).div (hc.sub continuous_const) fun x => sub_ne_zero.2 (hca x))))
    hy continuous_const fun x hx => by rw [hx]; ring

/-- **A change inside a window of coordinates**: two sets that agree outside the window and whose
parts inside are carried to each other by maps that fix what is outside a compact part are
homeomorphic. -/
theorem nonempty_homeomorph_of_window {E S : Type*} [TopologicalSpace E] [TopologicalSpace S]
    [T2Space S] {G : E → S} {U K PX PY : Set E} (hG : ContinuousOn G U) (hinj : InjOn G U)
    (hopen : ∀ V : Set E, IsOpen V → V ⊆ U → IsOpen (G '' V)) (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {X Y : Set S} (hX : X ∩ G '' U = G '' PX) (hY : Y ∩ G '' U = G '' PY)
    (hXY : X \ G '' U = Y \ G '' U) (hPX : PX ⊆ U) (hPY : PY ⊆ U) {φ ψ : E → E}
    (hφ : ContinuousOn φ PX) (hψ : ContinuousOn ψ PY) (hφm : MapsTo φ PX PY)
    (hψm : MapsTo ψ PY PX) (hl : ∀ p ∈ PX, ψ (φ p) = p) (hr : ∀ p ∈ PY, φ (ψ p) = p)
    (hφK : ∀ p ∈ PX, p ∉ K → φ p = p) (hψK : ∀ p ∈ PY, p ∉ K → ψ p = p) :
    Nonempty (X ≃ₜ Y) := by
  classical
  rcases isEmpty_or_nonempty E with hE | hE
  · have hU0 : G '' U = ∅ := by simp [eq_empty_of_isEmpty U]
    rw [hU0, sdiff_empty, sdiff_empty] at hXY
    exact ⟨Homeomorph.setCongr hXY⟩
  have hinv : ContinuousOn (invFunOn G U) (G '' U) := by
    refine (continuousOn_open_iff (hopen U hU subset_rfl)).2 fun V hV => ?_
    convert hopen (V ∩ U) (hV.inter hU) inter_subset_right using 1
    ext x
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, h⟩
      rw [mem_preimage, hinj.leftInvOn_invFunOn hp] at h
      exact ⟨p, ⟨h, hp⟩, rfl⟩
    · rintro ⟨p, ⟨hpV, hp⟩, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, by rw [mem_preimage, hinj.leftInvOn_invFunOn hp]; exact hpV⟩
  have hKc : IsClosed (G '' K) := (hK.image_of_continuousOn (hG.mono hKU)).isClosed
  have key : ∀ {X Y : Set S} {PX PY : Set E} {φ : E → E}, X ∩ G '' U = G '' PX →
      Y ∩ G '' U = G '' PY → X \ G '' U = Y \ G '' U → PX ⊆ U → PY ⊆ U → ContinuousOn φ PX →
      MapsTo φ PX PY → (∀ p ∈ PX, p ∉ K → φ p = p) →
      ∃ f : X → Y, Continuous f ∧ ∀ x : X,
        ((x : S) ∉ G '' U → (f x : S) = x) ∧ ∀ p ∈ PX, (x : S) = G p → (f x : S) = G (φ p) := by
    intro X Y PX PY φ hX hY hXY hPX hPY hφ hm hfix
    set f : S → S := fun x => if x ∈ G '' U then G (φ (invFunOn G U x)) else x with hf
    have hval : ∀ p ∈ PX, f (G p) = G (φ p) := fun p hp => by
      simp only [f, if_pos (mem_image_of_mem G (hPX hp)), hinj.leftInvOn_invFunOn (hPX hp)]
    have hid : ∀ x ∉ G '' U, f x = x := fun x h => if_neg h
    have hpre : ∀ {x}, x ∈ X → x ∈ G '' U → invFunOn G U x ∈ PX := fun {x} hx hxU => by
      obtain ⟨p, hp, rfl⟩ := hX.le ⟨hx, hxU⟩
      rwa [hinj.leftInvOn_invFunOn (hPX hp)]
    have hcont : ContinuousOn f X := by
      intro x hx
      by_cases hxU : x ∈ G '' U
      · have h1 : ContinuousOn (fun y => G (φ (invFunOn G U y))) (X ∩ G '' U) :=
          hG.comp (hφ.comp (hinv.mono inter_subset_right) fun y hy => hpre hy.1 hy.2)
            fun y hy => hPY (hm (hpre hy.1 hy.2))
        refine ((continuousWithinAt_inter ((hopen U hU subset_rfl).mem_nhds hxU)).1
          ((h1 x ⟨hx, hxU⟩).congr (fun y hy => ?_) ?_))
        · simp only [f, if_pos hy.2]
        · simp only [f, if_pos hxU]
      · refine continuousWithinAt_id.congr_of_eventuallyEq ?_ (hid x hxU)
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (hKc.isOpen_compl.mem_nhds fun h => hxU (image_mono hKU h))] with y hy hyK
        by_cases hyU : y ∈ G '' U
        · obtain ⟨p, hp, rfl⟩ := hX.le ⟨hy, hyU⟩
          rw [hval p hp, hfix p hp fun h => hyK (mem_image_of_mem G h)]
          rfl
        · exact hid y hyU
    have hmem : ∀ x ∈ X, f x ∈ Y := fun x hx => by
      by_cases hxU : x ∈ G '' U
      · obtain ⟨p, hp, rfl⟩ := hX.le ⟨hx, hxU⟩
        rw [hval p hp]
        exact (hY.ge (mem_image_of_mem G (hm hp))).1
      · rw [hid x hxU]
        exact (hXY.le ⟨hx, hxU⟩).1
    refine ⟨fun x => ⟨f x, hmem x x.2⟩, hcont.domRestrict.subtype_mk _, fun x => ⟨fun h => ?_, ?_⟩⟩
    · exact hid _ h
    · intro p hp e
      show f x = _
      rw [e, hval p hp]
  obtain ⟨f, hfc, hf⟩ := key hX hY hXY hPX hPY hφ hφm hφK
  obtain ⟨g, hgc, hg⟩ := key hY hX hXY.symm hPY hPX hψ hψm hψK
  refine ⟨⟨⟨f, g, fun x => Subtype.ext ?_, fun y => Subtype.ext ?_⟩, hfc, hgc⟩⟩
  · by_cases h : (x : S) ∈ G '' U
    · obtain ⟨p, hp, e⟩ := hX.le ⟨x.2, h⟩
      rw [(hg _).2 (φ p) (hφm hp) ((hf x).2 p hp e.symm), hl p hp, e]
    · rw [(hg _).1 (by rwa [(hf x).1 h]), (hf x).1 h]
  · by_cases h : (y : S) ∈ G '' U
    · obtain ⟨p, hp, e⟩ := hY.le ⟨y.2, h⟩
      rw [(hf _).2 (ψ p) (hψm hp) ((hg y).2 p hp e.symm), hr p hp, e]
    · rw [(hf _).1 (by rwa [(hg y).1 h]), (hg y).1 h]

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ}

/-- The part of the band between the second curve of the move and the meridian. -/
def belowCore (F : WindingFrame S (t + 1)) (κ ν : ℝ) : Set S :=
  {x | ∃ s θ, θ ∈ Ioo (lowHeight κ ν F.s₀ s) 0 ∧ x = F.band F.μ (s, θ)}

/-- The annulus of the finger: over the span what is left of the part below the meridian and of
the sweep of the finger, elsewhere the part below the meridian. -/
def fingerAnnulus (F : WindingFrame S (t + 1)) (a₀ δ₀ : ℝ) (q : ℕ) (i : ℤ) (κ ν : ℝ)
    (G : ℝ × ℝ → S) : Set S :=
  belowCore F κ ν \ G '' (Ioo (windowParam a₀ δ₀ q i (-(1 / 8) - ν / 2))
      (windowParam a₀ δ₀ q (i + 1) (-(1 / 24))) ×ˢ Ioo 0 1) ∪
    G '' {p | p ∈ Ioo (windowParam a₀ δ₀ q i (-(1 / 8) - ν / 2))
        (windowParam a₀ δ₀ q (i + 1) (-(1 / 24))) ×ˢ Ioo (0 : ℝ) 1 ∧
      (p.1 < min (fingerEdge a₀ δ₀ q i ν p.2) (windowParam a₀ δ₀ q (i + 1) 0) ∨
        max (fingerEdge a₀ δ₀ q i ν p.2) (windowParam a₀ δ₀ q (i + 1) 0) < p.1)}

variable {F : WindingFrame S (t + 1)} {κ ν : ℝ}

/-- **The part below the meridian** is an open annulus, whose closure adds only the two
curves. -/
theorem belowCore_spec (hb : ∀ s, |lowHeight κ ν F.s₀ s| < 1)
    (hneg : ∀ s, lowHeight κ ν F.s₀ s < 0) :
    IsOpen (belowCore F κ ν) ∧ IsPreconnected (belowCore F κ ν) ∧
      eulerCharacteristic (belowCore F κ ν) = 0 ∧
      closure (belowCore F κ ν) ⊆ belowCore F κ ν ∪
        (range (graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)) ∪ range (F.core F.μ)) ∧
      ∀ x ∈ belowCore F κ ν, x ∉ range (graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)) ∧
        x ∉ range (F.core F.μ) := by
  have := F.isOfType.t2Space
  set low := lowHeight κ ν F.s₀
  obtain ⟨-, hls, hlp⟩ := moveHeight_spec κ ν F.s₀
  have hG := F.isBand F.μ
  have hA : ∀ {s r : ℝ}, r ∈ Ioo (0 : ℝ) 1 → r * low s ∈ Ioo (low s) 0 := fun {s r} hr =>
    ⟨by nlinarith [hneg s, hr.2], mul_neg_of_pos_of_neg hr.1 (hneg s)⟩
  have hsmall : ∀ {s θ : ℝ}, θ ∈ Icc (low s) 0 → |θ| < 1 := fun {s θ} hθ =>
    abs_lt.2 ⟨by linarith [(abs_lt.1 (hb s)).1, hθ.1], by linarith [hθ.2]⟩
  set O : Set (ℝ × ℝ) := {p | p.2 ∈ Ioo (low p.1) 0}
  have hO : IsOpen O := (isOpen_lt (hls.continuous.comp continuous_fst) continuous_snd).inter
    (isOpen_lt continuous_snd continuous_const)
  have himg : belowCore F κ ν = F.band F.μ '' O := by
    ext x
    exact ⟨fun ⟨s, θ, h, e⟩ => ⟨(s, θ), h, e.symm⟩, fun ⟨p, h, e⟩ => ⟨p.1, p.2, h, e.symm⟩⟩
  have hopen : IsOpen (belowCore F κ ν) :=
    himg ▸ hG.isOpen_image hO fun p hp => hsmall (Ioo_subset_Icc_self hp)
  -- the annulus
  set H : Circle × Ioo (0 : ℝ) 1 → S := fun p =>
    graphCircle (F.band F.μ) (fun s => (p.2 : ℝ) * low s) p.1
  have hHe : ∀ (s : ℝ) (r : Ioo (0 : ℝ) 1), H (Circle.exp s, r) = F.band F.μ (s, r * low s) :=
    fun s r => Manifold.circleDescent_exp (hG.periodic_graph (h := fun s => (r : ℝ) * low s)
      fun s => congrArg ((r : ℝ) * ·) (hlp s)) s
  have hHc : Continuous H := (continuous_graphCircle_smul hG hls.continuous hlp).comp
    ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)
  have hHr : range H = belowCore F κ ν := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨u, r⟩, rfl⟩
      obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      exact ⟨s, _, hA r.2, hHe s r⟩
    · rintro _ ⟨s, θ, hθ, rfl⟩
      have hl : low s ≠ 0 := (hneg s).ne
      refine ⟨(Circle.exp s, ⟨θ / low s, div_pos_of_neg_of_neg hθ.2 (hneg s),
        (div_lt_one_of_neg (hneg s)).2 hθ.1⟩), ?_⟩
      rw [hHe]
      simp [hl]
  have hHi : Injective H := by
    rintro ⟨u, r⟩ ⟨u', r'⟩ he
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    obtain ⟨s', rfl⟩ := Circle.exp_surjective u'
    rw [hHe, hHe] at he
    obtain ⟨h2, k, hk⟩ := hG.injective (s, (r : ℝ) * low s) (s', (r' : ℝ) * low s')
      (hsmall (Ioo_subset_Icc_self (hA r.2))) (hsmall (Ioo_subset_Icc_self (hA r'.2))) he
    simp only at h2 hk
    have hk' : s = s' + k * (2 * π) := by linarith
    have hls' : low s = low s' := by rw [hk']; exact hlp.int_mul k s'
    rw [hls'] at h2
    exact Prod.ext (Circle.exp_eq_exp.2 ⟨k, hk'⟩)
      (Subtype.ext (mul_right_cancel₀ (hneg s').ne h2))
  have hHo : IsOpenMap H := by
    intro V hV
    set W : Set (ℝ × ℝ) := {p | p.2 ∈ Ioo (0 : ℝ) 1 ∧
      ∀ h : p.2 ∈ Ioo (0 : ℝ) 1, (Circle.exp p.1, (⟨p.2, h⟩ : Ioo (0 : ℝ) 1)) ∈ V}
    have hW : IsOpen W := by
      set π' : ℝ × Ioo (0 : ℝ) 1 → ℝ × ℝ := fun p => (p.1, p.2)
      have hπ' : IsOpenMap π' := IsOpenMap.id.prodMap isOpen_Ioo.isOpenMap_subtype_val
      convert hπ' _ (hV.preimage ((Circle.exp.continuous.comp continuous_fst).prodMk
        continuous_snd)) using 1
      ext p
      exact ⟨fun ⟨h, h'⟩ => ⟨(p.1, ⟨p.2, h⟩), h' h, rfl⟩,
        fun ⟨q, hq, e⟩ => e ▸ ⟨q.2.2, fun _ => hq⟩⟩
    have hQ : Continuous fun p : ℝ × ℝ => (p.1, p.2 / low p.1) :=
      continuous_fst.prodMk (continuous_snd.div (hls.continuous.comp continuous_fst)
        fun p => (hneg p.1).ne)
    have e : H '' V = F.band F.μ '' ((fun p : ℝ × ℝ => (p.1, p.2 / low p.1)) ⁻¹' W) := by
      refine subset_antisymm ?_ ?_
      · rintro _ ⟨⟨u, r⟩, hp, rfl⟩
        obtain ⟨s, rfl⟩ := Circle.exp_surjective u
        refine ⟨(s, (r : ℝ) * low s), ?_, (hHe s r).symm⟩
        simp only [mem_preimage, mul_div_assoc, div_self (hneg s).ne, mul_one]
        exact ⟨r.2, fun _ => hp⟩
      · rintro _ ⟨⟨s, θ⟩, ⟨h, h'⟩, rfl⟩
        refine ⟨_, h' h, ?_⟩
        rw [hHe]
        simp [(hneg s).ne]
    rw [e]
    exact hG.isOpen_image (hW.preimage hQ) fun p hp => hsmall (s := p.1) (Ioo_subset_Icc_self
      ⟨(div_lt_one_of_neg (hneg _)).1 hp.1.2,
        (div_pos_iff.1 hp.1.1).elim (fun h => absurd (hneg p.1) h.2.not_gt) And.left⟩)
  have hemb : Topology.IsOpenEmbedding H :=
    .of_continuous_injective_isOpenMap hHc hHi hHo
  have hpre : IsPreconnected (belowCore F κ ν) := by
    have : PreconnectedSpace (Ioo (0 : ℝ) 1) :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
    rw [← hHr]
    exact isPreconnected_range hHc
  refine ⟨hopen, hpre, ?_, ?_, ?_⟩
  · rw [← hHr, ← eulerCharacteristic_eq_of_homeomorph hemb.isEmbedding.toHomeomorph]
    have : ContractibleSpace (Ioo (0 : ℝ) 1) :=
      (convex_Ioo 0 1).contractibleSpace (nonempty_Ioo.2 one_pos)
    exact (Manifold.eulerCharacteristic_circle_prod_eq_zero
      (MorseCount.euler_contractible (Ioo (0 : ℝ) 1)).1).2
  · set K : Set S := (fun p : ℝ × ℝ => F.band F.μ (p.1, p.2 * low p.1)) ''
      (Icc 0 (2 * π) ×ˢ Icc (0 : ℝ) 1)
    have hK : IsClosed K := ((isCompact_Icc.prod isCompact_Icc).image
      (hG.contMDiff.continuous.comp (continuous_fst.prodMk
        (continuous_snd.mul (hls.continuous.comp continuous_fst))))).isClosed
    refine (closure_minimal ?_ hK).trans ?_
    · rintro _ ⟨s, θ, hθ, rfl⟩
      have hf : Periodic (fun x => F.band F.μ (x, θ / low s * low x)) (2 * π) := fun x => by
        simp only
        rw [show low (x + 2 * π) = low x from hlp x, hG.periodic]
      obtain ⟨s', hs', he⟩ := hf.exists_mem_Ico₀ Real.two_pi_pos s
      exact ⟨(s', _), ⟨Ico_subset_Icc_self hs', (div_pos_of_neg_of_neg hθ.2 (hneg s)).le,
        ((div_lt_one_of_neg (hneg s)).2 hθ.1).le⟩, by
          simpa [(hneg s).ne] using he.symm⟩
    · rintro _ ⟨⟨s, r⟩, ⟨-, hr⟩, rfl⟩
      rcases hr.1.eq_or_lt with e | e
      · refine Or.inr (Or.inr ⟨Circle.exp s, ?_⟩)
        rw [F.core_exp]
        simp only at e ⊢
        rw [← e, zero_mul]
      rcases hr.2.eq_or_lt with e' | e'
      · refine Or.inr (Or.inl ⟨Circle.exp s, ?_⟩)
        rw [graphCircle, Manifold.circleDescent_exp (hG.periodic_graph hlp)]
        simp only at e' ⊢
        rw [e', one_mul]
      · exact Or.inl ⟨s, _, hA ⟨e, e'⟩, rfl⟩
  · rintro _ ⟨s, θ, hθ, rfl⟩
    have hθ1 := hsmall (Ioo_subset_Icc_self hθ)
    refine ⟨fun h => hθ.1.ne' ((hG.mem_range_graphCircle_iff hlp hb hθ1).1 h), fun h => ?_⟩
    exact hθ.2.ne ((hG.mem_range_graphCircle_iff (f := fun _ => (0 : ℝ)) (p := (s, θ))
      (fun _ => rfl) (fun _ => by norm_num) hθ1).1 h)

namespace IsFingerPush

variable {a₀ δ₀ : ℝ} {q : ℕ} {i : ℤ} {δ : Circle → S} {Z : Set S}
  {G : ℝ × ℝ → S} {e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S}
  (P : IsFingerPush F a₀ δ₀ q i κ ν δ Z G e) (hq : 0 < q) (hδ : 0 < δ₀) (hδ1 : δ₀ ≤ 1)
  (hν : 0 < ν) (hν' : ν < 1 / 8) {v : ℝ × ℝ} (hv : |v.1| + |v.2| ≤ 1 / 2)
  (hb : ∀ s, |lowHeight κ ν F.s₀ s| < 1) (hneg : ∀ s, lowHeight κ ν F.s₀ s < 0)

include P

omit hq hδ hδ1 hν hν' in
/-- Over the span the part below the meridian is outside the places of the two curves. -/
theorem mem_belowCore_iff {p : ℝ × ℝ} (h1 : p.1 ∈ fingerSpan a₀ δ₀ q i ν) (h2 : |p.2| < 1) :
    G p ∈ belowCore F κ ν ↔
      p.1 < windowParam a₀ δ₀ q i (-(1 / 8) - ν) ∨ windowParam a₀ δ₀ q (i + 1) 0 < p.1 := by
  rw [show (G p ∈ belowCore F κ ν) = ∃ s θ, θ ∈ Ioo (lowHeight κ ν F.s₀ s) 0 ∧
    G p = F.band F.μ (s, θ) from rfl, P.between_iff p h1 h2, mem_Icc, not_and_or, not_le, not_le]

include hq hδ hδ1 hν hν'

/-- **The annulus of the finger** is homeomorphic to the part below the meridian. -/
theorem nonempty_homeomorph_fingerAnnulus :
    Nonempty (fingerAnnulus F a₀ δ₀ q i κ ν G ≃ₜ belowCore F κ ν) := by
  have := F.isOfType.t2Space
  obtain ⟨h01, h12, h23, h34, -⟩ := fingerSpan_order (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  obtain ⟨hout, hmem, -⟩ := fingerEdge_spec (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  set L₀ := windowParam a₀ δ₀ q i (-(1 / 8) - ν / 2)
  set L := windowParam a₀ δ₀ q i (-(1 / 8) - ν)
  set M := windowParam a₀ δ₀ q (i + 1) 0
  set R := windowParam a₀ δ₀ q (i + 1) (-(1 / 24))
  set g := fingerEdge a₀ δ₀ q i ν
  set a := (L₀ + L) / 2 with ha
  set b := (fingerTip a₀ δ₀ q i + R) / 2 with hb'
  have hgc : Continuous g :=
    continuous_const.add (continuous_const.mul (cosineHump_spec (1 / 4) (1 / 2)).1.continuous)
  set U : Set (ℝ × ℝ) := Ioo L₀ R ×ˢ Ioo (0 : ℝ) 1
  set PX : Set (ℝ × ℝ) := {p | p ∈ U ∧ (p.1 < min (g p.2) M ∨ max (g p.2) M < p.1)}
  set PY : Set (ℝ × ℝ) := {p | p ∈ U ∧ (p.1 < L ∨ M < p.1)}
  set φ : ℝ × ℝ → ℝ × ℝ := fun p => (if p.1 < min (g p.2) M then bend a (min (g p.2) M) L p.1
    else -bend (-b) (-max (g p.2) M) (-M) (-p.1), p.2)
  set ψ : ℝ × ℝ → ℝ × ℝ := fun p => (if p.1 < L then bend a L (min (g p.2) M) p.1
    else -bend (-b) (-M) (-max (g p.2) M) (-p.1), p.2)
  have hm : ∀ u, L ≤ min (g u) M := fun u => le_min (hmem u).1 h12.le
  have hM : ∀ u, max (g u) M ≤ fingerTip a₀ δ₀ q i := fun u => max_le (hmem u).2 h23.le
  have ha0 : L₀ < a := by linarith
  have haL : a < L := by linarith
  have hbR : b < R := by linarith
  have hab : ∀ u, a < min (g u) M ∧ -b < -max (g u) M := fun u =>
    ⟨haL.trans_le (hm u), by linarith [hM u]⟩
  have hbM : -b < -M := by linarith
  have hspan : ∀ p ∈ U, p.1 ∈ fingerSpan a₀ δ₀ q i ν ∧ |p.2| < 1 := fun p hp =>
    ⟨Ioo_subset_Icc_self hp.1, abs_lt.2 ⟨by linarith [hp.2.1], hp.2.2⟩⟩
  have hlo : ∀ {c d y : ℝ}, a < c → a < d → d ≤ R → L₀ < y → y < c →
      bend a c d y ∈ Ioo L₀ R := fun {c d y} hc hd hdR hy hyc => by
    obtain ⟨h1, -, h3, h4⟩ := bend_spec hc hd hyc
    refine ⟨?_, h1.trans_le hdR⟩
    rcases le_or_gt y a with h | h
    · rwa [h3 h]
    · exact ha0.trans (h4 h)
  have hhi : ∀ {c d y : ℝ}, -b < -c → -b < -d → L₀ ≤ d → y < R → c < y →
      -bend (-b) (-c) (-d) (-y) ∈ Ioo L₀ R := fun {c d y} hc hd hdL hy hyc => by
    obtain ⟨h1, -, h3, h4⟩ := bend_spec hc hd (neg_lt_neg hyc)
    refine ⟨by linarith, ?_⟩
    rcases le_or_gt (-y) (-b) with h | h
    · rwa [h3 h, neg_neg]
    · linarith [h4 h]
  have hminM : ∀ u, min (g u) M ≤ max (g u) M := fun u =>
    (min_le_right _ _).trans (le_max_right _ _)
  have hinU : ∀ p ∈ PX, φ p ∈ PY := by
    rintro ⟨y, u⟩ ⟨⟨hy, hu⟩, h⟩
    simp only [φ]
    by_cases hlt : y < min (g u) M
    · rw [if_pos hlt]
      exact ⟨⟨hlo (hab u).1 haL (by linarith) hy.1 hlt, hu⟩,
        Or.inl (bend_spec (hab u).1 haL hlt).1⟩
    · rw [if_neg hlt]
      have hgt := h.resolve_left hlt
      refine ⟨⟨hhi (hab u).2 hbM (by linarith) hy.2 hgt, hu⟩, Or.inr ?_⟩
      have := (bend_spec (hab u).2 hbM (neg_lt_neg hgt)).1
      show M < -bend (-b) (-max (g u) M) (-M) (-y)
      linarith
  have hinX : ∀ p ∈ PY, ψ p ∈ PX := by
    rintro ⟨y, u⟩ ⟨⟨hy, hu⟩, h⟩
    simp only [ψ]
    by_cases hlt : y < L
    · rw [if_pos hlt]
      exact ⟨⟨hlo haL (hab u).1 (by linarith [hminM u, hM u]) hy.1 hlt, hu⟩,
        Or.inl (bend_spec haL (hab u).1 hlt).1⟩
    · rw [if_neg hlt]
      have hgt := h.resolve_left hlt
      refine ⟨⟨hhi hbM (hab u).2 (by linarith [hminM u, hm u]) hy.2 hgt, hu⟩, Or.inr ?_⟩
      have := (bend_spec hbM (hab u).2 (neg_lt_neg hgt)).1
      show max (g u) M < -bend (-b) (-M) (-max (g u) M) (-y)
      linarith
  have hflat : ∀ u : ℝ, u ∈ Ioo (0 : ℝ) 1 → u ∉ Icc (1 / 4 : ℝ) (3 / 4) →
      min (g u) M = L ∧ max (g u) M = M := fun u hu hn => by
    rw [show g u = L from hout u (abs_lt.2 ⟨by linarith [hu.1], hu.2⟩)
      fun h => hn (Ioo_subset_Icc_self h)]
    exact ⟨min_eq_left h12.le, max_eq_right h12.le⟩
  refine nonempty_homeomorph_of_window (G := G) (U := U) (K := Icc a b ×ˢ Icc (1 / 4) (3 / 4))
    (PX := PX) (PY := PY) (φ := φ) (ψ := ψ) P.isBand.contMDiff.continuous.continuousOn
    (fun p hp p' hp' he => P.eq_of_span hq hδ hδ1 hν hν' (hspan p hp).1 (hspan p hp).2
      (hspan p' hp').1 (hspan p' hp').2 he)
    (fun V hV hVU => P.isBand.isOpen_image hV fun p hp => (hspan p (hVU hp)).2)
    (isOpen_Ioo.prod isOpen_Ioo) (isCompact_Icc.prod isCompact_Icc)
    (fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
      by linarith [hp.2.1], by linarith [hp.2.2]⟩)
    ?_ ?_ ?_ (fun p hp => hp.1) (fun p hp => hp.1) ?_ ?_ hinU hinX ?_ ?_ ?_ ?_
  · rw [fingerAnnulus, union_inter_distrib_right, sdiff_inter_self, empty_union,
      inter_eq_left]
    exact image_mono fun p hp => hp.1
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨hx, p, hp, rfl⟩
      exact ⟨p, ⟨hp, (P.mem_belowCore_iff (hspan p hp).1 (hspan p hp).2).1 hx⟩,
        rfl⟩
    · rintro _ ⟨p, ⟨hp, h⟩, rfl⟩
      exact ⟨(P.mem_belowCore_iff (hspan p hp).1 (hspan p hp).2).2 h, p, hp, rfl⟩
  · rw [fingerAnnulus, union_sdiff_distrib, sdiff_sdiff, union_self,
      sdiff_eq_empty.2 (image_mono fun p hp => hp.1), union_empty]
  · have hc1 : Continuous fun p : ℝ × ℝ => bend a (min (g p.2) M) L p.1 :=
      continuous_bend ((hgc.comp continuous_snd).min continuous_const) continuous_const
        continuous_fst fun p => (hab p.2).1.ne'
    have hc2 : Continuous fun p : ℝ × ℝ => -bend (-b) (-max (g p.2) M) (-M) (-p.1) :=
      (continuous_bend ((hgc.comp continuous_snd).max continuous_const).neg continuous_const
        continuous_fst.neg fun p => (hab p.2).2.ne').neg
    have ho1 : IsOpen {p : ℝ × ℝ | p.1 < min (g p.2) M} :=
      isOpen_lt continuous_fst ((hgc.comp continuous_snd).min continuous_const)
    have ho2 : IsOpen {p : ℝ × ℝ | max (g p.2) M < p.1} :=
      isOpen_lt ((hgc.comp continuous_snd).max continuous_const) continuous_fst
    refine ((ContinuousOn.union_of_isOpen ?_ ?_ ho1 ho2).mono fun p hp => hp.2).prodMk
      continuousOn_snd
    · exact hc1.continuousOn.congr fun p hp => if_pos hp
    · exact hc2.continuousOn.congr fun p hp => if_neg fun h =>
        lt_irrefl _ (hp.trans (h.trans_le (hminM p.2)))
  · have hc1 : Continuous fun p : ℝ × ℝ => bend a L (min (g p.2) M) p.1 :=
      continuous_bend continuous_const ((hgc.comp continuous_snd).min continuous_const)
        continuous_fst fun _ => haL.ne'
    have hc2 : Continuous fun p : ℝ × ℝ => -bend (-b) (-M) (-max (g p.2) M) (-p.1) :=
      (continuous_bend continuous_const ((hgc.comp continuous_snd).max continuous_const).neg
        continuous_fst.neg fun _ => hbM.ne').neg
    refine ((ContinuousOn.union_of_isOpen ?_ ?_ (isOpen_lt continuous_fst continuous_const)
      (isOpen_lt continuous_const continuous_fst)).mono fun p hp => hp.2).prodMk
        continuousOn_snd
    · exact hc1.continuousOn.congr fun p hp => if_pos hp
    · exact hc2.continuousOn.congr fun p hp => if_neg fun h =>
        lt_irrefl _ (h12.trans (lt_trans (show M < p.1 from hp) h))
  · rintro ⟨y, u⟩ ⟨-, h⟩
    by_cases hlt : y < min (g u) M
    · obtain ⟨h1, h2, -⟩ := bend_spec (hab u).1 haL hlt
      simp only [φ, ψ, if_pos hlt, if_pos h1, h2]
    · obtain ⟨h1, h2, -⟩ := bend_spec (hab u).2 hbM (neg_lt_neg (h.resolve_left hlt))
      have h3 : ¬-bend (-b) (-max (g u) M) (-M) (-y) < L := fun h4 => by linarith
      simp only [φ, ψ, if_neg hlt, if_neg h3, neg_neg, h2]
  · rintro ⟨y, u⟩ ⟨-, h⟩
    by_cases hlt : y < L
    · obtain ⟨h1, h2, -⟩ := bend_spec haL (hab u).1 hlt
      simp only [φ, ψ, if_pos hlt, if_pos h1, h2]
    · obtain ⟨h1, h2, -⟩ := bend_spec hbM (hab u).2 (neg_lt_neg (h.resolve_left hlt))
      have h3 : ¬-bend (-b) (-M) (-max (g u) M) (-y) < min (g u) M := fun h4 => by
        linarith [hminM u]
      simp only [φ, ψ, if_neg hlt, if_neg h3, neg_neg, h2]
  · rintro ⟨y, u⟩ ⟨⟨-, hu⟩, h⟩ hK
    simp only [φ, Prod.mk.injEq, and_true]
    by_cases hv : u ∈ Icc (1 / 4 : ℝ) (3 / 4)
    · have hy : y < a ∨ b < y := by
        by_contra hc
        push Not at hc
        exact hK ⟨hc, hv⟩
      rcases hy with hy | hy
      · have hlt : y < min (g u) M := hy.trans (hab u).1
        rw [if_pos hlt, (bend_spec (hab u).1 haL hlt).2.2.1 hy.le]
      · have hgt : max (g u) M < y := by linarith [(hab u).2]
        rw [if_neg fun h' => by linarith [hminM u],
          (bend_spec (hab u).2 hbM (neg_lt_neg hgt)).2.2.1 (by linarith), neg_neg]
    · obtain ⟨e1, e2⟩ := hflat u hu hv
      rw [e1, e2, bend_self haL, bend_self hbM, neg_neg, ite_self]
  · rintro ⟨y, u⟩ ⟨⟨-, hu⟩, h⟩ hK
    simp only [ψ, Prod.mk.injEq, and_true]
    by_cases hv : u ∈ Icc (1 / 4 : ℝ) (3 / 4)
    · have hy : y < a ∨ b < y := by
        by_contra hc
        push Not at hc
        exact hK ⟨hc, hv⟩
      rcases hy with hy | hy
      · have hlt : y < L := hy.trans haL
        rw [if_pos hlt, (bend_spec haL (hab u).1 hlt).2.2.1 hy.le]
      · rw [if_neg fun h' => by linarith, (bend_spec hbM (hab u).2
          (by linarith)).2.2.1 (by linarith), neg_neg]
    · obtain ⟨e1, e2⟩ := hflat u hu hv
      rw [e1, e2, bend_self haL, bend_self hbM, neg_neg, ite_self]

include hv hb hneg

/-- **The annulus of the finger is a region** of Euler characteristic zero. -/
theorem fingerAnnulus_mem_regions :
    fingerAnnulus F a₀ δ₀ q i κ ν G ∈ regions
        (range ∘ waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
        (range ∘ F.core) ∧
      eulerCharacteristic (fingerAnnulus F a₀ δ₀ q i κ ν G) = 0 := by
  have := F.isOfType.t2Space
  obtain ⟨hAo, hAc, hAχ, hAcl, hAoff⟩ := belowCore_spec hb hneg
  obtain ⟨Φ⟩ := P.nonempty_homeomorph_fingerAnnulus hq hδ hδ1 hν hν'
  refine ⟨?_, (eulerCharacteristic_eq_of_homeomorph Φ).trans hAχ⟩
  obtain ⟨h01, h12, h23, h34, -⟩ := fingerSpan_order (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  obtain ⟨hout, hmem, -⟩ := fingerEdge_spec (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  set L₀ := windowParam a₀ δ₀ q i (-(1 / 8) - ν / 2)
  set R := windowParam a₀ δ₀ q (i + 1) (-(1 / 24))
  set g := fingerEdge a₀ δ₀ q i ν
  set M := windowParam a₀ δ₀ q (i + 1) 0
  set low := graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)
  have hgc : Continuous g :=
    continuous_const.add (continuous_const.mul (cosineHump_spec (1 / 4) (1 / 2)).1.continuous)
  set U : Set (ℝ × ℝ) := Ioo L₀ R ×ˢ Ioo (0 : ℝ) 1
  set K : Set (ℝ × ℝ) := Icc ((L₀ + windowParam a₀ δ₀ q i (-(1 / 8) - ν)) / 2)
    ((fingerTip a₀ δ₀ q i + R) / 2) ×ˢ Icc (1 / 4 : ℝ) (3 / 4)
  have hKU : K ⊆ U := fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
    by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hspan : ∀ p ∈ U, p.1 ∈ fingerSpan a₀ δ₀ q i ν ∧ |p.2| < 1 := fun p hp =>
    ⟨Ioo_subset_Icc_self hp.1, abs_lt.2 ⟨by linarith [hp.2.1], hp.2.2⟩⟩
  set PX : Set (ℝ × ℝ) := {p | p ∈ U ∧ (p.1 < min (g p.2) M ∨ max (g p.2) M < p.1)}
  have hPXo : IsOpen PX := (isOpen_Ioo.prod isOpen_Ioo).inter
    ((isOpen_lt continuous_fst ((hgc.comp continuous_snd).min continuous_const)).union
      (isOpen_lt ((hgc.comp continuous_snd).max continuous_const) continuous_fst))
  have hcK : IsClosed (G '' K) :=
    ((isCompact_Icc.prod isCompact_Icc).image P.isBand.contMDiff.continuous).isClosed
  -- outside the compact part the annulus is the part below the meridian
  have hsame : ∀ x ∉ G '' K, x ∈ fingerAnnulus F a₀ δ₀ q i κ ν G ↔ x ∈ belowCore F κ ν := by
    intro x hx
    by_cases hxU : x ∈ G '' U
    · obtain ⟨p, hp, rfl⟩ := hxU
      rw [P.mem_belowCore_iff (hspan p hp).1 (hspan p hp).2]
      have hiff : G p ∈ fingerAnnulus F a₀ δ₀ q i κ ν G ↔
          (p.1 < min (g p.2) M ∨ max (g p.2) M < p.1) := by
        refine ⟨fun h => ?_, fun h => Or.inr ⟨p, ⟨hp, h⟩, rfl⟩⟩
        rcases h with ⟨-, h⟩ | ⟨p', ⟨hp', h⟩, he⟩
        · exact absurd ⟨p, hp, rfl⟩ h
        · rwa [P.eq_of_span hq hδ hδ1 hν hν' (hspan p' hp').1 (hspan p' hp').2 (hspan p hp).1
            (hspan p hp).2 he] at h
      rw [hiff]
      have hpK : p ∉ K := fun h => hx ⟨p, h, rfl⟩
      by_cases hu : p.2 ∈ Icc (1 / 4 : ℝ) (3 / 4)
      · have hy : p.1 < (L₀ + windowParam a₀ δ₀ q i (-(1 / 8) - ν)) / 2 ∨
            (fingerTip a₀ δ₀ q i + R) / 2 < p.1 := by
          by_contra hc
          push Not at hc
          exact hpK ⟨hc, hu⟩
        rcases hy with hy | hy
        · refine iff_of_true (Or.inl (lt_min ?_ ?_)) (Or.inl ?_) <;>
            linarith [(hmem p.2).1]
        · refine iff_of_true (Or.inr (max_lt ?_ ?_)) (Or.inr ?_) <;>
            linarith [(hmem p.2).2]
      · rw [show g p.2 = _ from hout p.2 (hspan p hp).2 fun h => hu (Ioo_subset_Icc_self h),
          min_eq_left h12.le, max_eq_right h12.le]
    · exact ⟨fun h => h.elim (fun h => h.1) fun h => absurd (image_mono (fun p hp => hp.1) h) hxU,
        fun h => Or.inl ⟨h, hxU⟩⟩
  have hopen : IsOpen (fingerAnnulus F a₀ δ₀ q i κ ν G) := by
    have e : fingerAnnulus F a₀ δ₀ q i κ ν G = belowCore F κ ν \ G '' K ∪ G '' PX := by
      ext x
      by_cases hx : x ∈ G '' K
      · have hxU : x ∈ G '' U := image_mono hKU hx
        exact ⟨fun h => h.elim (fun h => absurd hxU h.2) Or.inr,
          fun h => h.elim (fun h => absurd hx h.2) Or.inr⟩
      · rw [hsame x hx]
        refine ⟨fun h => Or.inl ⟨h, hx⟩, fun h => h.elim (fun h => h.1) fun h => ?_⟩
        exact (hsame x hx).1 (Or.inr h)
    rw [e]
    exact (hAo.sdiff hcK).union (P.isBand.isOpen_image hPXo fun p hp => (hspan p hp.1).2)
  have hconn : IsPreconnected (fingerAnnulus F a₀ δ₀ q i κ ν G) := by
    have : PreconnectedSpace (belowCore F κ ν) := isPreconnected_iff_preconnectedSpace.1 hAc
    exact isPreconnected_iff_preconnectedSpace.2
      (Φ.symm.surjective.denseRange.preconnectedSpace Φ.symm.continuous)
  have hne : (fingerAnnulus F a₀ δ₀ q i κ ν G).Nonempty := by
    obtain ⟨y⟩ : Nonempty (belowCore F κ ν) :=
      ⟨⟨_, F.s₀, lowHeight κ ν F.s₀ F.s₀ / 2,
        ⟨by linarith [hneg F.s₀], by linarith [hneg F.s₀]⟩, rfl⟩⟩
    exact ⟨_, (Φ.symm y).2⟩
  -- in the window
  have hcore : ∀ p ∈ U, G p ∈ range (F.core F.μ) ↔ p.1 = M := fun p hp =>
    P.core_iff p (hspan p hp).1 (hspan p hp).2
  have hfinger : ∀ p ∈ U, G p ∈ range (⇑e ∘ low) ↔ p.1 = g p.2 := fun p hp =>
    P.mem_range_pushed_iff hq hδ hδ1 hν hν' (hspan p hp).1 (hspan p hp).2
  have hfix : ∀ x ∉ G '' U, x ∈ range (⇑e ∘ low) ↔ x ∈ range low := fun x hx => by
    have hsub : fingerBox a₀ δ₀ q i ν ⊆ U := fun p hp =>
      ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
    have hxb : x ∉ G '' fingerBox a₀ δ₀ q i ν := fun h => hx (image_mono hsub h)
    rw [range_comp]
    refine ⟨?_, fun h => ⟨x, h, P.fixes x hxb⟩⟩
    rintro ⟨y, hy, h⟩
    rwa [show x = y from e.injective ((P.fixes x hxb).trans h.symm)]
  have hcurves : ∀ x, x ∈ range (⇑e ∘ low) ∨ x ∈ range (F.core F.μ) →
      x ∉ offCurves (range ∘ waveFamily F v (⇑e ∘ low)) (range ∘ F.core) := fun x hx h => h <|
    hx.imp (fun h => mem_iUnion.2 ⟨F.μ, by simpa [waveFamily_self] using h⟩)
      fun h => mem_iUnion.2 ⟨F.μ, h⟩
  -- the other circles stay in the middle halves of the tunnels
  have htun : ∀ x, x ∈ fingerAnnulus F a₀ δ₀ q i κ ν G → x ∉ halfBands F := by
    rintro x (⟨⟨s, θ, hθ, rfl⟩, -⟩ | ⟨p, hp, rfl⟩) h
    · obtain ⟨j, hj, p, hp, e⟩ := mem_iUnion₂.1 h
      refine hj (F.band_disjoint j F.μ p (s, θ)
        ((show |p.2| ≤ 1 / 2 from hp).trans_lt (by norm_num)) ?_ e)
      exact abs_lt.2 ⟨by linarith [(abs_lt.1 (hb s)).1, hθ.1], by linarith [hθ.2]⟩
    · exact P.tunnels p (hspan p hp.1).2 h
  refine FloerAnalysis.mem_regions_of_closure_subset hopen hconn hne (fun x hx hm => ?_)
    fun x hx => ?_
  · have hwave : ∀ (w : ℝ × ℝ) (γ : Circle → S), |w.1| + |w.2| ≤ 1 / 2 → ∀ j, j ≠ F.μ →
        x ∉ range (waveFamily F w γ j) := fun w γ hw j hj ⟨u, hu⟩ => by
      obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      rw [waveFamily_exp w γ hj] at hu
      exact htun x hx (hu ▸ band_mem_halfBands hj ((abs_wave_le w s).trans hw))
    have hμ : x ∈ range (⇑e ∘ low) ∨ x ∈ range (F.core F.μ) := by
      rcases hm with h | h <;> obtain ⟨j, hj⟩ := mem_iUnion.1 h <;>
        rcases eq_or_ne j F.μ with rfl | hjμ
      · exact Or.inl (by simpa [waveFamily_self] using hj)
      · exact absurd hj (hwave v _ hv j hjμ)
      · exact Or.inr hj
      · rw [← waveFamily_core] at hj
        exact absurd hj (hwave 0 _ (by norm_num) j hjμ)
    rcases hx with ⟨hA, hxU⟩ | ⟨p, ⟨hp, h⟩, rfl⟩
    · rcases hμ with h | h
      exacts [(hAoff x hA).1 ((hfix x hxU).1 h), (hAoff x hA).2 h]
    · rw [hfinger p hp, hcore p hp] at hμ
      rcases hμ with e | e <;> rcases h with h | h
      · exact (h.trans_le (min_le_left _ _)).ne e
      · exact ((le_max_left _ _).trans_lt h).ne' e
      · exact (h.trans_le (min_le_right _ _)).ne e
      · exact ((le_max_right _ _).trans_lt h).ne' e
  · by_cases hxU : x ∈ G '' U
    · obtain ⟨p, hp, rfl⟩ := hxU
      by_cases hX : p.1 < min (g p.2) M ∨ max (g p.2) M < p.1
      · exact Or.inl (Or.inr ⟨p, ⟨hp, hX⟩, rfl⟩)
      push Not at hX
      by_cases he : p.1 = g p.2 ∨ p.1 = M
      · exact Or.inr (hcurves _ (he.imp (hfinger p hp).2 (hcore p hp).2))
      -- otherwise a neighbourhood misses the annulus
      push Not at he
      exfalso
      set V : Set (ℝ × ℝ) := U ∩ ({q | min (g q.2) M < q.1} ∩ {q | q.1 < max (g q.2) M})
      have hV : IsOpen V := (isOpen_Ioo.prod isOpen_Ioo).inter
        ((isOpen_lt ((hgc.comp continuous_snd).min continuous_const) continuous_fst).inter
          (isOpen_lt continuous_fst ((hgc.comp continuous_snd).max continuous_const)))
      have hpV : p ∈ V := ⟨hp, lt_of_le_of_ne hX.1 fun e => by
          rcases min_choice (g p.2) M with c | c <;> rw [c] at e
          exacts [he.1 e.symm, he.2 e.symm],
        lt_of_le_of_ne hX.2 fun e => by
          rcases max_choice (g p.2) M with c | c <;> rw [c] at e
          exacts [he.1 e, he.2 e]⟩
      obtain ⟨_, ⟨p', hp', rfl⟩, hy⟩ := mem_closure_iff.1 hx _
        (P.isBand.isOpen_image hV fun q hq' => (hspan q hq'.1).2) ⟨p, hpV, rfl⟩
      rcases hy with ⟨-, h⟩ | ⟨p'', ⟨hp'', h⟩, e⟩
      · exact h ⟨p', hp'.1, rfl⟩
      · rw [P.eq_of_span hq hδ hδ1 hν hν' (hspan p'' hp'').1 (hspan p'' hp'').2
          (hspan p' hp'.1).1 (hspan p' hp'.1).2 e] at h
        rcases h with h | h
        exacts [lt_asymm h hp'.2.1, lt_asymm h hp'.2.2]
    · have hxK : x ∉ G '' K := fun h => hxU (image_mono hKU h)
      have hxA : x ∈ closure (belowCore F κ ν) := by
        refine mem_closure_iff.2 fun V hV hxV => ?_
        obtain ⟨y, ⟨hyV, hyK⟩, hy⟩ := mem_closure_iff.1 hx _ (hV.sdiff hcK) ⟨hxV, hxK⟩
        exact ⟨y, hyV, (hsame y hyK).1 hy⟩
      rcases hAcl hxA with h | h | h
      · exact Or.inl ((hsame x hxK).2 h)
      · exact Or.inr (hcurves x (Or.inl ((hfix x hxU).2 h)))
      · exact Or.inr (hcurves x (Or.inr h))

end IsFingerPush

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
