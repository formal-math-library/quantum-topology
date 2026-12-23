/-
A modelled piece is collared by two parallel sheets.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.MeetsEdge
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.Product
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.Reach
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.Split
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.CanSplit
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Combine
import Canon.Lemmas.FloerLinks.Detection.Refinement.Exact
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Width

/-!
# Collars of a region

A collar step on the side of `a` splits products off the region by the parallel sheet of that sign
and leaves one region modelling a twin; what it does to a sampled layout is recorded as passing
from a property `I` to a property `J`.  Two steps, one for each sign, collar the region.  A step
exists when parallel sheets can be placed, in a refined lattice, with the passage from `I` to `J`
for fine samplings at a region showing the far side of the sheet, given the children and the slabs,
as the regions on the near side are products.

## Main definitions

* `FloerLinks.Lattice.CollarStep`, `FloerLinks.Lattice.CollarPlaced`

## Main results

* `FloerLinks.Lattice.canBeCollared_of_steps`: two steps collar.
* `FloerLinks.Lattice.collarStep`: a step from a placed parallel sheet.
-/

noncomputable section

open Set Filter Topology Canon.Sutured Grid.Cubical
open Canon (SphereThree)
open FloerLinks.Detection (scaled)
open FloerLinks.Detection.Collar (collarSheet IsNarrow IsVertical exists_isNarrow
  exists_isVertical)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

/-- A twin of a twin is a twin. -/
theorem IsTwin.trans {P Q R : Piece SphereThree} (h : IsTwin P Q) (h' : IsTwin Q R) :
    IsTwin P R :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, fun x hx =>
    have hx' : x ∈ Q.edge := h.edge_eq.symm ▸ hx
    ⟨(h'.2.2 x hx').1.trans (h.2.2 x hx).1, (h'.2.2 x hx').2.trans (h.2.2 x hx).2⟩⟩

/-- **Products persist** when sheets are added in another region. -/
theorem IsProductRegion.persist {N M : ℕ} {L L' : Layout} {c₀ c : Vertex} (hN : 0 < N)
    (hreg : L.IsRegular) (hext : L.IsExtension L' M c₀)
    (hc : ¬SameRegion L.sheets c₀ (coarseCube M c)) (h : IsProductRegion N L (coarseCube M c)) :
    IsProductRegion (N * M) L' c := by
  obtain ⟨κ, hκ, hκ₁, hA⟩ := h
  have hM : (1 : ℝ) ≤ M := by exact_mod_cast hext.pos
  have hpos : 0 < κ / M := div_pos hκ (by linarith)
  have hmul : κ / M * M ≤ 1 := by rw [div_mul_cancel₀ _ (by linarith)]; exact hκ₁
  exact ⟨_, mul_pos hpos (by linarith), hmul,
    (hA.shrink hN hpos (div_le_self hκ.le hM) hκ₁).refine hext hreg.acute hpos hmul hc⟩

/-- One collar: products are split off the region, one region is left that models a twin, and if
the layout has the property `I` then the new one has the property `J` there. -/
def CollarStep (I J : Layout → Set Vertex → Vertex → Prop) : Prop :=
  ∀ (P : Piece SphereThree) (N : ℕ) (κ : ℝ) (L : Layout) (c₀ : Vertex)
    (e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree), 0 < N → P.IsTaut → P.HasEdgeSutures →
      P.filled = ∅ → L.IsRegular → IsModel N κ L c₀ P e →
        ∃ M L' c₁, L.IsExtension L' M c₀ ∧ L'.IsRegular ∧ (L.IsBalanced → L'.IsBalanced) ∧
          SameRegion L.sheets c₀ (coarseCube M c₁) ∧
          (∃ P₁ κ' e', IsTwin P P₁ ∧ IsModel (N * M) κ' L' c₁ P₁ e') ∧
          (∀ c, SameRegion L.sheets c₀ (coarseCube M c) → ¬SameRegion L'.sheets c₁ c →
            IsProductRegion (N * M) L' c) ∧
          ∀ K, c₀ ∉ K → I L K c₀ → J L' ({c | coarseCube M c ∈ K} ∪
            {c | SameRegion L.sheets c₀ (coarseCube M c) ∧ ¬SameRegion L'.sheets c₁ c}) c₁

/-- **Two steps collar a region.** -/
theorem canBeCollared_of_steps {J : Layout → Set Vertex → Vertex → Prop}
    (h₁ : CollarStep (fun L K _ => L.IsSampled K) J)
    (h₂ : CollarStep J fun L K c₁ => ∃ S next, L.IsCollaredAt S next c₁ ∧ L.IsSampledAt K S next) :
    CanBeCollared := by
  intro P N κ L c₀ e hN ht hE hf hreg hm
  obtain ⟨M, L₁, c₁, hext, hreg₁, hbal, hc₁, ⟨P₁, κ₁, e₁, htw, hm₁⟩, hprod, hIJ⟩ :=
    h₁ P N κ L c₀ e hN ht hE hf hreg hm
  obtain ⟨M₂, L₂, c₂, hext₂, hreg₂, hbal₂, hc₂, ⟨P₂, κ₂, e₂, htw₂, hm₂⟩, hprod₂, hIJ₂⟩ :=
    h₂ P₁ (N * M) κ₁ L₁ c₁ e₁ (Nat.mul_pos hN hext.pos) (htw.isTaut ht) (htw.hasEdgeSutures hE)
      (htw.2.1.trans hf) hreg₁ hm₁
  have hmem : SameRegion L.sheets c₀ (coarseCube (M * M₂) c₂) := by
    rw [← coarseCube_coarseCube]
    exact hc₁.trans (hext.sameRegion_coarse hc₂)
  refine ⟨M * M₂, L₂, c₂, hext.trans hext₂ hc₁, hreg₂, fun hb => hbal₂ (hbal hb), hmem,
    ⟨P₂, κ₂, e₂, htw.trans htw₂, by rwa [← mul_assoc]⟩, fun c hc hne => ?_, fun K hK hs => ?_⟩
  · rw [← coarseCube_coarseCube] at hc
    rw [← mul_assoc]
    by_cases h : SameRegion L₁.sheets c₁ (coarseCube M₂ c)
    · exact hprod₂ c h hne
    · exact (hprod _ hc h).persist (Nat.mul_pos hN hext.pos) hreg₁ hext₂ h
  · obtain ⟨S₀, next₀, hat⟩ := id hs
    have hnot : c₁ ∉ {c | coarseCube M c ∈ K} ∪
        {c | SameRegion L.sheets c₀ (coarseCube M c) ∧ ¬SameRegion L₁.sheets c₁ c} := by
      rintro (h | h)
      · exact hK (hat.regions _ _ hc₁.symm h)
      · exact h.2 .refl
    suffices he : {c | coarseCube (M * M₂) c ∈ K} ∪
        {c | SameRegion L.sheets c₀ (coarseCube (M * M₂) c) ∧ ¬SameRegion L₂.sheets c₂ c} =
      {c | coarseCube M₂ c ∈ {c | coarseCube M c ∈ K} ∪
          {c | SameRegion L.sheets c₀ (coarseCube M c) ∧ ¬SameRegion L₁.sheets c₁ c}} ∪
        {c | SameRegion L₁.sheets c₁ (coarseCube M₂ c) ∧ ¬SameRegion L₂.sheets c₂ c} from
      he ▸ hIJ₂ _ hnot (hIJ K hK hs)
    ext c
    simp only [mem_union, mem_ofPred_eq, ← coarseCube_coarseCube]
    constructor
    · rintro (h | ⟨h, hne⟩)
      · exact .inl (.inl h)
      · by_cases h' : SameRegion L₁.sheets c₁ (coarseCube M₂ c)
        exacts [.inr ⟨h', hne⟩, .inl (.inr ⟨h, h'⟩)]
    · rintro ((h | ⟨h, h'⟩) | ⟨h, hne⟩)
      exacts [.inl h, .inr ⟨h, fun hc => h' (hc₂.trans (hext₂.sameRegion_coarse hc))⟩,
        .inr ⟨hc₁.trans (hext.sameRegion_coarse h), hne⟩]

/-- Parallel sheets of the sign `a`, as low as wanted, of twins of a modelled piece can be placed
in a refined lattice so that fine samplings pass from `I` to `J` at a region off the slab with a
point of the far side of the sheet. -/
def CollarPlaced (a : ℝ) (I J : Layout → Set Vertex → Vertex → Prop) : Prop :=
  ∀ (P : Piece SphereThree) (N : ℕ) (κ : ℝ) (L : Layout) (c₀ : Vertex)
    (e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree), 0 < N → P.IsTaut → P.HasEdgeSutures →
      P.filled = ∅ → L.IsRegular → IsModel N κ L c₀ P e →
        ∀ b : Piece SphereThree → ℝ, (∀ Q, 0 < b Q) →
          ∃ k P₂ η κ' e' g, 0 < k ∧ IsTwin P P₂ ∧ η ∈ Ioo 0 (b P₂) ∧
            IsPlacedSheet (N * k) κ' (L.refined k) (scaled k c₀) P₂ (collarSheet P₂ a η) e' g ∧
            HoldsForFineSamplings (N * k) (L.refined k) (scaled k c₀) g fun M R δ l =>
              let slab := slabCubes (N * k) M (L.refined k) (scaled k c₀) g R δ l
              let L' := (L.refined k).split M slab (sheetAbove (N * k) M g l)
              ∀ c₁, SameRegion L.sheets c₀ (coarseCube (k * M) c₁) → c₁ ∉ slab →
                (∃ κ₁ ∈ Ioc (0 : ℝ) 1, ∃ y ∈ roundedPart (N * k * M) κ₁ L'.sheets c₁,
                  (0 < (g y).im ↔ a < 0)) →
                ∀ K, c₀ ∉ K → I L K c₀ → J L' ({c | coarseCube (k * M) c ∈ K} ∪
                  {c | SameRegion L.sheets c₀ (coarseCube (k * M) c) ∧
                    ¬SameRegion L'.sheets c₁ c}) c₁

/-- A parallel sheet never takes the value `-1`. -/
theorem collarSheet_ne_neg_one {P : Piece SphereThree} {a η : ℝ} (x : SphereThree) :
    collarSheet P a η x ≠ -1 := fun h => by
  have h' : (collarSheet P a η x).re = -1 := by simp [h]
  rw [collarSheet, Detection.Collar.turn_re, Detection.Collar.gauge] at h'
  have hd : (0 : ℝ) < 1 + 4 * Detection.Collar.dist P a η x ^ 2 := by positivity
  field_simp at h'
  nlinarith

/-- A region with a child beyond a parallel sheet shows the far side. -/
theorem exists_far_point {P P' : Piece SphereThree} {a η ε κ : ℝ} {N : ℕ} {L : Layout} {c : Vertex}
    {g : Space → ℂ} {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree}
    (hkeep : ∀ x, 0 < P.cutHeight (collarSheet P a η) ε x → ∀ y, Canon.toSphereThree y = e x →
      (0 < (g y).im ↔ 0 < (collarSheet P a η x).im))
    (hchild : P.IsChildOfWidth (collarSheet P a η) ε P')
    (hfar : ∃ x ∈ P'.side, 0 < Detection.Collar.dist P a η x) (hm : IsModel N κ L c P' e) :
    ∃ y ∈ roundedPart N κ L.sheets c, (0 < (g y).im ↔ a < 0) := by
  obtain ⟨x, hx, hxd⟩ := hfar
  have hopen : IsOpen {z | 0 < Detection.Collar.dist P a η z} :=
    isOpen_lt continuous_const Detection.Collar.contMDiff_dist.continuous
  -- an inner point of the child beyond the sheet
  obtain ⟨z, hz, hzd⟩ : ∃ z, 0 < P'.height z ∧ 0 < Detection.Collar.dist P a η z := by
    rcases (show 0 ≤ P'.height x from hx).lt_or_eq with h | h
    · exact ⟨x, h, hxd⟩
    by_contra! hnone
    have hmax : IsLocalMin (fun z => -P'.height z) x := by
      filter_upwards [hopen.mem_nhds hxd] with z (hz : 0 < Detection.Collar.dist P a η z)
      exact neg_le_neg (h ▸ not_lt.1 fun h' => hz.not_ge (hnone z h'))
    exact P'.isCompactSide.regular x h.symm
      (neg_eq_zero.1 (mfderiv_neg.symm.trans hmax.mfderiv_eq_zero))
  obtain ⟨hw, ⟨x₀, -, hs⟩, -⟩ := hchild
  have hside : P'.side ⊆ {z | 0 ≤ P.cutHeight (collarSheet P a η) ε z} :=
    hs ▸ connectedComponentIn_subset _ _
  have hcut : 0 < P.cutHeight (collarSheet P a η) ε z := by
    have hint := (hw.2 ε ⟨hw.1, le_rfl⟩).1.interior_eq
    have : z ∈ interior {z | 0 ≤ P.cutHeight (collarSheet P a η) ε z} :=
      interior_maximal (fun y (hy : 0 < P'.height y) => hside hy.le)
        (isOpen_lt continuous_const P'.continuous_height) hz
    rwa [hint] at this
  -- the rounding has points near its image
  set U := {z | 0 < P.cutHeight (collarSheet P a η) ε z ∧ 0 < Detection.Collar.dist P a η z}
  have hU : IsOpen (e '' U) := e.toHomeomorph.isOpenMap _
    (((hw.2 ε ⟨hw.1, le_rfl⟩).1.isOpen_pos).inter hopen)
  have hmem : e z ∈ roundedSide N κ L.sheets c := hm.side ▸ mem_image_of_mem e hz.le
  obtain ⟨_, ⟨z', ⟨hz'c, hz'd⟩, rfl⟩, y, hy, hye⟩ :=
    mem_closure_iff.1 hmem _ hU (mem_image_of_mem e ⟨hcut, hzd⟩)
  have him := hkeep z' hz'c y hye
  rw [collarSheet, Detection.Collar.turn_im] at him
  have hl : 0 < Detection.Collar.lift (Detection.Collar.dist P a η z') := by
    rw [Detection.Collar.lift]; positivity
  refine ⟨y, hy, him.trans ?_⟩
  rw [neg_pos]
  exact mul_neg_iff.trans ⟨fun h => h.elim (fun h => absurd h.2 hl.not_gt) And.left,
    fun h => .inr ⟨h, hl⟩⟩

/-- **A collar step from a placed parallel sheet.** -/
theorem collarStep {a : ℝ} (ha : a ^ 2 = 1) {I J : Layout → Set Vertex → Vertex → Prop}
    (hchild : ChildrenModelled) (hslab : SlabIsProduct)
    (hplace : CollarPlaced a I J) : CollarStep I J := by
  intro P N κ L c₀ e hN ht hE hf hreg hm
  choose δ hδ using fun Q : Piece SphereThree => exists_isNarrow Q
  choose Φ ρ hΦ using fun Q : Piece SphereThree => exists_isVertical Q
  obtain ⟨k, P₂, η, κ', e', g, hk, htw, hη, hg, hJ⟩ := hplace P N κ L c₀ e hN ht hE hf hreg hm
    (fun Q => min (δ Q) (ρ Q)) fun Q => lt_min (hδ Q).pos (hΦ Q).pos
  have hηδ : η ≤ δ P₂ := (hη.2.trans_le (min_le_left _ _)).le
  have hηρ : η < ρ P₂ := hη.2.trans_le (min_le_right _ _)
  have hf₂ : P₂.filled = ∅ := htw.2.1.trans hf
  have hE₂ := htw.hasEdgeSutures hE
  have hsheet := (hδ P₂).isSheet ha hη.1 hηδ hf₂
  obtain ⟨r, hr, hev⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1
    ((hΦ P₂).eventually_isProductRegion ha hη.1 hηρ)
  obtain ⟨ε, hεle, hadm⟩ := hsheet.exists_isAdmissibleWidth
    (lt_min (half_pos hr) (lt_min (half_pos (hδ P₂).pos) one_pos))
  have hεr : ε < r := (hεle.trans (min_le_left _ _)).trans_lt (half_lt_self hr)
  have hεδ : ε < δ P₂ := ((hεle.trans (min_le_right _ _)).trans (min_le_left _ _)).trans_lt
    (half_lt_self (hδ P₂).pos)
  have hε1 : ε ≤ 1 := (hεle.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hreg₁ : (L.refined k).IsRegular := hreg.refine hk (Layout.mem_refined hk)
    fun _ _ _ h => (Layout.refined_keep hk h).1
  have hi : IsInsertable P₂ (collarSheet P₂ a η) ε (N * k) κ' (L.refined k) (scaled k c₀) e' g :=
    ⟨Nat.mul_pos hN hk, htw.isTaut ht, hE₂, hf₂, hsheet, Detection.Collar.meetsEdge (hΦ P₂) ha hη.1
        hηρ hE₂,
      Detection.Collar.hasReachingRim ha, hadm, hreg₁, hg⟩
  obtain ⟨M, R, d, l, -, hgood, ⟨⟨κ₁, e₁, hc, honto, hkeep⟩, hprod⟩, hsam⟩ :=
    (((hchild _ _ _ _ _ _ _ _ _ hi).and (hslab _ _ _ _ _ _ _ _ _ hi)).and hJ).exists_sampling hi 0
  set slab := slabCubes (N * k) M (L.refined k) (scaled k c₀) g R d l
  set L' := (L.refined k).split M slab (sheetAbove (N * k) M g l)
  have hcs : coarseCube k (scaled k c₀) = c₀ :=
    (Detection.coarseCube_scaled hk c₀).1
  have hiff : ∀ c, SameRegion (L.refined k).sheets (scaled k c₀) (coarseCube M c) ↔
      SameRegion L.sheets c₀ (coarseCube (k * M) c) := fun c => by
    rw [Layout.sameRegion_refined_iff hk, hcs, coarseCube_coarseCube]
  obtain ⟨c₁, hc₁, hc₁s, ⟨P₁, e₂, htw₁, hm₁⟩, ⟨P', hP', hfar, hm'⟩, hothers⟩ :=
    exists_remainder_of_split (F := (slab : Set Vertex))
      (R := {c | SameRegion (L.refined k).sheets (scaled k c₀) (coarseCube M c)}) (hδ P₂) ha hη.1
      hηδ hadm.1 hεδ hε1 hf₂ (hgood.isRegular hreg₁).acute
      (fun P' hP' hx c => hev ⟨hadm.1, hεr⟩ P' hP' hx _ _ _ c e₁)
      (fun c hc₀ hcs => hc c hc₀ hcs) (fun x hx => honto x hx) fun c _ hcs => hprod c hcs
  obtain ⟨y, hy, hyim⟩ :=
    exists_far_point (hkeep fun x _ => collarSheet_ne_neg_one x) hP' hfar hm'
  refine ⟨k * M, L', c₁, (isExtension_refined hk).trans hgood.isExtension (by rw [hcs]; exact
      .refl),
    hgood.isRegular hreg₁, fun hb => hgood.isBalanced (hb.refined hk), (hiff c₁).1 hc₁, ?_,
    fun c hc₀ hne => ?_, hsam c₁ ((hiff c₁).1 hc₁) hc₁s ⟨κ₁, ⟨hm'.pos, hm'.le_one⟩, y, hy, hyim⟩⟩
  · exact ⟨P₁, κ₁, e₂, htw.trans htw₁, by rwa [← mul_assoc]⟩
  · rw [← mul_assoc]
    exact hothers c ((hiff c).2 hc₀) hne

/-- **A modelled piece can be collared.** -/
theorem canBeCollared {J : Layout → Set Vertex → Vertex → Prop} (hchild : ChildrenModelled)
    (hslab : SlabIsProduct)
    (hplace₁ : CollarPlaced 1 (fun L K _ => L.IsSampled K) J)
    (hplace₂ : CollarPlaced (-1) J
      fun L K c₁ => ∃ S next, L.IsCollaredAt S next c₁ ∧ L.IsSampledAt K S next) :
    CanBeCollared :=
  canBeCollared_of_steps (collarStep (by norm_num) hchild hslab hplace₁)
    (collarStep (by norm_num) hchild hslab hplace₂)

end FloerLinks.Lattice

end
