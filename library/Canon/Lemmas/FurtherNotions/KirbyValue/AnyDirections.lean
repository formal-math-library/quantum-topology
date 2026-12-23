/-
The value of a ribbon diagram of strands does not depend on the directions of the strands.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.SplitLeg
import Canon.Lemmas.FurtherNotions.KirbyValue.Turn
import Canon.Lemmas.Skein.RelativeRibbon.Basic
import Canon.Lemmas.SurgeredRibbon.Translate

/-!
# The value of a diagram of strands and their directions

Two ribbon diagrams with the same points, framings and coupons differ in the directions and colours
of their ribbons only.  If all ribbons have the colour of one strand, both diagrams have the same
value.  The directions of the free ends may differ too, so that the diagrams have different
boundaries.

## Main definitions

* `FurtherNotions.KirbyValue.framedPoints`: the points of a figure with the framing vectors there.
* `FurtherNotions.KirbyValue.commonPoints`: the points at which two diagrams have the same directions or
  opposite ones.

## Main results

* `FurtherNotions.KirbyValue.figure_eq_turnFigure`: one of the diagrams is the other one with some
  ribbons run backwards.
* `FurtherNotions.KirbyValue.arrow_mk_presentedVal_of_framedPoints`: the values of the diagrams.
-/

open CategoryTheory MonoidalCategory RibbonGraphB RibbonGraphB.Diagram Set
open ShortProofs.SurgeryHQFT (straightFigure exists_straightCoupon)
open scoped Topology

universe w v u

noncomputable section

namespace FurtherNotions.KirbyValue

/-- The points of the ribbons of a figure with the framing vectors there. -/
abbrev framedPoints {C : Type u} [Category.{v} C] (F : Figure C) :
    Set ((ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ) :=
  (fun z => (z.1, z.2.2.1)) '' F.1

section

variable {C : Type u} [Category.{v} C]

/-- The framed points of the image of a figure. -/
theorem framedPoints_map (F : Figure C) (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) :
    framedPoints (F.map f) = (fun q => (f q.1, fderiv ℝ f q.1 q.2)) '' framedPoints F := by
  simp only [framedPoints, Figure.map, image_image]

/-- The framed points of a coupon with vertical legs depend on the places of the legs only. -/
theorem framedPoints_straightFigure_subset {P Q P' Q' : Boundary C} (hP : P.IsCentred)
    (hQ : Q.IsCentred) (hP' : P'.IsCentred) (hQ' : Q'.IsCentred)
    (eP : Prod.fst '' P.pts ⊆ Prod.fst '' P'.pts) (eQ : Prod.fst '' Q.pts ⊆ Prod.fst '' Q'.pts)
    {lo hi s t : ℝ} {u u' : Arrow C} : framedPoints (straightFigure P Q lo hi s t u) ⊆
      framedPoints (straightFigure P' Q' lo hi s t u') := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨top, a, ha, k, hk, x, -, y, hy, w, rfl⟩ := (mem_straightFigure_fst_iff hP hQ).1 hz
  obtain ⟨a', ha', e⟩ : a.1 ∈ Prod.fst '' (if top then Q' else P').pts := by
    cases top
    exacts [eP (mem_image_of_mem _ ha), eQ (mem_image_of_mem _ ha)]
  refine ⟨_, (mem_straightFigure_fst_iff hP' hQ').2
    ⟨top, a', ha', k, hk, 1, one_pos, y, hy, w, rfl⟩, ?_⟩
  have h1 : a.2.1 = a'.2.1 := by
    cases top
    exacts [(hP a ha).2.trans (hP' a' ha').2.symm, (hQ a ha).2.trans (hQ' a' ha').2.symm]
  rw [e, h1]

end

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B A' B' : Boundary C}

/-- The points which two diagrams have in common and at which the tangent vectors of the second one
are `σ` times those of the first one. -/
def commonPoints (σ : ℝ) (D : Diagram A B) (D' : Diagram A' B') : Set (ℝ × ℝ × ℝ) :=
  {p | ∃ z ∈ D.figure.1, ∃ z' ∈ D'.figure.1, z.1 = p ∧ z'.1 = p ∧ z'.2.1 = σ • z.2.1}

section Common

variable (D : Diagram A B) (D' : Diagram A' B')

/-- The points with proportional tangent vectors form a closed set. -/
theorem isClosed_commonPoints {σ : ℝ} (hσ : σ ≠ 0) : IsClosed (commonPoints σ D D') := by
  have h0 {A B : Boundary C} (D : Diagram A B) (r : Fin D.graph.ribbons) {s : ℝ}
      (hs : s ∈ Icc (0 : ℝ) 1) : outward (D.graph.dir r) • deriv (D.strand r) s ≠ 0 :=
    smul_ne_zero (outward_ne_zero _) ((D.framing_independent r s hs).ne_zero 0)
  have h1 {A B : Boundary C} (D : Diagram A B) (r : Fin D.graph.ribbons) :
      Continuous fun s => outward (D.graph.dir r) • deriv (D.strand r) s := by
    have h := (D.strand_contDiff r).continuous_deriv (by simp)
    fun_prop
  let u (r : Fin D.graph.ribbons) (s : ℝ) := σ • outward (D.graph.dir r) • deriv (D.strand r) s
  let u' (r : Fin D'.graph.ribbons) (s : ℝ) := outward (D'.graph.dir r) • deriv (D'.strand r) s
  have hu (r) : Continuous (u r) := (h1 D r).const_smul σ
  have hu' (r) : Continuous (u' r) := h1 D' r
  let K (r r') : Set (ℝ × ℝ) := (Icc 0 1 ×ˢ Icc 0 1) ∩ {q | D.strand r q.1 = D'.strand r' q.2 ∧
    ‖u' r' q.2‖ • u r q.1 = ‖u r q.1‖ • u' r' q.2}
  have hK (r r') : IsCompact (K r r') := by
    refine (isCompact_Icc.prod isCompact_Icc).inter_right (IsClosed.and ?_ ?_)
    · exact isClosed_eq ((D.strand_contDiff r).continuous.comp continuous_fst)
        ((D'.strand_contDiff r').continuous.comp continuous_snd)
    · exact isClosed_eq (((hu' r').comp continuous_snd).norm.smul ((hu r).comp continuous_fst))
        (((hu r).comp continuous_fst).norm.smul ((hu' r').comp continuous_snd))
  have h2 : commonPoints σ D D' = ⋃ r, ⋃ r', (fun q => D.strand r q.1) '' K r r' := by
    ext p
    simp only [mem_iUnion]
    constructor
    · rintro ⟨_, ⟨r, s, hs, a, ha, b, -, c, rfl⟩, _, ⟨r', s', hs', a', ha', b', -, c', rfl⟩, rfl, e,
        h⟩
      have h3 : SameRay ℝ (u' r' s') (u r s) := Or.inr (Or.inr ⟨a', a, ha', ha, by
        simpa only [u, u', smul_smul, mul_comm, mul_left_comm] using h⟩)
      exact ⟨r, r', (s, s'), ⟨⟨hs, hs'⟩, e.symm, h3.norm_smul_eq⟩, rfl⟩
    · rintro ⟨r, r', ⟨s, s'⟩, ⟨⟨hs, hs'⟩, e, h⟩, rfl⟩
      refine ⟨_, ⟨r, s, hs, ‖u' r' s'‖, norm_pos_iff.2 (h0 D' r' hs'), 1, one_pos, 0, rfl⟩, _,
        ⟨r', s', hs', ‖u r s‖, norm_pos_iff.2 (smul_ne_zero hσ (h0 D r hs)), 1, one_pos, 0, rfl⟩,
        rfl, e.symm, ?_⟩
      simpa only [u, u', smul_smul, mul_assoc, mul_comm, mul_left_comm] using h.symm
  rw [h2]
  exact isClosed_iUnion_of_finite fun r => isClosed_iUnion_of_finite fun r' =>
    ((hK r r').image ((D.strand_contDiff r).continuous.comp continuous_fst)).isClosed

/-- At no point the directions are both equal and opposite. -/
theorem disjoint_commonPoints : Disjoint (commonPoints (-1) D D') (commonPoints 1 D D') := by
  refine disjoint_left.2 ?_
  rintro p ⟨z, hz, z', hz', rfl, e, h⟩ ⟨y, hy, y', hy', f, f', h'⟩
  obtain ⟨⟨k, hk, h1⟩, -⟩ := D.exists_smul_of_mem_figure hz hy f.symm
  obtain ⟨⟨k', hk', h2⟩, -⟩ := D'.exists_smul_of_mem_figure hz' hy' (e.trans f'.symm)
  rw [h2, h, h1, one_smul, neg_one_smul, smul_neg, neg_eq_iff_add_eq_zero, ← add_smul] at h'
  exact smul_ne_zero (add_pos hk' hk).ne' ((D.linearIndependent_of_mem_figure hz).ne_zero 0) h'

/-- The points at which two diagrams have opposite directions do not depend on their order. -/
theorem commonPoints_comm : commonPoints (-1) D' D = commonPoints (-1) D D' := by
  ext p
  constructor <;>
  · rintro ⟨z, hz, z', hz', e, e', h⟩
    exact ⟨z', hz', z, hz, e', e, by rw [h, neg_one_smul, neg_one_smul, neg_neg]⟩

end Common

variable {D : Diagram A B} {D' : Diagram A' B'}

/-- The framing vectors at a point determine the line of the tangent vectors. -/
theorem exists_eq_smul_of_framedPoints (h : framedPoints D'.figure ⊆ framedPoints D.figure)
    {z z' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ D.figure.1)
    (hz' : z' ∈ D'.figure.1) (e : z.1 = z'.1) : ∃ k : ℝ, k ≠ 0 ∧ z'.2.1 = k • z.2.1 := by
  have h1 (t : ℝ) : ∃ b > (0 : ℝ), ∃ c : ℝ,
      z'.2.2.1 + t • z'.2.1 = b • z.2.2.1 + c • z.2.1 := by
    obtain ⟨y, hy, e1⟩ := h (mem_image_of_mem _ (D'.mem_figure_rescale hz' one_pos one_pos t))
    obtain ⟨e1, e2⟩ := Prod.mk.inj e1
    obtain ⟨-, b, c, hb, e3⟩ := D.exists_smul_of_mem_figure hz hy (e.trans e1.symm)
    exact ⟨b, hb, c, by rw [← e3, e2]; simp only [one_smul]⟩
  obtain ⟨b₀, hb₀, c₀, h2⟩ := h1 0
  obtain ⟨b₁, hb₁, c₁, h3⟩ := h1 1
  rw [zero_smul, add_zero] at h2
  rw [one_smul] at h3
  have h4 : z'.2.1 = (b₁ - b₀) • z.2.2.1 + (c₁ - c₀) • z.2.1 := by
    rw [eq_sub_of_add_eq' h3, h2]
    module
  have h5 : b₁ = b₀ := by
    by_contra hne
    obtain ⟨b, hb, c, h6⟩ := h1 (b₀ / (b₀ - b₁))
    have h7 := (LinearIndependent.pair_iff.1 (D.linearIndependent_of_mem_figure hz)
      (c - c₀ - b₀ / (b₀ - b₁) * (c₁ - c₀)) b ?_).2
    · exact hb.ne' h7
    · have h8 : b₀ + b₀ / (b₀ - b₁) * (b₁ - b₀) = 0 := by
        have := sub_ne_zero.2 (Ne.symm hne)
        field_simp
        ring
      rw [h2, h4] at h6
      have h9 : b • z.2.2.1 + c • z.2.1 = (b₀ + b₀ / (b₀ - b₁) * (b₁ - b₀)) • z.2.2.1 +
          (c₀ + b₀ / (b₀ - b₁) * (c₁ - c₀)) • z.2.1 := by
        rw [← h6]
        module
      rw [h8, zero_smul, zero_add] at h9
      calc _ = (b • z.2.2.1 + c • z.2.1) - (c₀ + b₀ / (b₀ - b₁) * (c₁ - c₀)) • z.2.1 := by module
        _ = 0 := by rw [h9, sub_self]
  rw [h5, sub_self, zero_smul, zero_add] at h4
  refine ⟨c₁ - c₀, fun h6 => (D'.linearIndependent_of_mem_figure hz').ne_zero 0 ?_, h4⟩
  rw [h6, zero_smul] at h4
  exact h4

section Turned

variable {X : C} (hD : IsColoured X D) (hD' : IsColoured X D')
  (h : framedPoints D'.figure = framedPoints D.figure)

include hD hD' h

open Classical in
/-- The points of one diagram are those of the other one, with some tangent vectors reversed. -/
theorem turned_mem_figure {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ D.figure.1) :
    (z.1, if z.1 ∈ commonPoints (-1) D D' then -z.2.1 else z.2.1, z.2.2) ∈ D'.figure.1 := by
  obtain ⟨z', hz', e⟩ : (z.1, z.2.2.1) ∈ framedPoints D'.figure := h ▸ mem_image_of_mem _ hz
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  obtain ⟨k, hk, h1⟩ := exists_eq_smul_of_framedPoints h.subset hz hz' e1.symm
  have h2 := D'.mem_figure_rescale hz' (inv_pos.2 (abs_pos.2 hk)) one_pos 0
  rw [h1, e1, e2, one_smul, zero_smul, add_zero, (hD' _ hz').trans (hD _ hz).symm, smul_smul] at h2
  rcases hk.lt_or_gt with h3 | h3
  · rw [abs_of_neg h3, inv_neg, neg_mul, inv_mul_cancel₀ hk, neg_one_smul] at h2
    rwa [if_pos ⟨z, hz, _, h2, rfl, rfl, (neg_one_smul ℝ _).symm⟩]
  · rw [abs_of_pos h3, inv_mul_cancel₀ hk, one_smul] at h2
    rwa [if_neg fun h4 => (disjoint_commonPoints D D').le_bot
      ⟨h4, z, hz, _, h2, rfl, rfl, (one_smul ℝ _).symm⟩]

/-- Two diagrams of one colour with the same framed points and coupons differ in the directions of
some ribbons. -/
theorem figure_eq_turnFigure (h' : D'.figure.2 = D.figure.2) :
    D'.figure = turnFigure (commonPoints (-1) D D') D.figure := by
  classical
  refine Prod.ext (Set.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩) h'
  · have h1 := turned_mem_figure hD' hD h.symm hz
    rwa [commonPoints_comm] at h1
  · have h1 := turned_mem_figure hD hD' h hz
    dsimp only at h1
    split_ifs at h1
    · rwa [neg_neg] at h1
    · exact h1

/-- At every point the directions are equal or opposite. -/
theorem fst_mem_commonPoints {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ D.figure.1) : z.1 ∈ commonPoints (-1) D D' ∪ commonPoints 1 D D' := by
  classical
  refine or_iff_not_imp_left.2 fun h1 => ⟨z, hz, z, ?_, rfl, rfl, (one_smul ℝ _).symm⟩
  have h2 := turned_mem_figure hD hD' h hz
  rwa [if_neg h1] at h2

end Turned

/-! ### Values -/

/-- Two diagrams between the same boundaries have opposite directions only in the open cube. -/
theorem isPair_commonPoints (D D' : Diagram A B) :
    IsPair (commonPoints (-1) D D') (commonPoints 1 D D') := by
  refine ⟨isClosed_commonPoints D D' (by norm_num), isClosed_commonPoints D D' one_ne_zero,
    disjoint_commonPoints D D', ?_⟩
  rintro _ ⟨z, hz, z', hz', rfl, e, h⟩
  refine (D.mem_openCube_or_vertical_of_mem_figure hz).resolve_right fun ⟨_, h1, _⟩ => ?_
  have key {P : Boundary C} (hz : z ∈ P.cylinder.1) (hz' : z' ∈ P.cylinder.1) : False := by
    obtain ⟨a, ha, t, -, x, hx, y, -, w, rfl⟩ := hz
    obtain ⟨a', ha', t', -, x', hx', y', -, w', rfl⟩ := hz'
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    obtain rfl := P.position_injective _ ha' _ ha (Prod.ext e1 (Prod.mk.inj e2).1)
    have h2 : x' * outward a'.2.2.2 = -1 * (x * outward a'.2.2.2) :=
      congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
    exact mul_ne_zero (add_pos hx' hx).ne' (outward_ne_zero a'.2.2.2) (by linarith)
  obtain ⟨δ, hδ, -, c0, -, c1, -⟩ := D.exists_collar
  obtain ⟨δ', hδ', -, c0', -, c1', -⟩ := D'.exists_collar
  rcases h1 with h1 | h1
  · exact key (c0 z hz (h1.trans_le hδ.le)) (c0' z' hz' (by rw [e, h1]; exact hδ'.le))
  · exact key (c1 z hz (by rw [h1]; linarith)) (c1' z' hz' (by rw [e, h1]; linarith))

/-- Diagrams with the same framed points have their ends over the same points of the square. -/
theorem image_fst_pts_subset (h : framedPoints D'.figure ⊆ framedPoints D.figure) (top : Bool) :
    Prod.fst '' (if top then B' else A').pts ⊆ Prod.fst '' (if top then B else A).pts := by
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨τ, h1⟩ := D'.exists_mem_figure_of_mem_pts top ha
  obtain ⟨z, hz, e⟩ := h (mem_image_of_mem _ h1)
  obtain ⟨e, -⟩ := Prod.mk.inj e
  obtain ⟨a', ha', e', -⟩ := D.exists_mem_pts_of_mem_figure top hz
    (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e)
  have e2 := e'.symm.trans e
  exact ⟨a', ha', Prod.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.1) e2)
    (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e2)⟩

/-- Boundaries over the same points whose colour is its own dual have the same evaluation. -/
theorem evalObj_eq_of_image_fst {X : C} (hX : Xᘁ = X) {P Q : Boundary C}
    (hP : ∀ a ∈ P.pts, a.2.2.1 = X)
    (hQ : ∀ a ∈ Q.pts, a.2.2.1 = X) (h : Prod.fst '' P.pts = Prod.fst '' Q.pts) :
    P.evalObj = Q.evalObj := by
  classical
  have key {P : Boundary C} (hP : ∀ a ∈ P.pts, a.2.2.1 = X) :
      P.evalObj = tensorList (List.replicate (Prod.fst '' P.pts).ncard X) := by
    have h1 : P.pointList.map Boundary.ptObj = List.replicate P.pointList.length X := by
      refine List.eq_replicate_iff.2 ⟨List.length_map _, fun Y hY => ?_⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hY
      rw [Boundary.ptObj, hP a (P.mem_pointList.1 ha), hX, ite_self]
    have h2 : (Prod.fst '' P.pts).ncard = P.pointList.length := by
      rw [InjOn.ncard_image fun a ha b hb e => P.position_injective a ha b hb e,
        show P.pts = ↑P.pointList.toFinset by ext; simp, ncard_coe_finset,
        List.toFinset_card_of_nodup]
      exact P.pairwise_pointList.imp fun {a b} h (e : a = b) => Boundary.Before.irrefl b (e ▸ h)
    rw [Boundary.evalObj, h1, h2]
  rw [key hP, key hQ, h]

section Coupons

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- Coupons with vertical legs over the same points, whose colours are equal as arrows. -/
theorem exists_coupons (hθ : TensorCat.IsRibbon θ) {P Q P' Q' : Boundary C} (hP : P.IsCentred)
    (hQ : Q.IsCentred) (hP' : P'.IsCentred) (hQ' : Q'.IsCentred)
    (eQ : Prod.fst '' Q.pts = Prod.fst '' P.pts) (eP' : Prod.fst '' P'.pts = Prod.fst '' P.pts)
    (eQ' : Prod.fst '' Q'.pts = Prod.fst '' P.pts) {f : P.evalObj ⟶ Q.evalObj}
    {f' : P'.evalObj ⟶ Q'.evalObj} (hf : Arrow.mk f' = Arrow.mk f) :
    ∃ (F : Diagram P Q) (F' : Diagram P' Q'), F.presentedVal hθ hP hQ = f ∧
      F'.presentedVal hθ hP' hQ' = f' ∧ framedPoints F'.figure = framedPoints F.figure ∧
      F'.figure.2 = F.figure.2 ∧
      ∀ X, (∀ a ∈ P.pts, a.2.2.1 = X) → (∀ a ∈ Q.pts, a.2.2.1 = X) → (∀ a ∈ P'.pts, a.2.2.1 = X) →
        (∀ a ∈ Q'.pts, a.2.2.1 = X) → IsColoured X F ∧ IsColoured X F' := by
  obtain ⟨δ, ⟨hδ, hδ'⟩, h1⟩ : ∃ δ ∈ Ioo (0 : ℝ) (1 / 2), ∀ p ∈ Prod.fst '' P.pts,
      p.2 ∈ Ioo δ (1 - δ) := by
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p ∈ Prod.fst '' P.pts, p.2 ∈ Ioo δ (1 - δ) := by
      refine (P.finite.image _).eventually_all.2 ?_
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨-, h2, h3⟩ := P.mem_openSquare a ha
      filter_upwards [Ioo_mem_nhdsGT h2, Ioo_mem_nhdsGT (sub_pos.2 h3)] with δ h4 h5
      exact ⟨h4.2, by linarith [h5.2]⟩
    exact (Filter.Eventually.and (Ioo_mem_nhdsGT (by norm_num)) h1).exists
  have key {P₁ Q₁ : Boundary C} (hP₁ : P₁.IsCentred) (hQ₁ : Q₁.IsCentred)
      (e : Prod.fst '' P₁.pts = Prod.fst '' P.pts) (e' : Prod.fst '' Q₁.pts = Prod.fst '' P.pts)
      (f : P₁.evalObj ⟶ Q₁.evalObj) : ∃ F : Diagram P₁ Q₁, F.presentedVal hθ hP₁ hQ₁ = f ∧
        F.figure = straightFigure P₁ Q₁ δ (1 - δ) (1 / 3) (2 / 3) (Arrow.mk f) :=
    exists_straightCoupon hθ hP₁ hQ₁ hδ (by linarith) (by linarith)
      (fun a ha => h1 _ (e ▸ mem_image_of_mem _ ha)) (fun a ha => h1 _ (e' ▸ mem_image_of_mem _ ha))
      (by norm_num) (by norm_num) (by norm_num) f
  have colour {P₁ Q₁ : Boundary C} (hP₁ : P₁.IsCentred) (hQ₁ : Q₁.IsCentred) {X : C}
      (c : ∀ a ∈ P₁.pts, a.2.2.1 = X) (c' : ∀ a ∈ Q₁.pts, a.2.2.1 = X) {F : Diagram P₁ Q₁}
      {f : Arrow C} (hF : F.figure = straightFigure P₁ Q₁ δ (1 - δ) (1 / 3) (2 / 3) f) :
      IsColoured X F := fun z hz => by
    rw [hF] at hz
    obtain ⟨top, a, ha, -, -, -, -, -, -, -, rfl⟩ := (mem_straightFigure_fst_iff hP₁ hQ₁).1 hz
    cases top
    exacts [c a ha, c' a ha]
  obtain ⟨F, hF, hF'⟩ := key hP hQ rfl eQ f
  obtain ⟨F', h2, h3⟩ := key hP' hQ' eP' eQ' f'
  refine ⟨F, F', hF, h2, ?_, ?_, fun X c1 c2 c3 c4 =>
    ⟨colour hP hQ c1 c2 hF', colour hP' hQ' c3 c4 h3⟩⟩
  · rw [hF', h3]
    exact (framedPoints_straightFigure_subset hP' hQ' hP hQ eP'.subset
      (eQ'.trans eQ.symm).subset).antisymm (framedPoints_straightFigure_subset hP hQ hP' hQ'
        eP'.symm.subset (eQ.trans eQ'.symm).subset)
  · rw [hF', h3, hf]
    simp [straightFigure, Prod.snd_iSup]

end Coupons

section Strand

open Kirby Kirby.KirbyTangleCat FurtherNotions.KirbyPlug FurtherNotions.KirbyPlug.Enlargement

attribute [local instance] rightRigidCategory Kirby.KirbyTangleCat.strandPairing

variable {E : Enlargement.{w} kirbyRings} {A B A' B' : Boundary E.Obj} {D : Diagram A B}
  {D' : Diagram A' B'} (hD : IsColoured ⟨strand⟩ D) (hD' : IsColoured ⟨strand⟩ D')
  (h : framedPoints D'.figure = framedPoints D.figure) (h' : D'.figure.2 = D.figure.2)

include hD hD' h h'

/-- **The value of a diagram of strands does not depend on the directions** of its ribbons, also if
these have free ends and the boundaries are different. -/
theorem arrow_mk_presentedVal_of_framedPoints (hA : A.IsCentred) (hB : B.IsCentred)
    (hA' : A'.IsCentred) (hB' : B'.IsCentred) :
    Arrow.mk (D'.presentedVal (E.isRibbon_twistIso isRibbon_twist) hA' hB') =
      Arrow.mk (D.presentedVal (E.isRibbon_twistIso isRibbon_twist) hA hB) := by
  have c {P Q : Boundary E.Obj} {F : Diagram P Q} (hF : IsColoured ⟨strand⟩ F) (top : Bool) :
      ∀ a ∈ (if top then Q else P).pts, a.2.2.1 = ⟨strand⟩ := fun a ha => by
    obtain ⟨τ, h1⟩ := F.exists_mem_figure_of_mem_pts top ha
    exact hF _ h1
  have e (top : Bool) : Prod.fst '' (if top then B' else A').pts =
      Prod.fst '' (if top then B else A).pts :=
    (image_fst_pts_subset h.subset top).antisymm (image_fst_pts_subset h.symm.subset top)
  have eA : A'.evalObj = A.evalObj :=
    evalObj_eq_of_image_fst rfl (c hD' false) (c hD false) (e false)
  have eB : B'.evalObj = B.evalObj := evalObj_eq_of_image_fst rfl (c hD' true) (c hD true) (e true)
  obtain ⟨S, S', hS, hS', s1, s2, s3⟩ := exists_coupons (E.isRibbon_twistIso isRibbon_twist) hA' hA
    hA' hA' (e false).symm rfl rfl (f := eqToHom eA) (f' := 𝟙 _) (arrow_mk_eqToHom eA).symm
  obtain ⟨T, T', hT, hT', t1, t2, t3⟩ := exists_coupons (E.isRibbon_twistIso isRibbon_twist) hB hB'
    hB' hB' (e true) (e true) (e true) (f := eqToHom eB.symm) (f' := 𝟙 _)
    ((congrArg (fun X => Arrow.mk (𝟙 X)) eB).trans (arrow_mk_eqToHom eB.symm).symm)
  obtain ⟨s3, s4⟩ := s3 _ (c hD' false) (c hD false) (c hD' false) (c hD' false)
  obtain ⟨t3, t4⟩ := t3 _ (c hD true) (c hD' true) (c hD' true) (c hD' true)
  obtain ⟨H₁, h1⟩ := S.exists_isStack D
  obtain ⟨H, h2⟩ := H₁.exists_isStack T
  obtain ⟨H₁', h1'⟩ := S'.exists_isStack D'
  obtain ⟨H', h2'⟩ := H₁'.exists_isStack T'
  have stack {P Q R P' Q' R' : Boundary E.Obj} {F : Diagram P Q} {G : Diagram Q R} {K : Diagram P R}
      {F' : Diagram P' Q'} {G' : Diagram Q' R'} {K' : Diagram P' R'} (hK : F.IsStack G K)
      (hK' : F'.IsStack G' K') (f1 : framedPoints F'.figure = framedPoints F.figure)
      (f2 : F'.figure.2 = F.figure.2) (g1 : framedPoints G'.figure = framedPoints G.figure)
      (g2 : G'.figure.2 = G.figure.2) :
      framedPoints K'.figure = framedPoints K.figure ∧ K'.figure.2 = K.figure.2 := by
    constructor
    · rw [framedPoints, framedPoints, hK.1, hK'.1, image_union, image_union]
      exact congrArg₂ (· ∪ ·)
        ((framedPoints_map _ _).trans ((congrArg _ f1).trans (framedPoints_map _ _).symm))
        ((framedPoints_map _ _).trans ((congrArg _ g1).trans (framedPoints_map _ _).symm))
    · rw [hK.2, hK'.2, Figure.map, Figure.map, Figure.map, Figure.map, f2, g2]
  have colour {P Q R : Boundary E.Obj} {F : Diagram P Q} {G : Diagram Q R} {K : Diagram P R}
      (hK : F.IsStack G K) (hF : IsColoured ⟨strand⟩ F) (hG : IsColoured ⟨strand⟩ G) :
      IsColoured ⟨strand⟩ K := fun z hz => by
    rw [hK.1] at hz
    obtain ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ := hz
    exacts [hF y hy, hG y hy]
  have h3 := stack h1 h1' s1 s2 h h'
  have h4 := stack h2 h2' h3.1 h3.2 t1 t2
  have key : H'.presentedVal (E.isRibbon_twistIso isRibbon_twist) hA' hB' =
      H.presentedVal (E.isRibbon_twistIso isRibbon_twist) hA' hB' := by
    have c1 := colour h2 (colour h1 s3 hD) t3
    have c2 := colour h2' (colour h1' s4 hD') t4
    exact presentedVal_eq_of_turnFigure ⟨c1, fun _ => fst_mem_commonPoints c1 c2 h4.1⟩
      (isPair_commonPoints H H') (figure_eq_turnFigure c1 c2 h4.1 h4.2) hA' hB'
  rw [h2.presentedVal_eq _ hA' hB hB', h1.presentedVal_eq _ hA' hA hB,
    h2'.presentedVal_eq _ hA' hB' hB', h1'.presentedVal_eq _ hA' hA' hB', hS, hS', hT, hT',
    Category.id_comp, Category.comp_id, Category.assoc] at key
  exact (Arrow.mk_eq_mk_iff _ _).2 ⟨eA, eB, key⟩

end Strand

end FurtherNotions.KirbyValue

end
