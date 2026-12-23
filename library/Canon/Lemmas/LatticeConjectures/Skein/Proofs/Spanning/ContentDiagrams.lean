/-
Data outside boxes that lie in further disjoint boxes as diagrams in these boxes.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Box.Outer
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.Core
import Canon.Lemmas.RibbonGraph.Assembly
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Data outside boxes as diagrams in content boxes

When data outside boxes fall apart into parts in disjoint content boxes, with upright squares in
their open cubes and with free bases that run vertically into their tops at the points of given
boundaries, the parts are diagrams from nothing to these boundaries, and the figure of the data
is the join of the images of their figures.

## Main definitions

* `LatticeConjectures.Skein.IsContentData`: data that fall apart in this way.

## Main results

* `LatticeConjectures.Skein.IsContentData.exists_diagrams`: they are diagrams in the boxes.
-/

open CategoryTheory MonoidalCategory Set Filter Function RibbonGraphB
open scoped ContDiff Topology

universe v u w

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {ι : Type}
  {V : Type w}

/-- Data outside the boxes `σ j` that fall apart into parts in the content boxes `τ v`: upright
squares in the open cubes, ribbons in the open cubes away from their free bases, and free bases
that enter the tops vertically at the points of the boundaries `B v`, with the framings of these
scaled by `c v`. -/
structure IsContentData (σ : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (A A' : ι → Boundary C)
    (τ : V → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (B : V → Boundary C) (c : V → ℝ) (P : Shape C) : Prop where
  outer : IsOuter σ A A' P
  box : ∀ v, IsPositiveMap (τ v) univ
  disjoint : Pairwise fun v v' => Disjoint (range (τ v)) (range (τ v'))
  scale_pos : ∀ v, 0 < c v
  square : ∀ k, ∃ v, ∃ w : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ w ∧ ∀ q ∈ unitSquare,
    w q ∈ openCube ∧ P.plaque k q = τ v (w q) ∧ 0 < (fderiv ℝ w q (0, 1)).2.2
  inside : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (∀ e, P.graph.IsFree (r, e) → s ≠ level e) →
    ∃ v, P.strand r s ∈ τ v '' openCube
  ends : ∀ b, P.graph.IsFree b → ∃ v, ∃ a ∈ (B v).pts, P.colouring.ribbon b.1 = a.2.2.1 ∧
    a.2.2.2 = P.graph.upward b true ∧ P.strand b.1 (level b.2) = τ v (facePoint true a.1) ∧
    ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] (level b.2), ∃ z : ℝ,
      P.strand b.1 s = τ v (a.1.1, a.1.2, z) ∧
        P.framing b.1 s = c v • fderiv ℝ (τ v) (a.1.1, a.1.2, z) (a.2.1.1, a.2.1.2, 0)
  covered : ∀ v, ∀ a ∈ (B v).pts, ∃ b, P.graph.IsFree b ∧
    P.strand b.1 (level b.2) = τ v (facePoint true a.1)

namespace IsContentData

variable {σ : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {A A' : ι → Boundary C}
  {τ : V → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {B : V → Boundary C} {c : V → ℝ} {P : Shape C}
  (h : IsContentData σ A A' τ B c P)
include h

/-- A content box is smooth. -/
theorem contDiff_box (v : V) : ContDiff ℝ ∞ (τ v) :=
  contDiffOn_univ.1 (h.box v).contDiffOn

/-- A content box is injective. -/
theorem injective_box (v : V) : Function.Injective (τ v) :=
  fun _ _ he => (h.box v).injOn (mem_univ _) (mem_univ _) he

/-- The differential of a content box is injective. -/
theorem injective_fderiv (v : V) (x : ℝ × ℝ × ℝ) : Function.Injective (fderiv ℝ (τ v) x) :=
  injective_of_det3_pos _ ((h.box v).det_pos x (mem_univ _))

/-- A point lies in one content box. -/
theorem eq_of_mem_range {v v' : V} {x : ℝ × ℝ × ℝ} (hv : x ∈ range (τ v))
    (hv' : x ∈ range (τ v')) : v = v' :=
  by_contra fun hne => disjoint_left.1 (h.disjoint hne) hv hv'

/-- Every point of a ribbon lies in a content box. -/
theorem exists_mem_range (r : Fin P.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ v, P.strand r s ∈ range (τ v) := by
  by_cases hfree : ∀ e, P.graph.IsFree (r, e) → s ≠ level e
  · obtain ⟨v, hv⟩ := h.inside r s hs hfree
    exact ⟨v, image_subset_range _ _ hv⟩
  · push Not at hfree
    obtain ⟨e, he, rfl⟩ := hfree
    obtain ⟨v, a, -, -, -, hv, -⟩ := h.ends (r, e) he
    exact ⟨v, hv ▸ mem_range_self _⟩

/-- A ribbon lies in one content box. -/
theorem exists_owner (r : Fin P.graph.ribbons) :
    ∃ v, ∀ s ∈ Icc (0 : ℝ) 1, P.strand r s ∈ range (τ v) := by
  obtain ⟨v, hv⟩ := h.exists_mem_range r (left_mem_Icc.2 zero_le_one)
  refine ⟨v, fun s hs => ?_⟩
  have hopen : ∀ v, IsOpen (range (τ v)) := fun v => by
    rw [← image_univ]
    exact (h.box v).isOpen_image isOpen_univ isOpen_univ Subset.rfl
  have hcont := (h.outer.strand_contDiff r).continuous
  refine isPreconnected_Icc.subset_left_of_subset_union
    ((hopen v).preimage hcont)
    ((isOpen_iUnion fun v' => isOpen_iUnion fun (_ : v' ≠ v) => hopen v').preimage hcont)
    ?_ ?_ ⟨0, left_mem_Icc.2 zero_le_one, hv⟩ hs
  · refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨v', hne, hv'⟩ := mem_iUnion₂.1 hx'
    exact hne (h.eq_of_mem_range hv' hx)
  · intro x hx
    obtain ⟨v', hv'⟩ := h.exists_mem_range r hx
    by_cases he : v' = v
    · exact Or.inl (he ▸ hv')
    · exact Or.inr (mem_iUnion₂.2 ⟨v', he, hv'⟩)

/-- **The coordinates of a ribbon** in its content box. -/
theorem exists_coords (r : Fin P.graph.ribbons) : ∃ (v : V) (γ ν : ℝ → ℝ × ℝ × ℝ),
    ContDiff ℝ ∞ γ ∧ ContDiff ℝ ∞ ν ∧
    (P.graph.annular r = true → Periodic γ 1 ∧ Periodic ν 1) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, (fun t => τ v (γ t)) =ᶠ[𝓝 s] P.strand r ∧
      P.framing r s = c v • fderiv ℝ (τ v) (γ s) (ν s) := by
  obtain ⟨v, hv⟩ := h.exists_owner r
  obtain ⟨hopen, hinv⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv isOpen_univ
    (h.box v).contDiffOn (h.box v).injOn
    fun x hx => bijective_fderiv_of_det3_pos ((h.box v).det_pos x hx)
  rw [image_univ] at hopen hinv
  set ρ := invFunOn (τ v) univ with hρ
  set O := P.strand r ⁻¹' range (τ v) with hO
  have hOo : IsOpen O := hopen.preimage (h.outer.strand_contDiff r).continuous
  set N : ℝ → ℝ × ℝ × ℝ :=
    fun s => (c v)⁻¹ • fderiv ℝ ρ (P.strand r s) (P.framing r s) with hN
  have hγO : ContDiffOn ℝ ∞ (ρ ∘ P.strand r) O :=
    hinv.comp (h.outer.strand_contDiff r).contDiffOn fun s hs => hs
  have hNO : ContDiffOn ℝ ∞ N O :=
    (((hinv.fderiv_of_isOpen hopen (by simp)).comp (h.outer.strand_contDiff r).contDiffOn
      fun s hs => hs).clm_apply (h.outer.framing_contDiff r).contDiffOn).const_smul _
  have hkey : ∀ γ ν : ℝ → ℝ × ℝ × ℝ, (∀ s ∈ Icc (0 : ℝ) 1, γ =ᶠ[𝓝 s] ρ ∘ P.strand r ∧
      ν s = N s) → ∀ s ∈ Icc (0 : ℝ) 1, (fun t => τ v (γ t)) =ᶠ[𝓝 s] P.strand r ∧
        P.framing r s = c v • fderiv ℝ (τ v) (γ s) (ν s) := by
    intro γ ν heq s hs
    obtain ⟨hγ, hν⟩ := heq s hs
    have hright : ∀ x ∈ range (τ v), τ v (ρ x) = x := fun x hx =>
      invFunOn_eq (by simpa using hx)
    refine ⟨?_, ?_⟩
    · filter_upwards [hγ, hOo.mem_nhds (hv s hs)] with t ht htO
      rw [ht]
      exact hright _ htO
    · have hd : HasFDerivAt ρ (fderiv ℝ ρ (P.strand r s)) (P.strand r s) :=
        ((hinv.contDiffAt (hopen.mem_nhds (hv s hs))).differentiableAt (by simp)).hasFDerivAt
      have hid : (fderiv ℝ (τ v) (ρ (P.strand r s))).comp (fderiv ℝ ρ (P.strand r s)) =
          ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) :=
        ((((h.contDiff_box v).differentiable (by simp) _).hasFDerivAt.comp (P.strand r s)
          hd).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
            (hopen.mem_nhds (hv s hs)) fun x hx => (hright x hx).symm)).unique (hasFDerivAt_id _)
      rw [hν, hγ.self_of_nhds, hN, map_smul, smul_smul, mul_inv_cancel₀ (h.scale_pos v).ne',
        one_smul]
      exact (congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ => L (P.framing r s)) hid).symm
  cases hr : P.graph.annular r
  · obtain ⟨γ, hγ, hγe⟩ := exists_contDiff_eventuallyEq hOo isCompact_Icc hv hγO
    obtain ⟨ν, hν, hνe⟩ := exists_contDiff_eventuallyEq hOo isCompact_Icc hv hNO
    exact ⟨v, γ, ν, hγ, hν, fun h => by simp at h, hkey γ ν fun s hs =>
      ⟨hγe.filter_mono (nhds_le_nhdsSet hs),
        (hνe.filter_mono (nhds_le_nhdsSet hs)).self_of_nhds⟩⟩
  · obtain ⟨h1, h2⟩ := h.outer.annular_periodic r hr
    have hall : O = univ := eq_univ_of_forall fun s => by
      change P.strand r s ∈ range (τ v)
      obtain ⟨t, ht, he⟩ := h1.exists_mem_Ico₀ zero_lt_one s
      rw [he]
      exact hv t (Ico_subset_Icc_self ht)
    rw [hall, contDiffOn_univ] at hγO hNO
    refine ⟨v, _, _, hγO, hNO, fun _ => ⟨fun s => ?_, fun s => ?_⟩,
      hkey _ _ fun s _ => ⟨EventuallyEq.rfl, rfl⟩⟩
    · simp only [comp_apply, h1 s]
    · simp only [hN, h1 s, h2 s]

/-- The differential of the square of a coupon in coordinates. -/
theorem fderiv_plaque {k : Fin P.graph.coupons} {v : V} {w : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hw : ContDiff ℝ ∞ w) (he : ∀ q ∈ unitSquare, P.plaque k q = τ v (w q)) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) (x : ℝ × ℝ) :
    fderiv ℝ (P.plaque k) q x = fderiv ℝ (τ v) (w q) (fderiv ℝ w q x) := by
  have hu : UniqueDiffWithinAt ℝ unitSquare q :=
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) q hq
  have hτw : DifferentiableAt ℝ (fun q => τ v (w q)) q :=
    ((h.contDiff_box v).differentiable (by simp) _).comp q (hw.differentiable (by simp) q)
  have h1 : fderiv ℝ (P.plaque k) q = fderiv ℝ (fun q => τ v (w q)) q := by
    rw [← ((h.outer.plaque_contDiff k).differentiable (by simp) q).fderivWithin hu,
      ← hτw.fderivWithin hu]
    exact fderivWithin_congr he (he q hq)
  rw [h1, fderiv_comp_space ((h.contDiff_box v).differentiable (by simp) _)
    (hw.differentiable (by simp) q)]

/-- The content box of a ribbon. -/
def ribbonBox (r : Fin P.graph.ribbons) : V :=
  (h.exists_coords r).choose

/-- The curve of a ribbon in its content box. -/
def coordStrand (r : Fin P.graph.ribbons) : ℝ → ℝ × ℝ × ℝ :=
  (h.exists_coords r).choose_spec.choose

/-- The framing of a ribbon in its content box. -/
def coordFraming (r : Fin P.graph.ribbons) : ℝ → ℝ × ℝ × ℝ :=
  (h.exists_coords r).choose_spec.choose_spec.choose

/-- The content box of a coupon. -/
def couponBox (k : Fin P.graph.coupons) : V :=
  (h.square k).choose

/-- The square of a coupon in its content box. -/
def coordPlaque (k : Fin P.graph.coupons) : ℝ × ℝ → ℝ × ℝ × ℝ :=
  (h.square k).choose_spec.choose

/-- The properties of the coordinates of a ribbon. -/
theorem coords_spec (r : Fin P.graph.ribbons) :
    ContDiff ℝ ∞ (h.coordStrand r) ∧ ContDiff ℝ ∞ (h.coordFraming r) ∧
    (P.graph.annular r = true →
      Periodic (h.coordStrand r) 1 ∧ Periodic (h.coordFraming r) 1) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, (fun t => τ (h.ribbonBox r) (h.coordStrand r t)) =ᶠ[𝓝 s] P.strand r ∧
      P.framing r s = c (h.ribbonBox r) •
        fderiv ℝ (τ (h.ribbonBox r)) (h.coordStrand r s) (h.coordFraming r s) :=
  (h.exists_coords r).choose_spec.choose_spec.choose_spec

/-- The properties of the coordinates of a coupon. -/
theorem plaque_spec (k : Fin P.graph.coupons) :
    ContDiff ℝ ∞ (h.coordPlaque k) ∧ ∀ q ∈ unitSquare, h.coordPlaque k q ∈ openCube ∧
      P.plaque k q = τ (h.couponBox k) (h.coordPlaque k q) ∧
      0 < (fderiv ℝ (h.coordPlaque k) q (0, 1)).2.2 :=
  (h.square k).choose_spec.choose_spec

/-- The point of a ribbon from its coordinates. -/
theorem strand_eq (r : Fin P.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    τ (h.ribbonBox r) (h.coordStrand r s) = P.strand r s :=
  ((h.coords_spec r).2.2.2 s hs).1.self_of_nhds

/-- The velocity of a ribbon from its coordinates. -/
theorem deriv_eq (r : Fin P.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    deriv (P.strand r) s =
      fderiv ℝ (τ (h.ribbonBox r)) (h.coordStrand r s) (deriv (h.coordStrand r) s) := by
  rw [← ((h.coords_spec r).2.2.2 s hs).1.deriv_eq]
  exact deriv_comp_space ((h.contDiff_box _).differentiable (by simp) _)
    ((h.coords_spec r).1.differentiable (by simp) _)

/-- The framing of a ribbon from its coordinates. -/
theorem framing_eq (r : Fin P.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    P.framing r s = c (h.ribbonBox r) •
      fderiv ℝ (τ (h.ribbonBox r)) (h.coordStrand r s) (h.coordFraming r s) :=
  ((h.coords_spec r).2.2.2 s hs).2

/-- The content box of a ribbon holds its points. -/
theorem ribbonBox_eq {r : Fin P.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {v : V}
    (hv : P.strand r s ∈ range (τ v)) : h.ribbonBox r = v :=
  h.eq_of_mem_range (h.strand_eq r hs ▸ mem_range_self _) hv

/-- A leg lies in the content box of its coupon. -/
theorem ribbonBox_leg {k : Fin P.graph.coupons} {top : Bool} {l : Fin P.graph.ribbons × Bool}
    (hl : l ∈ P.graph.legs k top) : h.ribbonBox l.1 = h.couponBox k := by
  obtain ⟨xs, -, hxs, hall⟩ := h.outer.legs_attached k top
  obtain ⟨x, hx, hat⟩ : ∃ x ∈ xs,
      IsLegAt (P.strand l.1) (P.framing l.1) (P.plaque k) l.2 top x := by
    clear hxs
    generalize P.graph.legs k top = ls at hl hall
    induction hall with
    | nil => simp at hl
    | cons hab _ ih =>
      rcases List.mem_cons.1 hl with h1 | h1
      · subst h1
        exact ⟨_, List.mem_cons_self, hab⟩
      · obtain ⟨x, hx, hx'⟩ := ih h1
        exact ⟨x, List.mem_cons_of_mem _ hx, hx'⟩
  refine h.ribbonBox_eq (level_mem_Icc l.2) ?_
  rw [hat.1, ((h.plaque_spec k).2 (x, level top)
    ⟨Ioo_subset_Icc_self (hxs x hx), level_mem_Icc top⟩).2.1]
  exact mem_range_self _

variable (v : V)

/-- An enumeration of the ribbons in a content box. -/
def ribbonAt : Fin (Nat.card {r // h.ribbonBox r = v}) ≃ {r // h.ribbonBox r = v} :=
  (Finite.equivFin _).symm

/-- An enumeration of the coupons in a content box. -/
def couponAt : Fin (Nat.card {k // h.couponBox k = v}) ≃ {k // h.couponBox k = v} :=
  (Finite.equivFin _).symm

/-- The legs in a content box. -/
def partLegs (i : Fin (Nat.card {k // h.couponBox k = v})) (top : Bool) :
    List (Fin (Nat.card {r // h.ribbonBox r = v}) × Bool) :=
  (P.graph.legs (h.couponAt v i).1 top).attach.map fun l =>
    ((h.ribbonAt v).symm ⟨l.1.1, (h.ribbonBox_leg l.2).trans (h.couponAt v i).2⟩, l.1.2)

/-- A base in a content box is a leg exactly when it is one of the data. -/
theorem mem_partLegs {i : Fin (Nat.card {k // h.couponBox k = v})} {top : Bool}
    {m : Fin (Nat.card {r // h.ribbonBox r = v})} {e : Bool} :
    (m, e) ∈ h.partLegs v i top ↔
      ((h.ribbonAt v m).1, e) ∈ P.graph.legs (h.couponAt v i).1 top := by
  unfold partLegs
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨⟨r, e'⟩, hl⟩, -, hme⟩
    simp only [Prod.mk.injEq] at hme
    obtain ⟨rfl, rfl⟩ := hme
    rw [Equiv.apply_symm_apply]
    exact hl
  · intro hl
    refine ⟨⟨_, hl⟩, List.mem_attach _ _, Prod.ext ?_ rfl⟩
    exact (Equiv.symm_apply_eq _).2 (Subtype.ext rfl)

/-- The ribbon graph in a content box. -/
abbrev partGraph : RibbonGraphB where
  ribbons := Nat.card {r // h.ribbonBox r = v}
  coupons := Nat.card {k // h.couponBox k = v}
  dir m := P.graph.dir (h.ribbonAt v m).1
  annular m := P.graph.annular (h.ribbonAt v m).1
  legs := h.partLegs v
  legs_nodup i top := by
    refine List.Nodup.map (fun l l' e => ?_) (List.nodup_attach.2 (P.graph.legs_nodup _ _))
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq] at e
    exact Subtype.ext (Prod.ext e.1 e.2)
  legs_disjoint i top i' top' hne l hl hl' := by
    obtain ⟨m, e⟩ := l
    refine P.graph.legs_disjoint _ top _ top' (fun heq => ?_) ((h.mem_partLegs v).1 hl)
      ((h.mem_partLegs v).1 hl')
    simp only [Prod.mk.injEq] at heq
    exact hne (by rw [(h.couponAt v).injective (Subtype.ext heq.1), heq.2])
  annular_not_leg m e i top hm hl :=
    P.graph.annular_not_leg _ e _ top hm ((h.mem_partLegs v).1 hl)

/-- The object of a base of a coupon is unchanged. -/
theorem baseColour_partGraph (i : Fin (Nat.card {k // h.couponBox k = v})) (top : Bool) :
    (h.partGraph v).baseColour (fun m => P.colouring.ribbon (h.ribbonAt v m).1) i top =
      P.graph.baseColour P.colouring.ribbon (h.couponAt v i).1 top := by
  refine congrArg tensorList ?_
  change (h.partLegs v i top).map _ = _
  unfold partLegs
  conv_rhs => rw [← List.attach_map_subtype_val (P.graph.legs (h.couponAt v i).1 top)]
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun l _ => ?_
  change RibbonGraphB.legColour (h.partGraph v) _ (!top)
      (((h.ribbonAt v).symm ⟨l.1.1, (h.ribbonBox_leg l.2).trans (h.couponAt v i).2⟩, l.1.2) :
        Fin (h.partGraph v).ribbons × Bool) =
    P.graph.legColour P.colouring.ribbon (!top) l.1
  have e : (h.ribbonAt v ((h.ribbonAt v).symm
      ⟨l.1.1, (h.ribbonBox_leg l.2).trans (h.couponAt v i).2⟩)).1 = l.1.1 := by
    rw [Equiv.apply_symm_apply]
  exact congrArg (fun r => if ((l.1.2 == P.graph.dir r) == !top)
    then P.colouring.ribbon r else (P.colouring.ribbon r)ᘁ) e

/-- The colouring in a content box. -/
def partColouring : (h.partGraph v).Colouring C where
  ribbon m := P.colouring.ribbon (h.ribbonAt v m).1
  coupon i := eqToHom (h.baseColour_partGraph v i false) ≫
    P.colouring.coupon (h.couponAt v i).1 ≫ eqToHom (h.baseColour_partGraph v i true).symm

/-- The free bases in a content box are those of the data. -/
theorem partGraph_isFree_iff (m : Fin (Nat.card {r // h.ribbonBox r = v})) (e : Bool) :
    (h.partGraph v).IsFree (m, e) ↔ P.graph.IsFree ((h.ribbonAt v m).1, e) := by
  refine and_congr Iff.rfl ⟨fun hfree k top hl => ?_, fun hfree i top hl => ?_⟩
  · refine hfree ((h.couponAt v).symm ⟨k, (h.ribbonBox_leg hl).symm.trans (h.ribbonAt v m).2⟩)
      top ((h.mem_partLegs v).2 ?_)
    rw [Equiv.apply_symm_apply]
    exact hl
  · exact hfree _ top ((h.mem_partLegs v).1 hl)

/-- A vector of space from its image under the box of a ribbon. -/
theorem fderiv_inj {r : Fin P.graph.ribbons} (hr : h.ribbonBox r = v) {s : ℝ}
    {x y : ℝ × ℝ × ℝ}
    (he : fderiv ℝ (τ (h.ribbonBox r)) (h.coordStrand r s) x =
      fderiv ℝ (τ v) (h.coordStrand r s) y) : x = y := by
  subst hr
  exact h.injective_fderiv _ _ he

/-- The legs of the coupons in a content box are attached to their squares. -/
theorem part_legs_attached (i : Fin (Nat.card {k // h.couponBox k = v})) (top : Bool) :
    ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
      List.Forall₂ (fun b x => IsLegAt (h.coordStrand (h.ribbonAt v b.1).1)
        (h.coordFraming (h.ribbonAt v b.1).1) (h.coordPlaque (h.couponAt v i).1) b.2 top x)
        (h.partLegs v i top) xs := by
  obtain ⟨xs, hsort, hxs, hall⟩ := h.outer.legs_attached (h.couponAt v i).1 top
  refine ⟨xs, hsort, hxs, ?_⟩
  rw [← List.attach_map_subtype_val (P.graph.legs (h.couponAt v i).1 top),
    List.forall₂_map_left_iff, List.forall₂_iff_zip] at hall
  show List.Forall₂ _ (h.partLegs v i top) xs
  unfold partLegs
  refine List.forall₂_map_left_iff.2 (List.forall₂_iff_zip.2 ⟨hall.1, fun {l x} hlx => ?_⟩)
  obtain ⟨hat, ⟨α, β, hβ, hvel⟩, hdet⟩ := hall.2 hlx
  have hq : ((x, level top) : ℝ × ℝ) ∈ unitSquare :=
    ⟨Ioo_subset_Icc_self (hxs x (List.of_mem_zip hlx).2), level_mem_Icc top⟩
  have hs := level_mem_Icc l.1.2
  set m := (h.ribbonAt v).symm ⟨l.1.1, (h.ribbonBox_leg l.2).trans (h.couponAt v i).2⟩ with hm
  have hmr : (h.ribbonAt v m).1 = l.1.1 := by rw [hm, Equiv.apply_symm_apply]
  have hr : h.ribbonBox l.1.1 = v := (h.ribbonBox_leg l.2).trans (h.couponAt v i).2
  obtain ⟨hwc, hw⟩ := h.plaque_spec (h.couponAt v i).1
  have hpl := fun q hq => (hw q hq).2.1
  rw [(h.couponAt v i).2] at hpl
  have h1 := h.strand_eq l.1.1 hs
  rw [hr, hat, hpl _ hq] at h1
  have hpt : h.coordStrand l.1.1 (level l.1.2) =
      h.coordPlaque (h.couponAt v i).1 (x, level top) := h.injective_box v h1
  rw [h.deriv_eq _ hs, h.fderiv_plaque hwc hpl hq, h.fderiv_plaque hwc hpl hq, ← hpt] at hvel
  have hsmul : ∀ (a b x : ℝ × ℝ × ℝ) (t : ℝ), det3 a b (t • x) = t * det3 a b x :=
    fun a b x t => by
      simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
  rw [h.framing_eq _ hs, h.fderiv_plaque hwc hpl hq, h.fderiv_plaque hwc hpl hq, ← hpt, hr,
    hsmul, det3_map, mul_pos_iff_of_pos_left (h.scale_pos v),
    mul_pos_iff_of_pos_left ((h.box v).det_pos _ (mem_univ _))] at hdet
  refine ⟨?_, ⟨α, β, hβ, ?_⟩, ?_⟩
  · change h.coordStrand (h.ribbonAt v m).1 (level l.1.2) = _
    rw [hmr]
    exact hpt
  · change -outward l.1.2 • deriv (h.coordStrand (h.ribbonAt v m).1) (level l.1.2) = _
    rw [hmr]
    refine h.fderiv_inj v hr (s := level l.1.2) ?_
    simp only [map_add, map_smul] at hvel ⊢
    exact hvel
  · change 0 < det3 _ _ (h.coordFraming (h.ribbonAt v m).1 (level l.1.2))
    rw [hmr]
    exact hdet

/-- The free bases in a content box run vertically into its top. -/
theorem part_free_end (b : Fin (Nat.card {r // h.ribbonBox r = v}) × Bool)
    (hb : (h.partGraph v).IsFree b) :
    ∃ top, ∃ a ∈ (if top = true then B v else (Boundary.empty : Boundary C)).pts,
      (h.partColouring v).ribbon b.1 = a.2.2.1 ∧ a.2.2.2 = (h.partGraph v).upward b top ∧
        IsVerticalEnd (h.coordStrand (h.ribbonAt v b.1).1) (h.coordFraming (h.ribbonAt v b.1).1)
          b.2 top a.1 a.2.1 := by
  obtain ⟨m, e⟩ := b
  obtain ⟨v', a, ha, hcol, hsgn, hpt, hev⟩ := h.ends _ ((h.partGraph_isFree_iff v m e).1 hb)
  obtain rfl : v' = v :=
    ((h.ribbonBox_eq (level_mem_Icc e) (hpt ▸ mem_range_self _)).symm.trans
      (h.ribbonAt v m).2)
  refine ⟨true, a, ha, hcol, hsgn, ?_⟩
  set r := (h.ribbonAt v' m).1 with hr
  have hr' : h.ribbonBox r = v' := (h.ribbonAt v' m).2
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : ℝ, P.strand r s = τ v' (a.1.1, a.1.2, z) →
      P.framing r s = c v' • fderiv ℝ (τ v') (a.1.1, a.1.2, z) (a.2.1.1, a.2.1.2, 0) →
      h.coordStrand r s = (a.1.1, a.1.2, z) ∧
        h.coordFraming r s = (a.2.1.1, a.2.1.2, 0) := by
    intro s hs z h2 h3
    have h1 := h.strand_eq r hs
    rw [hr'] at h1
    have h4 := h.injective_box v' (h1.trans h2)
    rw [h.framing_eq r hs, hr', h4] at h3
    exact ⟨h4, h.injective_fderiv _ _ (smul_right_injective _ (h.scale_pos v').ne' h3)⟩
  have hin : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] (level e), s ∈ Icc (0 : ℝ) 1 := self_mem_nhdsWithin
  obtain ⟨z, hz1, hz2⟩ := (hev.self_of_nhdsWithin (level_mem_Icc e) :)
  obtain ⟨h5, h6⟩ := key _ (level_mem_Icc e) z hz1 hz2
  refine ⟨?_, h6, ?_⟩
  · rw [hpt] at hz1
    have h7 := h.injective_box v' hz1
    exact h5.trans h7.symm
  · filter_upwards [hev, hin] with s ⟨z', h1, h2⟩ hs
    obtain ⟨h3, h4⟩ := key s hs z' h1 h2
    exact ⟨congrArg Prod.fst h3, congrArg (fun x => x.2.1) h3, h4.trans h6.symm⟩

/-- **The part in a content box is a diagram.** -/
def part : Diagram (Boundary.empty : Boundary C) (B v) where
  graph := h.partGraph v
  colouring := h.partColouring v
  strand m := h.coordStrand (h.ribbonAt v m).1
  framing m := h.coordFraming (h.ribbonAt v m).1
  plaque i := h.coordPlaque (h.couponAt v i).1
  boundary_covered top a ha := by
    cases top
    · simp [Boundary.empty] at ha
    obtain ⟨⟨r, e⟩, hb, he⟩ := h.covered v a ha
    have hr : h.ribbonBox r = v :=
      h.ribbonBox_eq (level_mem_Icc e) (he ▸ mem_range_self _)
    refine ⟨((h.ribbonAt v).symm ⟨r, hr⟩, e), ?_, ?_⟩
    · rw [h.partGraph_isFree_iff, Equiv.apply_symm_apply]
      exact hb
    · change h.coordStrand (h.ribbonAt v ((h.ribbonAt v).symm ⟨r, hr⟩)).1 (level e) = _
      rw [Equiv.apply_symm_apply]
      have h1 := h.strand_eq r (level_mem_Icc e)
      rw [hr] at h1
      exact h.injective_box v (h1.trans he)
  plaque_upward i q hq := ((h.plaque_spec _).2 q hq).2.2
  strand_contDiff m := (h.coords_spec _).1
  framing_contDiff m := (h.coords_spec _).2.1
  plaque_contDiff i := (h.plaque_spec _).1
  framing_independent m s hs := by
    have hind := h.outer.framing_independent (h.ribbonAt v m).1 s hs
    rw [h.deriv_eq _ hs, h.framing_eq _ hs] at hind
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have hc := (h.scale_pos (h.ribbonBox (h.ribbonAt v m).1)).ne'
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hind a (b / c (h.ribbonBox _)) (by
      rw [smul_smul, div_mul_cancel₀ _ hc, ← map_smul, ← map_smul, ← map_add, hab, map_zero])
    exact ⟨h1, (div_eq_zero_iff.1 h2).resolve_right hc⟩
  plaque_immersion i q hq x y hxy := by
    refine h.outer.plaque_immersion (h.couponAt v i).1 q hq ?_
    rw [h.fderiv_plaque (h.plaque_spec _).1 (fun q hq => ((h.plaque_spec _).2 q hq).2.1) hq,
      h.fderiv_plaque (h.plaque_spec _).1 (fun q hq => ((h.plaque_spec _).2 q hq).2.1) hq, hxy]
  annular_periodic m hm := (h.coords_spec _).2.2.1 hm
  strand_injective m m' s s' hs hs' he := by
    have h1 := h.strand_eq (h.ribbonAt v m).1 hs
    have h2 := h.strand_eq (h.ribbonAt v m').1 hs'
    rw [(h.ribbonAt v m).2, he] at h1
    rw [(h.ribbonAt v m').2] at h2
    obtain ⟨h3, h4⟩ := h.outer.strand_injective _ _ s hs s' hs' (h1.symm.trans h2)
    exact ⟨(h.ribbonAt v).injective (Subtype.ext h3), h4⟩
  plaque_injective i i' q q' hq hq' he := by
    have h1 := ((h.plaque_spec (h.couponAt v i).1).2 q hq).2.1
    have h2 := ((h.plaque_spec (h.couponAt v i').1).2 q' hq').2.1
    rw [(h.couponAt v i).2, he] at h1
    rw [(h.couponAt v i').2] at h2
    obtain ⟨h3, h4⟩ := h.outer.plaque_injective _ _ q hq q' hq' (h1.trans h2.symm)
    exact ⟨(h.couponAt v).injective (Subtype.ext h3), h4⟩
  strand_plaque m i s q hs hq he := by
    have h1 := h.strand_eq (h.ribbonAt v m).1 hs
    have h2 := ((h.plaque_spec (h.couponAt v i).1).2 q hq).2.1
    rw [(h.ribbonAt v m).2, he] at h1
    rw [(h.couponAt v i).2] at h2
    obtain ⟨e, top, hl, hs', hq'⟩ :=
      h.outer.strand_plaque _ _ s hs q hq (h1.symm.trans h2.symm)
    exact ⟨e, top, (h.mem_partLegs v).2 hl, hs', hq'⟩
  legs_attached := h.part_legs_attached v
  strand_mem_openCube m s hs hfree := by
    obtain ⟨v', p, hp, hpe⟩ := h.inside (h.ribbonAt v m).1 s hs
      fun e he => hfree e ((h.partGraph_isFree_iff v m e).2 he)
    have h1 := h.strand_eq (h.ribbonAt v m).1 hs
    rw [(h.ribbonAt v m).2] at h1
    obtain rfl : v' = v := h.eq_of_mem_range ⟨p, hpe⟩ ⟨_, h1⟩
    rwa [← h.injective_box v' (hpe.trans h1.symm)]
  plaque_mem_openCube i q hq := ((h.plaque_spec _).2 q hq).1
  free_end := h.part_free_end v

omit v in
/-- **The figure of the data is that of the parts.** -/
theorem shapeFigure_eq : shapeFigure P = ⨆ v, (h.part v).figure.map (τ v) := by
  refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun z => ?_)
  · simp only [Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion, shapeFigure, Figure.map,
      Diagram.figure, Diagram.strandFigure, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, k, rfl⟩
      refine ⟨h.ribbonBox r, _, ⟨(h.ribbonAt _).symm ⟨r, rfl⟩, s, hs, a, ha,
        b * c (h.ribbonBox r), mul_pos hb (h.scale_pos _), k, rfl⟩, ?_⟩
      simp only [part, partGraph, partColouring, Equiv.apply_symm_apply, map_add, map_smul,
        h.strand_eq r hs, h.deriv_eq r hs, h.framing_eq r hs, smul_smul]
    · rintro ⟨v, _, ⟨m, s, hs, a, ha, b, hb, k, rfl⟩, rfl⟩
      have h1 := h.strand_eq (h.ribbonAt v m).1 hs
      have h2 := h.deriv_eq (h.ribbonAt v m).1 hs
      have h3 := h.framing_eq (h.ribbonAt v m).1 hs
      rw [(h.ribbonAt v m).2] at h1 h2 h3
      refine ⟨(h.ribbonAt v m).1, s, hs, a, ha, b / c v, div_pos hb (h.scale_pos v), k, ?_⟩
      rw [h2, h3, ← h1, smul_smul, div_mul_cancel₀ _ (h.scale_pos v).ne']
      simp only [part, partGraph, partColouring, map_add, map_smul]
  · simp only [Prod.snd_iSup, iSup_eq_iUnion, mem_iUnion, shapeFigure, Figure.map,
      Diagram.figure, Diagram.couponFigure, mem_image, mem_range]
    have key : ∀ (v : V) (i : Fin (Nat.card {k // h.couponBox k = v})),
        (τ v ∘ unitSquare.domRestrict ((h.part v).plaque i),
          Arrow.mk ((h.part v).colouring.coupon i)) =
        (unitSquare.domRestrict (P.plaque (h.couponAt v i).1),
          Arrow.mk (P.colouring.coupon (h.couponAt v i).1)) := by
      intro v i
      refine Prod.ext (funext fun q => ?_) (Assembly.arrow_mk_eqToHom _ _ _)
      change τ v (h.coordPlaque (h.couponAt v i).1 q.1) = P.plaque _ q.1
      rw [((h.plaque_spec _).2 q.1 q.2).2.1, (h.couponAt v i).2]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨h.couponBox k, _, ⟨(h.couponAt _).symm ⟨k, rfl⟩, rfl⟩,
        (key _ _).trans (by rw [Equiv.apply_symm_apply])⟩
    · rintro ⟨v, _, ⟨i, rfl⟩, rfl⟩
      exact ⟨(h.couponAt v i).1, (key v i).symm⟩

omit v in
/-- **The data are diagrams in the content boxes.** -/
theorem exists_diagrams : ∃ Λ : ∀ v, Diagram (Boundary.empty : Boundary C) (B v),
    shapeFigure P = ⨆ v, (Λ v).figure.map (τ v) :=
  ⟨h.part, h.shapeFigure_eq⟩

end IsContentData

end LatticeConjectures.Skein
