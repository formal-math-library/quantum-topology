/-
A ring round further strands exchanged for a ring round a banded point.
-/
import Canon.Lemmas.FurtherNotions.JointFaithful.Proofs.Kernel
import Canon.Lemmas.FurtherNotions.MarkedPoints.Rings
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.PointRadical
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.PointedSurface
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.SqueezeOff
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.ThreadRadical
import Canon.Lemmas.FurtherNotions.Proofs.MarkedPoints.Colours

/-!
# Rings round further strands

A surface carries banded points `P` and, beside them, intervals `Q` through which a framed link of
the thickened surface passes at small heights.  Let a combination of framed links off the intervals
act by zero whenever a point of `P` and its neighbour in `Q` have different colours.  Beside this
combination a ring round the neighbour acts like a ring round the banded point: it multiplies by the
scalar of the colour.

## Main results

* `FurtherNotions.PointAction.exists_isPointDisc`: discs with a given centre.
* `FurtherNotions.PointAction.mk_eq_pointClass_mul_of_lt`: rings at any heights round a marked point.
* `FurtherNotions.PointAction.sub_mul_mem_radical`: rings round two points.
* `FurtherNotions.PointAction.markedMap_ring`: a ring round further strands.
-/

open scoped Manifold ContDiff
open BordismB Function Metric FurtherNotions.MarkedPoints QuantumRep Set Skein TopologicalSpace WRT

noncomputable section

namespace FurtherNotions.PointAction

section Discs

variable {X : Type*} [TopologicalSpace X] {M : Set X}

/-- **The centre of a disc** may be any of its inner points. -/
theorem exists_isPointDisc {d : ℂ → X} (hd : ContinuousOn d (closedBall 0 1))
    (hdi : InjOn d (closedBall 0 1)) {x : X} (hx : x ∈ d '' ball 0 1)
    (hM : d '' closedBall 0 1 ∩ closure M = {x}) :
    ∃ e : ℂ → X, IsPointDisc M x e ∧ e '' sphere 0 1 = d '' sphere 0 1 := by
  obtain ⟨a, ha, rfl⟩ := hx
  rw [mem_ball_zero_iff] at ha
  let τ : ℂ → ℂ := fun z => z + (1 - ‖z‖) • a
  have hτ : Continuous τ := by fun_prop
  have hτb : MapsTo τ (closedBall 0 1) (closedBall 0 1) := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz ⊢
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    nlinarith [norm_nonneg a]
  have hτi : Injective τ := fun z w h => by
    have h1 : z - w = (‖z‖ - ‖w‖) • a := by
      have h2 : z + (1 - ‖z‖) • a = w + (1 - ‖w‖) • a := h
      simp only [Complex.real_smul] at h2 ⊢
      push_cast at h2 ⊢
      linear_combination h2
    by_contra hzw
    have h2 : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hzw)
    have h3 : ‖z - w‖ = |‖z‖ - ‖w‖| * ‖a‖ := by
      conv_lhs => rw [h1, norm_smul, Real.norm_eq_abs]
    nlinarith [abs_norm_sub_norm_le z w, norm_nonneg a]
  refine ⟨d ∘ τ, ⟨hd.comp hτ.continuousOn hτb, hdi.comp hτi.injOn hτb, by simp [τ], ?_⟩,
    image_congr fun z hz => ?_⟩
  · refine Subset.antisymm (fun y hy => hM.le ⟨?_, hy.2⟩) (singleton_subset_iff.2
      ⟨⟨0, mem_closedBall_self zero_le_one, by simp [τ]⟩, (hM.ge rfl).2⟩)
    obtain ⟨z, hz, rfl⟩ := hy.1
    exact mem_image_of_mem d (hτb hz)
  · show d (τ z) = d z
    simp [τ, mem_sphere_zero_iff_norm.1 hz]

variable [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  (o : Manifold.Orientation (𝓡 2) X) (A : ℂˣ)

/-- A band at any heights round a marked point, beside a framed link with no point above or below
it, multiplies the class of the link by that of the small loops. -/
theorem mk_eq_pointClass_mul_of_lt {g : ℕ} (hX : Surface.IsOfType X g 0 0) (hM : M.Finite) {x : X}
    {e : ℂ → X} (h : IsPointDisc M x e)
    {L L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured M × ℝ)} {a b : ℝ} (hab : a < b)
    (hL : Disjoint (shadow L) ((e '' sphere 0 1) ×ˢ univ))
    (hL' : shadow L' = shadow L ∪ (e '' sphere 0 1) ×ˢ Icc a b) :
    SkeinModule.mk (thickenedOrientation (o.restrictOpens (punctured M))) ℂ A L' =
      pointClass o A M x *
        SkeinModule.mk (thickenedOrientation (o.restrictOpens (punctured M))) ℂ A L := by
  set C : Set (punctured M) := Subtype.val ⁻¹' (e '' sphere 0 1) with hC
  have hLC : Disjoint (L : Set (punctured M × ℝ)) (C ×ˢ univ) := by
    rw [disjoint_left]
    exact fun q hq hqC => disjoint_left.1 hL (mem_image_of_mem _ hq) ⟨hqC.1, trivial⟩
  have hCp : ∀ T : Set ℝ, Prod.map Subtype.val id '' (C ×ˢ T) = (e '' sphere 0 1) ×ˢ T :=
    fun T => by rw [prodMap_image_prod, image_id, h.image_preimage]
  have hL'eq : (L' : Set (punctured M × ℝ)) = (L : Set (punctured M × ℝ)) ∪ C ×ˢ Icc a b := by
    refine (Subtype.val_injective.prodMap injective_id).image_injective ?_
    rw [image_union, hCp]
    exact hL'
  have hCc : IsCompact C := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, h.image_preimage]
    exact (isCompact_sphere _ _).image_of_continuousOn
      (h.continuousOn.mono sphere_subset_closedBall)
  obtain ⟨K, hK⟩ := exists_coe_eq_of_coe_eq_union L' L.isCompact_coe.isClosed
    (hCc.prod isCompact_Icc).isClosed (hLC.mono_right (prod_mono_right (subset_univ _))) hL'eq
  obtain ⟨K', hK', hKK⟩ := exists_mk_eq_of_lt (o.restrictOpens (punctured M)) A hab hK
  rw [← mk_eq_pointClass o A hX hM h (by rw [shadow, hK', hCp]), hKK]
  refine (SkeinAlgebra.mk_mul_mk_of_disjoint _ ℂ A ?_ (by rw [hK, union_comm]; exact hL'eq)).symm
  rw [hK, disjoint_left]
  rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', hqq⟩
  exact disjoint_left.1 hLC hq' ⟨hqq ▸ hq.1, trivial⟩

variable {o} in
include o in
/-- A framed link of the thickened surface without marked points is one without other marked points
if it has no point above or below them. -/
theorem exists_shadow_eq {M' : Set X} (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured M × ℝ))
    (h : ∀ y ∈ shadow L, y.1 ∉ closure M') :
    ∃ L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured M' × ℝ), shadow L' = shadow L := by
  have hL : (L.map (Prod.map Subtype.val id) : Set (X × ℝ)) = shadow L :=
    FramedLink.coe_map_prodMap_id contMDiff_subtype_val Subtype.val_injective
      (o.restrictOpens_preserves (punctured M)) L
  obtain ⟨L', -, hL'⟩ := ColouredCylinder.exists_image_eq (I := (𝓡 2).prod 𝓘(ℝ, ℝ))
    (f := Prod.map (Subtype.val : punctured M' → X) (id : ℝ → ℝ)) isOpen_univ
    (fun x _ => (Manifold.isLocalDiffeomorph_subtype_val _).prodMap
      (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph x)
    (Subtype.val_injective.prodMap injective_id).injOn (L.map (Prod.map Subtype.val id)) (by
      rw [hL]
      exact fun y hy => ⟨(⟨y.1, h y hy⟩, y.2), trivial, rfl⟩)
  exact ⟨L', hL'.trans hL⟩

end Discs

variable {S : ExtendedSurface} [ConnectedSpace S.surface.carrier] {P Q B : BandedPoints S} {p : ℕ}
  {A : ℂˣ} (hp : 3 ≤ p) (hA : orderOf A = 2 * p)

/-- **Rings round two points act alike** beside a skein that acts by zero whenever the colours of
the two points are different. -/
theorem sub_mul_mem_radical {i j : Fin B.count}
    {x : SkeinAlgebra (S.surface.orientation.restrictOpens (punctured (markedPoints B))) ℂ A}
    (hx : ∀ n : Fin B.count → ℕ, (∀ i, n i ∈ theoryColours p) → n i ≠ n j →
      markedMap { B with colour := n } hp hA x = 0) :
    (pointClass S.surface.orientation A (markedPoints B) (B.interval i 0) -
      pointClass S.surface.orientation A (markedPoints B) (B.interval j 0)) * x ∈
        radical (markedOrientation B) A := by
  obtain ⟨g, hS⟩ := exists_isOfType S.surface
  refine JointFaithful.mem_radical_of_markedMap_eq_zero hp hA ⟨_, i, rfl⟩ fun n hn => ?_
  have h := fun k => markedMap_pointClass (P := { B with colour := n }) hp hA hS k fun h => by
    have h1 : theoryColours p = colours (p / 2) := if_pos (h.symm ▸ by decide)
    have h2 := mem_colours.1 (h1.le (hn k))
    change n k ≤ 1
    omega
  refine (markedMap_mul (P := { B with colour := n }) hp hA _ _).trans ?_
  rcases eq_or_ne (n i) (n j) with hij | hij
  · refine (congrArg (· * _) ((map_sub (markedMap { B with colour := n } hp hA) _ _).trans
      ((congrArg₂ (· - ·) (h i) (h j)).trans ?_))).trans (zero_mul _)
    show peripheralValue (A : ℂ) (n i) • (1 : Module.End ℂ _) -
      peripheralValue (A : ℂ) (n j) • (1 : Module.End ℂ _) = 0
    rw [hij, sub_self]
  · exact (congrArg (_ * ·) (hx n hn hij)).trans (mul_zero _)

omit [ConnectedSpace S.surface.carrier] in
/-- The shadow of a union of disjoint framed links. -/
theorem shadow_union {M : Set S.surface.carrier}
    {K L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured M × ℝ)}
    (h : Disjoint (shadow K) (shadow L)) : shadow (K.union L) = shadow K ∪ shadow L := by
  rw [shadow, FramedLink.coe_union ((disjoint_image_iff
    (Subtype.val_injective.prodMap injective_id)).1 h), image_union]
  rfl

/-- **A ring round further strands acts as a scalar.**  The banded points `B` have the centres of
`P` and of `Q`, and the framed link `J` meets small heights only over the intervals of `Q`.  Let a
combination of framed links `L k` off these intervals act by zero whenever the points `j₁` and `j₂`
of `B`, one of `P` and one of `Q`, have different colours.  Beside this combination and `J` a ring
`R` round the point `j₂` acts by the scalar of the colour of the banded point. -/
theorem markedMap_ring (hB : markedPoints B = markedPoints P ∪ markedPoints Q)
    (hPQ : Disjoint (markedPoints P) (intervalSet Q)) {i : Fin P.count}
    (hi : p = 4 → P.colour i ≤ 1) {j₁ j₂ : Fin B.count} (h₁ : B.interval j₁ 0 = P.interval i 0)
    (h₂ : B.interval j₂ 0 ∈ intervalSet Q) {σ : Type*} {s : Finset σ} (w : σ → ℂ)
    {L' : σ → FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (markedPoints B) × ℝ)}
    (hL' : ∀ n : Fin B.count → ℕ, (∀ i, n i ∈ theoryColours p) → n j₂ ≠ n j₁ →
      markedMap { B with colour := n } hp hA
        (∑ k ∈ s, w k • SkeinModule.mk (markedOrientation B) ℂ A (L' k)) = 0)
    {L : σ → FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (markedPoints P) × ℝ)}
    (hLL : ∀ k ∈ s, shadow (L' k) = shadow (L k))
    (hLQ : ∀ k ∈ s, ∀ y ∈ shadow (L k), |y.2| ≤ 1 ∧ y.1 ∉ intervalSet Q)
    {a : ℝ} (ha : 1 < a) {J R : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (markedPoints P) × ℝ)}
    (hJ : ∀ y ∈ shadow J, |y.2| < a → y.1 ∈ intervalSet Q)
    {d : ℂ → S.surface.carrier} (hd : ContinuousOn d (closedBall 0 1))
    (hdi : InjOn d (closedBall 0 1)) (hdj : B.interval j₂ 0 ∈ d '' ball 0 1)
    (hdB : d '' closedBall 0 1 ∩ markedPoints B = {B.interval j₂ 0})
    (hdQ : Disjoint (d '' sphere 0 1) (intervalSet Q))
    (hdL : ∀ k ∈ s, Disjoint (shadow (L k)) ((d '' sphere 0 1) ×ˢ univ))
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hR : shadow R = (d '' sphere 0 1) ×ˢ Icc (-ζ) ζ) :
    markedMap P hp hA (∑ k ∈ s, w k •
        SkeinModule.mk (markedOrientation P) ℂ A ((L k).union (J.union R))) =
      peripheralValue (A : ℂ) (P.colour i) • markedMap P hp hA (∑ k ∈ s, w k •
        SkeinModule.mk (markedOrientation P) ℂ A ((L k).union J)) := by
  obtain ⟨g, hS⟩ := exists_isOfType S.surface
  have hcB := (finite_markedPoints B).isClosed.closure_eq
  have hxB : P.interval i 0 ∈ markedPoints B := ⟨j₁, h₁⟩
  have hxP : P.interval i 0 ∈ markedPoints P := ⟨i, rfl⟩
  have hdc : IsCompact (d '' closedBall 0 1) := (isCompact_closedBall _ _).image_of_continuousOn hd
  have hpr : ∀ K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (markedPoints P) × ℝ),
      IsCompact (Prod.fst '' shadow K) ∧ P.interval i 0 ∉ Prod.fst '' shadow K := fun K => by
    refine ⟨(K.isCompact_coe.image (continuous_subtype_val.prodMap continuous_id)).image
      continuous_fst, ?_⟩
    rintro ⟨_, ⟨q, -, rfl⟩, h⟩
    exact q.1.2 (subset_closure ((show (q.1 : S.surface.carrier) = _ from h) ▸ hxP))
  -- a thin disc round the banded point
  let T : Set S.surface.carrier := intervalSet Q ∪ d '' closedBall 0 1 ∪
    (Prod.fst '' shadow J ∪ ⋃ k ∈ s, Prod.fst '' shadow (L k))
  have hT : IsClosed T := ((isClosed_intervalSet Q).union hdc.isClosed).union
    ((hpr J).1.isClosed.union (s.finite_toSet.isCompact_biUnion fun k _ => (hpr (L k)).1).isClosed)
  have hxT : P.interval i 0 ∉ T := by
    rintro ((h | h) | h | h)
    · exact disjoint_left.1 hPQ hxP h
    · exact disjoint_left.1 hPQ hxP ((hdB.le ⟨h, hxB⟩).symm ▸ h₂)
    · exact (hpr J).2 h
    · obtain ⟨k, -, h⟩ := mem_iUnion₂.1 h
      exact (hpr (L k)).2 h
  obtain ⟨e, c₀, he0, hec, hei, heM, hc₀⟩ := exists_framedLink_band_around_of_notMem_closure
    (P := markedPoints B ∪ T) (x₀ := P.interval i 0) fun h => by
      have h := closure_minimal (t := markedPoints B \ {P.interval i 0} ∪ T) (by
        rintro x ⟨hx | hx, hxi⟩
        exacts [.inl ⟨hx, hxi⟩, .inr hx])
        (((finite_markedPoints B).subset sdiff_subset).isClosed.union hT) h
      exact h.elim (fun h => h.2 rfl) hxT
  have hes : Disjoint (e '' sphere 0 1) (markedPoints B ∪ T) := by
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ h
    have h0 := hei (sphere_subset_closedBall hz) (mem_closedBall_self zero_le_one)
      ((heM ⟨mem_image_of_mem e (sphere_subset_closedBall hz), subset_closure h⟩).trans he0.symm)
    simp [h0] at hz
  have hed : ∀ {M : Set S.surface.carrier}, M ⊆ markedPoints B → P.interval i 0 ∈ M →
      IsPointDisc M (P.interval i 0) e := fun {M} hM hx =>
    ⟨hec, hei, he0, Subset.antisymm (fun y hy => heM ⟨hy.1, closure_mono (hM.trans
      subset_union_left) hy.2⟩) (singleton_subset_iff.2 ⟨⟨0, mem_closedBall_self zero_le_one, he0⟩,
        subset_closure hx⟩)⟩
  -- the two rings beside the given links
  obtain ⟨c, hc⟩ := exists_shadow_eq (o := S.surface.orientation) (M' := markedPoints B) c₀ (by
    rw [hc₀, hcB]
    exact fun y hy h => disjoint_left.1 hes hy.1 (.inl h))
  obtain ⟨R', hR'⟩ := exists_shadow_eq (o := S.surface.orientation) (M' := markedPoints B) R (by
    rw [hR, hcB]
    exact fun y hy h => disjoint_left.1 hdQ hy.1
      ((hdB.le ⟨image_mono sphere_subset_closedBall hy.1, h⟩).symm ▸ h₂))
  rw [hc₀] at hc
  rw [hR] at hR'
  obtain ⟨d', hd', hdd⟩ := exists_isPointDisc (M := markedPoints B) hd hdi hdj (by rwa [hcB])
  have hLc : ∀ k ∈ s, Disjoint (shadow (L k)) ((e '' sphere 0 1) ×ˢ univ) := fun k hk =>
    disjoint_left.2 fun y hy h => disjoint_left.1 hes h.1
      (.inr (.inr (.inr (mem_iUnion₂.2 ⟨k, hk, mem_image_of_mem _ hy⟩))))
  have hLR' : ∀ k ∈ s, shadow ((L' k).union R') =
      shadow (L k) ∪ (d '' sphere 0 1) ×ˢ Icc (-ζ) ζ := fun k hk => by
    rw [shadow_union, hLL k hk, hR']
    rw [hLL k hk, hR']
    exact (hdL k hk).mono_right (prod_mono_right (subset_univ _))
  have hLc' : ∀ k ∈ s, shadow ((L' k).union c) =
      shadow (L k) ∪ (e '' sphere 0 1) ×ˢ Icc (-1) 1 := fun k hk => by
    rw [shadow_union, hLL k hk, hc]
    rw [hLL k hk, hc]
    exact (hLc k hk).mono_right (prod_mono_right (subset_univ _))
  have hmul : ∀ k ∈ s, (pointClass S.surface.orientation A (markedPoints B) (B.interval j₂ 0) -
      pointClass S.surface.orientation A (markedPoints B) (B.interval j₁ 0)) *
        SkeinModule.mk (markedOrientation B) ℂ A (L' k) =
      SkeinModule.mk (markedOrientation B) ℂ A ((L' k).union R') -
        SkeinModule.mk (markedOrientation B) ℂ A ((L' k).union c) := fun k hk => by
    rw [sub_mul, h₁]
    refine congrArg₂ (· - ·) (mk_eq_pointClass_mul_of_lt S.surface.orientation A hS
      (finite_markedPoints B) hd' (by linarith : -ζ < ζ) ?_ ?_).symm
      (mk_eq_pointClass_mul_of_lt S.surface.orientation A hS (finite_markedPoints B)
        (hed subset_rfl hxB) (by norm_num : (-1 : ℝ) < 1) ?_ ?_).symm
    · rw [hLL k hk, hdd]
      exact hdL k hk
    · rw [hLL k hk, hdd]
      exact hLR' k hk
    · rw [hLL k hk]
      exact hLc k hk
    · rw [hLL k hk]
      exact hLc' k hk
  -- the surface without the centres is squeezed off the further link
  let K : Set S.surface.carrier := d '' sphere 0 1 ∪ e '' sphere 0 1 ∪
    ⋃ k ∈ s, Prod.fst '' shadow (L k)
  have hK : IsClosed K := (((isCompact_sphere _ _).image_of_continuousOn
    (hd.mono sphere_subset_closedBall)).isClosed.union ((isCompact_sphere _ _).image_of_continuousOn
      (hec.mono sphere_subset_closedBall)).isClosed).union
        (s.finite_toSet.isCompact_biUnion fun k _ => (hpr (L k)).1).isClosed
  have hKQ : Disjoint K (intervalSet Q) := by
    rw [disjoint_left]
    rintro x ((h | h) | h) hx
    · exact disjoint_left.1 hdQ h hx
    · exact disjoint_left.1 hes h (.inr (.inl (.inl hx)))
    · obtain ⟨k, hk, y, hy, rfl⟩ := mem_iUnion₂.1 h
      exact (hLQ k hk y hy).2 hx
  obtain ⟨f, hf, hfi, hfo, hfK, hfr⟩ := exists_squeeze_off hB hPQ hK hKQ one_pos ha
  have hfJ : Disjoint (range f) (J : Set (punctured (markedPoints P) × ℝ)) := by
    rw [disjoint_left]
    rintro _ ⟨y, rfl⟩ h
    exact (hfr y).2 (hJ _ (mem_image_of_mem _ h) (hfr y).1)
  have hfs : ∀ K₁ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (markedPoints B) × ℝ),
      (∀ y ∈ shadow K₁, y.1 ∈ K ∧ |y.2| ≤ 1) → Prod.map Subtype.val id '' (f '' (K₁ : Set _)) =
        shadow K₁ := fun K₁ h => by
    rw [image_image]
    exact image_congr fun y hy => hfK y (h _ (mem_image_of_mem _ hy)).1
      (h _ (mem_image_of_mem _ hy)).2
  have hJd : ∀ y : S.surface.carrier × ℝ, y.1 ∉ intervalSet Q → |y.2| ≤ 1 → y ∉ shadow J :=
    fun y h1 h2 h => h1 (hJ y h (h2.trans_lt ha))
  have hLJ : ∀ k ∈ s, Disjoint (shadow (L k)) (shadow J) := fun k hk =>
    disjoint_left.2 fun y hy => hJd y (hLQ k hk y hy).2 (hLQ k hk y hy).1
  have hRJ : Disjoint (shadow J) (shadow R) := disjoint_right.2 fun y hy => by
    rw [hR] at hy
    exact hJd y (disjoint_left.1 hdQ hy.1) ((abs_le.2 hy.2).trans hζ1)
  have hu₁ : ∀ k ∈ s, SkeinModule.unionRight (markedOrientation B) (markedOrientation P) ℂ A f J
      (SkeinModule.mk (markedOrientation B) ℂ A ((L' k).union R')) =
        SkeinModule.mk (markedOrientation P) ℂ A ((L k).union (J.union R)) := fun k hk => by
    refine SkeinModule.unionRight_mk_of_coe_eq hf hfi hfo hfJ
      ((Subtype.val_injective.prodMap injective_id).image_injective ?_)
    rw [image_union, hfs _ fun y hy => ?_, hLR' k hk]
    · refine (shadow_union ?_).trans ?_
      · rw [shadow_union hRJ, disjoint_union_right]
        refine ⟨hLJ k hk, ?_⟩
        rw [hR]
        exact (hdL k hk).mono_right (prod_mono_right (subset_univ _))
      · rw [shadow_union hRJ, hR, union_comm (shadow J), union_assoc]
        rfl
    · rw [hLR' k hk] at hy
      rcases hy with hy | hy
      · exact ⟨.inr (mem_iUnion₂.2 ⟨k, hk, mem_image_of_mem _ hy⟩), (hLQ k hk y hy).1⟩
      · exact ⟨.inl (.inl hy.1), (abs_le.2 hy.2).trans hζ1⟩
  have hu₂ : ∀ k ∈ s, SkeinModule.unionRight (markedOrientation B) (markedOrientation P) ℂ A f J
      (SkeinModule.mk (markedOrientation B) ℂ A ((L' k).union c)) =
        pointClass S.surface.orientation A (markedPoints P) (P.interval i 0) *
          SkeinModule.mk (markedOrientation P) ℂ A ((L k).union J) := fun k hk => by
    rw [SkeinModule.unionRight_mk hf hfi hfo hfJ]
    refine mk_eq_pointClass_mul_of_lt _ A hS (finite_markedPoints P)
      (hed (hB ▸ subset_union_left) hxP) (by norm_num : (-1 : ℝ) < 1) ?_ ?_
    · rw [shadow_union (hLJ k hk), disjoint_union_left]
      exact ⟨hLc k hk, disjoint_left.2 fun y hy h => disjoint_left.1 hes h.1
        (.inr (.inr (.inl (mem_image_of_mem _ hy))))⟩
    · rw [shadow_union (hLJ k hk), shadow, FramedLink.coe_map_union hf hfi hfo _ hfJ, image_union,
        hfs _ fun y hy => ?_, hLc' k hk, union_right_comm]
      · rfl
      · rw [hLc' k hk] at hy
        rcases hy with hy | hy
        · exact ⟨.inr (mem_iUnion₂.2 ⟨k, hk, mem_image_of_mem _ hy⟩), (hLQ k hk y hy).1⟩
        · exact ⟨.inl (.inr hy.1), abs_le.2 hy.2⟩
  have hrad := radical_le_ker_markedMap hp hA ⟨_, hxP⟩ (unionRight_mem_radical hf hfi hfo hfJ
    (sub_mul_mem_radical hp hA (i := j₂) (j := j₁)
      (x := ∑ k ∈ s, w k • SkeinModule.mk (markedOrientation B) ℂ A (L' k)) hL'))
  rw [Finset.mul_sum, Finset.sum_congr rfl fun k hk => by rw [mul_smul_comm, hmul k hk],
    LinearMap.mem_ker, map_sum, map_sum] at hrad
  rw [map_sum, map_sum, Finset.smul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← hrad]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [map_smul, map_smul, map_smul, map_smul, map_sub, map_sub, hu₁ k hk, hu₂ k hk, smul_sub,
    markedMap_mul, markedMap_pointClass hp hA hS i hi, smul_one_mul, smul_comm]

end FurtherNotions.PointAction
