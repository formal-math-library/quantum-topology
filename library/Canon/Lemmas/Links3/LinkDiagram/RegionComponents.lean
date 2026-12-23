/-
The regions of a link diagram as the components of the plane cut along its curves.
-/
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.FurtherProofs.HaydenSundberg.SectorRegions
import Canon.Published3.LinkDiagram.Region

/-!
# The regions of a code are the regions of the picture

The code of a plane diagram has its regions as closed walks from corner to corner, and two sides for
every component without crossings.  For a connected diagram these are the connected components of
the plane cut along the curves.  A diagram with several pieces has for each of its pieces the
components of the plane cut along this piece.

## Main definitions

* `Published3.LinkDiagram.components S`: the components of a subset of the plane.
* `Published3.LinkDiagram.ContainsCorner`: a subset of the plane contains a corner at a crossing.

## Main results

* `Published3.LinkDiagram.exists_region_equiv`: connected diagrams.
* `Published3.LinkDiagram.exists_region_equiv_sigma`: all diagrams.
* `Published3.LinkDiagram.regionAt_eq_iff_exists_component`: corners in one region.
* `Published3.LinkDiagram.isIsthmus_iff_exists_component`: isthmuses.
-/

open Diagram Set Filter Topology ComplexCurve Diagram.RawPD.ComplexDrawing
open FurtherProofs.HaydenSundberg

noncomputable section

namespace Published3.LinkDiagram

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ}

/-- The connected components of a subset of the plane. -/
def components (S : Set (EuclideanSpace ℝ (Fin 2))) : Set (Set (EuclideanSpace ℝ (Fin 2))) :=
  connectedComponentIn S '' S

/-- The direction in which a dart that is placed on the plane diagram `D` leaves its crossing: along
the tangent vector of its branch or against it. -/
def leaving (o : P.Orientation) (D : PlaneDiagram k) (comp : P.Dart → Fin k) (par : P.Dart → ℝ)
    (d : P.Dart) : EuclideanSpace ℝ (Fin 2) :=
  if o.out d then deriv (D (comp d)) (par d) else -deriv (D (comp d)) (par d)

/-- A subset `C` of the plane contains the **corner** of a dart `d`: the points close to the
crossing that lie between the dart before `d` and `d`. -/
def ContainsCorner (o : P.Orientation) (D : PlaneDiagram k) (comp : P.Dart → Fin k)
    (par : P.Dart → ℝ) (C : Set (EuclideanSpace ℝ (Fin 2))) (d : P.Dart) : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → ∀ᶠ ε : ℝ in 𝓝[>] 0, D (comp d) (par d) +
    ε • (a • leaving o D comp par (d.1, d.2 - 1) + b • leaving o D comp par d) ∈ C

/-- Of finitely many disjoint closed connected sets, each is a component of the union. -/
private theorem connectedComponentIn_iUnion {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {B : ι → Set X} (hB : ∀ i, IsClosed (B i)) (hc : ∀ i, IsPreconnected (B i))
    (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j)) {i : ι} {x : X} (hx : x ∈ B i) :
    connectedComponentIn (⋃ i, B i) x = B i := by
  refine Subset.antisymm ?_ ((hc i).subset_connectedComponentIn hx (subset_iUnion B i))
  have h1 : IsClosed (⋃ j ∈ {j | j ≠ i}, B j) := (toFinite _).isClosed_biUnion fun j _ => hB j
  have h2 : Disjoint (B i) (⋃ j ∈ {j | j ≠ i}, B j) :=
    disjoint_iUnion₂_right.2 fun j hj => hd i j (Ne.symm hj)
  obtain h | h := isPreconnected_iff_subset_of_disjoint_closed.1
    (isPreconnected_connectedComponentIn (F := ⋃ i, B i) (x := x)) _ _ (hB i) h1
    (fun y hy => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hy)
      by_cases hji : j = i
      · exact .inl (hji ▸ hj)
      · exact .inr (mem_iUnion₂.2 ⟨j, hji, hj⟩))
    (by rw [h2.inter_eq, inter_empty])
  · exact h
  · exact absurd (h (mem_connectedComponentIn (mem_iUnion.2 ⟨i, hx⟩))) (disjoint_left.1 h2 hx)

/-- The drawing and the parts of a marked plane diagram. -/
private theorem exists_partData (h : P.IsMarking o D comp par) :
    ∃ (A : P.toRaw.ComplexDrawing o.toRaw k) (ι : Type) (_ : Finite ι)
      (M : A.PartData ι P.loops), (∀ i t, A.curve i t = planeToComplex (D i t)) ∧
        (∀ i t, A.velocity i t = planeToComplex (deriv (D i) t)) ∧ A.comp = comp ∧ A.par = par ∧
          ∀ i, (∃ d, A.comp d = i) ∨ ∃ j, M.free j = i := by
  obtain ⟨A, hc, hv, rfl, rfl⟩ := h.toRaw.exists_complexDrawing
  let r : P.toRaw.Crossing → P.toRaw.Crossing → Prop :=
    fun a b => ∃ i : ZMod 4, (P.toRaw.edge (a, i)).1 = b
  have hr : Std.Symm r := ⟨by
    rintro a _ ⟨i, rfl⟩
    exact ⟨(P.toRaw.edge (a, i)).2, congrArg Prod.fst (P.toRaw.edge_edge (a, i))⟩⟩
  let F : Fin P.loops ≃ {i : Fin k // ∀ t, D i t ∉ D.crossings} :=
    (Finite.equivFinOfCardEq h.2.2.2.2.2.2.symm).symm
  refine ⟨A, Quot r, Quot.finite r, ⟨(Quot.mk r, fun j => (F j).1), ⟨fun d =>
    (Quot.sound ⟨d.2, rfl⟩).symm, fun c c' hcc => ?_⟩, Quot.mk_surjective,
    fun j j' hj => F.injective (Subtype.ext hj), fun d j hd => ?_, fun j t i s hs => ?_⟩, hc, hv,
    rfl, rfl, fun i => ?_⟩
  · have := Quot.eqvGen_exact hcc
    clear hcc
    induction this with
    | rel a b hab => exact .single hab
    | refl a => exact .refl
    | symm a b _ ih => exact Relation.ReflTransGen.stdSymm.symm _ _ ih
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  · have hd : A.comp d = (F j).1 := hd
    exact (F j).2 (A.par d) (hd ▸ h.toRaw.mem_crossings d)
  · rw [hc, hc] at hs
    have hs := planeToComplex_injective hs
    by_contra hne
    exact (F j).2 t (hs ▸ D.mem_crossings hs hne)
  · by_cases hi : ∀ t, D i t ∉ D.crossings
    · exact .inr ⟨F.symm ⟨i, hi⟩, congrArg Subtype.val (F.apply_symm_apply _)⟩
    · push Not at hi
      obtain ⟨t, ht⟩ := hi
      obtain ⟨c, -, hct⟩ := h.2.2.2.2.1.surjOn ht
      obtain hs | hs := A.sameParam_of_curve_eq (c, 0) i t
        ((hc _ _).trans ((congrArg planeToComplex hct.symm).trans (hc _ _).symm))
      exacts [.inl ⟨_, hs.1.symm⟩, .inl ⟨_, hs.1.symm⟩]

/-- The plane as the complex plane. -/
private def plane : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
  (LinearEquiv.ofInjectiveOfFinrankEq (planeToComplex : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ)
    planeToComplex_injective (by simp [Complex.finrank_real_complex])).toContinuousLinearEquiv

private theorem plane_apply (v : EuclideanSpace ℝ (Fin 2)) : plane v = planeToComplex v := rfl

private theorem plane_corner (x u v : EuclideanSpace ℝ (Fin 2)) (a b ε : ℝ) :
    plane (x + ε • (a • u + b • v)) = plane x + ε * (a * plane u + b * plane v) := by
  simp only [map_add, map_smul, Complex.real_smul]

section

variable {A : P.toRaw.ComplexDrawing o.toRaw k} {ι : Type} {L : ℕ} (M : A.PartData ι L)

/-- A component on the right of a dart contains its corner. -/
private theorem containsCorner_of_isRightOf (hc : ∀ i t, A.curve i t = planeToComplex (D i t))
    (hv : ∀ i t, A.velocity i t = planeToComplex (deriv (D i) t)) {d : P.Dart} {q : ℂ}
    (hq : A.IsRightOf (connectedComponentIn A.supportᶜ q) d) :
    ContainsCorner o D A.comp A.par (plane ⁻¹' connectedComponentIn A.supportᶜ q) d := by
  intro a b ha hb
  have hrot : P.toRaw.rot (d.1, d.2 - 1) = d := Prod.ext rfl (sub_add_cancel _ _)
  have hq' : A.IsRightOf (connectedComponentIn A.supportᶜ q) (P.toRaw.rot (d.1, d.2 - 1)) := by
    rwa [hrot]
  filter_upwards [eventually_mem_sector hq' ha hb] with ε hε
  rw [hrot] at hε
  have hdir : ∀ e, A.dir e = plane (leaving o D A.comp A.par e) := fun e => by
    unfold RawPD.ComplexDrawing.dir leaving
    by_cases he : o.out e = true
    · rw [if_pos he, plane_apply, ← hv, o.toRaw.sgn_of_out he, Complex.ofReal_one, one_mul]
    · rw [if_neg he, map_neg, plane_apply, ← hv, o.toRaw.sgn_of_not_out he, Complex.ofReal_neg,
        Complex.ofReal_one, neg_one_mul]
  have h0 : plane (D (A.comp d) (A.par d)) = A.point (d.1, d.2 - 1) :=
    (hc _ _).symm.trans ((A.point_eq d.1 d.2).trans (A.point_eq d.1 (d.2 - 1)).symm)
  have h1 : plane (leaving o D A.comp A.par (d.1, d.2 - 1)) = A.dir (d.1, d.2 - 1) := (hdir _).symm
  have h2 : plane (leaving o D A.comp A.par d) = A.dir d := (hdir _).symm
  rw [mem_preimage, plane_corner, h0, h1, h2]
  exact hε

/-- A part of a drawing, in the plane. -/
private def part (i : ι ⊕ Fin L) : Set (EuclideanSpace ℝ (Fin 2)) := plane ⁻¹' M.partSet i

/-- Two points with the same winding numbers about a part are in one component off it. -/
private theorem mem_component {i : ι ⊕ Fin L} {x z : EuclideanSpace ℝ (Fin 2)} (hz : z ∉ part M i)
    (hx : x ∉ part M i) (h : M.partWinding i (plane z) = M.partWinding i (plane x)) :
    x ∈ connectedComponentIn (part M i)ᶜ z := by
  have h1 := M.mem_connectedComponentIn_partSet i hz hx h
  have h2 : plane.toHomeomorph '' (part M i)ᶜ = (M.partSet i)ᶜ := by
    rw [image_compl_eq plane.toHomeomorph.bijective]
    exact congrArg _ (image_preimage_eq _ plane.surjective)
  have h3 := plane.toHomeomorph.image_connectedComponentIn (s := (part M i)ᶜ) hz
  rw [h2] at h3
  obtain ⟨y, hy, hyx⟩ : plane x ∈ plane.toHomeomorph '' connectedComponentIn (part M i)ᶜ z :=
    h3 ▸ h1
  exact plane.injective hyx ▸ hy

/-- The winding numbers about a part are constant on the components off it. -/
private theorem partWinding_eq {i : ι ⊕ Fin L} {x z : EuclideanSpace ℝ (Fin 2)}
    (h : x ∈ connectedComponentIn (part M i)ᶜ z) :
    M.partWinding i (plane x) = M.partWinding i (plane z) := by
  have hz : z ∈ (part M i)ᶜ := connectedComponentIn_nonempty_iff.1 ⟨x, h⟩
  exact M.isPieceFamily.eq_of_isPreconnected i (plane '' connectedComponentIn (part M i)ᶜ z)
    (isPreconnected_connectedComponentIn.image _ plane.continuous.continuousOn)
    (disjoint_left.2 fun _ ⟨y, hy, hyz⟩ hp => connectedComponentIn_subset _ _ hy
      (show plane y ∈ M.partSet i from hyz ▸ hp)) _ ⟨x, h, rfl⟩ _
    ⟨z, mem_connectedComponentIn hz, rfl⟩

end

variable {A : P.toRaw.ComplexDrawing o.toRaw k} {ι : Type} (M : A.PartData ι P.loops)

private theorem piece_eq {d d' : P.Dart} (h : P.nextCorner.SameCycle d d') :
    M.piece d.1 = M.piece d'.1 := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ih.trans (M.isPieceMap.edge _).symm

/-- The part of a region of the code, and the winding numbers about this part. -/
private def value : Region P → (ι ⊕ Fin P.loops) × ((P.Dart → ℤ) → ℤ) :=
  fun r : Quotient (regionSetoid P) ⊕ Fin P.loops × Bool =>
    r.elim (Quotient.lift (fun d => (.inl (M.piece d.1), A.rightWinding M.piece d)) fun _ _ h =>
      Prod.ext (congrArg Sum.inl (piece_eq M h)) (rightWinding_eq_of_sameCycle M.isPieceMap h))
      fun j => (.inr j.1, if j.2 then 1 else 0)

private theorem value_injective : Function.Injective (value M) := by
  have hs : ∀ s t : Bool, (if s then (1 : (P.Dart → ℤ) → ℤ) else 0) = (if t then 1 else 0) →
      s = t := by
    have h0 : (1 : (P.Dart → ℤ) → ℤ) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
    rintro (_ | _) (_ | _) h
    exacts [rfl, absurd h.symm h0, absurd h h0, rfl]
  rintro (r | ⟨i, s⟩) (r' | ⟨j, t⟩) h
  · obtain ⟨d, rfl⟩ := Quotient.exists_rep r
    obtain ⟨d', rfl⟩ := Quotient.exists_rep r'
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact congrArg Sum.inl
      (Quotient.sound (sameCycle_of_rightWinding_eq M.isPieceMap (Sum.inl_injective h1) h2))
  · obtain ⟨d, rfl⟩ := Quotient.exists_rep r
    exact absurd (congrArg Prod.fst h : Sum.inl (M.piece d.1) = Sum.inr j) Sum.inl_ne_inr
  · obtain ⟨d, rfl⟩ := Quotient.exists_rep r'
    exact absurd (congrArg Prod.fst h : Sum.inr i = Sum.inl (M.piece d.1)) Sum.inr_ne_inl
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact congrArg Sum.inr (Prod.ext (Sum.inr_injective h1) (hs s t h2))

variable [Finite ι]

/-- The points next to a dart, on its right, have the winding numbers of the region of the dart. -/
private theorem eventually_partWinding {d : P.Dart} {θ : ℝ} (hθ : θ ∈ Ioo 0 (A.len d)) {w : ℂ}
    (hw : cross (o.toRaw.sgn d * A.velocity (A.comp d) (A.par d + o.toRaw.sgn d * θ)) w < 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      A.curve (A.comp d) (A.par d + o.toRaw.sgn d * θ) + ε * w ∉ M.partSet (.inl (M.piece d.1)) ∧
      M.partWinding (.inl (M.piece d.1))
        (A.curve (A.comp d) (A.par d + o.toRaw.sgn d * θ) + ε * w) = A.rightWinding M.piece d := by
  classical
  refine (M.eventually_partWinding_eq_sideValue hθ hw).mono fun ε h => ⟨h.1 _, (h.2 _).trans ?_⟩
  unfold PartData.sideValue PlaneMap.nestedValue
  rw [Function.update_self]

/-- The regions of the code have the winding numbers of the points off the parts. -/
private theorem exists_value_iff (i : ι ⊕ Fin P.loops) (w : (P.Dart → ℤ) → ℤ) :
    (∃ r, value M r = (i, w)) ↔ ∃ x ∉ part M i, M.partWinding i (plane x) = w := by
  classical
  constructor
  · rintro ⟨r | ⟨j, s⟩, h⟩
    · obtain ⟨d, rfl⟩ := Quotient.exists_rep r
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      obtain ⟨θ, hθ, u, hu⟩ := exists_cross_neg (A := A) d
      obtain ⟨ε, hε, hε'⟩ := (eventually_partWinding M hθ hu).exists
      refine ⟨plane.symm _, fun hm => hε ?_, (congrArg _ (plane.apply_symm_apply _)).trans hε'⟩
      exact plane.apply_symm_apply (A.curve (A.comp d) (A.par d + o.toRaw.sgn d * θ) + ε * u) ▸ hm
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      obtain ⟨q, hq, hin⟩ : ∃ q ∉ M.loopSet j, (q ∈ Jordan.inside (M.loopSet j) ↔ s = true) := by
        cases s
        · obtain ⟨q, -, hq, hoff, -⟩ := M.exists_dist_lt_partWinding_eq_outerValue j 0 one_pos
          exact ⟨q, hoff (.inr j), by
            simpa using fun h => (Jordan.disjoint_inside_outside _).le_bot ⟨h, hq⟩⟩
        · obtain ⟨q, -, hq, hoff, -⟩ := M.exists_dist_lt_partWinding_eq_innerValue j 0 one_pos
          exact ⟨q, hoff (.inr j), by simpa using hq⟩
      refine ⟨plane.symm q, fun hm => hq ?_, ?_⟩
      · exact plane.apply_symm_apply q ▸ hm
      · rw [plane.apply_symm_apply]
        exact if_congr hin rfl rfl
  · rintro ⟨x, hx, rfl⟩
    rcases i with i | j
    · obtain ⟨c, rfl⟩ := M.piece_surjective i
      obtain ⟨d, hd, he⟩ := exists_rightWinding_eq M.isPieceMap c hx
      exact ⟨regionAt P d, Prod.ext (congrArg Sum.inl hd) he.symm⟩
    · exact ⟨loopSide P j (decide (plane x ∈ Jordan.inside (M.loopSet j))),
        Prod.ext rfl (if_congr decide_eq_true_iff rfl rfl)⟩

omit [Finite ι] in
private theorem part_nonempty (i : ι ⊕ Fin P.loops) : (part M i).Nonempty :=
  ⟨plane.symm (M.partPoint i), by
    show plane (plane.symm (M.partPoint i)) ∈ M.partSet i
    rw [plane.apply_symm_apply]
    exact M.partPoint_mem i⟩

omit [Finite ι] in
private theorem disjoint_part {i j : ι ⊕ Fin P.loops} (hij : i ≠ j) :
    Disjoint (part M i) (part M j) :=
  (M.isPieceFamily.disjoint i j hij).preimage _

omit [Finite ι] in
/-- The parts make up the curves. -/
private theorem curves_eq (hc : ∀ i t, A.curve i t = planeToComplex (D i t))
    (hcov : ∀ i, (∃ d, A.comp d = i) ∨ ∃ j, M.free j = i) :
    ⋃ i, range (D i) = ⋃ i, part M i := by
  refine Subset.antisymm (iUnion_subset fun j => ?_) (iUnion_subset fun i y hy => ?_)
  · rintro _ ⟨t, rfl⟩
    obtain ⟨p, hp⟩ := M.curve_mem_partSet hcov j t
    exact mem_iUnion.2 ⟨p, show planeToComplex (D j t) ∈ M.partSet p from hc j t ▸ hp⟩
  · obtain ⟨j, t, hjt⟩ := M.partSet_subset_support i hy
    exact mem_iUnion.2 ⟨j, t, planeToComplex_injective ((hc j t).symm.trans hjt)⟩

/-- Each part is a component. -/
private theorem connectedComponentIn_part {i : ι ⊕ Fin P.loops} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ part M i) : connectedComponentIn (⋃ i, part M i) x = part M i :=
  connectedComponentIn_iUnion
    (fun i => (M.isPieceFamily.isCompact i).isClosed.preimage plane.continuous)
    (fun i => plane.toHomeomorph.isPreconnected_preimage.2 (M.isPieceFamily.isConnected i).2)
    (fun _ _ => disjoint_part M) hx

/-- **The regions of a diagram by pieces.**  The regions of the code of a plane diagram are the
components of the plane cut along one piece of the curves, for all pieces: the region with a given
corner is the component, cut along the piece of the crossing, that contains the corner. -/
theorem exists_region_equiv_sigma (h : P.IsMarking o D comp par) :
    ∃ e : Region P ≃ Σ K : components (⋃ i, range (D i)), components (K : Set _)ᶜ,
      ∀ d, D (comp d) (par d) ∈ (e (regionAt P d)).1.1 ∧
        ContainsCorner o D comp par (e (regionAt P d)).2.1 d := by
  obtain ⟨A, ι, _, M, hc, hv, rfl, rfl, hcov⟩ := exists_partData h
  rw [curves_eq M hc hcov]
  let R (r : Region P) (y : Σ K : components (⋃ i, part M i), components (K : Set _)ᶜ) : Prop :=
    y.1.1 = part M (value M r).1 ∧
      ∀ x ∈ y.2.1, M.partWinding (value M r).1 (plane x) = (value M r).2
  have h1 : ∀ r, ∃ y, R r y := fun r => by
    obtain ⟨z, hz, hw⟩ := (exists_value_iff M _ _).1 ⟨r, rfl⟩
    obtain ⟨x, hx⟩ := part_nonempty M (value M r).1
    exact ⟨⟨⟨_, x, mem_iUnion.2 ⟨_, hx⟩, connectedComponentIn_part M hx⟩, ⟨_, z, hz, rfl⟩⟩, rfl,
      fun y hy => (partWinding_eq M hy).trans hw⟩
  have h2 : ∀ r y y', R r y → R r y' → y = y' := by
    rintro r ⟨⟨K, hK⟩, ⟨_, z, hz, rfl⟩⟩ ⟨⟨K', hK'⟩, ⟨_, z', hz', rfl⟩⟩ ⟨h1, h2⟩ ⟨h1', h2'⟩
    obtain rfl : K = part M (value M r).1 := h1
    obtain rfl : K' = part M (value M r).1 := h1'
    have e := connectedComponentIn_eq (mem_component M hz hz'
      ((h2 z (mem_connectedComponentIn hz)).trans (h2' z' (mem_connectedComponentIn hz')).symm))
    exact congrArg (Sigma.mk _) (Subtype.ext e)
  have h3 : ∀ r r' y, R r y → R r' y → r = r' := by
    rintro r r' ⟨⟨K, hK⟩, ⟨_, z, hz, rfl⟩⟩ ⟨h1, h2⟩ ⟨h1', h2'⟩
    have hi : (value M r).1 = (value M r').1 := by
      by_contra hne
      obtain ⟨x, hx⟩ := part_nonempty M (value M r).1
      exact (disjoint_part M hne).le_bot ⟨hx, h1.symm.trans h1' ▸ hx⟩
    have hw := h2 z (mem_connectedComponentIn hz)
    rw [hi] at hw
    exact value_injective M
      (Prod.ext hi (hw.symm.trans (h2' z (mem_connectedComponentIn hz))))
  have h4 : ∀ y, ∃ r, R r y := by
    rintro ⟨⟨K, x, hx, hK⟩, ⟨_, z, hz, rfl⟩⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rw [connectedComponentIn_part M hi] at hK
    subst hK
    obtain ⟨r, hr⟩ := (exists_value_iff M i _).2 ⟨z, hz, rfl⟩
    refine ⟨r, by rw [hr], fun y hy => ?_⟩
    rw [hr]
    exact partWinding_eq M hy
  choose f hf using h1
  refine ⟨.ofBijective f ⟨fun r r' e => h3 r r' _ (hf r) (e ▸ hf r'),
    fun y => (h4 y).imp fun r hr => h2 r _ _ (hf r) hr⟩, fun d => ?_⟩
  show D (A.comp d) (A.par d) ∈ (f (regionAt P d)).1.1 ∧
    ContainsCorner o D A.comp A.par (f (regionAt P d)).2.1 d
  obtain ⟨hK, hC⟩ := hf (regionAt P d)
  generalize f (regionAt P d) = y at hK hC ⊢
  obtain ⟨⟨K, hK'⟩, ⟨_, z, hz, rfl⟩⟩ := y
  obtain rfl : K = part M (.inl (M.piece d.1)) := hK
  have hd : plane (D (A.comp d) (A.par d)) = A.point d := (hc _ _).symm
  refine ⟨?_, fun a b ha hb => ?_⟩
  · show plane _ ∈ M.partSet (.inl (M.piece d.1))
    rw [hd]
    exact point_mem_pieceSet M.isPieceMap d
  · obtain ⟨q, hq⟩ := A.exists_isRightOf d
    set T := connectedComponentIn A.supportᶜ q
    have hT : Disjoint T (M.partSet (.inl (M.piece d.1))) := disjoint_left.2 fun y hy hm =>
      connectedComponentIn_subset _ _ hy (M.partSet_subset_support _ hm)
    obtain ⟨θ, hθ, u, hu⟩ := exists_cross_neg (A := A) d
    obtain ⟨δ, hδ, -, hw⟩ := ((hq θ hθ u hu).and (eventually_partWinding M hθ hu)).exists
    filter_upwards [containsCorner_of_isRightOf hc hv hq a b ha hb] with ε hε
    exact mem_component M hz (fun hm => hT.le_bot ⟨hε, hm⟩)
      ((hC z (mem_connectedComponentIn hz)).trans (hw.symm.trans <|
        M.isPieceFamily.eq_of_isPreconnected _ T isPreconnected_connectedComponentIn hT _ hδ _ hε))

/-- **The regions of a connected diagram.**  The regions of the code of a connected plane diagram
are the components of the plane cut along its curves: the region with a given corner is the
component that contains the corner. -/
theorem exists_region_equiv (h : P.IsMarking o D comp par) (hD : IsConnected (⋃ i, range (D i))) :
    ∃ e : Region P ≃ components (⋃ i, range (D i))ᶜ,
      ∀ d, ContainsCorner o D comp par (e (regionAt P d)) d := by
  have hK : ∀ K ∈ components (⋃ i, range (D i)), K = ⋃ i, range (D i) := by
    rintro _ ⟨x, hx, rfl⟩
    exact hD.isPreconnected.connectedComponentIn hx
  have hS : ⋃ i, range (D i) ∈ components (⋃ i, range (D i)) := by
    obtain ⟨x, hx⟩ := hD.nonempty
    exact ⟨x, hx, hD.isPreconnected.connectedComponentIn hx⟩
  obtain ⟨e, he⟩ := exists_region_equiv_sigma h
  refine ⟨e.trans ⟨fun y => ⟨y.2.1,
      (congrArg (fun K => y.2.1 ∈ components Kᶜ) (hK _ y.1.2)).mp y.2.2⟩,
    fun C => ⟨⟨_, hS⟩, C⟩, ?_, fun _ => rfl⟩, fun d => (he d).2⟩
  rintro ⟨⟨K, hK'⟩, C⟩
  obtain rfl := hK K hK'
  rfl

/-- **Corners in one region.**  Two corners at one piece of a plane diagram have the same region of
the code exactly when one component of the plane cut along all curves contains both.  The diagram
need not be connected. -/
theorem regionAt_eq_iff_exists_component (h : P.IsMarking o D comp par) {d d' : P.Dart}
    (hd : D (comp d') (par d') ∈ connectedComponentIn (⋃ i, range (D i)) (D (comp d) (par d))) :
    regionAt P d = regionAt P d' ↔ ∃ C ∈ components (⋃ i, range (D i))ᶜ,
      ContainsCorner o D comp par C d ∧ ContainsCorner o D comp par C d' := by
  constructor
  · intro hr
    obtain ⟨A, hc, hv, rfl, rfl⟩ := h.toRaw.exists_complexDrawing
    obtain ⟨T, hT, hTs, h1, h2⟩ := A.exists_isRightOf_of_sameCycle (regionAt_eq_iff.1 hr)
    obtain ⟨θ, hθ, u, hu⟩ := exists_cross_neg (A := A) d
    obtain ⟨ε, hε⟩ := (h1 θ hθ u hu).exists
    set q := A.curve (A.comp d) (A.par d + o.toRaw.sgn d * θ) + ε * u
    have hsub := hT.subset_connectedComponentIn hε hTs
    have hS : plane.symm.toHomeomorph '' A.supportᶜ = (⋃ i, range (D i))ᶜ := by
      refine (plane.image_symm_eq_preimage _).trans (congrArg compl (ext fun x => ?_))
      rw [mem_iUnion]
      exact exists_congr fun i => exists_congr fun t => (hc i t ▸ planeToComplex_injective.eq_iff)
    refine ⟨plane ⁻¹' connectedComponentIn A.supportᶜ q, ⟨plane.symm q, hS ▸ ⟨q, hTs hε, rfl⟩, ?_⟩,
      containsCorner_of_isRightOf hc hv fun θ hθ u hu => (h1 θ hθ u hu).mono fun _ h => hsub h,
      containsCorner_of_isRightOf hc hv fun θ hθ u hu => (h2 θ hθ u hu).mono fun _ h => hsub h⟩
    rw [← hS]
    exact (plane.symm.toHomeomorph.image_connectedComponentIn (hTs hε)).symm.trans
      (plane.image_symm_eq_preimage _)
  · rintro ⟨_, ⟨x, hx, rfl⟩, h1, h2⟩
    obtain ⟨e, he⟩ := exists_region_equiv_sigma h
    refine e.injective ?_
    obtain ⟨hp, hC⟩ := he d
    obtain ⟨hp', hC'⟩ := he d'
    generalize e (regionAt P d) = y at hp hC ⊢
    generalize e (regionAt P d') = y' at hp' hC' ⊢
    obtain ⟨⟨_, z, hz, rfl⟩, ⟨_, w, hw, rfl⟩⟩ := y
    obtain ⟨⟨K', z', hz', hK'⟩, ⟨_, w', hw', rfl⟩⟩ := y'
    obtain rfl : connectedComponentIn (⋃ i, range (D i)) z = K' := by
      subst hK'
      rw [connectedComponentIn_eq hp, connectedComponentIn_eq hd, ← connectedComponentIn_eq hp']
    have key : ∀ {w : EuclideanSpace ℝ (Fin 2)} {f : P.Dart}, ContainsCorner o D comp par
        (connectedComponentIn (connectedComponentIn (⋃ i, range (D i)) z)ᶜ w) f →
        ContainsCorner o D comp par (connectedComponentIn (⋃ i, range (D i))ᶜ x) f →
        connectedComponentIn (connectedComponentIn (⋃ i, range (D i)) z)ᶜ w =
          connectedComponentIn (connectedComponentIn (⋃ i, range (D i)) z)ᶜ x := fun h h' => by
      obtain ⟨ε, hε, hε'⟩ := ((h 1 1 one_pos one_pos).and (h' 1 1 one_pos one_pos)).exists
      have hsub := isPreconnected_connectedComponentIn.subset_connectedComponentIn hε'
        ((connectedComponentIn_subset _ _).trans
          (compl_subset_compl.2 (connectedComponentIn_subset (⋃ i, range (D i)) z)))
      rw [connectedComponentIn_eq hε, connectedComponentIn_eq (hsub (mem_connectedComponentIn hx))]
    exact congrArg (Sigma.mk _) (Subtype.ext ((key hC h1).trans (key hC' h2).symm))

/-- **Isthmuses.**  A crossing of a plane diagram is an isthmus exactly when two of its four corners
lie in one component of the plane cut along the curves. -/
theorem isIsthmus_iff_exists_component (h : P.IsMarking o D comp par) (c : P.Crossing) :
    P.IsIsthmus c ↔ ∃ i j : ZMod 4, i ≠ j ∧ ∃ C ∈ components (⋃ i, range (D i))ᶜ,
      ContainsCorner o D comp par C (c, i) ∧ ContainsCorner o D comp par C (c, j) := by
  refine exists₂_congr fun i j => and_congr_right fun _ => regionAt_eq_iff.symm.trans
    (regionAt_eq_iff_exists_component h ?_)
  rw [show D (comp (c, j)) (par (c, j)) = D (comp (c, i)) (par (c, i)) from
    (h.toRaw.apply_dart_eq (c, j)).trans (h.toRaw.apply_dart_eq (c, i)).symm]
  exact mem_connectedComponentIn (mem_iUnion.2 ⟨_, _, rfl⟩)

end Published3.LinkDiagram
