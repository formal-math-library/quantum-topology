/-
Official interval bundles over a surface are the fibre atlases of the interiors.
-/
import Canon.Lemmas.Links3.Proofs.Knot.FibreAtlas
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Interval bundles and fibre atlases of the interior

An official interval bundle (`Published3.IntervalBundle`) has coordinates of the interior of a
three-manifold over the interior of a surface, and its fibres may be open or closed intervals.  A
fibre atlas (`Canon.FibreAtlas`) has coordinates of all of a manifold over all of a surface.  So the
official interval bundles with the projection `p` are the same as the fibre atlases of the map of
the interiors given by `p`, without any condition on the heights at the boundary.

## Main results

* `Published3.Links.FibreAtlas.exists_equiv`: the official interval bundles correspond to the fibre
  atlases of the interiors with given plane coordinates.
* `Published3.Links.FibreAtlas.isEmpty_fibreAtlas_of_isIBundleWithZeroSection`: a bundle of closed
  intervals has no fibre atlas over the whole surface.
-/

noncomputable section

namespace Published3.Links.FibreAtlas

open Canon Filter Set
open scoped Manifold ContDiff Topology

section Interior

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Type*} [TopologicalSpace K]
  {W : ModelWithCorners ℝ V K} {N : Type*} [TopologicalSpace N] [ChartedSpace K N]
  [IsManifold W ∞ N] {X : Type*} [TopologicalSpace X]

variable (W N) in
/-- The interior of a manifold, as an open submanifold. -/
def interiorOpens : TopologicalSpace.Opens N :=
  ⟨W.interior N, W.isOpen_interior (n := ∞) (by simp)⟩

variable (W N) in
/-- The inverse of the inclusion of the interior. -/
def interiorInv [h : Nonempty (interiorOpens W N)] : OpenPartialHomeomorph N (interiorOpens W N) :=
  ((interiorOpens W N).openPartialHomeomorphSubtypeCoe h).symm

variable [Nonempty (interiorOpens W N)] {φ : OpenPartialHomeomorph (interiorOpens W N) X}

/-- It takes interior points to themselves. -/
theorem interiorInv_coe (y : interiorOpens W N) : interiorInv W N (y : N) = y :=
  ((interiorOpens W N).openPartialHomeomorphSubtypeCoe ‹_›).left_inv (mem_univ y)

/-- A chart of the interior, as a chart of the manifold, is defined at the same points. -/
theorem mem_interiorInv_trans_source {y : N} : y ∈ (interiorInv W N ≫ₕ φ).source ↔
    ∃ hy : W.IsInteriorPoint y, (⟨y, hy⟩ : interiorOpens W N) ∈ φ.source := by
  have h : ∀ hy : W.IsInteriorPoint y, interiorInv W N y = ⟨y, hy⟩ := fun hy =>
    interiorInv_coe (⟨y, hy⟩ : interiorOpens W N)
  rw [OpenPartialHomeomorph.trans_source, interiorInv, OpenPartialHomeomorph.symm_source,
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
  exact ⟨fun h1 => ⟨h1.1, h h1.1 ▸ h1.2⟩, fun ⟨h1, h2⟩ =>
    ⟨h1, show interiorInv W N y ∈ φ.source from h h1 ▸ h2⟩⟩

/-- It has the same image. -/
theorem interiorInv_trans_target : (interiorInv W N ≫ₕ φ).target = φ.target :=
  inter_eq_left.2 fun _ _ => mem_univ _

end Interior

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {hM : Module.finrank ℝ E' = 3} {p : M → F} {o : Manifold.Orientation J M}

/-- A map which takes interior points to interior points, as a map of the interiors. -/
def interiorMap (hp : ∀ y, J.IsInteriorPoint y → I.IsInteriorPoint (p y)) (y : interiorOpens J M) :
    interiorOpens I F :=
  ⟨p y, hp y y.2⟩

/-- The fibre atlases of the map of the interiors that is given by `p`. -/
abbrev InteriorAtlas (hM : Module.finrank ℝ E' = 3) (o : Manifold.Orientation J M)
    (hp : ∀ y, J.IsInteriorPoint y → I.IsInteriorPoint (p y)) : Type _ :=
  Canon.FibreAtlas I J hM (o.restrictOpens (interiorOpens J M)).toOther (interiorMap hp)

/-- **An official interval bundle gives a fibre atlas of the interiors**, with the same heights up
to sign, for any plane coordinates over any open sets. -/
theorem exists_fibreAtlas_interior (B : IntervalBundle o I p) (L : E ≃L[ℝ] ℝ × ℝ)
    {U : interiorOpens I F → Set (interiorOpens I F)}
    (hU : ∀ b, IsOpen (U b) ∧ b ∈ U b ∧ U b ⊆ (extChartAt I b).source) :
    ∃ A : InteriorAtlas hM o B.isBundleOfIntervals.isInteriorPoint_proj, A.model = L ∧ A.base = U ∧
      ∀ c ∈ B.charts, ∀ y : interiorOpens J M, (y : M) ∈ c.1.source →
        |c.1 y 2| = |A.height (interiorMap B.isBundleOfIntervals.isInteriorPoint_proj y) y| := by
  classical
  have h0 : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num
  have hp : ContMDiff J I ∞ (interiorMap B.isBundleOfIntervals.isInteriorPoint_proj) := fun y =>
    (ContMDiffAt.subtypeVal_comp_iff _ _ _).1
      (B.isBundleOfIntervals.contMDiff.comp contMDiff_subtype_val y)
  choose c hc hxc using fun x : interiorOpens I F => B.exists_mem_source' x x.2
  have hP := fun x => B.isProductChart' _ (hc x)
  have hint : ∀ x z : interiorOpens I F, (z : F) ∈ (c x).2.source → ∀ v ∈ Ioo (-1 : ℝ) 1,
      J.IsInteriorPoint (IsProductChart.fibrePoint (c x).1 (c x).2 (z : F) v) :=
    fun x z hz v hv => by
      have h1 := (hP x).fibrePoint_mem_source hz hv
      rw [(hP x).source_eq] at h1
      exact h1.1
  have hsrc : ∀ x, ∀ y : interiorOpens J M, p y ∈ (c x).2.source → (y : M) ∈ (c x).1.source :=
    fun x y hy => by
      rw [(hP x).source_eq]
      exact ⟨y.2, hy⟩
  let C : interiorOpens I F →
      FibreCoordinate I J (interiorMap B.isBundleOfIntervals.isInteriorPoint_proj) := fun x =>
    { domain := {z | (z : F) ∈ (c x).2.source}
      coord := fun y => (c x).1 y 2
      lift := fun z v => if h : J.IsInteriorPoint (IsProductChart.fibrePoint (c x).1 (c x).2 z v)
        then ⟨_, h⟩ else ⟨_, hint z z (hxc z) 0 h0⟩
      isOpen_domain := (c x).2.open_source.preimage continuous_subtype_val
      coord_mem := fun y hy => (hP x).height_mem (hsrc x y hy)
      proj_lift := fun z hz v hv => by
        rw [dif_pos (hint x z hz v hv)]
        exact Subtype.ext ((hP x).proj_fibrePoint hz hv)
      coord_lift := fun z hz v hv => by
        rw [dif_pos (hint x z hz v hv)]
        change (c x).1 (IsProductChart.fibrePoint (c x).1 (c x).2 z v) 2 = v
        rw [IsProductChart.fibrePoint, (c x).1.right_inv ((hP x).mem_target hz hv)]
        rfl
      lift_coord := fun y hy => by
        have h1 := (hP x).fibrePoint_eq (hsrc x y hy)
        refine Subtype.ext ?_
        rw [dif_pos (show J.IsInteriorPoint (IsProductChart.fibrePoint (c x).1 (c x).2
          (interiorMap B.isBundleOfIntervals.isInteriorPoint_proj y : F) ((c x).1 y 2)) from
            h1.symm ▸ y.2)]
        exact h1
      contMDiffOn_coord := fun y hy => by
        have h1 := (hP x).contMDiffOn.contMDiffAt ((c x).1.open_source.mem_nhds (hsrc x y hy))
        have h2 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 2 := by fun_prop
        exact (h2.contMDiff.contMDiffAt.comp y
          (h1.comp y contMDiff_subtype_val.contMDiffAt)).contMDiffWithinAt
      contMDiffOn_lift := by
        rintro ⟨z, v⟩ ⟨hz, hv⟩
        refine ContMDiffAt.contMDiffWithinAt ((ContMDiffAt.subtypeVal_comp_iff _ _ _).1 ?_)
        have h1 := (contMDiffAt_fibrePoint (hP x) hz hv).comp (z, v)
          (f := fun w : interiorOpens I F × ℝ => ((w.1 : F), w.2))
          ((contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffAt
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [(((c x).2.open_source.preimage continuous_subtype_val).prod
          isOpen_Ioo).mem_nhds (show (z, v) ∈ _ ×ˢ Ioo (-1 : ℝ) 1 from ⟨hz, hv⟩)] with w hw
        exact congrArg Subtype.val (dif_pos (hint x w.1 hw.1 w.2 hw.2)) }
  obtain ⟨A, hL, hA, habs⟩ := exists_of_coordinates (hM := hM)
    (o.restrictOpens (interiorOpens J M)).toOther hp (C := C) hxc (fun x x' y hx hx' =>
      B.abs_height_eq' _ (hc x) _ (hc x') y ⟨hsrc x y hx, hsrc x' y hx'⟩) L hU
  refine ⟨A, hL, hA, fun c' hc' y hy => ?_⟩
  rw [habs]
  exact B.abs_height_eq' _ (hc _) _ hc' y ⟨hsrc _ y (hxc _), hy⟩

omit [FiniteDimensional ℝ E'] in
/-- Product coordinates of the interiors are product coordinates. -/
theorem isProductChart_of_interior {hp : ∀ y, J.IsInteriorPoint y → I.IsInteriorPoint (p y)}
    [Nonempty (interiorOpens J M)] [Nonempty (interiorOpens I F)]
    {φ : OpenPartialHomeomorph (interiorOpens J M) (EuclideanSpace ℝ (Fin 3))}
    {e : OpenPartialHomeomorph (interiorOpens I F) (EuclideanSpace ℝ (Fin 2))}
    (h : IsProductChart (o.restrictOpens (interiorOpens J M)) I (interiorMap hp) φ e) :
    IsProductChart o I p (interiorInv J M ≫ₕ φ) (interiorInv I F ≫ₕ e) := by
  have hφ : ∀ y : interiorOpens J M, (interiorInv J M ≫ₕ φ) y = φ y := fun y =>
    congrArg φ (interiorInv_coe y)
  have he : ∀ x : interiorOpens I F, (interiorInv I F ≫ₕ e) x = e x := fun x =>
    congrArg e (interiorInv_coe x)
  have hφs : ∀ y : interiorOpens J M, y ∈ φ.source →
      ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (interiorInv J M ≫ₕ φ) y := fun y hy => by
    refine contMDiffAt_subtype_iff.1 ?_
    exact (h.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hy)).congr_of_eventuallyEq
      (.of_forall hφ)
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨h1, h2⟩ := mem_interiorInv_trans_source.1 hy
    exact (hφs ⟨y, h1⟩ h2).contMDiffWithinAt
  · intro y hy
    obtain ⟨h1, h2⟩ := mem_interiorInv_trans_source.1 hy
    refine (o.restrictOpens_preserves (interiorOpens J M) ⟨y, h1⟩).of_comp_right ?_
      ((hφs ⟨y, h1⟩ h2).mdifferentiableAt (by simp))
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
    exact (h.preservesAt _ h2).congr_of_eventuallyEq (.of_forall fun y => (hφ y).symm)
  · intro x hx
    obtain ⟨h1, h2⟩ := mem_interiorInv_trans_source.1 hx
    refine (contMDiffAt_subtype_iff (x := (⟨x, h1⟩ : interiorOpens I F)).1 ?_).contMDiffWithinAt
    exact (h.base.1.contMDiffAt (e.open_source.mem_nhds h2)).congr_of_eventuallyEq (.of_forall he)
  · intro q hq
    exact (contMDiff_subtype_val.contMDiffAt.comp q (h.base.2.contMDiffAt
      (e.open_target.mem_nhds hq.1))).contMDiffWithinAt
  · ext y
    rw [mem_interiorInv_trans_source, h.source_eq]
    constructor
    · rintro ⟨h1, -, h2⟩
      exact ⟨h1, mem_interiorInv_trans_source.2 ⟨_, h2⟩⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨_, h3⟩ := mem_interiorInv_trans_source.1 h2
      exact ⟨h1, J.isInteriorPoint_iff_isInteriorPoint_val.2 h1, h3⟩
  · rw [interiorInv_trans_target, interiorInv_trans_target, h.target_eq]
  · intro y hy
    obtain ⟨h1, h2⟩ := mem_interiorInv_trans_source.1 hy
    exact (congrArg Diagram.vertProj (hφ ⟨y, h1⟩)).trans
      ((h.vertProj_eq _ h2).trans (he ⟨p y, hp y h1⟩).symm)

/-- **A fibre atlas of the interiors gives an official interval bundle**, whose coordinates are all
product coordinates with the same heights up to sign. -/
theorem exists_intervalBundle_interior [T2Space F] (h : IsBundleOfIntervals J I p)
    {hp : ∀ y, J.IsInteriorPoint y → I.IsInteriorPoint (p y)} (A : InteriorAtlas hM o hp) :
    ∃ B : IntervalBundle o I p, ∀ c, c ∈ B.charts ↔ IsProductChart o I p c.1 c.2 ∧
      ∀ y : interiorOpens J M, (y : M) ∈ c.1.source →
        |c.1 y 2| = |A.height (interiorMap hp y) y| := by
  refine ⟨⟨h, {c | IsProductChart o I p c.1 c.2 ∧ ∀ y : interiorOpens J M, (y : M) ∈ c.1.source →
    |c.1 y 2| = |A.height (interiorMap hp y) y|}, fun c hc => hc.1, fun x hx => ?_,
    fun c hc c' hc' y hy => ?_⟩, fun c => Iff.rfl⟩
  · have h0 : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num
    let b : interiorOpens I F := ⟨x, hx⟩
    have : Nonempty (interiorOpens I F) := ⟨b⟩
    have : Nonempty (interiorOpens J M) := ⟨A.point b b 0⟩
    refine ⟨(interiorInv J M ≫ₕ totalChart A b, interiorInv I F ≫ₕ baseChart A b),
      ⟨isProductChart_of_interior (isProductChart A b), fun y hy => ?_⟩,
      mem_interiorInv_trans_source.2 ⟨hx, (mem_baseChart_source A b).2
        ⟨I.isInteriorPoint_iff_isInteriorPoint_val.2 hx, A.mem_base b⟩⟩⟩
    obtain ⟨_, h1⟩ := mem_interiorInv_trans_source.1 hy
    rw [← abs_height_eq A b h1.2]
    exact congrArg (fun w => |totalChart A b w 2|) (interiorInv_coe y)
  · have h1 : J.IsInteriorPoint y := by
      have := hy.1
      rw [hc.1.source_eq] at this
      exact this.1
    rw [hc.2 ⟨y, h1⟩ hy.1, hc'.2 ⟨y, h1⟩ hy.2]

/-- Two fibre atlases with the plane coordinates `L` over the open sets `U` are **the same** if they
have the same heights and the same points over these sets; elsewhere their values mean nothing. -/
def atlasSetoid (hM : Module.finrank ℝ E' = 3) (o : ManifoldOrientation J M) (p : M → F)
    (L : E ≃L[ℝ] ℝ × ℝ) (U : F → Set F) :
    Setoid {A : Canon.FibreAtlas I J hM o p // A.model = L ∧ A.base = U} where
  r A A' := ∀ b, ∀ x ∈ U b, (∀ y, p y = x → A'.1.height b y = A.1.height b y) ∧
    ∀ v ∈ Ioo (-1 : ℝ) 1, A'.1.point b x v = A.1.point b x v
  iseqv := ⟨fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
    fun h b x hx => ⟨fun y hy => ((h b x hx).1 y hy).symm, fun v hv => ((h b x hx).2 v hv).symm⟩,
    fun h h' b x hx => ⟨fun y hy => ((h' b x hx).1 y hy).trans ((h b x hx).1 y hy),
      fun v hv => ((h' b x hx).2 v hv).trans ((h b x hx).2 v hv)⟩⟩

/-- Two official interval bundles are **the same** if the points have the same heights in both, up
to sign; then their coordinates form one official interval bundle. -/
def bundleSetoid (o : Manifold.Orientation J M) (p : M → F) : Setoid (IntervalBundle o I p) where
  r B B' := ∀ c ∈ B.charts, ∀ c' ∈ B'.charts, ∀ y ∈ c.1.source ∩ c'.1.source,
    |c'.1 y 2| = |c.1 y 2|
  iseqv := ⟨fun B => B.abs_height_eq', fun h c hc c' hc' y hy => (h c' hc' c hc y hy.symm).symm,
    fun {B B' B''} h h' c hc c' hc' y hy => by
      have hi := hy.1
      rw [(B.isProductChart' c hc).source_eq] at hi
      obtain ⟨d, hd, hyd⟩ := exists_mem_source B' hi.1
      exact (h' d hd c' hc' y ⟨hyd, hy.2⟩).trans (h c hc d hd y ⟨hy.1, hyd⟩)⟩

/-- **Official interval bundles are the fibre atlases of the interiors.**  Let `p` be a smooth
bundle of intervals.  Then the official interval bundles with the projection `p` correspond to the
fibre atlases of the map of the interiors, with given plane coordinates over given open sets.  The
points have the same heights in both, up to sign. -/
theorem exists_equiv [T2Space F] (hb : IsBundleOfIntervals J I p) (L : E ≃L[ℝ] ℝ × ℝ)
    {U : interiorOpens I F → Set (interiorOpens I F)}
    (hU : ∀ b, IsOpen (U b) ∧ b ∈ U b ∧ U b ⊆ (extChartAt I b).source) :
    ∃ e : Quotient (atlasSetoid (I := I) hM (o.restrictOpens (interiorOpens J M)).toOther
        (interiorMap hb.isInteriorPoint_proj) L U) ≃ Quotient (bundleSetoid (I := I) o p),
      ∀ A B, e ⟦A⟧ = ⟦B⟧ ↔ ∀ c ∈ B.charts, ∀ y : interiorOpens J M, (y : M) ∈ c.1.source →
        |c.1 y 2| = |A.1.height (interiorMap hb.isInteriorPoint_proj y) y| := by
  have hp := hb.isInteriorPoint_proj
  let S := atlasSetoid (I := I) hM (o.restrictOpens (interiorOpens J M)).toOther
    (interiorMap hp) L U
  let T := bundleSetoid (I := I) o p
  let R : {A : InteriorAtlas hM o hp // A.model = L ∧ A.base = U} → IntervalBundle o I p → Prop :=
    fun A B => ∀ c ∈ B.charts, ∀ y : interiorOpens J M, (y : M) ∈ c.1.source →
      |c.1 y 2| = |A.1.height (interiorMap hp y) y|
  have h1 : ∀ A, ∃ B, R A B := fun A => by
    obtain ⟨B, hB⟩ := exists_intervalBundle_interior hb A.1
    exact ⟨B, fun c hc => ((hB c).1 hc).2⟩
  have h2 : ∀ B, ∃ A, R A B := fun B => by
    obtain ⟨A, hL, hA, h⟩ := exists_fibreAtlas_interior (hM := hM) B L hU
    exact ⟨⟨A, hL, hA⟩, h⟩
  -- two atlases are the same exactly when their interval bundles are the same
  have h3 : ∀ A B, R A B → ∀ A' B', R A' B' → (S A A' ↔ T B B') := by
    intro A B h A' B' h'
    constructor
    · intro hA c hc c' hc' y hy
      have hi := hy.1
      rw [(B.isProductChart' c hc).source_eq] at hi
      rw [h c hc ⟨y, hi.1⟩ hy.1, h' c' hc' ⟨y, hi.1⟩ hy.2,
        (hA (interiorMap hp ⟨y, hi.1⟩) _ (hU _).2.1).1 _ rfl]
    · intro hB b x hx
      have habs : ∀ y : interiorOpens J M, J.IsInteriorPoint y →
          |A'.1.height (interiorMap hp y) y| = |A.1.height (interiorMap hp y) y| := fun y _ => by
        obtain ⟨c, hc, hyc⟩ := exists_mem_source B y.2
        obtain ⟨c', hc', hyc'⟩ := exists_mem_source B' y.2
        rw [← h c hc y hyc, ← h' c' hc' y hyc', hB c hc c' hc' y ⟨hyc, hyc'⟩]
      have hx1 : x ∈ A.1.base b := by rwa [A.2.2]
      have hx2 : x ∈ A'.1.base b := by rwa [A'.2.2]
      have hL := A'.2.1.trans A.2.1.symm
      exact ⟨fun y hy => height_eq habs hL (hy.symm ▸ hx1) (hy.symm ▸ hx2),
        fun v hv => point_eq habs hL hx1 hx2 hv⟩
  choose f hf using h1
  let g : Quotient S → Quotient T :=
    Quotient.map f fun A A' h => (h3 A _ (hf A) A' _ (hf A')).1 h
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨A⟩ ⟨A'⟩ h
      exact Quotient.sound ((h3 A _ (hf A) A' _ (hf A')).2 (Quotient.exact h))
    · rintro ⟨B⟩
      obtain ⟨A, hA⟩ := h2 B
      exact ⟨⟦A⟧, Quotient.sound ((h3 A _ (hf A) A _ hA).1 (Setoid.refl' _ A))⟩
  refine ⟨Equiv.ofBijective g hg, fun A B => ?_⟩
  change (⟦f A⟧ : Quotient T) = ⟦B⟧ ↔ R A B
  rw [Quotient.eq]
  refine ⟨fun h c hc y hy => ?_, fun h => (h3 A _ (hf A) A _ h).1 (Setoid.refl' _ A)⟩
  obtain ⟨c', hc', hyc'⟩ := exists_mem_source (f A) y.2
  rw [h c' hc' c hc y ⟨hyc', hy⟩, hf A c' hc' y hyc']

omit [IsManifold I ∞ F] in
/-- **The condition at the boundary cannot be dropped.**  A bundle of closed intervals has no fibre
atlas, but its interior has one. -/
theorem isEmpty_fibreAtlas_of_isIBundleWithZeroSection [Nonempty F] {s : F → M}
    (h : Manifold.IsIBundleWithZeroSection J I p s) (o : ManifoldOrientation J M) :
    IsEmpty (Canon.FibreAtlas I J hM o p) := by
  refine ⟨fun A => ?_⟩
  obtain ⟨b⟩ := ‹Nonempty F›
  obtain ⟨e, hb, -⟩ := h b
  have h1 : IsCompact (p ⁻¹' {b}) :=
    isCompact_iff_compactSpace.2 (e.preimageSingletonHomeomorph hb).symm.compactSpace
  have h2 : A.height b '' (p ⁻¹' {b}) = Ioo (-1) 1 := by
    refine Subset.antisymm (image_subset_iff.2 fun y hy => ?_) fun v hv => ?_
    · exact A.height_mem b y (hy.symm ▸ A.mem_base b)
    · exact ⟨_, A.proj_point b b (A.mem_base b) v hv, A.height_point b b (A.mem_base b) v hv⟩
  have h3 : ContinuousOn (A.height b) (p ⁻¹' {b}) :=
    (A.contMDiffOn_height b).continuousOn.mono fun y hy => hy.symm ▸ A.mem_base b
  have h4 := isClosed_Ioo_iff.1 (h2 ▸ h1.image_of_continuousOn h3).isClosed
  norm_num at h4

end Published3.Links.FibreAtlas
