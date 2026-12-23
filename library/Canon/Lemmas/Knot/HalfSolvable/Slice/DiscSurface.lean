/-
The surfaces and tori of the half-solution of an algebraically slice knot.
-/
import Canon.Knot.Solvable
import Canon.Lemmas.Knot.HalfSolvable.Slice.CutPart
import Canon.Lemmas.Knot.HalfSolvable.Slice.HandlebodyCore
import Canon.Lemmas.Knot.Solvable.Transfer
import Canon.Lemmas.TopManifold.CappedSurface
import Mathlib.Analysis.Complex.Isometry

/-!
# The surfaces and tori of a solution

Let a space `W` be covered by closed copies of the 4-ball and of `H × S¹`, for the standard solid
`H`, that meet only over the frontier of `H`.  Let surfaces with one boundary circle be pushed into
the ball with tubes, which go along the circle to the bands `meridian × arc` of the handlebody
piece.  Each of them, capped by the meridian disc, is a framed surface of every depth and a dual of
the torus over its core.  If the pushed surfaces are disjoint, so are the capped ones.

## Main results

* `TopManifold.MeetOnceTransversely.congr_open`: the relation only depends on an open set about
  the meeting point.
* `Knot.HalfSolvable.exists_framedSurfaces`: the surfaces.
-/

open Set Metric Topology Surface.StandardSolid

noncomputable section

/-- The plane. -/
private abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2)

/-- The space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The 4-ball. -/
private abbrev B₄ : Type := ↥(closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)

namespace TopManifold

/-- Meeting transversely in one point only depends on the sets inside an open set that contains
their common points. -/
theorem MeetOnceTransversely.congr_open {W : Type*} [TopologicalSpace W] {S T S' T' U : Set W}
    (h : MeetOnceTransversely S T) (hU : IsOpen U) (hST : S ∩ T ⊆ U) (hST' : S' ∩ T' ⊆ U)
    (hS : S' ∩ U = S ∩ U) (hT : T' ∩ U = T ∩ U) : MeetOnceTransversely S' T' := by
  obtain ⟨p, hp, Φ, hpΦ, hΦS, hΦT⟩ := h
  have hpU : p ∈ U := hST (hp.ge rfl)
  have key : ∀ (A A' : Set W) (P : Set (EuclideanSpace ℝ (Fin 4))), A' ∩ U = A ∩ U →
      Φ '' (Φ.source ∩ A) = Φ.target ∩ P →
      (Φ.restrOpen U hU) '' ((Φ.restrOpen U hU).source ∩ A') = (Φ.restrOpen U hU).target ∩ P := by
    intro A A' P hA hP
    have hAU : ∀ x ∈ U, (x ∈ A' ↔ x ∈ A) := fun x hx => by
      simpa [hx] using Set.ext_iff.1 hA x
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hxA⟩, rfl⟩
      rw [OpenPartialHomeomorph.restrOpen_source] at hx
      refine ⟨(Φ.restrOpen U hU).map_source (by rwa [OpenPartialHomeomorph.restrOpen_source]), ?_⟩
      exact (hP.le ⟨x, ⟨hx.1, (hAU x hx.2).1 hxA⟩, rfl⟩).2
    · rintro ⟨hy, hyP⟩
      have hy' := (Φ.restrOpen U hU).map_target hy
      rw [OpenPartialHomeomorph.restrOpen_source] at hy'
      obtain ⟨x, ⟨hx, hxA⟩, rfl⟩ := hP.ge
        ⟨show y ∈ Φ.target from hy.1, hyP⟩
      have hxU : x ∈ U := by
        have : Φ.symm (Φ x) ∈ U := hy'.2
        rwa [Φ.left_inv hx] at this
      exact ⟨x, ⟨by rw [OpenPartialHomeomorph.restrOpen_source]; exact ⟨hx, hxU⟩,
        (hAU x hxU).2 hxA⟩, rfl⟩
  refine ⟨p, ?_, Φ.restrOpen U hU, by rw [OpenPartialHomeomorph.restrOpen_source]
                                      exact ⟨hpΦ, hpU⟩, key S S' _ hS hΦS, key T T' _ hT hΦT⟩
  rw [← inter_eq_left.2 hST', ← hp, ← inter_eq_left.2 hST, inter_inter_distrib_right,
    inter_inter_distrib_right S, hS, hT]

end TopManifold

namespace Knot.HalfSolvable

open SliceBoundary (arcPoint isOpenEmbedding_arcPoint)

/-- The closed unit discs of the Euclidean and of the complex plane. -/
def discToComplex : closedBall (0 : E₂) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
  Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.subtype fun x => by
    rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff,
      LinearIsometryEquiv.coe_toHomeomorph, LinearIsometryEquiv.norm_map]

/-- The unit circle goes to the unit circle, point by point. -/
theorem discToComplex_circleDisc (z : Circle) :
    (discToComplex (TopManifold.circleDisc z) : ℂ) = z := by
  show Complex.orthonormalBasisOneI.repr.symm (Surface.circlePlane z) = z
  rw [LinearIsometryEquiv.symm_apply_eq]
  ext i
  fin_cases i <;> simp [Surface.circlePlane]

/-- A point of a meridian disc outside the interior of the solid is on its circle. -/
theorem norm_eq_one_of_notMem_interior {g : ℕ} (k : Fin g) {w : ℝ} (hw : |w| ≤ bandWidth g) {u : ℂ}
    (hu : ‖u‖ ≤ 1) (h : discPoint k w u ∉ interior (Manifold3.smoothHandlebody g)) : ‖u‖ = 1 := by
  have hre : -1 ≤ u.re := (abs_le.1 ((Complex.abs_re_le_norm u).trans hu)).1
  rw [← discPoint_mem_standard_iff k hw hu,
    show Surface.standard g = {q | Surface.StandardModel.defect g q = 0} from
      Surface.StandardModel.carrier_eq_zeroSet g]
  rw [Manifold3.interior_smoothHandlebody] at h
  have h' := discPoint_mem k hw hu
  rw [Manifold3.smoothHandlebody_eq] at h'
  exact le_antisymm h' (not_lt.1 h)

variable {g : ℕ}

/-- The tube of a meridian disc in `H × S¹` given by small parameters of the band and of the arc. -/
def discTube (k : Fin g) (q : E₂ → Ioo (-bandWidth g) (bandWidth g) × ℝ)
    (p : closedBall (0 : E₂) 1 × E₂) : Manifold3.smoothHandlebody g × Circle :=
  ((discBand k (discToComplex p.1, (q p.2).1)).1, arcPoint (q p.2).2)

/-- The tube of a meridian disc is openly embedded. -/
theorem isOpenEmbedding_discTube (k : Fin g) {q : E₂ → Ioo (-bandWidth g) (bandWidth g) × ℝ}
    (hq : IsOpenEmbedding q) : IsOpenEmbedding (discTube k q) :=
  (((isOpen_bandSet k).isOpenEmbedding_subtypeVal.comp (discBand k).isOpenEmbedding).prodMap
    isOpenEmbedding_arcPoint).comp
      ((Homeomorph.prodAssoc _ _ _).symm.isOpenEmbedding.comp
        (discToComplex.isOpenEmbedding.prodMap hq))

/-- The zero section of the tube is the meridian disc at the height `1`. -/
theorem range_discTube_zero (k : Fin g) {q : E₂ → Ioo (-bandWidth g) (bandWidth g) × ℝ}
    (hw : ((q 0).1 : ℝ) = 0) (hs : (q 0).2 = 0) :
    (range fun u => discTube k q (u, 0)) = discSlice k 1 := by
  have h1 : arcPoint 0 = 1 := by simp [arcPoint]
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨?_, (discBand k (discToComplex u, (q 0).1)).2.2, ?_⟩
    · show discPoint k (q 0).1 _ 0 = _
      rw [discPoint_zero, hw, add_zero]
    · show arcPoint (q 0).2 = 1
      rw [hs, h1]
  · rintro ⟨h0, hy, hθ⟩
    have hb : x.1 ∈ bandSet k := ⟨by rw [h0, sub_self, abs_zero]; exact bandWidth_pos k, hy⟩
    obtain ⟨p, hp⟩ := (discBand k).surjective ⟨x.1, hb⟩
    have hp0 : (p.2 : ℝ) = 0 := by
      have := congrArg (fun y : bandSet k => (y.1 : E₃) 0) hp
      simp only [discBand_apply, discPoint_zero, h0] at this
      linarith
    refine ⟨discToComplex.symm p.1, Prod.ext ?_ (by rw [hθ]; exact (congrArg arcPoint hs).trans h1)⟩
    show (discBand k (discToComplex (discToComplex.symm p.1), (q 0).1)).1 = x.1
    rw [Homeomorph.apply_symm_apply, show (q 0).1 = p.2 from Subtype.ext (hw.trans hp0.symm),
      Prod.mk.eta, hp]

/-- The points of `H × S¹` over the interior of the solid. -/
def interiorPart (g : ℕ) : Set (Manifold3.smoothHandlebody g × Circle) :=
  {x | (x.1 : E₃) ∈ interior (Manifold3.smoothHandlebody g)}

/-- The part over the interior is open. -/
theorem isOpen_interiorPart (g : ℕ) : IsOpen (interiorPart g) :=
  isOpen_interior.preimage (continuous_subtype_val.comp continuous_fst)

/-- The tori lie over the interior. -/
theorem coreTorus_subset_interiorPart (k : Fin g) : coreTorus k ⊆ interiorPart g := by
  rintro x ⟨⟨z, hz⟩, -⟩
  show (x.1 : E₃) ∈ interior (Manifold3.smoothHandlebody g)
  rw [← hz]
  exact coreTube_mem_interior k _

/-- The tori are framed surfaces of depth zero in `H × S¹`. -/
theorem isFramedDerivedSurface_coreTorus (k : Fin g) :
    TopManifold.IsFramedDerivedSurface 0 (coreTorus k) :=
  ⟨⟨1, isOfType_coreTorus k⟩, ⟨torusTube k, isOpenEmbedding_torusTube k, torusTube_zero k⟩,
    fun _ => le_top.trans_eq (derivedSeries_zero _).symm⟩

/-- **The surfaces of a solution.**  Surfaces pushed into the ball with tubes that go to the bands
of meridians times the arc, capped by the meridian discs, are framed surfaces of every depth and
duals of the tori over the cores.  They are disjoint if the pushed surfaces are. -/
theorem exists_framedSurfaces {W : Type*} [TopologicalSpace W] [T2Space W]
    {j : B₄ → W} (hj : IsClosedEmbedding j)
    {j₂ : Manifold3.smoothHandlebody g × Circle → W} (hj₂ : IsClosedEmbedding j₂)
    (hcov : range j ∪ range j₂ = univ) (hseam : ∀ x, j₂ x ∈ range j → x ∉ interiorPart g)
    {S : Fin g → Type*} [∀ k, TopologicalSpace (S k)] {h : Fin g → ℕ}
    (hS : ∀ k, Surface.IsOfType (S k) (h k) 1 0) {a : ∀ k, Circle → S k}
    (hac : ∀ k, Continuous (a k)) (hai : ∀ k, Function.Injective (a k))
    (hab : ∀ k z, ¬ Surface.IsPlanarAt (a k z))
    {Γ : ∀ k, S k × E₂ → B₄} (hΓ : ∀ k, IsOpenEmbedding (Γ k))
    (hΓb : ∀ k p v, j (Γ k (p, v)) ∈ range j₂ → p ∈ range (a k))
    {q : Fin g → E₂ → Ioo (-bandWidth g) (bandWidth g) × ℝ} (hq : ∀ k, IsOpenEmbedding (q k))
    (hqw : ∀ k, ((q k 0).1 : ℝ) = 0) (hqs : ∀ k, (q k 0).2 = 0)
    (hglue : ∀ k z v, j (Γ k (a k z, v)) = j₂ (⟨discPoint k ((q k v).1 : ℝ) z,
      discPoint_mem k (abs_lt.2 (q k v).1.2).le (Circle.norm_coe z).le⟩, arcPoint (q k v).2)) :
    ∃ L T : Fin g → Set W,
      (∀ k n, TopManifold.IsFramedDerivedSurface n (L k)) ∧
      (∀ k, TopManifold.IsFramedDerivedSurface 0 (T k)) ∧
      (∀ k, TopManifold.MeetOnceTransversely (L k) (T k)) ∧
      (∀ k l, k ≠ l → Disjoint (L k) (T l) ∧ Disjoint (T k) (T l)) ∧
      ∀ k l, k ≠ l → Disjoint (range (Γ k)) (range (Γ l)) → Disjoint (L k) (L l) := by
  have hsc : SimplyConnectedSpace B₄ :=
    have : ContractibleSpace B₄ := (convex_closedBall 0 1).contractibleSpace ⟨0, by simp⟩
    inferInstance
  have hglue' : ∀ k z v, j (Γ k (a k z, v)) =
      j₂ (discTube k (q k) (TopManifold.circleDisc z, v)) := fun k z v => by
    rw [hglue]
    refine congrArg (fun x => j₂ (x, arcPoint (q k v).2)) (Subtype.ext ?_)
    show _ = discPoint k (q k v).1 (discToComplex (TopManifold.circleDisc z))
    rw [discToComplex_circleDisc]
  have mB : ∀ k u v, j₂ (discTube k (q k) (u, v)) ∈ range j → ‖(u : E₂)‖ = 1 := fun k u v h => by
    have h1 := norm_eq_one_of_notMem_interior k (abs_lt.2 (q k v).1.2).le
      (mem_closedBall_zero_iff.1 (discToComplex u).2) (hseam _ h)
    rwa [← LinearIsometryEquiv.norm_map Complex.orthonormalBasisOneI.repr.symm (u : E₂)]
  let L : Fin g → Set W := fun k =>
    (range fun p => j (Γ k (p, 0))) ∪ j₂ '' discSlice k 1
  have hL : ∀ k n, TopManifold.IsFramedDerivedSurface n (L k) := fun k n => by
    have := TopManifold.isFramedDerivedSurface_capped hj hj₂ hcov (hS k) (hac k) (hai k) (hab k)
      (hΓ k) (isOpenEmbedding_discTube k (hq k)) (hglue' k) (hΓb k) (mB k) n
    show TopManifold.IsFramedDerivedSurface n (_ ∪ _)
    rwa [← range_discTube_zero k (hqw k) (hqs k), ← range_comp]
  -- the open copy of the part over the interior
  have hU₂ : IsOpenEmbedding ((interiorPart g).domRestrict j₂) := by
    refine ⟨hj₂.isEmbedding.comp IsEmbedding.subtypeVal, ?_⟩
    have e : range ((interiorPart g).domRestrict j₂) =
        (range j ∪ j₂ '' (interiorPart g)ᶜ)ᶜ := by
      ext y
      constructor
      · rintro ⟨⟨x, hx⟩, rfl⟩ (hy | ⟨x', hx', e⟩)
        · exact hseam x hy hx
        · exact hx' (hj₂.injective e ▸ hx)
      · intro hy
        rcases hcov.symm.subset (mem_univ y) with h | ⟨x, rfl⟩
        · exact absurd (Or.inl h) hy
        · exact ⟨⟨x, by_contra fun hx => hy (Or.inr ⟨x, hx, rfl⟩)⟩, rfl⟩
    rw [e]
    exact (hj.isClosed_range.union
      (hj₂.isClosedMap _ (isOpen_interiorPart g).isClosed_compl)).isOpen_compl
  -- a point of a surface over the interior lies on its disc
  have hmem : ∀ k x, x ∈ interiorPart g → j₂ x ∈ L k → x ∈ discSlice k 1 := by
    rintro k x hx (⟨p, hp⟩ | ⟨y, hy, e⟩)
    · exact absurd hx (hseam x ⟨_, hp⟩)
    · exact hj₂.injective e ▸ hy
  have hLT : ∀ k l, k ≠ l → Disjoint (L k) (j₂ '' coreTorus l) := fun k l hkl => by
    refine disjoint_left.2 ?_
    rintro _ hy ⟨x, hx, rfl⟩
    exact disjoint_left.1 (disjoint_discSlice_coreTorus hkl 1)
      (hmem k x (coreTorus_subset_interiorPart l hx) hy) hx
  -- the surfaces are disjoint
  have hLL : ∀ k l, k ≠ l → Disjoint (range (Γ k)) (range (Γ l)) → Disjoint (L k) (L l) := by
    intro k l hkl hΓd
    have hcross : ∀ k l, Disjoint (range (Γ k)) (range (Γ l)) →
        ∀ p x, x ∈ discSlice l 1 → j (Γ k (p, 0)) ≠ j₂ x := by
      intro k l hΓd p x hx e
      rw [← range_discTube_zero l (hqw l) (hqs l)] at hx
      obtain ⟨u, rfl⟩ := hx
      obtain ⟨z, hz⟩ := TopManifold.exists_circlePlane_eq (mB l u 0 ⟨_, e⟩)
      rw [show u = TopManifold.circleDisc z from Subtype.ext hz.symm] at e
      exact disjoint_left.1 hΓd (mem_range_self (p, 0))
        ⟨(a l z, 0), (hj.injective (e.trans (hglue' l z 0).symm)).symm⟩
    refine disjoint_left.2 ?_
    rintro y (⟨p, rfl⟩ | ⟨x, hx, rfl⟩) (⟨p', hp'⟩ | ⟨x', hx', hxe⟩)
    · exact disjoint_left.1 hΓd (mem_range_self (p, 0)) ⟨(p', 0), hj.injective hp'⟩
    · exact hcross k l hΓd p x' hx' hxe.symm
    · exact hcross l k hΓd.symm p' x hx hp'
    · have e := hj₂.injective hxe
      subst e
      have hc : Surface.holeCentre g k = Surface.holeCentre g l := hx.1.symm.trans hx'.1
      have := Surface.StandardModel.three_radius_lt_abs_centre_sub hkl
      have h0 : 3 * Surface.holeRadius g < |Surface.holeCentre g k - Surface.holeCentre g l| := this
      rw [hc, sub_self, abs_zero] at h0
      linarith [bandWidth_pos k, show bandWidth g = Surface.holeRadius g / 2 from rfl]
  refine ⟨L, fun k => j₂ '' coreTorus k, hL, fun k => ?_, fun k => ?_,
    fun k l hkl => ⟨hLT k l hkl, ?_⟩, hLL⟩
  · exact (isFramedDerivedSurface_coreTorus k).image ⟨j₂, hj₂.continuous⟩ (isOpen_interiorPart g)
      (coreTorus_subset_interiorPart k) hU₂
  · have hU : IsOpen (j₂ '' interiorPart g) := by
      rw [← range_domRestrict j₂ (interiorPart g)]
      exact hU₂.isOpen_range
    have hV := isOpen_interiorPart g
    have hcore := coreTorus_subset_interiorPart k
    refine (((meetOnceTransversely_discSlice_coreTorus k 1).congr_open hV
      (inter_subset_right.trans hcore) (inter_subset_right.trans hcore)
      (show (discSlice k 1 ∩ interiorPart g) ∩ interiorPart g = _ by
        rw [inter_assoc, inter_self]) rfl).image ⟨j₂, hj₂.continuous⟩ hV inter_subset_right
      hcore hU₂).congr_open hU ?_ ?_ ?_ rfl
    · exact inter_subset_right.trans (image_mono hcore)
    · exact inter_subset_right.trans (image_mono hcore)
    · ext y
      constructor
      · rintro ⟨hy, x, hx, rfl⟩
        exact ⟨⟨x, ⟨hmem k x hx hy, hx⟩, rfl⟩, x, hx, rfl⟩
      · rintro ⟨⟨x, hx, rfl⟩, hy⟩
        exact ⟨Or.inr ⟨x, hx.1, rfl⟩, hy⟩
  · refine (disjoint_image_iff hj₂.injective).2 (disjoint_left.2 ?_)
    rintro x ⟨⟨z, hz⟩, -⟩ ⟨⟨z', hz'⟩, -⟩
    exact disjoint_left.1 (disjoint_range_coreTube hkl) (hz ▸ mem_range_self (z, (0 : E₂)))
      ⟨(z', (0 : E₂)), hz'⟩

end Knot.HalfSolvable

end
