/-
Half discs at the boundary of a half-open cylinder.
-/
import Canon.Bordism.Cylinder
import Canon.Lemmas.FurtherNotions.CircleCapping.Basic
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.Radius
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.SimplyConnected

/-!
# Half discs in a cylinder

Any two half discs at the boundary of a half-open cylinder differ by an embedding of the cylinder
into itself. This follows from the classification of capped surfaces, applied to the annulus.

## Main results

* `FurtherNotions.CircleCapping.exists_diffeomorph_halfDisc`: half discs at the boundary of a compact
  connected surface.
* `FurtherNotions.CircleCapping.exists_embedding`: half discs at the boundary of a half-open cylinder.
-/

open Set Function Topology Manifold StatementNotions.OpenModuli BordismB OpenClosedTFT
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.CircleCapping

/-- A surface with half plane charts at its boundary has an orientation which they preserve. -/
theorem exists_preserves {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) {e : EuclideanHalfSpace 2 → S}
    (he : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ e) :
    ∃ o' : Manifold.Orientation (𝓡∂ 2) S, planeOrientation.Preserves o' e := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have key : ∀ o' : Manifold.Orientation (𝓡∂ 2) S,
      planeOrientation.PreservesAt o' e (edgePoint 0) → planeOrientation.Preserves o' e :=
    fun o' h y => h.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      isPreconnected_univ (fun y _ => he y) (mem_univ _) (mem_univ y)
  exact (Manifold.Orientation.preservesAt_or_neg planeOrientation o
    ((he (edgePoint 0)).bijective_mfderiv hn)).elim (fun h => ⟨o, key o h⟩) fun h => ⟨-o, key _ h⟩

/-- Two half discs at the boundary of a compact connected surface differ by a diffeomorphism. -/
theorem exists_diffeomorph_halfDisc {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ConnectedSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) {e e' : EuclideanHalfSpace 2 → S}
    (he : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ e) (hei : Injective e)
    (he' : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ e') (hei' : Injective e') (r : ℝ) :
    ∃ Φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S, ∀ y, ‖y.1‖ ≤ r → Φ (e y) = e' y := by
  obtain ⟨o₁, h₁⟩ := exists_preserves o he
  obtain ⟨o₂, h₂⟩ := exists_preserves o he'
  let M : CappedSurface Unit := ⟨S, o₁, fun _ => e, fun _ => he, fun _ => hei, fun _ => h₁,
    fun i j h => absurd (Subsingleton.elim i j) h⟩
  let M' : CappedSurface Unit := ⟨S, o₂, fun _ => e', fun _ => he', fun _ => hei', fun _ => h₂,
    fun i j h => absurd (Subsingleton.elim i j) h⟩
  have : ConnectedSpace M.carrier := inferInstanceAs (ConnectedSpace S)
  have : ConnectedSpace M'.carrier := inferInstanceAs (ConnectedSpace S)
  have hs : M.arcs.succ = M'.arcs.succ := Subsingleton.elim _ _
  have hw : Nat.card M.arcs.Window = Nat.card M'.arcs.Window := by
    have h3 := M.card_sameCycle_add_card_window
    have h4 := M'.card_sameCycle_add_card_window
    rw [hs] at h3
    exact add_left_cancel (h3.trans h4.symm)
  obtain ⟨Φ, -, hΦ⟩ := M.exists_diffeomorph_of_norm_le M' hs hw rfl r
  exact ⟨Φ, hΦ ()⟩

/-- The annulus. -/
abbrev Annulus : Type := (cylinder circle).carrier

instance : ConnectedSpace Annulus := inferInstanceAs (ConnectedSpace (Icc (0 : ℝ) 1 × Circle))

/-- The height of a point of the annulus, from `0` to `1`. -/
def annulusHeight (x : Annulus) : ℝ := (x : Icc (0 : ℝ) 1 × Circle).1

theorem continuous_annulusHeight : Continuous annulusHeight :=
  continuous_subtype_val.comp (continuous_fst (X := Icc (0 : ℝ) 1) (Y := Circle))

theorem mem_boundary_annulus {x : Annulus} :
    x ∈ (𝓡∂ 2).boundary Annulus ↔ annulusHeight x = 0 ∨ annulusHeight x = 1 := by
  have h : (𝓡∂ 2).boundary Annulus =
      ((𝓡∂ 1).prod (𝓡 1)).boundary (Icc (0 : ℝ) 1 × Circle) :=
    (ProdOverHalfSpace.boundary_eq 1 (Icc (0 : ℝ) 1 × Circle)).trans (image_id _)
  rw [h, ModelWithCorners.boundary_of_boundaryless_right, boundary_Icc]
  exact ⟨fun h => h.1.imp (congrArg Subtype.val) (congrArg Subtype.val),
    fun h => ⟨h.imp Subtype.ext Subtype.ext, mem_univ _⟩⟩

/-- The half-open cylinder is the annulus without one of its boundary circles. -/
def toAnnulus (z : Cylinder) : Annulus :=
  ((projIcc 0 1 zero_le_one (halfLineCoord z.1 / (1 + halfLineCoord z.1)), z.2) :
    Icc (0 : ℝ) 1 × Circle)

theorem annulusHeight_toAnnulus (z : Cylinder) :
    annulusHeight (toAnnulus z) = halfLineCoord z.1 / (1 + halfLineCoord z.1) := by
  have h := halfLineCoord_nonneg z.1
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one
    ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩)

theorem isLocalDiffeomorph_toAnnulus :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ toAnnulus := by
  have h : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞ fun z : Cylinder =>
      ((projIcc 0 1 zero_le_one (halfLineCoord z.1 / (1 + halfLineCoord z.1)), z.2) :
        Icc (0 : ℝ) 1 × Circle) := fun z => by
    refine isRealCoord_halfLine.isLocalDiffeomorphAt_prod (I := 𝓡 1) (N := Circle)
      (isRealCoord_Icc (a := 0) (b := 1)) (U := Ioi (-1)) (V := Iio 1) (φ := fun t => t / (1 + t))
      (ψ := fun s => s / (1 - s)) isOpen_Ioi isOpen_Iio ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact contDiffOn_id.div (by fun_prop) fun t ht => by
        have : -1 < t := ht
        linarith
    · exact contDiffOn_id.div (by fun_prop) fun t ht => by
        have : t < 1 := ht
        linarith
    · intro t _ (ht : 0 ≤ t)
      have h : t / (1 + t) < 1 := (div_lt_one (by positivity)).2 (by linarith)
      exact ⟨h, by positivity, h.le⟩
    · intro s (hs : s < 1) hs'
      have h : 0 ≤ s / (1 - s) := div_nonneg hs'.1 (by linarith)
      exact ⟨lt_of_lt_of_le (by norm_num) h, h⟩
    · intro t _ (ht : 0 ≤ t)
      have : 1 + t ≠ 0 := by positivity
      field_simp
      ring
    · intro s (hs : s < 1) _
      have : 1 - s ≠ 0 := by linarith
      field_simp
      ring
    · exact lt_of_lt_of_le (by norm_num) (halfLineCoord_nonneg z.1)
  exact (Manifold.ProdOverHalfSpace.diffeomorph 1 (Icc (0 : ℝ) 1 × Circle)
    ∞).isLocalDiffeomorph_diffeomorph_comp_iff.2 h

theorem injective_toAnnulus : Injective toAnnulus := by
  intro z w h
  have h1 := annulusHeight_toAnnulus z
  rw [h, annulusHeight_toAnnulus, div_eq_div_iff] at h1
  · exact Prod.ext (halfLine_ext (by linarith))
      (congrArg (fun x : Icc (0 : ℝ) 1 × Circle => x.2) h)
  · linarith [halfLineCoord_nonneg w.1]
  · linarith [halfLineCoord_nonneg z.1]

theorem mem_range_toAnnulus {x : Annulus} (hx : annulusHeight x < 1) : x ∈ range toAnnulus := by
  have h0 : 0 ≤ annulusHeight x := (x : Icc (0 : ℝ) 1 × Circle).1.2.1
  have h1 : 0 ≤ annulusHeight x / (1 - annulusHeight x) := div_nonneg h0 (by linarith)
  refine ⟨(halfLineMk (annulusHeight x / (1 - annulusHeight x)), (x : Icc (0 : ℝ) 1 × Circle).2),
    Prod.ext (Subtype.ext ?_) rfl⟩
  refine (annulusHeight_toAnnulus _).trans ?_
  rw [halfLineCoord_mk_of_nonneg h1]
  have : 1 - annulusHeight x ≠ 0 := by linarith
  show _ = annulusHeight x
  field_simp
  ring

/-- Two half discs at the boundary of the half-open cylinder differ by an embedding of the
cylinder. -/
theorem exists_embedding {a b : EuclideanHalfSpace 2 → Cylinder}
    (ha : IsLocalDiffeomorph (𝓡∂ 2) ((𝓡∂ 1).prod (𝓡 1)) ∞ a) (ha' : Injective a)
    (hb : IsLocalDiffeomorph (𝓡∂ 2) ((𝓡∂ 1).prod (𝓡 1)) ∞ b) (hb' : Injective b) (r : ℝ) :
    ∃ Θ : Cylinder → Cylinder,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞ Θ ∧ Injective Θ ∧
      ∀ y, ‖y.1‖ ≤ r → Θ (a y) = b y := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_halfDisc (cylinder circle).orientation
    (e := toAnnulus ∘ a) (e' := toAnnulus ∘ b)
    (fun y => IsLocalDiffeomorphAt.comp _ _ (ha y) (isLocalDiffeomorph_toAnnulus _))
    (injective_toAnnulus.comp ha')
    (fun y => IsLocalDiffeomorphAt.comp _ _ (hb y) (isLocalDiffeomorph_toAnnulus _))
    (injective_toAnnulus.comp hb') (max r 0)
  have hbd : ∀ x : Annulus, Φ x ∈ (𝓡∂ 2).boundary Annulus ↔ x ∈ (𝓡∂ 2).boundary Annulus :=
    fun x => Set.ext_iff.1 (Φ.preimage_boundary hn) x
  have h0 : ∀ f : EuclideanHalfSpace 2 → Cylinder,
      IsLocalDiffeomorph (𝓡∂ 2) ((𝓡∂ 1).prod (𝓡 1)) ∞ f → (f (edgePoint 0)).1 = halfLineMk 0 := by
    intro f hf
    have h : edgePoint 0 ∈ f ⁻¹' ((𝓡∂ 1).prod (𝓡 1)).boundary Cylinder := by
      rw [hf.preimage_boundary hn]
      exact isBoundaryPoint_edgePoint 0
    rw [ModelWithCorners.boundary_of_boundaryless_right] at h
    exact halfLine_ext (((mem_boundary_euclideanHalfSpace_iff _).1 h.1).trans
      (halfLineCoord_mk_of_nonneg le_rfl).symm)
  have hlt : ∀ z, annulusHeight (Φ (toAnnulus z)) < 1 := by
    intro z
    by_contra hz
    have hz1 : annulusHeight (toAnnulus z) = 0 := by
      have h1 : annulusHeight (Φ (toAnnulus z)) = 1 :=
        le_antisymm (Φ (toAnnulus z) : Icc (0 : ℝ) 1 × Circle).1.2.2 (not_lt.1 hz)
      refine (mem_boundary_annulus.1 ((hbd _).1
        (mem_boundary_annulus.2 (.inr h1)))).resolve_right fun h => ?_
      rw [annulusHeight_toAnnulus, div_eq_one_iff_eq (by linarith [halfLineCoord_nonneg z.1])] at h
      linarith
    have hz0 : z.1 = halfLineMk 0 := by
      rw [annulusHeight_toAnnulus, div_eq_zero_iff] at hz1
      refine halfLine_ext ((hz1.resolve_right ?_).trans (halfLineCoord_mk_of_nonneg le_rfl).symm)
      linarith [halfLineCoord_nonneg z.1]
    have hg : Continuous fun w : Circle => annulusHeight (Φ (toAnnulus (halfLineMk 0, w))) :=
      continuous_annulusHeight.comp (Φ.continuous.comp
        (isLocalDiffeomorph_toAnnulus.contMDiff.continuous.comp (Continuous.prodMk_right _)))
    have hb0 : ∀ w : Circle, annulusHeight (toAnnulus (halfLineMk 0, w)) = 0 := fun w => by
      rw [annulusHeight_toAnnulus, halfLineCoord_mk_of_nonneg le_rfl, zero_div]
    obtain ⟨w, hw⟩ : (1 / 2 : ℝ) ∈ range fun w : Circle =>
        annulusHeight (Φ (toAnnulus (halfLineMk 0, w))) := by
      refine mem_range_of_exists_le_of_exists_ge hg ⟨(a (edgePoint 0)).2, ?_⟩ ⟨z.2, ?_⟩
      · rw [← h0 a ha, Prod.mk.eta, show Φ (toAnnulus (a (edgePoint 0))) =
          toAnnulus (b (edgePoint 0)) from hΦ _ (by simp [edgePoint_val]),
          show b (edgePoint 0) = (halfLineMk 0, (b (edgePoint 0)).2) from
            Prod.ext (h0 b hb) rfl, hb0]
        norm_num
      · rw [← hz0, Prod.mk.eta]
        linarith [not_lt.1 hz]
    have h1 := mem_boundary_annulus.1 ((hbd _).2 (mem_boundary_annulus.2 (.inl (hb0 w))))
    simp only at hw
    rw [hw] at h1
    norm_num at h1
  have hr : ∀ z, Φ (toAnnulus z) ∈ range toAnnulus := fun z => mem_range_toAnnulus (hlt z)
  refine ⟨fun z => invFun toAnnulus (Φ (toAnnulus z)), fun z => ?_, fun z w h => ?_,
    fun y hy => ?_⟩
  · obtain ⟨w, hw⟩ := hr z
    have h1 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ (fun z => Φ (toAnnulus z)) z :=
      IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_toAnnulus z) (Φ.isLocalDiffeomorph _)
    have h2 : IsLocalDiffeomorphAt (𝓡∂ 2) ((𝓡∂ 1).prod (𝓡 1)) ∞ (invFun toAnnulus)
        (Φ (toAnnulus z)) := by
      rw [← hw]
      exact isLocalDiffeomorphAt_invFun_apply isLocalDiffeomorph_toAnnulus injective_toAnnulus w
    exact IsLocalDiffeomorphAt.comp _ _ h1 h2
  · exact injective_toAnnulus (Φ.injective ((invFun_eq (hr z)).symm.trans
      ((congrArg toAnnulus h).trans (invFun_eq (hr w)))))
  · show invFun toAnnulus (Φ (toAnnulus (a y))) = b y
    rw [show Φ (toAnnulus (a y)) = toAnnulus (b y) from hΦ y (hy.trans (le_max_left _ _))]
    exact leftInverse_invFun injective_toAnnulus _

end FurtherNotions.CircleCapping
