/-
The open middle of a closure: the interior of `M` with the open product piece glued on.
-/
import Canon.Lemmas.GaugeAnalysis.Closure.Collar
import Canon.Lemmas.GaugeAnalysis.Closure.Discs
import Canon.Lemmas.GaugeAnalysis.Closure.EuclideanGluing
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Surface.Torus

/-!
# The middle of a closure

The interior of `M` and the product of the punctured standard surface with `(0, π)` are glued
along the insides of the discs: the point at radius `r` and angle `θ` about the `i`-th annulus is
the point at depth `sinh r sin θ` over the height `cosh r cos θ` of the collar of that annulus.
As `r` runs to `0` these points run to the annulus, so the product piece is attached along it.

## Main definitions

* `GaugeAnalysis.Closure.Bulk K γ d`: the glued manifold with its two charts.

## Main results

* `GaugeAnalysis.Closure.exists_bulk`: for suitable orientations of the discs it exists.
-/

open Set Function Filter Topology Real
open scoped Manifold ContDiff
open Sutured (SuturedManifold)

noncomputable section

namespace GaugeAnalysis.Closure

attribute [local instance] Sutured.boundaryCharts Sutured.isManifold_boundaryCharts

/-- The product piece: the punctured surface times `(0, π)`. -/
def Discs.slab {g n : ℕ} (d : Discs g n) : TopologicalSpace.Opens (Surface.standard g × ℝ) :=
  ⟨(d.punctured : Set (Surface.standard g)) ×ˢ Ioo 0 π, d.punctured.isOpen.prod isOpen_Ioo⟩

/-- The orientation of the product piece. -/
def slabOrientation (g : ℕ) :
    Manifold.Orientation ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Surface.standard g × ℝ) :=
  (Surface.standardOrientation g).prod Manifold.lineOrientation

/-- The depth is positive off the axis. -/
theorem elliptic_fst_pos {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo 0 π) :
    0 < (elliptic (r, θ)).1 :=
  mul_pos (Real.sinh_pos_iff.2 hr) (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}

/-- The middle of a closure: the interior of `M` and the product piece, glued in the coordinates
about the annuli. -/
structure Bulk (K : BoundaryCollar M) (γ : SuturedManifold o) {g : ℕ}
    (d : Discs g γ.numAnnuli) where
  /-- The glued space. -/
  W : Type
  /-- Its topology. -/
  [top : TopologicalSpace W]
  /-- Its charts. -/
  [charted : ChartedSpace (EuclideanSpace ℝ (Fin 3)) W]
  /-- It is smooth. -/
  [manifold : IsManifold (𝓡 3) ∞ W]
  /-- It is Hausdorff. -/
  [t2 : T2Space W]
  /-- The chart from `M`, of interest on the interior. -/
  jA : M → W
  /-- The chart from the product, of interest on the slab. -/
  jB : Surface.standard g × ℝ → W
  /-- Its orientation. -/
  orientation : Manifold.Orientation (𝓡 3) W
  isLocalDiffeomorphAt_jA : ∀ m ∈ (𝓡∂ 3).interior M,
    IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡 3) ∞ jA m
  isLocalDiffeomorphAt_jB : ∀ q ∈ d.slab,
    IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ jB q
  injOn_jA : InjOn jA ((𝓡∂ 3).interior M)
  injOn_jB : InjOn jB d.slab
  cover : ∀ w, (∃ m ∈ (𝓡∂ 3).interior M, jA m = w) ∨ ∃ q ∈ d.slab, jB q = w
  eq_iff : ∀ m ∈ (𝓡∂ 3).interior M, ∀ q ∈ d.slab, jA m = jB q ↔
    ∃ i p, p.2 ∈ Ioo (0 : ℝ) (1 / 2) ∧ q.1 = d.band i p ∧ K.arm γ elliptic i (p, q.2) = m
  preservesAt_jA : ∀ m ∈ (𝓡∂ 3).interior M, o.PreservesAt orientation jA m
  preservesAt_jB : ∀ q ∈ d.slab, (slabOrientation g).PreservesAt orientation jB q

section BulkInstances

variable {K : BoundaryCollar M} {γ : SuturedManifold o} {g : ℕ} {d : Discs g γ.numAnnuli}

/-- The topology of the middle. -/
instance Bulk.instTopologicalSpace (B : Bulk K γ d) : TopologicalSpace B.W := B.top

/-- The charts of the middle. -/
instance Bulk.instChartedSpace (B : Bulk K γ d) :
    ChartedSpace (EuclideanSpace ℝ (Fin 3)) B.W := B.charted

/-- The middle is smooth. -/
instance Bulk.instIsManifold (B : Bulk K γ d) : IsManifold (𝓡 3) ∞ B.W := B.manifold

/-- The middle is Hausdorff. -/
instance Bulk.instT2Space (B : Bulk K γ d) : T2Space B.W := B.t2

end BulkInstances

variable (K : BoundaryCollar M) (γ : SuturedManifold o) {g : ℕ}

/-- The planes can be turned over so that, about each annulus, the two coordinate systems have
the same orientation. -/
theorem exists_flip_preservesAt (d : Discs g γ.numAnnuli) :
    ∃ f : Fin γ.numAnnuli → Bool, ∀ i, ∃ o₀ : Manifold.Orientation
      (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((Circle × ℝ) × ℝ),
      ∀ p : (Circle × ℝ) × ℝ, p.1.2 ∈ Ioo (0 : ℝ) (1 / 2) → p.2 ∈ Ioo 0 π →
        o₀.PreservesAt o (K.arm γ elliptic i) p ∧
          o₀.PreservesAt (slabOrientation g) (Prod.map ((d.flip f).band i) id) p := by
  let o₂ := Surface.circleOrientation.prod Manifold.lineOrientation
  let o₀ := o₂.prod Manifold.lineOrientation
  let D₂ : Set (Circle × ℝ) := univ ×ˢ Iio (1 / 2 : ℝ)
  have hD₂ : IsPreconnected D₂ := isPreconnected_univ.prod isPreconnected_Iio
  let D₀ : Set ((Circle × ℝ) × ℝ) := (univ ×ˢ Ioo (0 : ℝ) (1 / 2)) ×ˢ Ioo 0 π
  have hD₀ : IsPreconnected D₀ :=
    (isPreconnected_univ.prod isPreconnected_Ioo).prod isPreconnected_Ioo
  -- one orientation of the plane makes the band positive
  obtain ⟨w, hw₂⟩ : ∃ w, ∀ p ∈ D₂, o₂.PreservesAt (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w)
      bandPolar p := by
    let w₀ : _root_.Orientation ℝ ℂ (Fin (Module.finrank ℝ ℂ)) :=
      (Module.finBasis ℝ ℂ).orientation
    rcases o₂.forall_preservesAt_or_forall_neg (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w₀)
      (f := bandPolar) (n := ∞) (by simp) hD₂ (fun p hp => isLocalDiffeomorphAt_bandPolar hp.2)
      with h | h
    · exact ⟨w₀, h⟩
    · exact ⟨-w₀, fun p hp => h p hp⟩
  let oC := Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w
  have hconj : oC.Preserves (-oC) (Complex.conjCLE : ℂ → ℂ) := by
    have h := Manifold.Orientation.preserves_ofModel_continuousLinearEquiv Complex.conjCLE w
    have hwneg : _root_.Orientation.map (Fin (Module.finrank ℝ ℂ))
        Complex.conjCLE.toLinearEquiv w = -w :=
      (w.map_eq_neg_iff_det_neg _ (by simp)).2 (by
        show LinearMap.det ((Complex.conjCLE : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) < 0
        have : (Complex.conjCLE : ℂ →L[ℝ] ℂ).det = -1 := Complex.det_conjAe
        exact this.trans_lt (by norm_num))
    rwa [hwneg] at h
  -- a plane turned over where needed carries either sign
  have key : ∀ i, ∀ oS : Manifold.Orientation (𝓡 2) (Surface.standard g), ∃ b : Bool,
      ∀ p ∈ D₂, o₂.PreservesAt oS (d.disc i ∘ (if b then Complex.conjCLE
        else ContinuousLinearEquiv.refl ℝ ℂ) ∘ bandPolar) p := by
    intro i oS
    have hdd : MDifferentiable 𝓘(ℝ, ℂ) (𝓡 2) (d.disc i) :=
      (d.isLocalDiffeomorph i).contMDiff.mdifferentiable (by simp)
    have hpd : ∀ p, MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) bandPolar p := fun p =>
      contMDiff_bandPolar.mdifferentiableAt (by simp)
    rcases oC.forall_preservesAt_or_forall_neg oS (f := d.disc i) (n := ∞) (by simp)
      isPreconnected_univ (fun w _ => d.isLocalDiffeomorph i w) with h | h
    · exact ⟨false, fun p hp => (h _ trivial).comp (hw₂ p hp) (hdd _) (hpd p)⟩
    · refine ⟨true, fun p hp => ?_⟩
      have h' : (-oC).PreservesAt oS (d.disc i) (Complex.conjCLE (bandPolar p)) := by
        have := Manifold.Orientation.preservesAt_neg_neg_iff.2
          (h (Complex.conjCLE (bandPolar p)) trivial)
        rwa [Manifold.Orientation.neg_neg] at this
      have hc : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Complex.conjCLE : ℂ → ℂ) (bandPolar p) :=
        Complex.conjCLE.differentiableAt.mdifferentiableAt
      exact Manifold.Orientation.PreservesAt.comp (f := Complex.conjCLE ∘ bandPolar) h'
        ((hconj _).comp (hw₂ p hp) hc (hpd p)) (hdd _) (hc.comp p (hpd p))
  have sign : ∀ i, ∃ b : Bool, ∃ o₁ : Manifold.Orientation
      (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((Circle × ℝ) × ℝ), ∀ p ∈ D₀,
      o₁.PreservesAt o (K.arm γ elliptic i) p ∧
        o₁.PreservesAt (slabOrientation g) (Prod.map (d.disc i ∘ (if b then Complex.conjCLE
          else ContinuousLinearEquiv.refl ℝ ℂ) ∘ bandPolar) id) p := by
    intro i
    have prod : ∀ (b : Bool) (oS : Manifold.Orientation (𝓡 2) (Surface.standard g)),
        ∀ p : (Circle × ℝ) × ℝ, o₂.PreservesAt oS (d.disc i ∘ (if b then Complex.conjCLE
          else ContinuousLinearEquiv.refl ℝ ℂ) ∘ bandPolar) p.1 →
        o₀.PreservesAt (oS.prod Manifold.lineOrientation) (Prod.map (d.disc i ∘
          (if b then Complex.conjCLE else ContinuousLinearEquiv.refl ℝ ℂ) ∘ bandPolar) id) p := by
      intro b oS p hb
      refine Manifold.Orientation.PreservesAt.prodMap hb (Manifold.Orientation.preservesAt_id _ _)
        ?_ mdifferentiableAt_id
      cases b <;> exact (((d.isLocalDiffeomorph i).contMDiff.comp
        ((ContinuousLinearEquiv.contDiff _).contMDiff.comp contMDiff_bandPolar)).mdifferentiableAt
          (by simp))
    rcases o₀.forall_preservesAt_or_forall_neg o (f := K.arm γ elliptic i) (n := ∞) (by simp) hD₀
      (fun p hp => K.isLocalDiffeomorphAt_arm γ contDiff_elliptic
        (injective_fderiv_elliptic (Or.inl hp.1.2.1.ne')) (elliptic_fst_pos hp.1.2.1 hp.2)) with h | h
    · obtain ⟨b, hb⟩ := key i (Surface.standardOrientation g)
      exact ⟨b, o₀, fun p hp => ⟨h p hp, prod b _ p (hb p.1 ⟨trivial, hp.1.2.2⟩)⟩⟩
    · obtain ⟨b, hb⟩ := key i (-Surface.standardOrientation g)
      refine ⟨b, -o₀, fun p hp => ?_⟩
      have h1 := Manifold.Orientation.preservesAt_neg_neg_iff.2 (h p hp)
      have h2 := Manifold.Orientation.preservesAt_neg_neg_iff.2
        (prod b _ p (hb p.1 ⟨trivial, hp.1.2.2⟩))
      rw [Manifold.Orientation.neg_neg] at h1
      rw [Manifold.Orientation.neg_prod, Manifold.Orientation.neg_neg] at h2
      exact ⟨h1, h2⟩
  choose f o₁ hf using sign
  exact ⟨f, fun i => ⟨o₁ i, fun p hp hq => hf i p ⟨⟨trivial, hp⟩, hq⟩⟩⟩

omit [CompactSpace M] [T2Space M] in
variable (M) in
/-- The interior of a 3-manifold as an open subset. -/
def interiorPart : TopologicalSpace.Opens M :=
  ⟨(𝓡∂ 3).interior M, ModelWithCorners.isOpen_interior (n := ∞) (by simp)⟩

instance : BoundarylessManifold (𝓡∂ 3) (interiorPart M) where
  isInteriorPoint' x := by
    show extChartAt (𝓡∂ 3) x x ∈ interior (range (𝓡∂ 3))
    rw [Manifold.extChartAt_opens_apply]
    exact x.2

/-- If about each annulus the turned planes give both coordinate systems one orientation, the
interior of `M` and the slab glue to an oriented manifold. -/
theorem exists_bulk_aux (d : Discs g γ.numAnnuli) (f : Fin γ.numAnnuli → Bool)
    (hor : ∀ i, ∃ o₀ : Manifold.Orientation
      (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((Circle × ℝ) × ℝ),
      ∀ p : (Circle × ℝ) × ℝ, p.1.2 ∈ Ioo (0 : ℝ) (1 / 2) → p.2 ∈ Ioo 0 π →
        o₀.PreservesAt o (K.arm γ elliptic i) p ∧
          o₀.PreservesAt (slabOrientation g) (Prod.map ((d.flip f).band i) id) p) :
    Nonempty (Bulk K γ (d.flip f)) := by
  classical
  let e := d.flip f
  let S : Set ((Circle × ℝ) × ℝ) := {p | p.1.2 ∈ Ioo (0 : ℝ) (1 / 2) ∧ p.2 ∈ Ioo 0 π}
  have hSo : IsOpen S := (isOpen_Ioo.preimage (continuous_snd.comp continuous_fst)).inter
    (isOpen_Ioo.preimage continuous_snd)
  have hT : ∀ i, ∀ p ∈ S, IsLocalDiffeomorphAt (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (Prod.map (e.band i) id) p := fun i p hp =>
    (e.isLocalDiffeomorphAt_band i hp.1.2).prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _)
  have hTmem : ∀ i, ∀ p ∈ S, Prod.map (e.band i) id p ∈ e.slab := fun i p hp =>
    ⟨e.band_mem_punctured i hp.1.2, hp.2⟩
  let U : TopologicalSpace.Opens e.slab :=
    ⟨{b | (b : Surface.standard g × ℝ) ∈ ⋃ i, Prod.map (e.band i) id '' S}, by
      refine (isOpen_iUnion fun i => ?_).preimage continuous_subtype_val
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨Φ, hΦ, he⟩ := hT i p hp
      rw [he hΦ]
      refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
        (hSo.inter Φ.open_source) inter_subset_right).mem_nhds ⟨p, ⟨hp, hΦ⟩, rfl⟩) ?_
      rintro _ ⟨x, ⟨hxS, hxΦ⟩, rfl⟩
      exact ⟨x, hxS, he hxΦ⟩⟩
  have hU : ∀ b : U, ∃ i p, p ∈ S ∧ Prod.map (e.band i) id p = (b : Surface.standard g × ℝ) :=
    fun b => by
      obtain ⟨i, p, hp, h⟩ := mem_iUnion.1 b.2
      exact ⟨i, p, hp, h⟩
  choose iU pU hpU hbU using hU
  let σ : U → interiorPart M := fun b => ⟨K.arm γ elliptic (iU b) (pU b),
    K.arm_mem_interior γ (elliptic_fst_pos (hpU b).1.1 (hpU b).2)⟩
  have hσ : ∀ (b : U) i p, p ∈ S → Prod.map (e.band i) id p = (b : Surface.standard g × ℝ) →
      (σ b : M) = K.arm γ elliptic i p := by
    intro b i p hp h
    have h' := (hbU b).trans h.symm
    simp only [Prod.map, Prod.ext_iff, id] at h'
    obtain ⟨hi, h1⟩ := e.band_eq (hpU b).1.2 hp.1.2 h'.1
    show K.arm γ elliptic (iU b) (pU b) = _
    rw [hi, Prod.ext h1 h'.2]
  have hinj : Injective σ := by
    intro b b' h
    obtain ⟨hi, hz, he⟩ := K.eq_of_arm_eq γ (elliptic_fst_pos (hpU b).1.1 (hpU b).2).le
      (elliptic_fst_pos (hpU b').1.1 (hpU b').2).le (congrArg Subtype.val h)
    have he' := injOn_elliptic (show (_, _) ∈ _ from ⟨trivial, (hpU b).2⟩)
      (show (_, _) ∈ _ from ⟨trivial, (hpU b').2⟩) he
    refine Subtype.ext (Subtype.ext ((hbU b).symm.trans ?_))
    rw [hi, Prod.ext (Prod.ext hz (Prod.ext_iff.1 he').1) (Prod.ext_iff.1 he').2]
    exact hbU b'
  -- σ read in the coordinates about one annulus
  have hlocal : ∀ b : U, ∃ j : (Circle × ℝ) × ℝ → U, j (pU b) = b ∧
      IsLocalDiffeomorphAt (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ j
        (pU b) ∧ ∀ᶠ p in 𝓝 (pU b), ((j p : e.slab) : Surface.standard g × ℝ) =
          Prod.map (e.band (iU b)) id p ∧ (σ (j p) : M) = K.arm γ elliptic (iU b) p := by
    intro b
    let j : (Circle × ℝ) × ℝ → U := fun p => if h : p ∈ S then
      ⟨⟨_, hTmem (iU b) p h⟩, mem_iUnion.2 ⟨iU b, mem_image_of_mem _ h⟩⟩ else b
    have hj : ∀ p ∈ S, ((j p : e.slab) : Surface.standard g × ℝ) =
        Prod.map (e.band (iU b)) id p := fun p hp => by simp [j, dif_pos hp]
    refine ⟨j, Subtype.ext (Subtype.ext ((hj _ (hpU b)).trans (hbU b))), ?_, ?_⟩
    · refine Manifold.isLocalDiffeomorphAt_of_comp_left
        (j := fun x : U => ((x : e.slab) : Surface.standard g × ℝ))
        (Subtype.val_injective.comp Subtype.val_injective)
        ((Manifold.isLocalDiffeomorph_subtype_val U _).comp _ _
          (Manifold.isLocalDiffeomorph_subtype_val _ _)) ?_
      exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hT _ _ (hpU b))
        ((hSo.eventually_mem (hpU b)).mono fun p hp => (hj p hp).symm)
    · filter_upwards [hSo.eventually_mem (hpU b)] with p hp
      exact ⟨hj p hp, hσ _ _ p hp (hj p hp).symm⟩
  have hσd : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ σ := by
    intro b
    obtain ⟨j, hjb, hjd, hje⟩ := hlocal b
    refine Manifold.isLocalDiffeomorphAt_of_comp_left (j := (Subtype.val : interiorPart M → M))
      Subtype.val_injective (Manifold.isLocalDiffeomorph_subtype_val _ _) ?_
    rw [← hjb]
    exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq hjd
      (K.isLocalDiffeomorphAt_arm γ contDiff_elliptic
        (injective_fderiv_elliptic (Or.inl (hpU b).1.1.ne')) (elliptic_fst_pos (hpU b).1.1 (hpU b).2))
      (hje.mono fun p hp => hp.2)
  have hsep : ∀ (a : interiorPart M) (b : e.slab), a ∉ range σ → b ∉ U →
      ∃ (P : Set (interiorPart M)) (Q : Set e.slab), IsOpen P ∧ IsOpen Q ∧ a ∈ P ∧ b ∈ Q ∧
        ∀ x : U, (x : e.slab) ∈ Q → σ x ∉ P := by
    intro a b _ hb
    have hbody : (b : Surface.standard g × ℝ).1 ∈ e.body := by
      refine (e.mem_body_or_band b.2.1).resolve_right fun ⟨i, p, hp, h⟩ => hb ?_
      exact mem_iUnion.2 ⟨i, (p, _), ⟨hp, b.2.2⟩, Prod.ext h rfl⟩
    obtain ⟨δ, hδ, hδa⟩ : ∃ δ > 0, (a : M) ∉ K.lift '' (Icc 0 (Real.sinh δ) ×ˢ univ) := by
      by_cases h : (a : M) ∈ K.lift '' (Ici 0 ×ˢ univ)
      · obtain ⟨⟨x, y⟩, ⟨hx, -⟩, h⟩ := h
        have hx0 : 0 < x := lt_of_le_of_ne hx fun h0 => by
          have hint : (a : M) ∈ (𝓡∂ 3).interior M := a.2
          rw [← h, ← h0, K.lift_zero] at hint
          exact ((𝓡∂ 3).disjoint_interior_boundary (M := M)).ne_of_mem hint y.2 rfl
        refine ⟨Real.arsinh (x / 2), Real.arsinh_pos_iff.2 (by linarith), ?_⟩
        rintro ⟨v, ⟨hv, -⟩, hv'⟩
        have := (Prod.ext_iff.1 (K.injOn_lift hv.1 (show (x, y) ∈ {v | 0 ≤ v.1} from hx)
          (hv'.trans h.symm))).1
        rw [Real.sinh_arsinh] at hv
        linarith [hv.2, show v.1 = x from this]
      · exact ⟨1, one_pos, fun ⟨v, ⟨hv, _⟩, hv'⟩ => h ⟨v, ⟨hv.1, trivial⟩, hv'⟩⟩
    refine ⟨Subtype.val ⁻¹' (K.lift '' (Icc 0 (Real.sinh δ) ×ˢ univ))ᶜ,
      (fun x : e.slab => (x : Surface.standard g × ℝ).1) ⁻¹' (e.inner δ)ᶜ,
      (K.isClosed_lift_image _).isOpen_compl.preimage continuous_subtype_val,
      (e.isClosed_inner δ).isOpen_compl.preimage (continuous_fst.comp continuous_subtype_val),
      hδa, e.notMem_inner hbody hδ, fun x hx => ?_⟩
    have hfst : ((x : e.slab) : Surface.standard g × ℝ).1 = e.band (iU x) (pU x).1 :=
      (Prod.ext_iff.1 (hbU x)).1.symm
    have hlt : (pU x).1.2 < δ := by
      refine e.lt_of_notMem_inner (hpU x).1.2 (i := iU x) ?_
      rw [← hfst]
      exact hx
    intro hP
    refine hP ⟨((elliptic ((pU x).1.2, (pU x).2)).1, _), ⟨⟨?_, ?_⟩, trivial⟩, rfl⟩
    · exact (elliptic_fst_pos (hpU x).1.1 (hpU x).2).le
    · exact (mul_le_of_le_one_right (Real.sinh_nonneg_iff.2 (hpU x).1.1.le)
        (Real.sin_le_one _)).trans (Real.sinh_le_sinh.2 hlt.le)
  have : Nonempty e.slab := by
    obtain ⟨q, hq⟩ := e.isConnected_punctured.nonempty
    exact ⟨⟨(q, π / 2), hq, by constructor <;> linarith [Real.pi_pos]⟩⟩
  obtain ⟨W, _, _, _, _, ja, jb, hja, hjb, hjad, hjbd, hcov, heq, horW⟩ :=
    exists_euclideanGluing (I := 𝓡∂ 3) (J := (𝓡 2).prod 𝓘(ℝ, ℝ)) (n := 3) (by simp) (by simp)
      U σ hinj hσd hsep
  obtain ⟨oW, hoA, hoB⟩ := horW (o.restrictOpens _) ((slabOrientation g).restrictOpens _) (by
    intro b
    obtain ⟨j, hjb', hjd, hje⟩ := hlocal b
    obtain ⟨o₀, ho⟩ := hor (iU b)
    obtain ⟨harm, hband⟩ := ho _ (hpU b).1 (hpU b).2
    -- read in the coordinates, `σ` is the map `arm`
    let v : U → Surface.standard g × ℝ := fun x => ((x : e.slab) : Surface.standard g × ℝ)
    have hv : ∀ x, (((slabOrientation g).restrictOpens e.slab).restrictOpens U).PreservesAt
        (slabOrientation g) v x := fun x =>
      ((slabOrientation g).restrictOpens_preserves e.slab _).comp
        (((slabOrientation g).restrictOpens e.slab).restrictOpens_preserves U x)
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    have hvd : ∀ x, MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) v x := fun x =>
      ((contMDiff_subtype_val (n := ∞)).comp contMDiff_subtype_val).mdifferentiableAt (by simp)
    have hjo : o₀.PreservesAt (((slabOrientation g).restrictOpens e.slab).restrictOpens U) j
        (pU b) := by
      refine Manifold.Orientation.PreservesAt.of_comp_left (g := v) (hv _) ?_ (hvd _)
        (hjd.contMDiffAt.mdifferentiableAt (by simp))
      exact hband.congr_of_eventuallyEq (hje.mono fun p hp => hp.1.symm)
    have hval : ∀ x, (o.restrictOpens (interiorPart M)).PreservesAt o Subtype.val x :=
      o.restrictOpens_preserves _
    have hσv : (((slabOrientation g).restrictOpens e.slab).restrictOpens U).PreservesAt o
        (Subtype.val ∘ σ) b := by
      rw [← hjb']
      refine Manifold.Orientation.PreservesAt.of_comp_right hjo
        (harm.congr_of_eventuallyEq (hje.mono fun p hp => hp.2.symm)) ?_
        (hjd.contMDiffAt.mdifferentiableAt (by simp))
      exact ((contMDiff_subtype_val (n := ∞)).comp hσd.contMDiff).mdifferentiableAt (by simp)
    exact Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val) (hval _) hσv
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hσd.contMDiff.mdifferentiableAt (by simp)))
  have hWne : Nonempty W := ⟨jb (Classical.arbitrary _)⟩
  let jA : M → W := extend Subtype.val ja fun _ => Classical.arbitrary W
  let jB : Surface.standard g × ℝ → W := extend Subtype.val jb fun _ => Classical.arbitrary W
  have hA : ∀ a, jA (a : interiorPart M) = ja a := Subtype.val_injective.extend_apply _ _
  have hB : ∀ b, jB (b : e.slab) = jb b := Subtype.val_injective.extend_apply _ _
  have hAd : ∀ a : interiorPart M, IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡 3) ∞ jA (a : M) := fun a =>
    Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (Manifold.isLocalDiffeomorph_subtype_val _ a) (hjad a) (Eventually.of_forall hA)
  have hBd : ∀ b : e.slab, IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ jB
      (b : Surface.standard g × ℝ) := fun b =>
    Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (Manifold.isLocalDiffeomorph_subtype_val _ b) (hjbd b) (Eventually.of_forall hB)
  exact ⟨{
    W := W
    jA := jA
    jB := jB
    orientation := oW
    isLocalDiffeomorphAt_jA := fun m hm => hAd ⟨m, hm⟩
    isLocalDiffeomorphAt_jB := fun q hq => hBd ⟨q, hq⟩
    injOn_jA := fun m hm m' hm' h => congrArg Subtype.val
      (hja.injective ((hA ⟨m, hm⟩).symm.trans (h.trans (hA ⟨m', hm'⟩))))
    injOn_jB := fun q hq q' hq' h => congrArg Subtype.val
      (hjb.injective ((hB ⟨q, hq⟩).symm.trans (h.trans (hB ⟨q', hq'⟩))))
    cover := fun w => by
      rcases hcov.ge (mem_univ w) with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact Or.inl ⟨a, a.2, hA a⟩
      · exact Or.inr ⟨b, b.2, hB b⟩
    eq_iff := fun m hm q hq => by
      refine Iff.trans ?_ ((heq ⟨m, hm⟩ ⟨q, hq⟩).trans ⟨?_, ?_⟩)
      · rw [← hA ⟨m, hm⟩, ← hB ⟨q, hq⟩]
      · rintro ⟨h, hσm⟩
        obtain ⟨hi, hq'⟩ := Prod.ext_iff.1 (hbU ⟨_, h⟩)
        refine ⟨iU ⟨_, h⟩, (pU ⟨_, h⟩).1, (hpU _).1, hi.symm, ?_⟩
        rw [show q.2 = (pU ⟨_, h⟩).2 from hq'.symm]
        exact congrArg Subtype.val hσm
      · rintro ⟨i, p, hp, hq1, hm'⟩
        have h : (⟨q, hq⟩ : e.slab) ∈ U :=
          mem_iUnion.2 ⟨i, (p, q.2), ⟨hp, hq.2⟩, Prod.ext hq1.symm rfl⟩
        exact ⟨h, Subtype.ext ((hσ ⟨_, h⟩ i (p, q.2) ⟨hp, hq.2⟩ (Prod.ext hq1.symm rfl)).trans hm')⟩
    preservesAt_jA := fun m hm => by
      refine Manifold.Orientation.PreservesAt.of_comp_right (j := Subtype.val)
        (w := (⟨m, hm⟩ : interiorPart M)) (o.restrictOpens_preserves _ _)
        ((hoA _).congr_of_eventuallyEq (Eventually.of_forall fun a => (hA a).symm))
        ((hAd _).contMDiffAt.mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    preservesAt_jB := fun q hq => by
      refine Manifold.Orientation.PreservesAt.of_comp_right (j := Subtype.val)
        (w := (⟨q, hq⟩ : e.slab)) ((slabOrientation g).restrictOpens_preserves _ _)
        ((hoB _).congr_of_eventuallyEq (Eventually.of_forall fun a => (hB a).symm))
        ((hBd _).contMDiffAt.mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) }⟩

/-- **The middle of a closure exists**, for every genus of the auxiliary surface. -/
theorem exists_bulk (g : ℕ) :
    ∃ d : Discs g γ.numAnnuli, Nonempty (Bulk K γ d) := by
  obtain ⟨d⟩ := exists_discs g γ.numAnnuli
  obtain ⟨f, hf⟩ := exists_flip_preservesAt K γ d
  exact ⟨d.flip f, exists_bulk_aux K γ d f hf⟩

end GaugeAnalysis.Closure
