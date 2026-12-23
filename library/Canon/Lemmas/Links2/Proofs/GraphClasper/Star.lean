/-
The star-shaped claspers of the proofs and the official flat ones.
-/
import Canon.Lemmas.Links2.Proofs.GraphClasper.Chord

/-!
# Star-shaped graph claspers

The proofs use a graph clasper of the space with one node at the origin and three edges along the
coordinate axes (`Canon.ClasperModels.starClasper`).  It is the official flat clasper
`Published2.GraphClasper.star` up to an orientation-preserving diffeomorphism of the space.

## Main result

* `Published2.Links.GraphClasper.exists_isCarriedLink_starClasper`: the diffeomorphism carries the
  framed link of the one onto that of the other. -/

open Clasper Set Function Published2.GraphClasper
open Canon.ClasperCharts (Space3)
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.GraphClasper

/-- The constituents of the clasper of the proofs with three disk-leaves, numbered kind by kind. -/
def starNumbering : Fin 0 ⊕ Fin 3 ⊕ Fin 1 ≃ Fin 4 where
  toFun := Sum.elim Fin.elim0 (Sum.elim Fin.succ fun _ => 0)
  invFun := Fin.cases (.inr (.inr 0)) fun j => .inr (.inl j)
  left_inv := by
    rintro (i | i | v)
    · exact i.elim0
    · simp
    · simp [Subsingleton.elim v 0]
  right_inv := fun v => by
    refine Fin.cases ?_ (fun j => ?_) v <;> simp

open Canon.ClasperModels (starClasper)

/-- The clasper of the proofs with one node and three disk-leaves. -/
def starDiscs : Canon.GraphClasper
    (Manifold.Orientation.ofOther (Canon.standardOrientation 3)).toOther :=
  starClasper (fun _ => .diskLeaf) (by simp)

/-- The numbering respects the kinds. -/
theorem kind_starNumbering (c : Fin 0 ⊕ Fin 3 ⊕ Fin 1) :
    starDiscs.kind (starNumbering c) = kindOf c := by
  rcases c with i | i | v
  · exact i.elim0
  · rfl
  · rfl

/-- The incidences of the clasper of the proofs are those of the flat one. -/
theorem starEnds_starDiscs : StarModel.starEnds starDiscs starNumbering kind_starNumbering =
    starEnds (Equiv.emptySum (Fin 0) (Fin 3)) := by
  refine Equiv.ext fun x => ?_
  rcases x with i | i | ⟨v, k⟩
  · exact i.elim0
  · rfl
  · rfl

/-- The parts of the plane under the three edges of the flat star. -/
def starRegion (S : Set ℂ) : Set ℂ := ⋃ k : Fin 3, (fun z => slotDir k * z) '' S

/-- The rotation to a slot as a linear isomorphism. -/
theorem image_slotDir_mul (k : Fin 3) (S : Set ℂ) :
    (fun z => slotDir k * z) '' S = (fun z => (starRingEnd ℂ) (slotDir k) * z) ⁻¹' S :=
  congrFun (image_eq_preimage_of_inverse (conj_slotDir_mul_cancel k) (slotDir_mul_conj_cancel k)) S

/-- The region of the flat star is open. -/
theorem isOpen_starRegion : IsOpen (starRegion armRegion) :=
  isOpen_iUnion fun k => by
    rw [image_slotDir_mul]
    exact isOpen_armRegion.preimage (continuous_const.mul continuous_id)

/-- The region of the flat star is star-shaped. -/
theorem starConvex_starRegion : StarConvex ℝ 0 (starRegion armRegion) :=
  starConvex_iUnion fun k => by
    have h : StarConvex ℝ (LinearMap.mulLeft ℝ (slotDir k) 0)
        ((fun z => slotDir k * z) '' armRegion) :=
      (convex_armRegion.starConvex zero_mem_armRegion).linear_image _
    rwa [map_zero] at h

/-- The tubes of the flat star lie over their shadows. -/
theorem starChart_stdTube_mem (x : Fin 0 ⊕ Fin 3 ⊕ Fin 1 × Fin 3) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    starChart (Equiv.emptySum (Fin 0) (Fin 3)) (endConstituent x)
      (slotRot (endSlot x) (stdTube (t, w))) ∈
        Icc (-(3 / 10) : ℝ) (3 / 10) ×ˢ starRegion armShadow := by
  obtain ⟨h1, h2⟩ := stdTube_mem t hw
  rcases x with i | i | ⟨v, k⟩
  · exact i.elim0
  · refine ⟨h1, mem_iUnion.2 ⟨i, 26 / 5 - (stdTube (t, w)).2, Or.inr ?_, ?_⟩⟩
    · rw [Metric.mem_closedBall, dist_eq_norm] at h2 ⊢
      rwa [show 26 / 5 - (stdTube (t, w)).2 - 21 / 5 = -((stdTube (t, w)).2 - 1) by ring, norm_neg]
    · show _ = (outerEnd i (slotRot 0 (stdTube (t, w)))).2
      rw [slotRot_zero]
      rfl
  · exact ⟨h1, mem_iUnion.2 ⟨k, _, Or.inl h2, rfl⟩⟩

/-- The charts of the flat star cover the slab over its region. -/
theorem starRegion_subset : Ioo (-1 : ℝ) 1 ×ˢ starRegion armRegion ⊆
    ⋃ c, starChart (Equiv.emptySum (Fin 0) (Fin 3)) c '' chartDomain c := by
  rintro ⟨h, _⟩ ⟨hh, hz'⟩
  obtain ⟨k, z, hz, rfl⟩ := mem_iUnion.1 hz'
  rcases mem_or_stdFlip_mem (p := (h, z)) (abs_lt.2 hh) hz with h1 | h1
  · refine mem_iUnion.2 ⟨.inr (.inr 0), (h, slotDir k * z), ?_, rfl⟩
    rcases h1 with ⟨h1, h2⟩ | h1
    · exact Or.inl ⟨h1, by rwa [norm_mul, norm_slotDir, one_mul]⟩
    · exact Or.inr (mem_iUnion.2 ⟨k, _, h1, rfl⟩)
  · exact mem_iUnion.2 ⟨.inr (.inl k), _, h1, congrArg (slotRot k) (stdFlip_stdFlip false (h, z))⟩

/-- The clasper with three disk-leaves and the flat one. -/
theorem exists_isCarriedLink_starDiscs :
    ∃ D : Space3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ Space3,
      Canon.IsOrientationPreserving (Canon.standardOrientation 3) (Canon.standardOrientation 3) D ∧
      ∀ τ : Fin 3 × Bool → Circle × ℂ → Space3,
        Canon.IsFramedLinkTubes (Canon.standardOrientation 3) τ →
        (∀ x t w, ‖w‖ ≤ 1 → τ (starEnds (Equiv.emptySum (Fin 0) (Fin 3)) x) (Circle.exp t, w) =
          modelToEuclidean (starChart (Equiv.emptySum (Fin 0) (Fin 3)) (endConstituent x)
            (slotRot (endSlot x) (stdTube (t, w))))) →
        starDiscs.IsCarriedLink D (Equiv.refl _) τ := by
  have h₀ := isAtlas_star (Equiv.emptySum (Fin 0) (Fin 3)) (γ := ∅) (by simp)
    (fun i => ⟨∅, by simp⟩) (by simp)
  rw [← starEnds_starDiscs] at h₀ ⊢
  have hS : turnTwist (StarModel.starEnds starDiscs starNumbering kind_starNumbering)
      (fun _ => false) (Sum.elim Fin.elim0 (Sum.elim (ModelBridge.backModel.edgeTwist starDiscs)
        fun _ => false)) = ModelBridge.backModel.edgeTwist starDiscs := by
    rw [starEnds_starDiscs]
    funext k
    exact (Bool.false_xor _).trans (Bool.false_xor _)
  exact exists_isCarriedLink_of_isAtlas ofOther_standardOrientation starDiscs starNumbering
    kind_starNumbering
    (S := Sum.elim Fin.elim0 (Sum.elim (ModelBridge.backModel.edgeTwist starDiscs) fun _ => false))
    h₀ (fun _ => rfl) hS isOpen_starRegion starConvex_starRegion
    (mem_iUnion.2 ⟨0, 0, zero_mem_armRegion, mul_zero _⟩) starRegion_subset
    (isCompact_iUnion fun k => isCompact_armShadow.image (continuous_const.mul continuous_id))
    (iUnion_mono fun k => image_mono armShadow_subset) (by norm_num) (by norm_num)
    fun x t w hw => starChart_stdTube_mem x t hw

variable {l d : ℕ}

/-- The link of a star-shaped clasper of the proofs does not depend on the kinds of its ends. -/
theorem halfEdgeImage_starClasper {k : Fin 3 → Canon.Clasper.Constituent} (hk : ∀ v, k v ≠ .node)
    (i : Fin 3 × Bool) (S : Set Space3) :
    (starClasper k hk).halfEdgeImage i S = starDiscs.halfEdgeImage i S := by
  rcases i with ⟨j, _ | _⟩
  · rfl
  · have h : ∀ (k : Fin 3 → Canon.Clasper.Constituent) (hk : ∀ v, k v ≠ .node),
        (starClasper k hk).halfEdgeImage (j, true) S =
          Canon.ClasperModels.starChart j.succ '' S ∪
            Canon.ClasperModels.starEdge j '' (Canon.Clasper.edgeTurn true '' S) := by
      intro k hk
      have h1 : (k j).turn ⟨0, by simp [Canon.ClasperModels.numEnds_eq_one (hk j)]⟩ '' S = S :=
        (image_congr fun p _ => Canon.ClasperModels.turn_eq_self (hk j) _ p).trans (image_id' S)
      exact congrArg (fun T => Canon.ClasperModels.starChart j.succ '' T ∪
        Canon.ClasperModels.starEdge j '' (Canon.Clasper.edgeTurn true '' S)) h1
    exact (h k hk).trans (h _ _).symm

/-- **Star-shaped graph claspers.**  Let `e` say at the end of which edge each of `l` leaves and `d`
disk-leaves sits, so that the constituents at the outer ends are of the kinds `k`.  Some
orientation-preserving diffeomorphism of the space carries the framed link of the official flat
clasper with one node onto that of the clasper of the proofs. -/
theorem exists_isCarriedLink_starClasper (e : Fin l ⊕ Fin d ≃ Fin 3)
    {k : Fin 3 → Canon.Clasper.Constituent} (hk : ∀ v, k v = endKind e v) :
    ∃ (U : Set Space3) (τ : Fin 3 × Bool → Circle × ℂ → Space3) (D : Space3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ Space3),
      (inSpace (star e ∅ (by simp) (fun _ => ⟨∅, by simp⟩) (by simp))).IsSurgeryTube U
        (fun i => Canon.solidTorusCover (τ i)) ∧
      Canon.IsOrientationPreserving (Canon.standardOrientation 3) (Canon.standardOrientation 3) D ∧
      (starClasper k fun v => hk v ▸ endKind_ne_node e v).IsCarriedLink D (Equiv.refl _) τ := by
  obtain ⟨U, τ, hU, hl, hτ⟩ := exists_isSurgeryTube_inSpace
    (G := star e ∅ (by simp) (fun _ => ⟨∅, by simp⟩) (by simp))
    (isAtlas_star e (by simp) (fun _ => ⟨∅, by simp⟩) (by simp))
  obtain ⟨D, hD, hDeq⟩ := exists_isCarriedLink_starDiscs
  have h := hDeq τ hl fun x t w hw => by
    rcases x with i | i | ⟨v, k⟩
    · exact i.elim0
    · obtain ⟨j | j, hj⟩ := e.surjective i
      · subst hj
        exact hτ (.inl j) t w hw
      · subst hj
        exact hτ (.inr (.inl j)) t w hw
    · exact hτ (.inr (.inr (v, k))) t w hw
  exact ⟨U, τ, D, hU, hD, hl, fun i => (h.core i).trans (halfEdgeImage_starClasper _ i _).symm,
    fun i z => (h.plane i z).mono fun t ht => (halfEdgeImage_starClasper _ i _).symm.subset ht⟩

end Published2.Links.GraphClasper
