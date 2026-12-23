/-
The thinnest strips and annuli exist.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Thin
import Canon.Lemmas.StatementNotions.OpenModuli.HalfPlaneDiscs
import Canon.Lemmas.StatementNotions.OpenModuli.Strips

/-!
# The thinnest strips and annuli

The disjoint union of the collars of a boundary type, each of them an incoming and an outgoing
collar at once, is a family of surfaces, which does not depend on the parameter.

## Main results

* `FurtherNotions.StatementNotions.OpenModuli.OpenClosedFamily.exists_isThin`
-/

open ChainFactorization Set Filter Topology Function Manifold StatementNotions.OpenModuli
open scoped Manifold ContDiff

universe u

noncomputable section

namespace FurtherNotions.StatementNotions.OpenModuli.OpenClosedFamily

open FurtherNotions OpenClosedModuli _root_.StatementNotions.OpenModuli.OpenClosedFamily

variable {L : Type u} {α β : OpenClosedBoundary L}

/-- The collars of a boundary type are a surface. -/
theorem exists_isThin_refl (α : OpenClosedBoundary L) (n : ℕ) :
    ∃ X : OpenClosedFamily α α n, IsThin (.refl α) X := by
  let _ : ChartedSpace (EuclideanHalfSpace 2) (EndPoint α) :=
    FieldTheoryResults.RTDefect.sigmaChartedSpace _
  have : IsManifold (𝓡∂ 2) ∞ (EndPoint α) :=
    FieldTheoryResults.RTDefect.isManifold_sigmaChartedSpace _ _
  let i : ∀ k : Fin α.numClosed ⊕ Fin α.numOpen, ExtendedSimplex n → collar k → EndPoint α :=
    fun k _ z => ⟨k, z⟩
  have hi : ∀ k, IsEmbeddingFamily (i k) := fun k =>
    ⟨fun b z z' h => eq_of_heq (Sigma.mk.inj h).2, fun q =>
      ((Diffeomorph.refl (𝓡 n) _ ∞).isLocalDiffeomorph q.1).prodMap
        (FieldTheoryResults.RTDefect.isLocalDiffeomorph_sigmaMk
          (fun k : Fin α.numClosed ⊕ Fin α.numOpen => collar k) (𝓡∂ 2) (n := ∞) k q.2)⟩
  obtain ⟨J, hJ, h⟩ := exists_isComplexFamily hi
    (fun k => isComplexFamily_planeI n (M := collar k) fun _ _ => rfl)
    (fun b w => ⟨w.1, w.2, rfl⟩) fun b k k' z z' hz v v' hv => by
      obtain ⟨rfl, hz'⟩ := Sigma.mk.inj hz
      obtain rfl := eq_of_heq hz'
      rw [((hi k).isLocalDiffeomorph_apply b z |>.mfderivToContinuousLinearEquiv
        (by simp)).injective hv]
  have hcol : ∀ k E, IsCollar J (i k) E := fun k E => ⟨hi k, h k, fun _ _ _ _ => rfl⟩
  have hemb : ∀ k : Fin α.numClosed ⊕ Fin α.numOpen,
      IsClosedEmbedding fun z : collar k => (⟨k, z⟩ : EndPoint α) := fun k =>
    IsClosedEmbedding.sigmaMk (σ := fun k : Fin α.numClosed ⊕ Fin α.numOpen => collar k)
  have b₀ : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  have hr : Continuous fun p : EndPoint α => collarRadius p.1 p.2.1 :=
    continuous_sigma fun k => continuous_radius k
  have hmem : ∀ {k z}, (⟨k, z⟩ : EndPoint α) ∈ (𝓡∂ 2).boundary (EndPoint α) ↔
      z ∈ (𝓡∂ 2).boundary (collar k) := fun {k z} => (hi k).mem_boundary_iff b₀
  let l : (𝓡∂ 2).boundary (EndPoint α) → L := fun x => match x with
    | ⟨⟨.inl k, z⟩, hx⟩ => ((isEmpty_boundary_collar k).false ⟨z, hmem.1 hx⟩).elim
    | ⟨⟨.inr k, z⟩, _⟩ => if z.1.1 1 < 0 then α.src k else α.tgt k
  let X : OpenClosedFamily α α n :=
    { carrier := EndPoint α
      J := J
      isComplexFamily := hJ
      incoming := i
      isCollar_incoming := fun k => hcol k _
      tendsto_incoming := fun k b => HalfDiscs.tendsto_cocompact_of_comp _ hr
        (fun p => p.2.2.1.ne') fun _ => rfl
      incoming_ne := fun k k' hk b z z' h => hk (Sigma.mk.inj h).1
      outgoing := i
      isCollar_outgoing := fun k => hcol k _
      tendsto_outgoing := fun k b => HalfDiscs.tendsto_cocompact_of_comp _ hr
        (fun p => p.2.2.2.ne) fun _ => rfl
      outgoing_ne := fun k k' hk b z z' h => hk (Sigma.mk.inj h).1
      radius_le_radius := fun k k' b z w h =>
        (congrArg (fun p : EndPoint α => collarRadius p.1 p.2.1) h).ge
      isCompact_core := fun b => by
        refine (isCompact_iUnion fun k : Fin α.numClosed ⊕ Fin α.numOpen =>
          (isCompact_collarRadius_mem_Icc k one_lt_two (by norm_num : (4 : ℝ) < 8)).image
            (hemb k).continuous).of_isClosed_subset ?_ ?_
        · exact ((isOpen_iUnion fun k => ((hi k).isOpenEmbedding b).isOpenMap _
            (isOpen_lt (continuous_radius k) continuous_const)).union (isOpen_iUnion fun k =>
              ((hi k).isOpenEmbedding b).isOpenMap _
                (isOpen_lt continuous_const (continuous_radius k)))).isClosed_compl
        · rintro ⟨k, z⟩ hz
          rw [mem_compl_iff, mem_union, not_or] at hz
          exact mem_iUnion.2 ⟨k, z, ⟨not_lt.1 fun h => hz.1 (mem_iUnion.2 ⟨k, z, h, rfl⟩),
            not_lt.1 fun h => hz.2 (mem_iUnion.2 ⟨k, z, h, rfl⟩)⟩, rfl⟩
      nonempty_boundary := by
        rintro b ⟨k | k, z⟩
        · exact .inr ⟨k, z, mem_connectedComponent⟩
        · let w : collar (.inr k : Fin α.numClosed ⊕ Fin α.numOpen) := ⟨⟨!₂[0, 3], le_rfl⟩, by
            have h : ‖(!₂[0, 3] : Plane)‖ = 3 := by
              rw [EuclideanSpace.norm_eq, Fin.sum_univ_two,
                Real.sqrt_eq_iff_mul_self_eq (by positivity) (by norm_num)]
              norm_num
            show 1 < ‖(!₂[0, 3] : Plane)‖ ∧ ‖(!₂[0, 3] : Plane)‖ < 8
            rw [h]
            norm_num⟩
          exact .inl ⟨⟨.inr k, w⟩, ((isPreconnected_univ (α := halfAnnulus)).image _
            (hemb (.inr k)).continuous.continuousOn).subset_connectedComponent ⟨z, trivial, rfl⟩
              ⟨w, trivial, rfl⟩, hmem.2 (HalfDiscs.mem_boundary_iff.2 rfl)⟩
      label := l
      isLocallyConstant_label := by
        refine (IsLocallyConstant.iff_exists_open _).2 ?_
        rintro ⟨⟨k | k, z⟩, hx⟩
        · exact ((isEmpty_boundary_collar k).false ⟨z, hmem.1 hx⟩).elim
        have h1 : Continuous fun w : halfAnnulus => w.1.1 1 := (EuclideanSpace.proj (𝕜 := ℝ)
          (1 : Fin 2)).continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
        have h0 : z.1.1 1 ≠ 0 := fun h0 => by
          have h2 := HalfDiscs.mem_boundary_iff.1 (hmem.1 hx)
          have h3 : 1 < ‖z.1.1‖ := z.2.1
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, h2, h0] at h3
          norm_num at h3
        have hU : ∀ {V : Set halfAnnulus}, IsOpen V → IsOpen
            {y : (𝓡∂ 2).boundary (EndPoint α) | y.1 ∈ i (.inr k) b₀ '' V} :=
          fun hV => (((hi (.inr k)).isOpenEmbedding b₀).isOpenMap _ hV).preimage
            continuous_subtype_val
        rcases lt_or_gt_of_ne h0 with h0 | h0
        · refine ⟨_, hU (isOpen_lt h1 continuous_const), ⟨z, h0, rfl⟩, ?_⟩
          rintro ⟨_, _⟩ ⟨w, hw, rfl⟩
          exact (if_pos hw).trans (if_pos h0).symm
        · refine ⟨_, hU (isOpen_lt continuous_const h1), ⟨z, h0, rfl⟩, ?_⟩
          rintro ⟨_, _⟩ ⟨w, hw, rfl⟩
          exact (if_neg (not_lt.2 (le_of_lt hw))).trans (if_neg (not_lt.2 h0.le)).symm
      label_incoming := by
        rintro k b z ⟨_, hx⟩ rfl
        rfl
      label_outgoing := by
        rintro k b z ⟨_, hx⟩ rfl
        rfl }
  exact ⟨X, fun b p => congrArg (X.outPoint b) p.map_refl, fun b p => ⟨p, rfl⟩⟩

/-- The outgoing boundaries of a family of surfaces can be renumbered. -/
theorem exists_renumber {γ : OpenClosedBoundary L} {n : ℕ} (X : OpenClosedFamily α β n)
    (e : BoundaryIso β γ) : ∃ (Y : OpenClosedFamily α γ n) (i : X.carrier → Y.carrier),
      Surjective i ∧ (∀ b p, Y.inPoint b p = i (X.inPoint b p)) ∧
        ∀ b p, Y.outPoint b (p.map e) = i (X.outPoint b p) := by
  obtain ⟨out, hout⟩ : ∃ out : ∀ k : Fin γ.numClosed ⊕ Fin γ.numOpen, ExtendedSimplex n →
      collar k → X.carrier, ∀ b (p : EndPoint γ), out p.1 b p.2 = X.outPoint b (p.map e.symm) :=
    ⟨fun k b z => X.outPoint b (EndPoint.map e.symm ⟨k, z⟩), fun _ _ => rfl⟩
  have hs : ∀ k : Fin γ.numClosed ⊕ Fin γ.numOpen,
      ∃ l : Fin β.numClosed ⊕ Fin β.numOpen, l.map e.closed e.intervals = k := fun k =>
    ⟨k.map e.closed.symm e.intervals.symm, by rcases k with k | k <;> simp⟩
  have hout' : ∀ (k : Fin β.numClosed ⊕ Fin β.numOpen) t z w, w.1 = z.1 →
      out (k.map e.closed e.intervals) t w = X.outgoing k t z := fun k t z w hw => by
    have h := EndPoint.ext (p := (⟨_, w⟩ : EndPoint γ)) (q := EndPoint.map e ⟨k, z⟩) rfl hw
    exact (hout t ⟨_, w⟩).trans (congrArg (X.outPoint t)
      ((congrArg (EndPoint.map e.symm) h).trans (EndPoint.map_symm e.symm _)))
  have hcore : ∀ b, (⋃ k, out k b '' {z | 4 < collarRadius k z.1}) =
      ⋃ k, X.outgoing k b '' {z | 4 < collarRadius k z.1} := fun b => by
    refine subset_antisymm (iUnion_subset fun k => ?_) (iUnion_subset fun k => ?_)
    · rintro _ ⟨z, hz, rfl⟩
      refine mem_iUnion.2 ⟨_, (EndPoint.map e.symm ⟨k, z⟩).2, ?_, (hout b ⟨k, z⟩).symm⟩
      exact lt_of_lt_of_eq hz
        (congrFun (collarRadius_map e.symm.closed e.symm.intervals k) z.1).symm
    · rintro _ ⟨z, hz, rfl⟩
      refine mem_iUnion.2 ⟨_, (EndPoint.map e ⟨k, z⟩).2, ?_, hout' k b z _ rfl⟩
      exact lt_of_lt_of_eq hz (congrFun (collarRadius_map e.closed e.intervals k) z.1).symm
  let Y : OpenClosedFamily α γ n :=
    { carrier := X.carrier
      J := X.J
      isComplexFamily := X.isComplexFamily
      incoming := X.incoming
      isCollar_incoming := X.isCollar_incoming
      tendsto_incoming := X.tendsto_incoming
      incoming_ne := X.incoming_ne
      outgoing := out
      isCollar_outgoing := fun k => by
        obtain ⟨k, rfl⟩ := hs k
        exact union_collar_induction (fun U r c => IsCollar X.J c {z | 4 < r z}) (hout' k)
          (X.isCollar_outgoing k)
      tendsto_outgoing := fun k b => by
        obtain ⟨k, rfl⟩ := hs k
        exact union_collar_induction (fun U r c => Tendsto (c b) (comap (fun z => r z) (𝓝[<] 8))
          (cocompact X.carrier)) (hout' k) (X.tendsto_outgoing k b)
      outgoing_ne := fun k l hkl b z w h => hkl (congrArg Sigma.fst
        (EndPoint.map_injective e.symm (X.outPoint_injective b
          ((hout b ⟨k, z⟩).symm.trans (h.trans (hout b ⟨l, w⟩))))))
      radius_le_radius := fun k l b z w h => by
        have h := X.radius_le_radius k _ b z (EndPoint.map e.symm ⟨l, w⟩).2
          (h.trans (hout b ⟨l, w⟩))
        exact le_of_eq_of_le
          (congrFun (collarRadius_map e.symm.closed e.symm.intervals l) w.1).symm h
      isCompact_core := fun b => (congrArg (fun s => IsCompact (_ ∪ s)ᶜ) (hcore b)).mpr
        (X.isCompact_core b)
      nonempty_boundary := X.nonempty_boundary
      label := X.label
      isLocallyConstant_label := X.isLocallyConstant_label
      label_incoming := X.label_incoming
      label_outgoing := fun k b z x hx => by
        refine (X.label_outgoing (e.symm.intervals k) b z x (hx.trans (hout b ⟨_, z⟩))).trans ?_
        rw [e.symm.src_eq, e.symm.tgt_eq] }
  exact ⟨Y, id, surjective_id, fun _ _ => rfl, fun b p => hout' p.1 b p.2 _ rfl⟩

/-- The thinnest strips and annuli exist. -/
theorem exists_isThin (n : ℕ) (e : BoundaryIso α β) :
    ∃ X : OpenClosedFamily α β n, IsThin e X := by
  obtain ⟨X, hX⟩ := exists_isThin_refl α n
  obtain ⟨Y, i, hi, hin, hout⟩ := exists_renumber X e
  refine ⟨Y, fun b p => ?_, fun b y => ?_⟩
  · rw [hout, hin, ← hX.outgoing, EndPoint.map_refl]
  · obtain ⟨x, rfl⟩ := hi y
    obtain ⟨p, rfl⟩ := hX.exists_eq b x
    exact ⟨p, hin b p⟩

end FurtherNotions.StatementNotions.OpenModuli.OpenClosedFamily
