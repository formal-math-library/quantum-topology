/-
Perturbations along the slices of necks which end before a given time.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.TorusTerms

/-!
# Slicings

A slicing of a framed four-manifold consists of disjoint necks which end before a given time, and of
an open set which covers the rest.  The perturbations which depend on the connection along the
slices of the necks satisfy the hypotheses of unique continuation.  They may be added and multiplied
by numbers, and terms on the torus ends may be added if parts of the ends are taken as further
necks.

## Main definitions

* `FurtherProofs.PropertyP.Slicing G he τ r`: slicings with necks before the time `r`.
* `FurtherProofs.PropertyP.Slicing.withEnds`: the slicing with parts of the torus ends.
* `FurtherProofs.PropertyP.Perturbation.IsSlicedBy P S`: perturbations along the slices.

## Main results

* `FurtherProofs.PropertyP.Perturbation.IsTorusTerm.isSlicedBy`: terms on the torus ends.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Gauge.CurvatureEstimates

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ} {r a b : ℝ}

/-- Disjoint necks which end before the time `r`, and an open set which covers the rest. -/
structure Slicing (G : Type*) [Group G] [MulAction G M] (he : IsLocalFrameOn I E ∞ e univ)
    (τ : M → ℝ) (r : ℝ) where
  /-- The index set of the necks. -/
  index : Type
  /-- The open set. -/
  free : Set M
  /-- The time on the necks. -/
  time : index → M → ℝ
  /-- The necks. -/
  neck : index → Set M
  /-- The times which occur on the necks. -/
  times : index → Set ℝ
  isNeckSystem : IsNeckSystem G he free time neck times
  time_smul (l : index) (g : G) (x : M) : x ∈ neck l → time l (g • x) = time l x
  mem_free (x : M) : r < τ x → x ∈ free
  notMem_neck (l : index) (x : M) : r < τ x → x ∉ neck l

variable {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}

namespace Slicing

/-- The slicing without necks. -/
instance : Inhabited (Slicing G he τ r) :=
  ⟨{ index := Empty
     free := univ
     time := fun l => l.elim
     neck := fun l => l.elim
     times := fun l => l.elim
     isNeckSystem := ⟨isOpen_univ, fun l => l.elim, fun _ => .inl trivial, fun l => l.elim,
       fun _ _ _ => trivial, fun l => l.elim, fun l => l.elim, fun l => l.elim⟩
     time_smul := fun l => l.elim
     mem_free := fun _ _ => trivial
     notMem_neck := fun l => l.elim }⟩

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M] {κ : Type} {Φ : κ → TorusEnd e G}

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
theorem notMem_Ioo (S : Slicing G he τ r) (l : S.index) (x : M) (hx : x ∈ S.neck l) (r' : ℝ) :
    τ x ∉ Ioo r r' := fun hx' => S.notMem_neck l x hx'.1 hx

/-- The slicing in which the torus ends between the time `r` and a later time are further necks.
The open set does not contain the times between `a` and `b`. -/
def withEnds (S : Slicing G he τ r) (hτ : IsTorusTime τ Φ) (hr : 0 ≤ r) (ha : r < a) (b : ℝ) :
    Slicing G he τ (max r (b + 1)) where
  index := S.index ⊕ κ
  free := S.free ∩ {x | τ x ∉ Icc a b}
  time := Sum.elim S.time fun _ => τ
  neck := Sum.elim S.neck fun k => (Φ k).coord '' slab (Ioo r (max r (b + 1)))
  times := Sum.elim S.times fun _ => Ioo r (max r (b + 1))
  isNeckSystem := hτ.isNeckSystem he isOpen_Ioo ordConnected_Ioo (fun _ hs => hr.trans_lt hs.1)
    S.isNeckSystem (fun l x hx => S.notMem_Ioo l x hx _) isClosed_Icc
      (Icc_subset_Ioo ha (lt_max_of_lt_right (lt_add_one b)))
  time_smul := by
    rintro (l | l) g x hx
    exacts [S.time_smul l g x hx, hτ.smul g x]
  mem_free x hx := ⟨S.mem_free x ((le_max_left _ _).trans_lt hx), fun hx' =>
    (((le_max_right _ _).trans_lt hx).trans_le hx'.2).not_gt (lt_add_one b)⟩
  notMem_neck := by
    rintro (l | l) x hx
    · exact S.notMem_neck l x ((le_max_left _ _).trans_lt hx)
    · rintro ⟨y, hy, rfl⟩
      rw [hτ.apply_coord l (hr.trans_lt hy.1)] at hx
      exact hx.not_gt hy.2

end Slicing

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {P Q : Perturbation (I := I) e q} {S : Slicing G he τ r}

namespace Perturbation

/-- The perturbation depends on the connection along the slices, and it vanishes after the last
neck. -/
structure IsSlicedBy (P : Perturbation (I := I) e q) (S : Slicing G he τ r) : Prop where
  isSliced : P.IsSliced S.free S.time S.neck
  le_of_mem (x : M) : x ∈ P.support → τ x ≤ r

namespace IsSlicedBy

theorem zero : (0 : Perturbation (I := I) e q).IsSlicedBy S :=
  ⟨⟨fun _ _ _ => rfl, fun _ _ _ => funext₂ fun _ _ => (smul_zero _).symm⟩, fun _ h => h.elim⟩

theorem smul (h : P.IsSlicedBy S) (c : ℝ) : (c • P).IsSlicedBy S := ⟨h.1.smul c, h.2⟩

theorem add (h : P.IsSlicedBy S) (h' : Q.IsSlicedBy S) : (P + Q).IsSlicedBy S :=
  ⟨h.1.add h'.1, fun x hx => hx.elim (h.2 x) (h'.2 x)⟩

/-- **Perturbations with further terms** along the slices. -/
theorem addTerms {ν : Type*} [Fintype ν] {R : ν → Perturbation (I := I) e q}
    (h : P.IsSlicedBy S) (hR : ∀ m, (R m).IsSlicedBy S) (w : ν → ℝ) :
    (P.addTerms R w).IsSlicedBy S :=
  addTerms_induction (p := fun P' => P'.IsSlicedBy S) h fun m c _ h' => ((hR m).smul c).add h'

variable [BoundarylessManifold I M] {κ : Type} {Φ : κ → TorusEnd e G} (hτ : IsTorusTime τ Φ)
  (hr : 0 ≤ r) (ha : r < a)

theorem withEnds (h : P.IsSlicedBy S) : P.IsSlicedBy (S.withEnds hτ hr ha b) :=
  ⟨(h.1.mono inter_subset_left).sumElim _ _, fun x hx => (h.2 x hx).trans (le_max_left _ _)⟩

end IsSlicedBy

/-- **Terms on the torus ends** depend on the connection along the slices. -/
theorem IsTorusTerm.isSlicedBy [BoundarylessManifold I M] {κ : Type} {Φ : κ → TorusEnd e G} {k : κ}
    {J : Set ℝ} (h : P.IsTorusTerm (Φ k) J) (hτ : IsTorusTime τ Φ) (hr : 0 ≤ r) (ha : r < a)
    (hJ : J ⊆ Icc a b) : P.IsSlicedBy (S.withEnds hτ hr ha b) := by
  have h1 : Icc a b ⊆ Ioo r (max r (b + 1)) :=
    Icc_subset_Ioo ha (lt_max_of_lt_right (lt_add_one b))
  refine ⟨h.isSliced hτ S.isNeckSystem isOpen_Ioo ordConnected_Ioo (fun _ hs => hr.trans_lt hs.1)
    (fun l x hx => S.notMem_Ioo l x hx _) isClosed_Icc h1 hJ, fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := h.support_subset hx
  have h2 := h1 (hJ hy)
  rw [hτ.apply_coord k (hr.trans_lt h2.1)]
  exact h2.2.le

end Perturbation

end FurtherProofs.PropertyP
