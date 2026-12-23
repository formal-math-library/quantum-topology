/-
The faces where a vertex runs into a leg, and where two neighbouring legs run together.
-/
import Canon.Lemmas.Jacobi.Invariance.Closed
import Canon.Lemmas.Jacobi.Invariance.FaceSmooth
import Canon.Lemmas.Jacobi.Invariance.STUDiagram

/-!
# The two kinds of faces in STU

At such a face there are as many places as for a diagram with one leg less than the merged ones.
In the gauge given by the logarithm of the length of the screen the form of the face is a kernel
on the screen, the area form of the sphere over the radius or `1 / τ`, times one form on the
configurations of the places.

## Main definitions

* `Jacobi.Invariance.Face.legPair`, `Jacobi.Invariance.Face.legVertex`: the two faces.
* `Jacobi.Invariance.mergedForm`: the form on the places.

## Main results

* `Jacobi.Invariance.Face.density_legPair`, `Jacobi.Invariance.Face.density_legVertex`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped ContDiff Topology Classical

noncomputable section

namespace Jacobi.Invariance

open Diagram
open Convergence (Config configBasis pairForm pairForm_apply pairForm_tails pairForm_rename
  pairForm_split pairForm_congr partPair)

variable {t m : ℕ}

/-- The basis vector of a slot. -/
theorem configBasis_inl {s : ℕ} (x : Fin t) (j : Fin 3) :
    (configBasis (Sum.inl (x, j)) : Config t s) = (0, Pi.single x (EuclideanSpace.single j 1)) := by
  refine Prod.ext ?_ ?_
  · simp [configBasis]
  · simp [configBasis, Pi.basis_apply]

/-- The basis vector of a leg. -/
theorem configBasis_inr {s : ℕ} (a : Fin s) :
    (configBasis (Sum.inr a) : Config t s) = (Pi.single a 1, 0) := by
  refine Prod.ext ?_ ?_
  · simp [configBasis, Pi.basisFun_apply]
  · simp [configBasis]

/-- A linear map before the maps of the edges acts on the vectors. -/
theorem pairForm_map {H : Type*} [Fintype H] [DecidableEq H] {M N : Type*} [AddCommGroup M]
    [Module ℝ M] [AddCommGroup N] [Module ℝ N] {p : H → H} {T : Finset H}
    (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T) (y : H → Convergence.Space)
    (L : H → N →ₗ[ℝ] Convergence.Space) (Λ : M →ₗ[ℝ] N) (w : H → M) :
    pairForm hp hT y (fun h => (L h).comp Λ) w = pairForm hp hT y L (Λ ∘ w) := by
  simp [pairForm_apply]

/-- A cyclic shift of the slots is an even permutation. -/
theorem sign_slotShift {s : ℕ} (v : Fin t) (i : Fin 3) :
    Equiv.Perm.sign (slotShift v i : Equiv.Perm (HalfEdge (Fin t) (Fin s))) = 1 := by
  rw [slotShift_eq]
  split_ifs with h
  · exact map_one _
  · rw [map_mul, Equiv.Perm.sign_swap (by simpa [eq_comm] using h),
      Equiv.Perm.sign_swap (by simpa [eq_comm] using h)]
    rfl

variable (v : Fin (t + 1)) (q : Fin (m + 2)) (l : Fin (m + 1))

/-- The name of a leg after the two are merged. -/
def mergeLeg (a : Fin (m + 2)) : Fin (m + 1) :=
  if h : a = q then l else legShift q l ⟨a, h⟩

theorem mergeLeg_of_ne {a : Fin (m + 2)} (h : a ≠ q) : mergeLeg q l a = legShift q l ⟨a, h⟩ :=
  dif_neg h

theorem mergeLeg_self : mergeLeg q l q = l := dif_pos rfl

theorem mergeLeg_prev : mergeLeg q l (q - 1) = l := by
  rw [mergeLeg_of_ne q l (sub_one_ne q), legShift_prev]

theorem mergeLeg_eq_iff {a b : Fin (m + 2)} :
    mergeLeg q l a = mergeLeg q l b ↔
      a = b ∨ (a = q - 1 ∨ a = q) ∧ (b = q - 1 ∨ b = q) := by
  have key : ∀ c, mergeLeg q l c = l → c = q - 1 ∨ c = q := by
    intro c hc
    by_cases h : c = q
    · exact Or.inr h
    · rw [mergeLeg_of_ne q l h] at hc
      exact Or.inl (congrArg Subtype.val
        ((legShift q l).injective (hc.trans (legShift_prev q l).symm)))
  have hl : ∀ c, c = q - 1 ∨ c = q → mergeLeg q l c = l := by
    rintro c (rfl | h)
    · exact mergeLeg_prev q l
    · rw [h, mergeLeg_self]
  refine ⟨fun h => ?_, ?_⟩
  · by_cases ha : a = q - 1 ∨ a = q
    · exact Or.inr ⟨ha, key b (h.symm.trans (hl a ha))⟩
    · by_cases hb : b = q - 1 ∨ b = q
      · exact absurd (key a (h.trans (hl b hb))) ha
      · rw [not_or] at ha hb
        rw [mergeLeg_of_ne q l ha.2, mergeLeg_of_ne q l hb.2] at h
        exact Or.inl (congrArg Subtype.val ((legShift q l).injective h))
  · rintro (rfl | ⟨ha, hb⟩)
    · rfl
    · rw [hl a ha, hl b hb]

/-- The place of a vertex after the two legs are merged. -/
def mergeVertex : Fin t ⊕ Fin (m + 2) → Fin t ⊕ Fin (m + 1) := Sum.map id (mergeLeg q l)

/-- The coordinates of the places, without the second of the two legs. -/
def dropLeg : Config t (m + 2) →L[ℝ] Config t (m + 1) :=
  ((ContinuousLinearMap.pi fun j =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 2) => ℝ)
      ((legShift q l).symm j).1)).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    (ContinuousLinearMap.snd ℝ _ _)

theorem dropLeg_fst (c : Config t (m + 2)) (j : Fin (m + 1)) :
    (dropLeg q l c).1 j = c.1 ((legShift q l).symm j).1 := rfl

theorem dropLeg_snd (c : Config t (m + 2)) : (dropLeg q l c).2 = c.2 := rfl

/-- The coordinates of the places, without the vertex. -/
def dropVertex : Config (t + 1) (m + 1) →L[ℝ] Config t (m + 1) :=
  (ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.pi fun x =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (t + 1) => Convergence.Space)
      (v.succAbove x)).comp (ContinuousLinearMap.snd ℝ _ _))

theorem dropVertex_fst (c : Config (t + 1) (m + 1)) : (dropVertex v c).1 = c.1 := rfl

theorem dropVertex_snd (c : Config (t + 1) (m + 1)) (x : Fin t) :
    (dropVertex v c).2 x = c.2 (v.succAbove x) := rfl

variable {Γ : CurveFamily} {u₀ : ℝ} (V : Variation Γ u₀)

/-- The moved difference of the ends of an edge between the places. -/
def mergedDiff (R : Diagram (Fin t) (Fin (m + 2))) (h : HalfEdge (Fin t) (Fin (m + 2)))
    (z : ℝ × Config t (m + 1)) : Convergence.Space :=
  V.move z.1 (knotPosition (Γ.curve u₀) z.2 (mergeVertex q l (vertexOf (R.pair h)))) -
    V.move z.1 (knotPosition (Γ.curve u₀) z.2 (mergeVertex q l (vertexOf h)))

theorem contDiff_mergedDiff (R : Diagram (Fin t) (Fin (m + 2)))
    (h : HalfEdge (Fin t) (Fin (m + 2))) : ContDiff ℝ ∞ (mergedDiff q l V R h) :=
  (V.contDiff_move.comp (contDiff_fst.prodMk (Variation.contDiff_position _))).sub
    (V.contDiff_move.comp (contDiff_fst.prodMk (Variation.contDiff_position _)))

/-- The frame of the places, with the motion along the family in the place of the leg `q`. -/
def mergedFrame (h : HalfEdge (Fin t) (Fin (m + 2))) : ℝ × Config t (m + 1) :=
  if h = Sum.inr q then (1, 0) else (0, configBasis (Sum.map id (mergeLeg q l) h))

/-- The form on the configurations of the places. -/
def mergedForm (R : Diagram (Fin t) (Fin (m + 2))) {T : Finset (HalfEdge (Fin t) (Fin (m + 2)))}
    (hT : R.IsEdgeDirection T) (z : Config t (m + 1)) : ℝ :=
  formValue R hT (fun h => mergedDiff q l V R h (u₀, z))
    (fun h => (fderiv ℝ (mergedDiff q l V R h) (u₀, z) :
      ℝ × Config t (m + 1) →ₗ[ℝ] Convergence.Space))
    (mergedFrame q l)

namespace Face

/-- Two neighbouring legs run together. -/
def legPair : Face t (m + 2) where
  A := {Sum.inr (q - 1), Sum.inr q}
  a := Sum.inr (q - 1)
  a_mem := Finset.mem_insert_self _ _
  two_le := by rw [Finset.card_pair (by simp)]
  anchor_leg _ _ := ⟨_, rfl⟩

/-- A vertex runs into a leg. -/
def legVertex : Face (t + 1) (m + 1) where
  A := {Sum.inr l, Sum.inl v}
  a := Sum.inr l
  a_mem := Finset.mem_insert_self _ _
  two_le := by rw [Finset.card_pair (by simp)]
  anchor_leg _ _ := ⟨_, rfl⟩

/-- The gauge of two legs: the logarithm of the absolute offset. -/
def legGauge (c : Config t (m + 2)) : ℝ := Real.log (c.1 q)

/-- The gauge of a vertex and a leg: the logarithm of the length of the offset. -/
def vertexGauge (c : Config (t + 1) (m + 1)) : ℝ := Real.log ‖c.2 v‖

theorem mem_legPair {a : Fin t ⊕ Fin (m + 2)} :
    a ∈ (legPair (t := t) q).A ↔ a = Sum.inr (q - 1) ∨ a = Sum.inr q := by
  simp [legPair]

theorem mem_legPair_moving {a : Fin t ⊕ Fin (m + 2)} :
    a ∈ (legPair (t := t) q).moving ↔ a = Sum.inr q := by
  rw [mem_moving, mem_legPair]
  refine ⟨fun h => h.1.resolve_left h.2, ?_⟩
  rintro rfl
  exact ⟨Or.inr rfl, fun e => sub_one_ne q (Sum.inr_injective e).symm⟩

theorem mem_legVertex {a : Fin (t + 1) ⊕ Fin (m + 1)} :
    a ∈ (legVertex v l).A ↔ a = Sum.inr l ∨ a = Sum.inl v := by
  simp [legVertex]

theorem mem_legVertex_moving {a : Fin (t + 1) ⊕ Fin (m + 1)} :
    a ∈ (legVertex v l).moving ↔ a = Sum.inl v := by
  rw [mem_moving, mem_legVertex]
  refine ⟨fun h => h.1.resolve_left h.2, ?_⟩
  rintro rfl
  exact ⟨Or.inr rfl, Sum.inl_ne_inr⟩

theorem collapsed_legPair (c : Config t (m + 2)) (a : Fin t ⊕ Fin (m + 2)) :
    (legPair q).collapsed (Γ.curve u₀) c a =
      knotPosition (Γ.curve u₀) (dropLeg q l c) (mergeVertex q l a) := by
  have hbase : (Γ.curve u₀) (c.1 (q - 1)) =
      knotPosition (Γ.curve u₀) (dropLeg q l c) (Sum.inr l) := by
    show _ = Γ.curve u₀ ((dropLeg q l c).1 l)
    rw [dropLeg_fst, (Equiv.symm_apply_eq _).2 (legShift_prev q l).symm]
  unfold collapsed
  by_cases ha : a ∈ (legPair (t := t) q).A
  · rw [if_pos ha]
    rcases (mem_legPair q).1 ha with rfl | rfl
    · show _ = knotPosition _ _ (Sum.inr (mergeLeg q l (q - 1)))
      rw [mergeLeg_prev]
      exact hbase
    · show _ = knotPosition _ _ (Sum.inr (mergeLeg q l q))
      rw [mergeLeg_self]
      exact hbase
  · rw [if_neg ha]
    rcases a with x | a
    · rfl
    · have hq : a ≠ q := fun e => ha ((mem_legPair q).2 (Or.inr (congrArg Sum.inr e)))
      simp [mergeVertex, knotPosition, mergeLeg_of_ne q l hq, dropLeg_fst]

theorem edgeDiff_legPair (R : Diagram (Fin t) (Fin (m + 2)))
    (hR : R.pair (Sum.inr (q - 1)) ≠ Sum.inr q) (h : HalfEdge (Fin t) (Fin (m + 2))) :
    (legPair q).edgeDiff V R h =
      fun z => mergedDiff q l V R h (z.1, dropLeg q l z.2) := by
  have hleg : ∀ x : HalfEdge (Fin t) (Fin (m + 2)), vertexOf x ∈ (legPair (t := t) q).A →
      x = Sum.inr (q - 1) ∨ x = Sum.inr q := fun x hx => by
    rcases x with ⟨x, j⟩ | a
    · simp [mem_legPair, vertexOf] at hx
    · simpa [mem_legPair, vertexOf] using hx
  funext z
  unfold edgeDiff
  rw [if_neg, collapsed_legPair q l, collapsed_legPair q l]
  · rfl
  · rintro ⟨h1, h2⟩
    rcases hleg _ h1 with rfl | rfl <;> rcases hleg _ h2 with e | e
    · exact R.pair_ne _ e
    · exact hR e
    · exact hR ((R.pair_eq_iff).1 e).symm
    · exact R.pair_ne _ e

theorem fderiv_legGauge (c : Config t (m + 2)) (hc : c.1 q ≠ 0) (a : Config t (m + 2)) :
    fderiv ℝ (legGauge q) c a = (c.1 q)⁻¹ * a.1 q := by
  have h := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 2) => ℝ) q).comp
    (ContinuousLinearMap.fst ℝ (Fin (m + 2) → ℝ) (Fin t → Convergence.Space))).hasFDerivAt
      (x := c)).log hc
  rw [show legGauge q = fun c : Config t (m + 2) => Real.log (c.1 q) from rfl]
  refine Eq.trans (DFunLike.congr_fun h.fderiv a) ?_
  simp

/-- **The form where two legs run together.** -/
theorem density_legPair (R : Diagram (Fin t) (Fin (m + 2)))
    (hR : R.pair (Sum.inr (q - 1)) ≠ Sum.inr q) {T : Finset (HalfEdge (Fin t) (Fin (m + 2)))}
    (hT : R.IsEdgeDirection T) (c : Config t (m + 2)) (hc : c.1 q ≠ 0) :
    (legPair q).density V R hT (legGauge q) c =
      (c.1 q)⁻¹ * mergedForm q l V R hT (dropLeg q l c) := by
  set Λ : ℝ × Config t (m + 2) →L[ℝ] ℝ × Config t (m + 1) :=
    (ContinuousLinearMap.id ℝ ℝ).prodMap (dropLeg q l) with hΛ
  have hd : ∀ h, fderiv ℝ ((legPair q).edgeDiff V R h) (u₀, c) =
      (fderiv ℝ (mergedDiff q l V R h) (u₀, dropLeg q l c)).comp Λ := fun h => by
    rw [edgeDiff_legPair q l V R hR]
    exact ((((contDiff_mergedDiff q l V R h).differentiable (by simp) _).hasFDerivAt
      (x := Λ (u₀, c))).comp (u₀, c) Λ.hasFDerivAt).fderiv
  have hframe : (fun b => Λ (fderiv ℝ (legGauge q) c (configBasis b), configBasis b)) =
      Function.update (mergedFrame q l) (Sum.inr q) ((c.1 q)⁻¹ • mergedFrame q l (Sum.inr q)) := by
    funext b
    rcases b with ⟨x, j⟩ | a
    · rw [Function.update_of_ne Sum.inl_ne_inr, mergedFrame, if_neg Sum.inl_ne_inr]
      refine Prod.ext ?_ ?_
      · simp [hΛ, fderiv_legGauge q c hc, configBasis_inl]
      · refine Prod.ext ?_ ?_ <;> simp [hΛ, configBasis_inl, dropLeg]
        · rfl
    · by_cases ha : a = q
      · subst ha
        rw [Function.update_self, mergedFrame, if_pos rfl]
        refine Prod.ext ?_ ?_
        · simp [hΛ, fderiv_legGauge a c hc, configBasis_inr]
        · refine Prod.ext (funext fun j => ?_) ?_
          · simp [hΛ, configBasis_inr, dropLeg, ((legShift a l).symm j).2]
          · simp [hΛ, configBasis_inr, dropLeg]
      · rw [Function.update_of_ne (by simp [ha]), mergedFrame, if_neg (by simp [ha])]
        refine Prod.ext ?_ ?_
        · simp [hΛ, fderiv_legGauge q c hc, configBasis_inr, Ne.symm ha]
        · refine Prod.ext (funext fun j => ?_) ?_
          · simp only [hΛ, configBasis_inr, Sum.map_inr, mergeLeg_of_ne q l ha]
            simp [dropLeg, Pi.single_apply]
            exact if_congr ⟨fun h => by subst h; simp, fun h => by subst h; simp⟩ rfl rfl
          · simp [hΛ, configBasis_inr, dropLeg]
  rw [density, formValue, mergedForm, formValue, mul_left_comm]
  congr 1
  simp only [hd]
  simp only [edgeDiff_legPair q l V R hR, ContinuousLinearMap.toLinearMap_comp]
  rw [pairForm_map]
  show pairForm _ _ _ _ (fun b => Λ (fderiv ℝ (legGauge q) c (configBasis b), configBasis b)) = _
  rw [hframe, AlternatingMap.map_update_smul, Function.update_eq_self, smul_eq_mul]

theorem collapsed_legVertex (c : Config (t + 1) (m + 1)) (a : Fin t ⊕ Fin (m + 2)) :
    (legVertex v l).collapsed (Γ.curve u₀) c (stuVertex v q l a) =
      knotPosition (Γ.curve u₀) (dropVertex v c) (mergeVertex q l a) := by
  unfold collapsed
  rcases a with x | a
  · rw [show stuVertex v q l (Sum.inl x) = Sum.inl (v.succAbove x) from rfl,
      if_neg (by simp [mem_legVertex, Fin.succAbove_ne])]
    rfl
  · by_cases h : a = q ∨ a = q - 1
    · rw [show stuVertex v q l (Sum.inr a) = Sum.inl v by simp [stuVertex, h],
        if_pos ((mem_legVertex v l).2 (Or.inr rfl))]
      have : mergeLeg q l a = l := by
        rcases h with rfl | rfl
        · exact mergeLeg_self a l
        · exact mergeLeg_prev q l
      simp [mergeVertex, this, basePoint, legVertex, knotPosition, dropVertex_fst]
    · rw [show stuVertex v q l (Sum.inr a) = Sum.inr (mergeLeg q l a) by
          rw [not_or] at h
          simp [stuVertex, mergeLeg_of_ne q l h.1, h]]
      rw [if_neg]
      · rfl
      · rw [mem_legVertex]
        rintro (e | e)
        · rw [not_or] at h
          have e' := (mergeLeg_eq_iff q l).1
            ((Sum.inr_injective e).trans (mergeLeg_self q l).symm)
          rcases e' with e | ⟨e | e, -⟩
          · exact h.1 e
          · exact h.2 e
          · exact h.1 e
        · exact Sum.inr_ne_inl e

variable (i : Fin 3)

theorem edgeDiff_legVertex (R : Diagram (Fin t) (Fin (m + 2)))
    (hR : R.pair (Sum.inr (q - 1)) ≠ Sum.inr q) (h : HalfEdge (Fin t) (Fin (m + 2))) :
    (legVertex v l).edgeDiff V (stuDiagram v i q l R) (stuEquiv v i q l (Sum.inl h)) =
      fun z => mergedDiff q l V R h (z.1, dropVertex v z.2) := by
  have hleg : ∀ x : HalfEdge (Fin t) (Fin (m + 2)),
      stuVertex v q l (vertexOf x) ∈ (legVertex v l).A →
      x = Sum.inr (q - 1) ∨ x = Sum.inr q := fun x hx => by
    rcases x with ⟨x, j⟩ | a
    · simp [mem_legVertex, vertexOf, stuVertex, Fin.succAbove_ne] at hx
    · by_cases ha : a = q ∨ a = q - 1
      · exact (ha.symm).imp (congrArg Sum.inr) (congrArg Sum.inr)
      · rw [not_or] at ha
        rcases (mem_legVertex v l).1 hx with e | e
        · simp only [vertexOf, stuVertex, Sum.elim_inr, ha, or_self, dite_false,
            Sum.inr.injEq] at e
          exact absurd (congrArg Subtype.val ((legShift q l).injective
            (e.trans (legShift_prev q l).symm))) ha.2
        · simp [vertexOf, stuVertex, ha] at e
  funext z
  unfold edgeDiff
  rw [stuDiagram_pair, vertexOf_stuEquiv, vertexOf_stuEquiv, if_neg, collapsed_legVertex v q l,
    collapsed_legVertex v q l]
  · rfl
  · rintro ⟨h1, h2⟩
    rcases hleg _ h1 with rfl | rfl <;> rcases hleg _ h2 with e | e
    · exact R.pair_ne _ e
    · exact hR e
    · exact hR ((R.pair_eq_iff).1 e).symm
    · exact R.pair_ne _ e

theorem edgeDiff_legVertex_leg (R : Diagram (Fin t) (Fin (m + 2)))
    (z : ℝ × Config (t + 1) (m + 1)) :
    (legVertex v l).edgeDiff V (stuDiagram v i q l R) (Sum.inr l) z =
      fderiv ℝ (V.move z.1) (Γ.curve u₀ (z.2.1 l)) (z.2.2 v) := by
  unfold edgeDiff
  rw [stuDiagram_pair_leg]
  simp [vertexOf, screen, basePoint, legVertex, knotPosition, moving]

theorem contDiff_edgeDiff_legVertex_leg :
    ContDiff ℝ ∞ fun z : ℝ × Config (t + 1) (m + 1) =>
      fderiv ℝ (V.move z.1) (Γ.curve u₀ (z.2.1 l)) (z.2.2 v) := by
  refine (ContDiff.fderiv (f := fun (z : ℝ × Config (t + 1) (m + 1)) (x : Convergence.Space) =>
      V.move z.1 x) (g := fun z => Γ.curve u₀ (z.2.1 l)) (n := ∞) (m := ∞) ?_ ?_
      (by simp)).clm_apply ((contDiff_apply ℝ Convergence.Space v).comp contDiff_snd.snd)
  · exact V.contDiff_move.comp (contDiff_fst.fst.prodMk contDiff_snd)
  · exact (Γ.contDiff_curve u₀).comp ((contDiff_apply ℝ ℝ l).comp contDiff_snd.fst)

theorem fderiv_edgeDiff_legVertex_leg (R : Diagram (Fin t) (Fin (m + 2)))
    (c a : Config (t + 1) (m + 1)) :
    fderiv ℝ ((legVertex v l).edgeDiff V (stuDiagram v i q l R) (Sum.inr l)) (u₀, c)
      ((0 : ℝ), a) = a.2 v := by
  rw [funext (edgeDiff_legVertex_leg v q l V i R)]
  set G := fun z : ℝ × Config (t + 1) (m + 1) =>
    fderiv ℝ (V.move z.1) (Γ.curve u₀ (z.2.1 l)) (z.2.2 v)
  have h1 := ((contDiff_edgeDiff_legVertex_leg v l V).differentiable (by simp) (u₀, c)
    ).hasFDerivAt.comp c (hasFDerivAt_prodMk_right u₀ c)
  have h2 : (fun c : Config (t + 1) (m + 1) => G (u₀, c)) = fun c => c.2 v := by
    funext c
    have : V.move u₀ = id := funext V.move_center
    simp [G, this]
  have h3 : HasFDerivAt (fun c : Config (t + 1) (m + 1) => c.2 v) _ c :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (t + 1) => Convergence.Space) v).comp
      (ContinuousLinearMap.snd ℝ (Fin (m + 1) → ℝ) (Fin (t + 1) → Convergence.Space)))).hasFDerivAt
  rw [← h2] at h3
  simpa using DFunLike.congr_fun (h1.unique h3) a

theorem fderiv_vertexGauge (c : Config (t + 1) (m + 1)) (hc : c.2 v ≠ 0)
    (a : Config (t + 1) (m + 1)) :
    fderiv ℝ (vertexGauge v) c a = (‖c.2 v‖ ^ 2)⁻¹ * inner ℝ (c.2 v) (a.2 v) := by
  have hn : ‖c.2 v‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hc)
  have h := ((((hasStrictFDerivAt_norm_sq (c.2 v)).hasFDerivAt).comp c
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (t + 1) => Convergence.Space) v).comp
      (ContinuousLinearMap.snd ℝ (Fin (m + 1) → ℝ)
        (Fin (t + 1) → Convergence.Space))).hasFDerivAt (x := c))).log (by exact hn)).const_mul
          (1 / 2 : ℝ)
  have he : vertexGauge v = fun c : Config (t + 1) (m + 1) =>
      (1 / 2 : ℝ) * Real.log ((fun x => ‖x‖ ^ 2) (c.2 v)) := funext fun c => by
    simp [vertexGauge, Real.log_pow]
  rw [he]
  refine Eq.trans (DFunLike.congr_fun h.fderiv a) ?_
  simp
  ring

/-- The kernel on the offset of a vertex from a leg. -/
def vertexKernel (x : Convergence.Space) : ℝ := (4 * Real.pi * ‖x‖ ^ 3)⁻¹

/-- The tails that go with those of the diagram before the merging. -/
def stuTails (T : Finset (HalfEdge (Fin t) (Fin (m + 2)))) :
    Finset (HalfEdge (Fin (t + 1)) (Fin (m + 1))) :=
  insert (Sum.inr l) (T.map (Function.Embedding.inl.trans (stuEquiv v i q l).toEmbedding))

theorem stuEquiv_mem_stuTails {T : Finset (HalfEdge (Fin t) (Fin (m + 2)))}
    (h : HalfEdge (Fin t) (Fin (m + 2))) :
    stuEquiv v i q l (Sum.inl h) ∈ stuTails v q l i T ↔ h ∈ T := by
  have hne : stuEquiv v i q l (Sum.inl h) ≠ Sum.inr l := fun e =>
    Sum.inl_ne_inr ((stuEquiv v i q l).injective (e.trans (stuEquiv_one v i q l).symm))
  simp [stuTails, hne]

theorem slot_notMem_stuTails {T : Finset (HalfEdge (Fin t) (Fin (m + 2)))} :
    Sum.inl (v, i) ∉ stuTails v q l i T := by
  simp only [stuTails, Finset.mem_insert, reduceCtorEq, Finset.mem_map, false_or, not_exists,
    not_and]
  exact fun h _ e => Sum.inl_ne_inr ((stuEquiv v i q l).injective
    (e.trans (stuEquiv_zero v i q l).symm))

theorem leg_mem_stuTails {T : Finset (HalfEdge (Fin t) (Fin (m + 2)))} :
    Sum.inr l ∈ stuTails v q l i T := Finset.mem_insert_self _ _

theorem isEdgeDirection_stuTails {R : Diagram (Fin t) (Fin (m + 2))}
    {T : Finset (HalfEdge (Fin t) (Fin (m + 2)))} (hT : R.IsEdgeDirection T) :
    (stuDiagram v i q l R).IsEdgeDirection (stuTails v q l i T) := by
  intro z
  obtain ⟨y, rfl⟩ := (stuEquiv v i q l).surjective z
  rcases y with h | j
  · rw [stuDiagram_pair, stuEquiv_mem_stuTails, stuEquiv_mem_stuTails]
    exact hT h
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · rw [stuEquiv_zero,
        ((stuDiagram v i q l R).pair_eq_iff).2 (stuDiagram_pair_leg v i q l R).symm]
      exact iff_of_false (slot_notMem_stuTails v q l i) (not_not.2 (leg_mem_stuTails v q l i))
    · rw [stuEquiv_one, stuDiagram_pair_leg]
      exact iff_of_true (leg_mem_stuTails v q l i) (slot_notMem_stuTails v q l i)

theorem card_stuTails (T : Finset (HalfEdge (Fin t) (Fin (m + 2)))) :
    (stuTails v q l i T).card = T.card + 1 := by
  rw [stuTails, Finset.card_insert_of_notMem, Finset.card_map]
  simp only [Finset.mem_map, not_exists, not_and]
  exact fun h _ e => Sum.inl_ne_inr ((stuEquiv v i q l).injective
    (e.trans (stuEquiv_one v i q l).symm))

set_option maxHeartbeats 400000 in
-- the split of the form is checked in one declaration
/-- The form with one vector of the vertex replaced. -/
theorem pairForm_update_legVertex (R : Diagram (Fin t) (Fin (m + 2)))
    (hR : R.pair (Sum.inr (q - 1)) ≠ Sum.inr q) {T : Finset (HalfEdge (Fin t) (Fin (m + 2)))}
    (hT : R.IsEdgeDirection T) (c : Config (t + 1) (m + 1)) (j : Fin 3)
    (Z : ℝ × Config (t + 1) (m + 1)) :
    pairForm (Convergence.pair_involutive (stuDiagram v i q l R))
        (Convergence.mem_iff_pair_notMem (isEdgeDirection_stuTails v q l i hT))
        (fun h => (legVertex v l).edgeDiff V (stuDiagram v i q l R) h (u₀, c))
        (fun h => (fderiv ℝ ((legVertex v l).edgeDiff V (stuDiagram v i q l R) h) (u₀, c) :
          ℝ × Config (t + 1) (m + 1) →ₗ[ℝ] Convergence.Space))
        (Function.update (fun b => ((0 : ℝ), configBasis b)) (Sum.inl (v, j)) Z) =
      -(2 * (c.2 v j * vertexKernel (c.2 v))) *
        pairForm (Convergence.pair_involutive R) (Convergence.mem_iff_pair_notMem hT)
          (fun h => mergedDiff q l V R h (u₀, dropVertex v c))
          (fun h => (fderiv ℝ (mergedDiff q l V R h) (u₀, dropVertex v c) :
            ℝ × Config t (m + 1) →ₗ[ℝ] Convergence.Space))
          (Function.update (mergedFrame q l) (Sum.inr q) (Z.1, dropVertex v Z.2)) := by
  set D := stuDiagram v i q l R
  set e := stuEquiv v i q l
  set w₀ := Function.update (fun b : HalfEdge (Fin (t + 1)) (Fin (m + 1)) =>
    ((0 : ℝ), (configBasis b : Config (t + 1) (m + 1)))) (Sum.inl (v, j)) Z with hw₀
  set g : Equiv.Perm (HalfEdge (Fin (t + 1)) (Fin (m + 1))) :=
    slotShift v (j - i - 1) * Equiv.swap (Sum.inl (v, i + 2)) (Sum.inr l) with hg
  have hne : ∀ a b : Fin 3, a ≠ b →
      (Sum.inl (v, a) : HalfEdge (Fin (t + 1)) (Fin (m + 1))) ≠ Sum.inl (v, b) :=
    fun a b h e => h (Prod.ext_iff.1 (Sum.inl_injective e)).2
  have h3 : ∀ a : Fin 3, a ≠ a + 2 ∧ a + 1 ≠ a + 2 ∧ a + 1 ≠ a ∧ a + 2 ≠ a := by decide
  have h5 : ∀ i j : Fin 3, i + (j - i - 1) = j + 2 ∧ i + 1 + (j - i - 1) = j ∧
      i + 2 + (j - i - 1) = j + 1 := by decide
  have g0 : g (Sum.inl (v, i)) = Sum.inl (v, j + 2) := by
    rw [hg, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (hne _ _ (h3 i).1) Sum.inl_ne_inr, slotShift_self]
    rw [(h5 i j).1]
  have g1 : g (Sum.inl (v, i + 1)) = Sum.inl (v, j) := by
    rw [hg, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (hne _ _ (h3 i).2.1) Sum.inl_ne_inr, slotShift_self]
    rw [(h5 i j).2.1]
  have g2 : g (Sum.inl (v, i + 2)) = Sum.inr l := by
    rw [hg, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    rfl
  have gl : g (Sum.inr l) = Sum.inl (v, j + 1) := by
    rw [hg, Equiv.Perm.mul_apply, Equiv.swap_apply_right, slotShift_self]
    rw [(h5 i j).2.2]
  have gsign : Equiv.Perm.sign g = -1 := by
    rw [hg, map_mul, sign_slotShift, Equiv.Perm.sign_swap Sum.inl_ne_inr, one_mul]
  set P := pairForm (Convergence.pair_involutive D)
    (Convergence.mem_iff_pair_notMem (isEdgeDirection_stuTails v q l i hT))
    (fun h => (legVertex v l).edgeDiff V D h (u₀, c))
    (fun h => (fderiv ℝ ((legVertex v l).edgeDiff V D h) (u₀, c) :
      ℝ × Config (t + 1) (m + 1) →ₗ[ℝ] Convergence.Space))
  have hperm : P w₀ = -P (w₀ ∘ g) := by
    rw [AlternatingMap.map_perm, gsign, Units.neg_smul, one_smul, neg_neg]
  rw [hperm, neg_mul]
  congr 1
  -- the part of the edge between the vertex and the leg
  set Q : HalfEdge (Fin (t + 1)) (Fin (m + 1)) → Prop :=
    fun h => h = Sum.inl (v, i) ∨ h = Sum.inr l with hQdef
  have hvi : D.pair (Sum.inl (v, i)) = Sum.inr l :=
    (D.pair_eq_iff).2 (stuDiagram_pair_leg v i q l R).symm
  have hQ : ∀ h, Q h → Q (D.pair h) := by
    rintro h (rfl | rfl)
    · exact Or.inr hvi
    · exact Or.inl (stuDiagram_pair_leg v i q l R)
  have hQe : ∀ h, ¬Q (e (Sum.inl h)) := by
    rintro h (h' | h')
    · exact Sum.inl_ne_inr (e.injective (h'.trans (stuEquiv_zero v i q l).symm))
    · exact Sum.inl_ne_inr (e.injective (h'.trans (stuEquiv_one v i q l).symm))
  have hQn : ∀ z, ¬Q z → ∃ h, e (Sum.inl h) = z := by
    intro z hz
    obtain ⟨y, rfl⟩ := e.surjective z
    rcases y with h | a
    · exact ⟨h, rfl⟩
    · obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
      · exact absurd (Or.inl (stuEquiv_zero v i q l)) hz
      · exact absurd (Or.inr (stuEquiv_one v i q l)) hz
  set Λ : ℝ × Config (t + 1) (m + 1) →L[ℝ] ℝ × Config t (m + 1) :=
    (ContinuousLinearMap.id ℝ ℝ).prodMap (dropVertex v) with hΛ
  have hd : ∀ h, fderiv ℝ ((legVertex v l).edgeDiff V D (e (Sum.inl h))) (u₀, c) =
      (fderiv ℝ (mergedDiff q l V R h) (u₀, dropVertex v c)).comp Λ := fun h => by
    rw [edgeDiff_legVertex v q l V i R hR]
    exact ((((contDiff_mergedDiff q l V R h).differentiable (by simp) _).hasFDerivAt
      (x := Λ (u₀, c))).comp (u₀, c) Λ.hasFDerivAt).fderiv
  have hx : ∀ a, Λ ((0 : ℝ), configBasis (Sum.inl (v, a))) = 0 := fun a => by
    refine Prod.ext ?_ (Prod.ext ?_ (funext fun x => ?_)) <;>
      simp [hΛ, configBasis_inl, dropVertex, Fin.succAbove_ne]
  have hWx : ∀ b, Q b → ∃ a, a ≠ j ∧ (w₀ ∘ g) b = ((0 : ℝ), configBasis (Sum.inl (v, a))) := by
    rintro b (rfl | rfl)
    · exact ⟨j + 2, (h3 j).2.2.2, by simp [g0, hw₀, (h3 j).2.2.2]⟩
    · exact ⟨j + 1, (h3 j).2.2.1, by simp [gl, hw₀, (h3 j).2.2.1]⟩
  rw [pairForm_split _ _ _ _ _ hQ fun h _ hn b hb => by
    obtain ⟨h', rfl⟩ := hQn h hn
    obtain ⟨a, -, hb'⟩ := hWx b hb
    show (fderiv ℝ _ (u₀, c)) ((w₀ ∘ g) b) = 0
    rw [hd, hb', ContinuousLinearMap.comp_apply, hx, map_zero]]
  congr 1
  · -- the edge between the vertex and the leg
    have hne' : (Sum.inr l : HalfEdge (Fin (t + 1)) (Fin (m + 1))) ≠ Sum.inl (v, i) :=
      Sum.inr_ne_inl
    let g₂ : Fin 2 ≃ {h // Q h} :=
      { toFun := ![⟨Sum.inr l, Or.inr rfl⟩, ⟨Sum.inl (v, i), Or.inl rfl⟩]
        invFun := fun h => if h.1 = Sum.inr l then 0 else 1
        left_inv := fun a => by fin_cases a <;> simp
        right_inv := fun h => by
          obtain ⟨h, rfl | rfl⟩ := h <;> simp }
    have hg₂ : ∀ a, partPair Q hQ (g₂ a) = g₂ (Equiv.swap 0 1 a) := by
      intro a
      fin_cases a <;> refine Subtype.ext ?_ <;>
        simp [g₂, partPair, hvi, stuDiagram_pair_leg, D]
    rw [pairForm_rename (T := {0}) (p := Equiv.swap 0 1)
      (show Function.Involutive (Equiv.swap (0 : Fin 2) 1) from Equiv.swap_apply_self _ _)
      (fun a => by fin_cases a <;> simp) _ _ g₂ hg₂ ?_, pairForm_apply,
      show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} from by decide,
      Finset.sum_pair (by decide)]
    · have e0 : (g₂ 0).1 = Sum.inr l := rfl
      have e1 : (g₂ 1).1 = Sum.inl (v, i) := rfl
      simp only [Finset.prod_singleton, Function.comp_apply, Equiv.Perm.sign_one, Units.val_one,
        Equiv.Perm.coe_one, id, Equiv.swap_apply_left, Equiv.swap_apply_right, e0, e1,
        Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide), Units.val_neg, Int.cast_neg,
        Int.cast_one, one_mul, neg_mul]
      simp only [gl, g0, hw₀, Function.update_of_ne (hne _ _ (h3 j).2.2.1),
        Function.update_of_ne (hne _ _ (h3 j).2.2.2), ContinuousLinearMap.coe_coe, D,
        fderiv_edgeDiff_legVertex_leg, configBasis_inl, Pi.single_eq_same,
        edgeDiff_legVertex_leg, show V.move u₀ = id from funext V.move_center, fderiv_id,
        ContinuousLinearMap.id_apply, Convergence.solidAngleForm_eq, vertexKernel]
      simp only [Convergence.tripleDet, PiLp.single_apply]
      fin_cases j <;> simp <;> ring
    · ext h
      obtain ⟨h, rfl | rfl⟩ := h
      · simp [g₂, slot_notMem_stuTails]
      · simp [g₂, leg_mem_stuTails]
  · -- the other edges
    let g₃ : HalfEdge (Fin t) (Fin (m + 2)) ≃ {h // ¬Q h} :=
      Equiv.ofBijective (fun h => ⟨e (Sum.inl h), hQe h⟩)
        ⟨fun a b h => Sum.inl_injective (e.injective (congrArg Subtype.val h)),
          fun z => (hQn z.1 z.2).imp fun _ h => Subtype.ext h⟩
    rw [pairForm_rename (Convergence.pair_involutive R) (Convergence.mem_iff_pair_notMem hT) _ _ g₃
      (fun h => Subtype.ext (stuDiagram_pair v i q l R h)) ?_]
    · have hL : (fun h : HalfEdge (Fin t) (Fin (m + 2)) =>
          (fderiv ℝ ((legVertex v l).edgeDiff V D (g₃ h).1) (u₀, c) :
            ℝ × Config (t + 1) (m + 1) →ₗ[ℝ] Convergence.Space)) = fun h =>
          (fderiv ℝ (mergedDiff q l V R h) (u₀, dropVertex v c) :
            ℝ × Config t (m + 1) →ₗ[ℝ] Convergence.Space).comp Λ.toLinearMap := by
        funext h
        rw [show (g₃ h).1 = e (Sum.inl h) from rfl, hd, ContinuousLinearMap.toLinearMap_comp]
      have hy : (fun h : HalfEdge (Fin t) (Fin (m + 2)) =>
          (legVertex v l).edgeDiff V D (g₃ h).1 (u₀, c)) =
          fun h => mergedDiff q l V R h (u₀, dropVertex v c) :=
        funext fun h => congrFun (edgeDiff_legVertex v q l V i R hR h) (u₀, c)
      show pairForm _ _ (fun h => (legVertex v l).edgeDiff V D (g₃ h).1 (u₀, c))
        (fun h => (fderiv ℝ ((legVertex v l).edgeDiff V D (g₃ h).1) (u₀, c) :
          ℝ × Config (t + 1) (m + 1) →ₗ[ℝ] Convergence.Space))
        (fun h => w₀ (g (g₃ h).1)) = _
      rw [hL, hy, pairForm_map]
      congr 1
      funext h
      show Λ (w₀ (g (e (Sum.inl h)))) = _
      rcases h with ⟨x, a⟩ | a
      · have hv := Fin.succAbove_ne v x
        rw [stuEquiv_inl_inl, hg, Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne (by simp [hv]) Sum.inl_ne_inr, slotShift_of_ne hv, hw₀,
          Function.update_of_ne (by simp [hv]), Function.update_of_ne Sum.inl_ne_inr,
          mergedFrame, if_neg Sum.inl_ne_inr]
        refine Prod.ext ?_ (Prod.ext ?_ (funext fun y => ?_))
        · simp [hΛ]
        · simp [hΛ, configBasis_inl, dropVertex]
        · simp [hΛ, configBasis_inl, dropVertex, Pi.single_apply]
      · by_cases ha : a = q
        · subst ha
          rw [stuEquiv_right, add_comm (1 : Fin 3), g1, hw₀, Function.update_self,
            Function.update_self]
          rfl
        rw [Function.update_of_ne (by simp [ha]), mergedFrame, if_neg (by simp [ha])]
        have hl : g (e (Sum.inl (Sum.inr a))) = Sum.inr (mergeLeg q l a) := by
          by_cases hp : a = q - 1
          · subst hp
            rw [stuEquiv_left, add_comm (2 : Fin 3), g2, mergeLeg_prev]
          · have hm : legShift q l ⟨a, ha⟩ ≠ l := fun h' => hp (congrArg Subtype.val
              ((legShift q l).injective (h'.trans (legShift_prev q l).symm)))
            rw [stuEquiv_of_ne v i q l ha hp, hg, Equiv.Perm.mul_apply,
              Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (by simp [hm]), mergeLeg_of_ne q l ha]
            rfl
        rw [hl, hw₀, Function.update_of_ne Sum.inr_ne_inl]
        refine Prod.ext ?_ (Prod.ext (funext fun y => ?_) ?_)
        · simp [hΛ]
        · simp [hΛ, configBasis_inr, dropVertex]
        · simp [hΛ, configBasis_inr, dropVertex]
          rfl
    · ext z
      obtain ⟨h, rfl⟩ := g₃.surjective z
      rw [Finset.mem_subtype, Finset.mem_map_equiv, Equiv.symm_apply_apply,
        show (g₃ h).1 = stuEquiv v i q l (Sum.inl h) from rfl, stuEquiv_mem_stuTails]

/-- **The form where a vertex runs into a leg.** -/
theorem density_legVertex (R : Diagram (Fin t) (Fin (m + 2)))
    (hR : R.pair (Sum.inr (q - 1)) ≠ Sum.inr q) {T : Finset (HalfEdge (Fin t) (Fin (m + 2)))}
    (hT : R.IsEdgeDirection T) (c : Config (t + 1) (m + 1)) (hc : c.2 v ≠ 0) :
    (legVertex v l).density V (stuDiagram v i q l R) (isEdgeDirection_stuTails v q l i hT)
        (vertexGauge v) c =
      -vertexKernel (c.2 v) * mergedForm q l V R hT (dropVertex v c) := by
  set r : HalfEdge (Fin (t + 1)) (Fin (m + 1)) → ℝ := fun b =>
    fderiv ℝ (vertexGauge v) c (configBasis b) with hr
  set P := pairForm (Convergence.pair_involutive (stuDiagram v i q l R))
    (Convergence.mem_iff_pair_notMem (isEdgeDirection_stuTails v q l i hT))
    (fun h => (legVertex v l).edgeDiff V (stuDiagram v i q l R) h (u₀, c))
    (fun h => (fderiv ℝ ((legVertex v l).edgeDiff V (stuDiagram v i q l R) h) (u₀, c) :
      ℝ × Config (t + 1) (m + 1) →ₗ[ℝ] Convergence.Space)) with hP
  set base : HalfEdge (Fin (t + 1)) (Fin (m + 1)) → ℝ × Config (t + 1) (m + 1) :=
    fun b => (0, configBasis b) with hbase
  set M := pairForm (Convergence.pair_involutive R) (Convergence.mem_iff_pair_notMem hT)
    (fun h => mergedDiff q l V R h (u₀, dropVertex v c))
    (fun h => (fderiv ℝ (mergedDiff q l V R h) (u₀, dropVertex v c) :
      ℝ × Config t (m + 1) →ₗ[ℝ] Convergence.Space)) with hM
  have hrb : ∀ b, r b = if b.elim (fun a => a.1 = v) (fun _ => False) then
      (‖c.2 v‖ ^ 2)⁻¹ * b.elim (fun a => c.2 v a.2) (fun _ => 0) else 0 := by
    intro b
    simp only [hr, fderiv_vertexGauge v c hc]
    rcases b with ⟨x, a⟩ | a
    · by_cases hxv : x = v
      · subst hxv
        simp [configBasis_inl, EuclideanSpace.inner_single_right]
      · simp [configBasis_inl, hxv]
    · simp [configBasis_inr]
  have hU : ∀ j, P (Function.update base (Sum.inl (v, j)) (1, 0)) =
      -(2 * (c.2 v j * vertexKernel (c.2 v))) * M (mergedFrame q l) := by
    intro j
    rw [hP, hbase, pairForm_update_legVertex v q l V i R hR hT c j]
    congr 2
    rw [Function.update_eq_self_iff]
    simp [mergedFrame]
  have h0 : P base = 0 := by
    have h := pairForm_update_legVertex v q l V i R hR hT c 0
      ((0 : ℝ), configBasis (Sum.inl (v, (0 : Fin 3))))
    rw [Function.update_eq_self] at h
    rw [hP, hbase, h]
    refine mul_eq_zero_of_right _ (AlternatingMap.map_coord_zero _ (i := Sum.inr q) ?_)
    rw [Function.update_self]
    refine Prod.ext rfl (Prod.ext ?_ (funext fun x => ?_)) <;>
      simp [configBasis_inl, dropVertex, Fin.succAbove_ne]
  have hw : (fun b => (fderiv ℝ (vertexGauge v) c (configBasis b), configBasis b)) =
      fun b => base b + r b • ((1 : ℝ), (0 : Config (t + 1) (m + 1))) :=
    funext fun b => by simp [hbase, hr]
  rw [density, formValue, mergedForm, formValue, ← hP, ← hM, hw,
    Convergence.alternatingMap_add_smul, h0, zero_add, card_stuTails]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_eq_single v (fun x _ hx => ?_)
    (by simp), Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin (m + 1))))
      (fun a _ => by simp [hrb]), add_zero]
  · simp only [hrb, hU, Sum.elim_inl, if_true]
    have hn : ‖c.2 v‖ ^ 2 = ∑ j, c.2 v j ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq]
    have hn0 : ‖c.2 v‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hc)
    calc ((2 : ℝ) ^ (T.card + 1))⁻¹ * ∑ j, (‖c.2 v‖ ^ 2)⁻¹ * c.2 v j *
          (-(2 * (c.2 v j * vertexKernel (c.2 v))) * M (mergedFrame q l))
        = -(((2 : ℝ) ^ T.card)⁻¹ * vertexKernel (c.2 v) * M (mergedFrame q l)) *
            ((‖c.2 v‖ ^ 2)⁻¹ * ∑ j, c.2 v j ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [pow_succ (2 : ℝ)]
          field_simp
      _ = _ := by
          rw [← hn, inv_mul_cancel₀ hn0]
          ring
  · exact Finset.sum_eq_zero fun a _ => by simp [hrb, hx]

end Face

end Jacobi.Invariance
