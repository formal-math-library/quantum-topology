import Canon.Lemmas.FurtherTheory.BordismLooping.FoldedFamilies
import Canon.Lemmas.Tangle.Higher.Colimit.Family
import Canon.Lemmas.Bordism.Higher.IntGap
import Canon.Lemmas.Bordism.Higher.ShiftPath


/-!
# Bordisms moved in new directions

Families of bordisms in `ℝ^∞` whose points lie over no interval in some new directions may be moved
there: the new coordinates are changed smoothly as long as they stay in the gaps between the
intervals, and a function of the position is entered in front of the coordinates of `ℝ^∞`, at once
or in the course of a motion. The result is a family of bordisms again.

## Main definitions

* `FurtherTheorems.MonoidalTower.IsBordism n I M`: the set `M` is a family of bordisms in `ℝ^∞`.
* `FurtherTheorems.MonoidalTower.move w P Q`: the motion of the points.

## Main results

* `FurtherTheorems.MonoidalTower.isPBordTuple_iff`: tuples are families of disjoint bordisms.
* `FurtherTheorems.MonoidalTower.IsBordism.move`: the result of a motion is a family of bordisms.
-/

open Filter Topology Function HigherBord FurtherTheory
open scoped ContDiff

namespace FurtherTheorems.MonoidalTower

variable {r r' n d d' l : ℕ} {k : Fin d → ℕ} {k' : Fin d' → ℕ}

/-- A linear map that a smooth map carries to a linear map is carried by its derivative. -/
theorem apply_fderiv_of_forall {E E' G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup G] [NormedSpace ℝ G] {Φ : E → E'}
    (hΦ : ContDiff ℝ ∞ Φ) (P : E' →L[ℝ] G) (P₀ : E →L[ℝ] G) (h : ∀ y, P (Φ y) = P₀ y) (x e : E) :
    P (fderiv ℝ Φ x e) = P₀ e := by
  have h1 := fderiv_comp (𝕜 := ℝ) x P.differentiableAt (hΦ.differentiable (by simp) x)
  rw [P.fderiv, show P ∘ Φ = P₀ from funext h, P₀.fderiv] at h1
  exact (congrArg (fun t => t e) h1).symm

/-- The image of a simplex of bordisms under a smooth map over the extended simplex that is an
injective immersion on it and carries it properly and boundedly into a new family of boxes. -/
theorem exists_image_contDiff (σ : PBordSimplex r n d k l) (I' : ∀ i : Fin d', IntSimplex (k' i) l)
    {Φ : Ambient r d l → Ambient r' d' l} (hΦ : ContDiff ℝ ∞ Φ) (hs : ∀ e, (Φ e).2.2 = e.2.2)
    {F : Total r d l → Total r' d' l} (hF : ∀ x, (F x).toAmbient = Φ x.toAmbient)
    (himm : ∀ x ∈ σ.M, Injective (fderiv ℝ Φ x.toAmbient)) (hinj : Set.InjOn F σ.M)
    (hbox : ∀ x ∈ σ.M, (F x).2 ∈ boxFamily I')
    (hbdd : Bornology.IsBounded (Prod.fst '' (F '' σ.M)))
    (hproper : ∀ C ⊆ boxFamily I', IsCompact C → ∃ C₀ ⊆ boxFamily σ.I, IsCompact C₀ ∧
      ∀ x ∈ σ.M, (F x).2 ∈ C → x.2 ∈ C₀)
    (hcut : ∀ i' j', ∀ x ∈ σ.M, (I' i').a j' x.2.2 ≤ (F x).2.1 i' →
      (F x).2.1 i' ≤ (I' i').b j' x.2.2 →
      ∃ (i : Fin d) (ι : {a : Fin d' // i' ≤ a} → {a : Fin d // i ≤ a}),
        Injective ι ∧ (∀ e a, (Φ e).2.1 a.1 = e.2.1 (ι a).1) ∧
        ∃ j, (σ.I i).a j x.2.2 ≤ x.2.1 i ∧ x.2.1 i ≤ (σ.I i).b j x.2.2) :
    ∃ τ : PBordSimplex r' n d' k' l, τ.I = I' ∧ τ.M = F '' σ.M := by
  have : LocallyCompactSpace (ExtSimplex l) := ExtSimplex.isLocallyCompactSpace l
  have hFc : Continuous F := Total.isInducing_toAmbient.continuous_iff.2
    ((hΦ.continuous.comp Total.continuous_toAmbient).congr fun x => (hF x).symm)
  have hs' : ∀ x, (F x).2.2 = x.2.2 := fun x =>
    Subtype.ext ((congrArg (fun e : Ambient r' d' l => e.2.2) (hF x)).trans (hs _))
  have hcompact : ∀ C ⊆ boxFamily I', IsCompact C → IsCompact (F '' σ.M ∩ Prod.snd ⁻¹' C) := by
    intro C hC hCc
    obtain ⟨C₀, hC₀, hC₀c, hx⟩ := hproper C hC hCc
    have h1 : F '' σ.M ∩ Prod.snd ⁻¹' C = F '' (σ.M ∩ Prod.snd ⁻¹' C₀) ∩ Prod.snd ⁻¹' C := by
      ext y
      constructor
      · rintro ⟨⟨x, hxM, rfl⟩, hy⟩
        exact ⟨⟨x, ⟨hxM, hx x hxM hy⟩, rfl⟩, hy⟩
      · rintro ⟨⟨x, hxM, rfl⟩, hy⟩
        exact ⟨⟨x, hxM.1, rfl⟩, hy⟩
    rw [h1]
    exact ((σ.proper C₀ hC₀ hC₀c).image hFc).inter_right (hCc.isClosed.preimage continuous_snd)
  have hnear : ∀ x ∈ σ.M, ∀ W ∈ 𝓝 x.toAmbient, ∀ᶠ y in 𝓝 (Φ x.toAmbient),
      y ∈ Total.toAmbient '' (F '' σ.M) → y ∈ Φ '' (Total.toAmbient '' σ.M ∩ W) := by
    intro x hx W hW
    obtain ⟨C, hCc, hxC, hC⟩ := exists_compact_subset (isOpen_boxes I') (hbox x hx)
    obtain ⟨C₀, hC₀, hC₀c, hC₀m⟩ := hproper C hC hCc
    have hA : IsClosed (F '' (σ.M ∩ Prod.snd ⁻¹' C₀ ∩ (Total.toAmbient ⁻¹' interior W)ᶜ)) :=
      (((σ.proper C₀ hC₀ hC₀c).inter_right
        (isOpen_interior.preimage Total.continuous_toAmbient).isClosed_compl).image hFc).isClosed
    obtain ⟨O, hO, hOe⟩ := Total.isInducing_toAmbient.isOpen_iff.1
      (hA.isOpen_compl.inter (isOpen_interior.preimage (continuous_snd (X := Fin r' → ℝ)) :
        IsOpen (Prod.snd ⁻¹' interior C)))
    have hmem : ∀ z, (F z).toAmbient ∈ O ↔
        F z ∉ F '' (σ.M ∩ Prod.snd ⁻¹' C₀ ∩ (Total.toAmbient ⁻¹' interior W)ᶜ) ∧
          (F z).2 ∈ interior C := fun z => Set.ext_iff.1 hOe (F z)
    refine eventually_nhds_iff.2 ⟨O, ?_, hO, hF x ▸ (hmem x).2 ⟨?_, hxC⟩⟩
    · rintro _ hy ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      obtain ⟨h1, h2⟩ := (hmem z).1 hy
      refine ⟨z.toAmbient, ⟨⟨z, hz, rfl⟩, interior_subset ?_⟩, (hF z).symm⟩
      by_contra hzW
      exact h1 ⟨z, ⟨⟨hz, hC₀m z hz (interior_subset h2)⟩, hzW⟩, rfl⟩
    · rintro ⟨z, ⟨⟨hz, -⟩, hzW⟩, hzx⟩
      exact hzW (hinj hz hx hzx ▸ mem_interior_iff_mem_nhds.2 hW)
  have himage : ∀ x ∈ σ.M, ∀ᶠ z in 𝓝 x.toAmbient, z ∈ Total.toAmbient '' σ.M →
      Φ z ∈ Total.toAmbient '' (F '' σ.M) := fun x _ => Eventually.of_forall fun _ ⟨z, hz, he⟩ =>
    ⟨F z, ⟨z, hz, rfl⟩, (hF z).trans (congrArg Φ he)⟩
  refine ⟨{ I := I', M := F '' σ.M, subset_box := ?_, isBounded := hbdd
            isClosed := fun x hx hb => mem_of_mem_closure_of_isCompact_inter_preimage
              (isOpen_boxes I') hcompact hx hb
            proper := hcompact, submersion := ?_, cut_submersive := ?_ }, rfl, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hbox x hx
  · rintro _ ⟨x, hx, rfl⟩
    rw [hF]
    exact (σ.submersion x hx).image hΦ (himm x hx) (himage x hx) (hnear x hx) fun e =>
      apply_fderiv_of_forall hΦ
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) hs x.toAmbient e
  · rintro i' j' _ ⟨x, hx, rfl⟩ h1 h2
    rw [hs'] at h1 h2
    obtain ⟨i, ι, hι, hkeep, j, hj1, hj2⟩ := hcut i' j' x hx h1 h2
    rw [hF]
    let q : ({a : Fin d // i ≤ a} → ℝ) × (Fin (l + 1) → ℝ) →ₗ[ℝ]
        ({a : Fin d' // i' ≤ a} → ℝ) × (Fin (l + 1) → ℝ) :=
      (LinearMap.funLeft ℝ ℝ ι).prodMap LinearMap.id
    refine ((σ.cut_submersive i j x hx hj1 hj2).mono q
      (T' := Submodule.prod ⊤ (simplexDirection l)) (fun w hw => ?_) fun w hw =>
        ⟨trivial, hw.2⟩).image hΦ (himm x hx) (himage x hx) (hnear x hx) fun e => ?_
    · exact ⟨(extend ι w.1 0, w.2), ⟨trivial, hw.2⟩,
        Prod.ext (funext fun a => hι.extend_apply w.1 0 a) rfl⟩
    · refine Prod.ext (funext fun a => ?_) (apply_fderiv_of_forall hΦ
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) hs x.toAmbient e)
      exact apply_fderiv_of_forall hΦ
        ((ContinuousLinearMap.proj a.1).comp
          ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
        ((ContinuousLinearMap.proj (ι a).1).comp
          ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
        (fun y => hkeep y a) x.toAmbient e

/-! ### Bordisms in `ℝ^∞` -/

/-- The set `M` is a family of `n`-dimensional bordisms in `ℝ^∞` with the intervals `I`. -/
def IsBordism (n : ℕ) (I : ∀ i : Fin d, IntSimplex (k i) l) (M : Set (TotalInf d l)) : Prop :=
  ∃ (r : ℕ) (σ : PBordSimplex r n d k l), σ.I = I ∧ Total.toInf '' σ.M = M

variable {I : ∀ i : Fin d, IntSimplex (k i) l}

/-- A tuple of bordisms is a family of pairwise disjoint ones. -/
theorem isPBordTuple_iff {m : ℕ} {M : Fin m → Set (TotalInf d l)} :
    IsPBordTuple n I M ↔ (∀ β, IsBordism n I (M β)) ∧ Pairwise (Function.onFun Disjoint M) := by
  refine and_congr_left fun _ => ⟨fun ⟨r, h⟩ β => ⟨r, h β⟩, fun h => ?_⟩
  choose r σ hI hM using h
  refine ⟨Finset.univ.sup r, fun β => ?_⟩
  obtain ⟨τ, hτI, hτM⟩ :=
    (σ β).exists_toInf_image_eq (Finset.le_sup (Finset.mem_univ β) : r β ≤ Finset.univ.sup r)
  exact ⟨τ, hτI.trans (hI β), hτM.trans (hM β)⟩

/-- The union of finitely many disjoint bordisms is a bordism. -/
theorem IsBordism.iUnion {m : ℕ} {M : Fin m → Set (TotalInf d l)} (h : ∀ β, IsBordism n I (M β))
    (hd : Pairwise (Function.onFun Disjoint M)) : IsBordism n I (⋃ β, M β) := by
  obtain ⟨⟨r, hr⟩, -⟩ := isPBordTuple_iff.2 ⟨h, hd⟩
  choose σ hI hM using hr
  obtain ⟨τ, hτI, hτM⟩ := PBordSimplex.exists_iUnion I σ hI fun β β' hne =>
    Disjoint.of_image (f := Total.toInf) (by rw [hM, hM]; exact hd hne)
  exact ⟨r, τ, hτI, by rw [hτM, Set.image_iUnion]; exact Set.iUnion_congr hM⟩

/-- The part of a bordism over a set of positions that is open and closed as seen from it. -/
theorem IsBordism.inter {M : Set (TotalInf d l)} (h : IsBordism n I M)
    {U Z : Set ((Fin d → ℝ) × ExtSimplex l)} (hU : IsOpen U) (hZ : IsClosed Z)
    (hUZ : ∀ x ∈ M, x.2 ∈ U ↔ x.2 ∈ Z) : IsBordism n I (M ∩ Prod.snd ⁻¹' U) := by
  obtain ⟨r, σ, rfl, rfl⟩ := h
  have hmem : ∀ x ∈ σ.M, x.2 ∈ U ↔ x.2 ∈ Z := fun x hx => hUZ _ ⟨x, hx, rfl⟩
  obtain ⟨O, hO, hOU⟩ := Total.isInducing_toAmbient.isOpen_iff.1
    (hU.preimage (continuous_snd (X := Fin r → ℝ)))
  have hOU' : ∀ x : Total r d l, x.toAmbient ∈ O ↔ x.2 ∈ U := fun x => Set.ext_iff.1 hOU x
  have himage : Total.toAmbient '' (σ.M ∩ Prod.snd ⁻¹' U) = Total.toAmbient '' σ.M ∩ O := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hxU⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, (hOU' x).2 hxU⟩
    · rintro ⟨⟨x, hx, rfl⟩, hxO⟩
      exact ⟨x, ⟨hx, (hOU' x).1 hxO⟩, rfl⟩
  refine ⟨r, { I := σ.I, M := σ.M ∩ Prod.snd ⁻¹' U
               subset_box := fun x hx => σ.subset_box x hx.1
               isBounded := σ.isBounded.subset (Set.image_mono Set.inter_subset_left)
               isClosed := fun x hx hb => ?_, proper := fun C hC hCc => ?_
               submersion := fun x hx => ?_, cut_submersive := fun i j x hx h1 h2 => ?_ }, rfl,
    Total.toInf_image_inter σ.M U⟩
  · have hxM := σ.isClosed x (closure_mono Set.inter_subset_left hx) hb
    exact ⟨hxM, (hmem x hxM).2 ((hZ.preimage continuous_snd).closure_subset_iff.2
      (fun y hy => (hmem y hy.1).1 hy.2) hx)⟩
  · have e : σ.M ∩ Prod.snd ⁻¹' U ∩ Prod.snd ⁻¹' C =
        σ.M ∩ Prod.snd ⁻¹' C ∩ Prod.snd ⁻¹' Z := by
      ext x
      exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, (hmem x h.1.1).1 h.1.2⟩,
        fun h => ⟨⟨h.1.1, (hmem x h.1.1).2 h.2⟩, h.1.2⟩⟩
    rw [e]
    exact (σ.proper C hC hCc).inter_right (hZ.preimage continuous_snd)
  · rw [himage]
    exact (σ.submersion x hx.1).inter_open hO ((hOU' x).2 hx.2)
  · rw [himage]
    exact (σ.cut_submersive i j x hx.1 h1 h2).inter_open hO ((hOU' x).2 hx.2)

/-- Points of `ℝ^∞` moved at the times with the values `w` at the vertices towards the shift by
`P`, with new coordinates `Q` in the directions. -/
noncomputable def move (w : Fin (l + 1) → ℝ) (P : (Fin d → ℝ) × (Fin (l + 1) → ℝ) → ℝ)
    (Q : (Fin d → ℝ) × (Fin (l + 1) → ℝ) → Fin d' → ℝ) (x : TotalInf d l) : TotalInf d' l :=
  (shiftPath (ExtSimplex.stepTime w x.2.2) (P (x.2.1, x.2.2.1)) x.1, Q (x.2.1, x.2.2.1), x.2.2)

/-- The time of the motion on the vector space around the extended simplex. -/
noncomputable def step (w x : Fin (l + 1) → ℝ) : ℝ := Real.smoothTransition (∑ i, x i * w i)

/-- The time of the motion is smooth. -/
theorem contDiff_step (w : Fin (l + 1) → ℝ) : ContDiff ℝ ∞ (step w) :=
  Real.smoothTransition.contDiff.comp
    (ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).mul contDiff_const)

section Move

variable (w : Fin (l + 1) → ℝ) (P : (Fin d → ℝ) × (Fin (l + 1) → ℝ) → ℝ)
  (Q : (Fin d → ℝ) × (Fin (l + 1) → ℝ) → Fin d' → ℝ)

/-- The motion of points with `r` coordinates, in the vector spaces. -/
noncomputable def moveAmbient (r : ℕ) (e : Ambient r d l) : Ambient (r + 1) d' l :=
  (fun a => shiftPath (step w e.2.2) (P e.2) (extendZero r e.1) a, Q e.2, e.2.2)

/-- The motion of points with `r` coordinates. -/
noncomputable def moveTotal (r : ℕ) (x : Total r d l) : Total (r + 1) d' l :=
  (fun a => shiftPath (ExtSimplex.stepTime w x.2.2) (P (x.2.1, x.2.2.1)) (extendZero r x.1) a,
    Q (x.2.1, x.2.2.1), x.2.2)

/-- The motion of points with `r` coordinates is that of points of `ℝ^∞`. -/
theorem toInf_moveTotal (x : Total r d l) : (moveTotal w P Q r x).toInf = move w P Q x.toInf := by
  refine Prod.ext (funext fun a => ?_) rfl
  by_cases h : a < r + 1
  · exact dif_pos h
  · refine (dif_neg h).trans ?_
    obtain ⟨a, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    simp [move, shiftPath, shiftInf, Total.toInf, extendZero, show ¬a + 1 < r by omega,
      show ¬a < r by omega]

variable {P Q} (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)

/-- The coordinates of a vector, followed by zeros, are smooth functions of it. -/
theorem contDiff_extendZero (r a : ℕ) : ContDiff ℝ ∞ fun v : Fin r → ℝ => extendZero r v a := by
  unfold extendZero
  split_ifs
  · exact contDiff_apply ℝ ℝ _
  · exact contDiff_const

include hP hQ

/-- The motion is smooth. -/
theorem contDiff_moveAmbient : ContDiff ℝ ∞ (moveAmbient w P Q r) := by
  refine ContDiff.prodMk (contDiff_pi.2 fun a => ?_) ((hQ.comp contDiff_snd).prodMk
    contDiff_snd.snd)
  have hw : ContDiff ℝ ∞ fun e : Ambient r d l => step w e.2.2 :=
    (contDiff_step w).comp contDiff_snd.snd
  refine ((contDiff_const.sub hw).mul ((contDiff_extendZero r a).comp contDiff_fst)).add
    (hw.mul ?_)
  induction a using Fin.cases with
  | zero => exact hP.comp contDiff_snd
  | succ a => exact (contDiff_extendZero r a).comp contDiff_fst

/-- The derivative of the motion is injective where the coordinates `Q`, together with `P` unless
the time is `0`, determine the directions to first order. -/
theorem injective_fderiv_moveAmbient {x : Ambient r d l}
    (h : ∀ u : Fin d → ℝ, fderiv ℝ Q x.2 (u, 0) = 0 →
      (step w x.2.2 = 0 ∨ fderiv ℝ P x.2 (u, 0) = 0) → u = 0) :
    Injective (fderiv ℝ (moveAmbient w P Q r) x) := by
  have hΦ := contDiff_moveAmbient (r := r) w hP hQ
  refine (injective_iff_map_eq_zero _).2 ?_
  rintro ⟨v, u, t⟩ he
  have hd := (hΦ.differentiable (by simp) x).hasFDerivAt
  obtain rfl : t = 0 := (apply_fderiv_of_forall hΦ
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) (fun _ => rfl) x
    (v, u, t)).symm.trans (congrArg (fun e : Ambient (r + 1) d' l => e.2.2) he)
  have hQ0 : fderiv ℝ Q x.2 (u, 0) = 0 := (DFunLike.congr_fun (hd.snd.fst.unique
    ((hQ.differentiable (by simp) x.2).hasFDerivAt.comp x hasFDerivAt_snd)) (v, u, 0)).symm.trans
      (congrArg (fun e : Ambient (r + 1) d' l => e.2.1) he)
  have hPl : HasDerivAt (fun τ : ℝ => P (x.2 + τ • (u, 0))) (fderiv ℝ P x.2 (u, 0)) 0 :=
    (hP.differentiable (by simp) x.2).hasFDerivAt.hasLineDerivAt (u, 0)
  have hvl : ∀ a, HasDerivAt (fun τ : ℝ => extendZero r (x.1 + τ • v) a) (extendZero r v a) 0 := by
    intro a
    unfold extendZero
    split_ifs with ha
    · simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v ⟨a, ha⟩)).const_add (x.1 ⟨a, ha⟩)
    · exact hasDerivAt_const _ _
  have hv : shiftPath (step w x.2.2) (fderiv ℝ P x.2 (u, 0)) (extendZero r v) = 0 := by
    funext a
    by_cases ha : a < r + 1
    · refine Eq.trans (HasDerivAt.unique ?_ ((hasFDerivAt_pi'.1 hd.fst ⟨a, ha⟩).hasLineDerivAt
        (v, u, 0))) (congrFun (congrArg (fun e : Ambient (r + 1) d' l => e.1) he) ⟨a, ha⟩)
      have e : (fun τ : ℝ => (moveAmbient w P Q r (x + τ • (v, u, 0))).1 ⟨a, ha⟩) = fun τ : ℝ =>
          (1 - step w x.2.2) * extendZero r (x.1 + τ • v) a +
            step w x.2.2 * shiftInf (P (x.2 + τ • (u, 0))) (extendZero r (x.1 + τ • v)) a := by
        funext τ
        simp [moveAmbient, shiftPath]
      refine HasDerivAt.congr_of_eventuallyEq ?_ (Eventually.of_forall (congrFun e))
      refine ((hvl a).const_mul _).add (HasDerivAt.const_mul _ ?_)
      cases a with
      | zero => exact hPl
      | succ a => exact hvl a
    · obtain ⟨a, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
      simp [shiftPath, shiftInf, extendZero, show ¬a + 1 < r by omega, show ¬a < r by omega]
  have hz : extendZero r (0 : Fin r → ℝ) = 0 := funext fun a => by simp [extendZero]
  by_cases h0 : step w x.2.2 = 0
  · rw [h0, shiftPath_zero, ← hz] at hv
    rw [extendZero_injective r hv, h u hQ0 (Or.inl h0)]
    rfl
  · have h1 : shiftPath (step w x.2.2) 0 (extendZero r (0 : Fin r → ℝ)) = 0 := by
      funext a
      cases a <;> simp [shiftPath, shiftInf, hz]
    obtain ⟨h2, rfl⟩ := shiftPath_injective h0 (hv.trans h1.symm)
    rw [h u hQ0 (Or.inr h2)]
    rfl

end Move

/-- Only finitely many coordinates in `ℝ^∞` of a point of a bordism differ from `0`. -/
theorem IsBordism.exists_eq_zero {M : Set (TotalInf d l)} (h : IsBordism n I M) {x : TotalInf d l}
    (hx : x ∈ M) : ∃ r, ∀ a, r ≤ a → x.1 a = 0 := by
  obtain ⟨r, σ, rfl, rfl⟩ := h
  obtain ⟨y, -, rfl⟩ := hx
  exact ⟨r, fun a ha => dif_neg (not_lt.2 ha)⟩

/-- Two points with finitely many coordinates that are moved to one point. -/
theorem eq_of_move_eq {w : Fin (l + 1) → ℝ} {P P' : (Fin d → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
    {Q Q' : (Fin d → ℝ) × (Fin (l + 1) → ℝ) → Fin d' → ℝ} {x y : TotalInf d l}
    (hx : ∃ r, ∀ a, r ≤ a → x.1 a = 0) (hy : ∃ r, ∀ a, r ≤ a → y.1 a = 0)
    (h : move w P Q x = move w P' Q' y) :
    x.1 = y.1 ∧ x.2.2 = y.2.2 ∧ Q (x.2.1, x.2.2.1) = Q' (y.2.1, y.2.2.1) ∧
      (ExtSimplex.stepTime w x.2.2 = 0 ∨ P (x.2.1, x.2.2.1) = P' (y.2.1, y.2.2.1)) := by
  obtain ⟨r, hr⟩ := hx
  obtain ⟨r', hr'⟩ := hy
  have hext : ∀ v : ℕ → ℝ, (∀ a, max r r' ≤ a → v a = 0) →
      extendZero (max r r') (fun a => v a) = v := fun v hv => funext fun a => by
    by_cases h : a < max r r'
    · exact dif_pos h
    · exact (dif_neg h).trans (hv a (not_lt.1 h)).symm
  have hvx := hext x.1 fun a ha => hr a ((le_max_left r r').trans ha)
  have hvy := hext y.1 fun a ha => hr' a ((le_max_right r r').trans ha)
  have hs : x.2.2 = y.2.2 := congrArg (fun z : TotalInf d' l => z.2.2) h
  have h1 : shiftPath (ExtSimplex.stepTime w x.2.2) (P (x.2.1, x.2.2.1)) x.1 =
      shiftPath (ExtSimplex.stepTime w y.2.2) (P' (y.2.1, y.2.2.1)) y.1 :=
    congrArg (fun z : TotalInf d' l => z.1) h
  have h2 : Q (x.2.1, x.2.2.1) = Q' (y.2.1, y.2.2.1) := congrArg (fun z : TotalInf d' l => z.2.1) h
  rw [← congrArg (ExtSimplex.stepTime w) hs] at h1
  by_cases h0 : ExtSimplex.stepTime w x.2.2 = 0
  · rw [h0, shiftPath_zero, shiftPath_zero] at h1
    exact ⟨h1, hs, h2, Or.inl h0⟩
  · rw [← hvx, ← hvy] at h1
    obtain ⟨h3, h4⟩ := shiftPath_injective h0 h1
    exact ⟨(hvx.symm.trans (congrArg _ h4)).trans hvy, hs, h2, Or.inr h3⟩

/-- A point in a gap lies in the box. -/
theorem inGap_mem_box {a : ℕ} {I : IntSimplex a l} {c : Fin a} {s : ExtSimplex l} {t : ℝ}
    (h : I.InGap c s t) : I.a 0 s < t ∧ t < I.b (Fin.last a) s :=
  ⟨((I.a_mono _ _ (Fin.zero_le _) s).trans_lt (I.lt _ s)).trans h.1,
    h.2.trans ((I.lt _ s).trans_le (I.b_mono _ _ (Fin.le_last _) s))⟩

/-- A point in a gap lies in no interval. -/
theorem inGap_not_mem {a : ℕ} {I : IntSimplex a l} {c : Fin a} {s : ExtSimplex l} {t : ℝ}
    (h : I.InGap c s t) (j : Fin (a + 1)) : ¬(I.a j s ≤ t ∧ t ≤ I.b j s) := by
  rintro ⟨h1, h2⟩
  rcases le_or_gt j c.castSucc with hj | hj
  · exact (h2.trans (I.b_mono _ _ hj s)).not_gt h.1
  · exact ((I.a_mono _ _ (Fin.castSucc_lt_iff_succ_le.1 hj) s).trans h1).not_gt h.2

/-- **Bordisms moved in new directions.** A family that lies over no interval in the first `k`
directions is carried by a motion that keeps the old directions and lands in gaps in the new ones
to a family. -/
theorem IsBordism.move {d k k' : ℕ} {K : Fin (d + k) → ℕ} {K' : Fin (d + k') → ℕ}
    {I : ∀ i, IntSimplex (K i) l} {I' : ∀ i, IntSimplex (K' i) l} {M : Set (TotalInf (d + k) l)}
    (h : IsBordism n I M) (hM : AvoidsNew I M)
    (hI : ∀ j : Fin d, ∃ e : K' (j.addNat k') = K (j.addNat k),
      I' (j.addNat k') = (I (j.addNat k)).reindex (castHom e)) (w : Fin (l + 1) → ℝ)
    {P : (Fin (d + k) → ℝ) × (Fin (l + 1) → ℝ) → ℝ} (hP : ContDiff ℝ ∞ P)
    {Q : (Fin (d + k) → ℝ) × (Fin (l + 1) → ℝ) → Fin (d + k') → ℝ} (hQ : ContDiff ℝ ∞ Q)
    (hold : ∀ y (j : Fin d), Q y (j.addNat k') = y.1 (j.addNat k))
    (hnew : ∀ x ∈ M, ∀ i : Fin (d + k'), (i : ℕ) < k' →
      ∃ c, (I' i).InGap c x.2.2 (Q (x.2.1, x.2.2.1) i))
    (hbdd : ∃ C, ∀ x ∈ M, |P (x.2.1, x.2.2.1)| ≤ C)
    (himm : ∀ x ∈ M, ∀ u : Fin (d + k) → ℝ, fderiv ℝ Q (x.2.1, x.2.2.1) (u, 0) = 0 →
      (ExtSimplex.stepTime w x.2.2 = 0 ∨ fderiv ℝ P (x.2.1, x.2.2.1) (u, 0) = 0) → u = 0)
    (hinj : ∀ x ∈ M, ∀ y ∈ M, x.2.2 = y.2.2 → Q (x.2.1, x.2.2.1) = Q (y.2.1, y.2.2.1) →
      (ExtSimplex.stepTime w x.2.2 = 0 ∨ P (x.2.1, x.2.2.1) = P (y.2.1, y.2.2.1)) →
        x.2.1 = y.2.1) :
    IsBordism n I' (MonoidalTower.move w P Q '' M) := by
  obtain ⟨r, σ, rfl, rfl⟩ := h
  have hmem : ∀ x ∈ σ.M, x.toInf ∈ Total.toInf '' σ.M := fun x hx => ⟨x, hx, rfl⟩
  have hends : ∀ (j : Fin d) s, (I' (j.addNat k')).a 0 s = (σ.I (j.addNat k)).a 0 s ∧
      (I' (j.addNat k')).b (Fin.last _) s = (σ.I (j.addNat k)).b (Fin.last _) s := fun j s => by
    obtain ⟨e, he⟩ := hI j
    rw [he, IntSimplex.reindex_a, IntSimplex.reindex_b, castHom_zero, castHom_last]
    exact ⟨rfl, rfl⟩
  refine ⟨r + 1, (exists_image_contDiff σ I' (contDiff_moveAmbient (r := r) w hP hQ)
    (fun _ => rfl) (F := moveTotal w P Q r) (fun _ => rfl)
    (fun x hx => injective_fderiv_moveAmbient w hP hQ (himm _ (hmem x hx))) ?_ ?_ ?_ ?_ ?_).imp
      fun τ hτ => ⟨hτ.1, ?_⟩⟩
  · intro x hx y hy hxy
    have hz : ∀ x : Total r (d + k) l, ∃ r, ∀ a, r ≤ a → x.toInf.1 a = 0 := fun x =>
      ⟨r, fun a ha => dif_neg (not_lt.2 ha)⟩
    obtain ⟨h1, h2, h3, h4⟩ := eq_of_move_eq (hz x) (hz y) (((toInf_moveTotal w P Q x).symm.trans
      (congrArg Total.toInf hxy)).trans (toInf_moveTotal w P Q y))
    exact Total.toInf_injective
      (Prod.ext h1 (Prod.ext (hinj _ (hmem x hx) _ (hmem y hy) h2 h3 h4) h2))
  · intro x hx i
    by_cases hi : (i : ℕ) < k'
    · obtain ⟨c, hc⟩ := hnew _ (hmem x hx) i hi
      exact inGap_mem_box hc
    · obtain ⟨j, rfl⟩ := exists_eq_addNat hi
      rw [(hends j _).1, (hends j _).2]
      have hb := σ.subset_box x hx (j.addNat k)
      exact ⟨hb.1.trans_eq (hold (x.2.1, x.2.2.1) j).symm, (hold (x.2.1, x.2.2.1) j).trans_lt hb.2⟩
  · obtain ⟨C, hC⟩ := hbdd
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 σ.isBounded
    refine isBounded_iff_forall_norm_le.2 ⟨|B| + |C|, ?_⟩
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
    have hv : ∀ a, |extendZero r x.1 a| ≤ |B| + |C| := fun a =>
      ((abs_extendZero_le x.1 a).trans ((hB _ ⟨x, hx, rfl⟩).trans (le_abs_self B))).trans
        (le_add_of_nonneg_right (abs_nonneg C))
    have hs : |shiftInf (P (x.2.1, x.2.2.1)) (extendZero r x.1) a| ≤ |B| + |C| := by
      rcases (a : ℕ) with _ | a
      · exact ((hC _ (hmem x hx)).trans (le_abs_self C)).trans
          (le_add_of_nonneg_left (abs_nonneg B))
      · exact hv a
    have h0 := Real.smoothTransition.nonneg (ExtSimplex.affine w x.2.2)
    have h1 := Real.smoothTransition.le_one (ExtSimplex.affine w x.2.2)
    obtain ⟨p1, p2⟩ := abs_le.1 (hv a)
    obtain ⟨q1, q2⟩ := abs_le.1 hs
    change |(1 - ExtSimplex.stepTime w x.2.2) * extendZero r x.1 a + ExtSimplex.stepTime w x.2.2 *
      shiftInf (P (x.2.1, x.2.2.1)) (extendZero r x.1) a| ≤ _
    have m0 : 0 ≤ ExtSimplex.stepTime w x.2.2 := h0
    have m1 : 0 ≤ 1 - ExtSimplex.stepTime w x.2.2 := sub_nonneg.2 h1
    exact abs_le.2 ⟨by nlinarith [mul_le_mul_of_nonneg_left p1 m1, mul_le_mul_of_nonneg_left q1 m0],
      by nlinarith [mul_le_mul_of_nonneg_left p2 m1, mul_le_mul_of_nonneg_left q2 m0]⟩
  · intro C hC hCc
    obtain ⟨C₀, hC₀, hC₀c, hC₀m⟩ := exists_isCompact_of_old σ.I
      (C := (fun q : (Fin (d + k') → ℝ) × ExtSimplex l =>
        ((fun j => q.1 (j.addNat k') : Fin d → ℝ), q.2)) '' C) (by
        rintro _ ⟨q, hq, rfl⟩ j
        have hb := hC hq (j.addNat k')
        rwa [(hends j _).1, (hends j _).2] at hb)
      (hCc.image ((continuous_pi fun j => (continuous_apply (j.addNat k')).comp
        continuous_fst).prodMk continuous_snd))
    refine ⟨C₀, hC₀, hC₀c, fun x hx hxC => hC₀m x.2 ⟨_, hxC, Prod.ext (funext fun j =>
      hold (x.2.1, x.2.2.1) j) rfl⟩ fun i hi => ?_⟩
    obtain ⟨h1, h2⟩ := between_of_avoidsNew hM (hmem x hx) (σ.subset_box x hx) hi
    exact ⟨h1.le, h2.le⟩
  · intro i' j' x hx h1 h2
    by_cases hi : (i' : ℕ) < k'
    · obtain ⟨c, hc⟩ := hnew _ (hmem x hx) i' hi
      exact absurd ⟨h1, h2⟩ (inGap_not_mem hc j')
    · obtain ⟨j, rfl⟩ := exists_eq_addNat hi
      obtain ⟨e, he⟩ := hI j
      refine ⟨j.addNat k, fun a => ⟨(subDir k' j a).1.addNat k,
        (Fin.addNat_le_addNat_iff k).2 (subDir k' j a).2⟩, fun a b hab => subDir_injective j
          (Subtype.ext ((Fin.addNat_inj k).1 (congrArg Subtype.val hab))), fun y a => ?_,
        castHom e j', ?_⟩
      · refine Eq.trans ?_ (hold y.2 (subDir k' j a).1)
        rw [addNat_subDir]
        rfl
      · rw [he] at h1 h2
        exact ⟨h1.trans_eq (hold (x.2.1, x.2.2.1) j), (hold (x.2.1, x.2.2.1) j).symm.trans_le h2⟩
  · rw [hτ.2, Set.image_image, Set.image_image]
    exact Set.image_congr fun x _ => toInf_moveTotal w P Q x

end FurtherTheorems.MonoidalTower
