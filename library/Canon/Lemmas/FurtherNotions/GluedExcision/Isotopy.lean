import Canon.Lemmas.FactorizationHomology.SurfaceExcision.PreimageLocallyConstant
import Canon.Lemmas.FurtherTheory.GluedHomology.Basic
import Canon.Lemmas.FurtherNotions.GluedExcision.Slide

/-!
# Isotopies of the preimages of intervals

Let `p` be a real function on a manifold with values in an interval `J` that is the projection of
a product over the interior of `J`.  The inclusion of the preimages of two disc-like open subsets
of `J` whose inclusion is an isotopy equivalence has an inverse up to isotopy.

## Main results

* `FurtherNotions.GluedExcision.exists_joined_slide`: sliding the preimage of a union of disjoint
  basic intervals inside itself is isotopic to the identity.
* `FurtherNotions.GluedExcision.exists_isotopyInverse`: the inverse up to isotopy.
-/

universe u

open CategoryTheory Set Topology Filter
open FactorizationHomology (IncreasingMap)
open FactorizationHomology.IntervalOp
open FurtherTheory.GluedHomology

noncomputable section

namespace FurtherNotions.GluedExcision

variable {n : ℕ} {P : ManifoldClass.{u} n} {M : Mfld P} {Y : Type*} [TopologicalSpace Y]
  {J : Set ℝ} {p : C(M, ℝ)} {e : (p ⁻¹' interior J) ≃ₜ Y × interior J}

/-- Let `p` be the projection of a product over the interior of the interval `J`, and let
increasing maps send each of finitely many disjoint basic intervals into itself and be the
identity near the ends of `J`.  Then sliding the preimage of the union of the intervals by these
maps is an embedding of it in itself that is isotopic to the identity. -/
theorem exists_joined_slide (hJ : J.OrdConnected) (he : ∀ x, ((e x).2 : ℝ) = p x)
    (hp : ∀ x, p x ∈ J) {k : ℕ} {B : Fin k → Set ℝ} (hB : ∀ i, IsBasic J (B i))
    (hd : Pairwise (Function.onFun Disjoint B)) {ψ : Fin k → IncreasingMap}
    (hψ : ∀ i, ∀ x ∈ B i, ψ i x ∈ B i)
    (hfix : ∀ i, ∀ x ∈ B i, x ∉ interior J → ∀ᶠ y in 𝓝 x, ψ i y = y)
    {V : Mfld P} (j : V ⟶ M) (hV : range j.1 = p ⁻¹' ⋃ i, B i) :
    ∃ h : V ⟶ V, Joined (𝟙 V) h ∧ ∀ x, j.1 (h.1 x) = slide e (pushMap B ψ 1) (j.1 x) := by
  have hmem : ∀ x ∈ range j.1, ∃ i, p x ∈ B i := fun x hx => mem_iUnion.1 (hV.le hx)
  have hin : ∀ t : ℝ, ∀ x : M, p x ∈ interior J → pushMap B ψ t (p x) ∈ interior J :=
    fun t x hx => pushMap_mem_interior hJ hd hψ hfix hx t
  have hout : ∀ t : ℝ, ∀ x : M, p x ∉ interior J → pushMap B ψ t (p x) = p x :=
    fun t x hx => pushMap_eq_self hd hfix hx t
  have hnhds : ∀ (x : M) i, p x ∈ B i → ∀ᶠ y in 𝓝 x, p y ∈ B i := fun x i hi => by
    obtain ⟨O, hO, hBO⟩ := (hB i).2.2.2.1
    rw [hBO] at hi ⊢
    filter_upwards [p.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds hi.1)] with y hy
    exact ⟨hy, hp _⟩
  have hpush : ∀ i, ∀ x ∈ B i, ∀ t, pushMap B ψ t x =
      (1 - Real.smoothTransition t) * x + Real.smoothTransition t * ψ i x :=
    fun i x hx t => pushMap_of_mem hd hx t
  -- the slides of the points of `V` depend continuously on the time and the point
  have hslide : Continuous fun q : ℝ × range j.1 => slide e (pushMap B ψ q.1) q.2 := by
    refine continuous_slide he (continuous_iff_continuousAt.2 fun q => ?_)
      (fun t x => hin t x) fun x hx => ?_
    · obtain ⟨i, hi⟩ := hmem _ q.2.2
      have hc : Continuous fun q : ℝ × range j.1 => (1 - Real.smoothTransition q.1) * p q.2 +
          Real.smoothTransition q.1 * ψ i (p q.2) := by
        have h₁ := (Real.smoothTransition.continuous).comp
          (continuous_fst (X := ℝ) (Y := range j.1))
        have h₂ : Continuous fun q : ℝ × range j.1 => p q.2 := by fun_prop
        exact ((continuous_const.sub h₁).mul h₂).add
          (h₁.mul ((ψ i).contDiff.continuous.comp h₂))
      refine hc.continuousAt.congr ?_
      filter_upwards [(continuous_subtype_val.comp continuous_snd).continuousAt.eventually
        (hnhds _ i hi)] with q' hq'
      exact (hpush i _ hq' _).symm
    · obtain ⟨i, hi⟩ := hmem _ x.2
      filter_upwards [continuous_subtype_val.continuousAt.eventually (hnhds _ i hi),
        (p.continuous.comp continuous_subtype_val).continuousAt.eventually
          (hfix i _ hi hx)] with y hy hy' t
      have hy' : ψ i (p y) = p y := hy'
      rw [hpush i _ hy, hy']
      ring
  have hrange : ∀ t : ℝ, ∀ x : V, ∃ y : V, j.1 y = slide e (pushMap B ψ t) (j.1 x) :=
    fun t x => hV.ge (by
      obtain ⟨i, hi⟩ := hmem _ ⟨x, rfl⟩
      exact mem_iUnion.2 ⟨i, (apply_slide he (hin t _) (hout t _)).symm ▸
        pushMap_mem hB hd hψ hi t⟩)
  choose G hG using hrange
  have hGc : Continuous (Function.uncurry G) := by
    refine j.2.isInducing.continuous_iff.2 ((hslide.comp (f := fun q : ℝ × V =>
      (q.1, (⟨j.1 q.2, q.2, rfl⟩ : range j.1))) ?_).congr fun q => (hG q.1 q.2).symm)
    exact continuous_fst.prodMk (Continuous.subtype_mk (by fun_prop) _)
  have hGi : ∀ t, Function.Injective (G t) := fun t x y hxy => by
    refine j.2.injective (injOn_slide he (S := range j.1) (c := pushMap B ψ t)
      ((injOn_pushMap hB hd hψ t).mono ?_) (fun x _ => hin t x) (fun x _ => hout t x)
      ⟨x, rfl⟩ ⟨y, rfl⟩ ?_)
    · rw [hV]
      exact image_preimage_subset _ _
    · rw [← hG, ← hG, hxy]
  let F : ℝ → (V ⟶ V) := fun t =>
    Mfld.homOfInjective ⟨G t, hGc.comp (.prodMk_right t)⟩ (hGi t)
  have hF : Continuous F :=
    Mfld.continuous_iff.2 (ContinuousMap.continuous_of_continuous_uncurry _ hGc)
  refine ⟨F 1, ⟨⟨⟨fun t => F t, hF.comp continuous_subtype_val⟩, ?_, ?_⟩⟩, hG 1⟩
  · refine Mfld.Hom.ext fun x => j.2.injective ((hG _ x).trans (slide_eq_self he ?_))
    obtain ⟨i, hi⟩ := hmem _ ⟨x, rfl⟩
    rw [hpush i _ hi]
    simp
  · exact congrArg F (by simp)

/-- Let `p` be the projection of a product over the interior of the interval `J`.  The inclusion
of the preimages of two disc-like open subsets of `J` whose inclusion is an isotopy equivalence
has an inverse up to isotopy. -/
theorem exists_isotopyInverse (hJ : J.OrdConnected) (he : ∀ x, ((e x).2 : ℝ) = p x)
    (hp : ∀ x, p x ∈ J) {U U' : Set ℝ} (h : IsIsotopyEquivalence J U U') {V V' : Mfld P}
    {j : V ⟶ M} (hV : range j.1 = p ⁻¹' U) {j' : V' ⟶ M} (hV' : range j'.1 = p ⁻¹' U')
    {g : V ⟶ V'} (hg : g ≫ j' = j) :
    ∃ l : V' ⟶ V, Joined (g ≫ l) (𝟙 V) ∧ Joined (l ≫ g) (𝟙 V') := by
  obtain ⟨k, I, I', hI, hd', rfl, rfl⟩ := h
  have hd : Pairwise (Function.onFun Disjoint I) := fun i i' hi =>
    (hd' hi).mono (hI i).2.2.1 (hI i').2.2.1
  choose ψ hψ hfix using fun i => exists_push hJ (hI i).2.1 (hI i).1.2.2.1
    (hI i).1.nontrivial (hI i).2.2.1 fun x hx hxi => (hI i).2.2.2 x hx
      (isLeast_or_isGreatest_of_notMem_interior hJ ((hI i).2.1.1 hx) hxi)
  obtain ⟨f', hf', hf'j⟩ := exists_joined_slide hJ he hp (fun i => (hI i).2.1) hd'
    (fun i x hx => (hI i).2.2.1 (hψ i x hx)) hfix j' hV'
  obtain ⟨f, hf, hfj⟩ := exists_joined_slide hJ he hp (fun i => (hI i).1) hd
    (fun i x hx => hψ i x ((hI i).2.2.1 hx)) (fun i x hx => hfix i x ((hI i).2.2.1 hx)) j hV
  have hone : pushTime 1 = 1 := Subtype.ext (by simp [pushTime])
  have hpush' : ∀ i, ∀ x ∈ I' i, pushMap I' ψ 1 x = ψ i x := fun i x hx => by
    rw [pushMap_of_mem hd' hx, hone, IncreasingMap.mix_apply]
    simp
  have hpush : ∀ i, ∀ x ∈ I i, pushMap I ψ 1 x = ψ i x := fun i x hx => by
    rw [pushMap_of_mem hd hx, hone, IncreasingMap.mix_apply]
    simp
  have hsub : range (f' ≫ j').1 ⊆ range j.1 := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hV'.le ⟨x, rfl⟩)
    refine hV.ge (mem_iUnion.2 ⟨i, ?_⟩)
    rw [Mfld.comp_apply, hf'j, apply_slide he
      (fun h => pushMap_mem_interior hJ hd' (fun i x hx => (hI i).2.2.1 (hψ i x hx)) hfix h 1)
      (fun h => pushMap_eq_self hd' hfix h 1), hpush' i _ hi]
    exact hψ i _ hi
  obtain ⟨l, hl⟩ := Mfld.exists_comp_eq_of_range_subset j (f' ≫ j') hsub
  have h₁ : l ≫ g = f' := Mfld.Hom.ext fun x => j'.2.injective
    (congrArg (fun k : V' ⟶ M => k.1 x) (show (l ≫ g) ≫ j' = f' ≫ j' by
      rw [Category.assoc, hg, hl]))
  have h₂ : g ≫ l = f := Mfld.Hom.ext fun x => j.2.injective (by
    have hx : j'.1 (g.1 x) = j.1 x := congrArg (fun k : V ⟶ M => k.1 x) hg
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hV.le ⟨x, rfl⟩)
    refine (congrArg (fun k : V' ⟶ M => k.1 (g.1 x)) hl).trans ?_
    rw [hfj, Mfld.comp_apply, hf'j, hx]
    exact slide_congr ((hpush' i _ ((hI i).2.2.1 hi)).trans (hpush i _ hi).symm))
  exact ⟨l, h₂ ▸ hf.symm, h₁ ▸ hf'.symm⟩

end FurtherNotions.GluedExcision
