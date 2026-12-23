import Canon.Lemmas.InfinityCat.OverSliceRightFibration
import Canon.Lemmas.InfinityCat.PresentableLimits.FinalVertex
import Canon.Lemmas.InfinityCat.PullbackSliceColimit
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.InfinityCat.SmallModelComma
import Canon.Lemmas.InfinityCat.SmallModelMappingSpaces

/-!
# Final objects of comma categories of cocontinuous functors

Let `F : C ⟶ D` carry small colimit cocones to colimit cocones, with `C` presentable and `D`
with small fillers.  Then every `F / d` has a strongly final vertex.  Indeed `F / d` has small
colimits and small fillers; a colimit cocone of generators with apex under an object of `F / d`
lifts to a colimit cocone in `F / d`, and moving the edges to `d` of the lifted diagram to chosen
representatives is a transformation to a diagram with vertices in a small set.

## Main results

* `InfinityCat.exists_isStronglyFinal_overObjects_of_generators`: the final vertices, for a
  cocomplete `C` with a small set of vertices of which every vertex is a colimit.
* `InfinityCat.exists_isStronglyFinal_overObjects`: the final vertices.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]

omit [Quasicategory C] [Quasicategory D] in
/-- A family of maps indexed by the vertices of `K`, as a map on the simplices of `K` that are
degenerate on a vertex. -/
theorem exists_constantSimplices_family {K B : SSet.{u}} (Φ : K _⦋0⦌ → (B ⟶ D)) :
    ∃ G : (constantSimplices K : SSet.{u}) ⊗ B ⟶ D, ∀ d k b,
      G.app d (⟨K.map (SimplexCategory.const d.unop ⦋0⦌ 0).op k, k, rfl⟩, b) =
        (Φ k).app d b := by
  let zero : ∀ d : SimplexCategoryᵒᵖ, K.obj d → K _⦋0⦌ := fun d x =>
    K.map (SimplexCategory.const ⦋0⦌ d.unop 0).op x
  have hzero : ∀ d k, zero d (K.map (SimplexCategory.const d.unop ⦋0⦌ 0).op k) = k := fun d k => by
    simp only [zero, ← Functor.map_comp_apply, ← op_comp, Subsingleton.elim
      (SimplexCategory.const ⦋0⦌ d.unop 0 ≫ SimplexCategory.const d.unop ⦋0⦌ 0) (𝟙 _), op_id,
      Functor.map_id_apply]
  refine ⟨{ app := fun d => ↾ fun p => (Φ (zero d p.1.1)).app d p.2
            naturality := fun d d' θ => ?_ }, fun d k b => ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun p => ?_
    obtain ⟨⟨_, k, rfl⟩, b⟩ := p
    change (Φ (zero d' (K.map θ (K.map _ k)))).app d' (B.map θ b) = D.map θ ((Φ _).app d b)
    rw [hzero, ← NatTrans.naturality_apply]
    rw [← Functor.map_comp_apply, show (SimplexCategory.const d.unop ⦋0⦌ 0).op ≫ θ =
      (SimplexCategory.const d'.unop ⦋0⦌ 0).op from Quiver.Hom.unop_inj (Subsingleton.elim _ _),
      hzero]
  · change (Φ (zero d _)).app d b = _
    rw [hzero]

omit [Quasicategory C] [Quasicategory D] in
/-- Maps on the boundary of an interval agree as soon as they agree on both ends. -/
theorem boundary_one_hom_ext {a b : Δ[1] ⟶ D}
    (h₀ : a.app _ (stdSimplex.obj₀Equiv.symm 0) = b.app _ (stdSimplex.obj₀Equiv.symm 0))
    (h₁ : a.app _ (stdSimplex.obj₀Equiv.symm 1) = b.app _ (stdSimplex.obj₀Equiv.symm 1)) :
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ a =
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ b := by
  ext d ⟨t, ht⟩
  obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary ht
  change a.app d (endSimplex d i) = b.app d (endSimplex d i)
  rw [endSimplex, NatTrans.naturality_apply a, NatTrans.naturality_apply b]
  obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
  exacts [congrArg _ h₀, congrArg _ h₁]

/-- **The comma categories of a functor that preserves small colimits have final objects** when
its source is cocomplete and every vertex of it is the colimit of a small diagram of vertices of a
small set. -/
theorem exists_isStronglyFinal_overObjects_of_generators (hfC : HasSmallFillers.{w} C)
    (hC : ∀ (K : SSet.{u}), (∀ n, Small.{w} (K.obj n)) → HasColimitsOfShape K C)
    (S : Set (C _⦋0⦌)) [hSmall : Small.{w} S]
    (hgen : ∀ x : C _⦋0⦌, ∃ (K : SSet.{u}) (h : K ⊗ Δ[1] ⟶ C), (∀ n, Small.{w} (K.obj n)) ∧
      IsColimitCocone h x ∧ ∀ k, (ι₀ ≫ h).app _ k ∈ S)
    (hD : HasSmallFillers.{w} D) (F : C ⟶ D)
    (hF : ∀ (K : SSet.{u}), (∀ n, Small.{w} (K.obj n)) → PreservesColimitsOfShape K F)
    (d : D _⦋0⦌) : ∃ u : (overObjects F d) _⦋0⦌, IsStronglyFinal u := by
  have hsq : IsPullback (overObjects.base F d) (Limits.pullback.snd _ _) F
      (altSliceOver.forget (SSet.yonedaEquiv.symm d)) := IsPullback.of_hasPullback _ _
  choose R hR hRσ hRcov using hD 0
  let Ends (y : C _⦋0⦌) (e : Δ[1] ⟶ D) : Prop :=
    e.app _ (stdSimplex.obj₀Equiv.symm 0) = F.app _ y ∧
      e.app _ (stdSimplex.obj₀Equiv.symm 1) = d
  let T : C _⦋0⦌ → Set (Δ[1] ⟶ D) := fun y =>
    {r | ∃ h : ∃ e, Ends y e, r ∈ R ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ h.choose)}
  have hT : ∀ y, Small.{w} (T y) := fun y => by
    by_cases h : ∃ e, Ends y e
    · have := hR ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ h.choose)
      exact small_subset (s := R ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ h.choose))
        fun r ⟨_, hr⟩ => hr
    · have : IsEmpty (T y) := ⟨fun r => h r.2.choose⟩
      infer_instance
  let S' : Set ((overObjects F d) _⦋0⦌) := {v | ∃ s ∈ S, ∃ r ∈ T s,
    (overObjects.base F d).app _ v = s ∧
      overObjects.homotopy (SSet.yonedaEquiv.symm v) = snd Δ[0] Δ[1] ≫ r}
  have : Small.{w} S' := by
    refine small_of_injective (α := S') (β := Σ s : S, T s.1)
      (f := fun v => ⟨⟨_, v.2.choose_spec.1⟩,
        ⟨v.2.choose_spec.2.choose, v.2.choose_spec.2.choose_spec.1⟩⟩) fun v v' hvv => ?_
    refine Subtype.ext (SSet.yonedaEquiv.symm.injective (overObjects.hom_ext ?_ ?_))
    · have h := congrArg (fun p : Σ s : S, T s.1 => p.1.1) hvv
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, v.2.choose_spec.2.choose_spec.2.1,
        v'.2.choose_spec.2.choose_spec.2.1]
      exact h
    · have h := congrArg (fun p : Σ s : S, T s.1 => p.2.1) hvv
      rw [v.2.choose_spec.2.choose_spec.2.2, v'.2.choose_spec.2.choose_spec.2.2]
      exact congrArg (snd Δ[0] Δ[1] ≫ ·) h
  refine exists_isStronglyFinal_of_cover (hfC.overObjects hD F d)
    (fun K hK => hasColimitsOfShape_of_isPullback hsq (hC K hK) (hF K hK)) S'
    fun x => ?_
  obtain ⟨K, h, hK, hh, hqS⟩ := hgen ((overObjects.base F d).app _ x)
  let q : K ⟶ C := ι₀ ≫ h
  have h₀ : ι₀ ≫ h = q := rfl
  have h₁ : ι₁ ≫ h = SSet.const ((overObjects.base F d).app _ x) := hh.choose
  -- the colimit cocone lifts to one under `x`
  let e : Δ[1] ⟶ D :=
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
      overObjects.homotopy (SSet.yonedaEquiv.symm x)
  let Hx : K ⊗ Δ[1] ⟶ D := overObjects.homotopy (SSet.const x : K ⟶ overObjects F d)
  obtain ⟨L, -, hL₀, hL₁, hLH⟩ := exists_square_one (⊥ : K.Subcomplex)
    (((⊥ : K.Subcomplex).ι ▷ Δ[1] ▷ Δ[1]) ≫ fst _ _ ≫ fst _ _ ≫ SSet.const d) (h ≫ F)
    (SSet.const d) Hx (by ext _ ⟨⟨_, hb⟩, _⟩; exact hb.elim)
    (by ext _ ⟨⟨_, hb⟩, _⟩; exact hb.elim) (by ext _ ⟨⟨_, hb⟩, _⟩; exact hb.elim)
    (by rw [overObjects.ι₀_homotopy, const_comp, const_comp, ← Category.assoc, h₁, const_comp])
    (by rw [overObjects.ι₁_homotopy, comp_const])
    fun n b _ => nonempty_invStruct_of_eq (by
      rw [← comp_const (fst K Δ[1]) d]
      exact homotopyTrace_fst _ _)
  let s : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ ((K ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}) :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)
  let h' : K ⊗ Δ[1] ⟶ overObjects F d := overObjects.mk h (s ≫ L)
    (by rw [← hL₀]; ext _ ⟨b, t⟩; rfl)
    (by
      ext m ⟨b, t⟩
      exact congrArg (fun φ : K ⊗ Δ[1] ⟶ D => φ.app m (b, t)) hL₁)
  have hh'x : ι₁ ≫ h' = SSet.const x := by
    refine overObjects.hom_ext ?_ ?_
    · rw [Category.assoc, overObjects.mk_base, h₁, const_comp]
    · rw [overObjects.homotopy_comp, overObjects.homotopy_mk]
      exact Eq.trans (by ext _ ⟨b, t⟩; rfl) hLH
  have hh' : IsColimitCocone h' x := by
    refine IsColimitCocone.of_isPullback hsq hh'x ?_ ?_ <;> rw [overObjects.mk_base]
    exacts [hh, hF K hK _ _ hh]
  -- the edges to `d` move to the chosen ones
  let q' : K ⟶ overObjects F d := ι₀ ≫ h'
  let H : K ⊗ Δ[1] ⟶ D := overObjects.homotopy q'
  have hq' : q' ≫ overObjects.base F d = q := by
    rw [Category.assoc, overObjects.mk_base, h₀]
  let edge : K _⦋0⦌ → (Δ[1] ⟶ D) := fun k => lift (SSet.const k) (𝟙 _) ≫ H
  have hat : ∀ k i, (edge k).app _ (stdSimplex.obj₀Equiv.symm i) =
      H.app _ (k, stdSimplex.obj₀Equiv.symm i) := fun k i =>
    congrArg (fun z => H.app _ (z, stdSimplex.obj₀Equiv.symm i))
      (InitialVertex.const_app_zero k (stdSimplex.obj₀Equiv.symm i))
  have hedge : ∀ k, Ends (q.app _ k) (edge k) := fun k =>
    ⟨(hat k 0).trans ((congrArg (fun z => H.app _ (k, z))
        (InitialVertex.const_app_zero _ k).symm).trans (congrArg (fun φ : K ⟶ D => φ.app _ k)
        ((overObjects.ι₀_homotopy q').trans (congrArg (· ≫ F) hq')))),
      (hat k 1).trans (((congrArg (fun z => H.app _ (k, z))
        (InitialVertex.const_app_zero _ k).symm).trans (congrArg (fun φ : K ⟶ D => φ.app _ k)
        (overObjects.ι₁_homotopy q'))).trans (InitialVertex.const_app_zero _ k))⟩
  have hrep : ∀ k, ∃ r ∈ T (q.app _ k),
      RelHomotopic (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) (edge k) r := fun k => by
    have hE : ∃ e, Ends (q.app _ k) e := ⟨_, hedge k⟩
    obtain ⟨r, hr, hk⟩ := hRcov _ (edge k) (boundary_one_hom_ext
      ((hedge k).1.trans hE.choose_spec.1.symm) ((hedge k).2.trans hE.choose_spec.2.symm))
    exact ⟨r, ⟨hE, hr⟩, hk⟩
  choose r hr Φ hΦ₀ hΦ₁ hΦA using hrep
  obtain ⟨G, hG⟩ := exists_constantSimplices_family (B := Δ[1] ⊗ Δ[1]) Φ
  let GA : ((constantSimplices K : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ D :=
    lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _)) ≫ G
  have hΦend : ∀ k m (i : Fin 2) (t : (Δ[1] : SSet.{u}).obj m),
      (Φ k).app m (endSimplex m i, t) = (edge k).app m (endSimplex m i) := fun k m i t =>
    congrArg (fun φ : (((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u})) ⊗ Δ[1] ⟶ D =>
      φ.app m (⟨endSimplex m i,
        (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])⟩, t))
      (hΦA k)
  obtain ⟨M, hMA, hM₀, hM₁, hMH⟩ := exists_square_zero (constantSimplices K) GA
    (fst K Δ[1] ≫ q ≫ F) (SSet.const d) H
    (by
      ext m ⟨⟨_, k, rfl⟩, t⟩
      refine (hG m k _).trans ((hΦend k m 0 t).trans ?_)
      exact congrArg (fun φ : K ⟶ D => φ.app m (K.map _ k))
        ((overObjects.ι₀_homotopy q').trans (congrArg (· ≫ F) hq')))
    (by
      ext m ⟨⟨_, k, rfl⟩, t⟩
      refine (hG m k _).trans ((hΦend k m 1 t).trans ?_)
      exact congrArg (fun φ : K ⟶ D => φ.app m (K.map _ k)) (overObjects.ι₁_homotopy q'))
    (by
      ext m ⟨⟨_, k, rfl⟩, t⟩
      exact (hG m k _).trans (congrArg (fun φ : Δ[1] ⟶ D => φ.app m t) (hΦ₀ k)))
    (by rw [ι₀_fst_assoc, overObjects.ι₀_homotopy, hq'])
    (by rw [overObjects.ι₁_homotopy, comp_const])
    fun n b _ => ⟨_, homotopyTrace_fst _ _⟩
  let T' : K ⊗ Δ[1] ⟶ overObjects F d := overObjects.mk (fst K Δ[1] ≫ q) (s ≫ M)
    (by rw [Category.assoc, ← hM₀]; ext _ ⟨b, t⟩; rfl)
    (by
      ext m ⟨b, t⟩
      exact congrArg (fun φ : K ⊗ Δ[1] ⟶ D => φ.app m (b, t)) hM₁)
  refine ⟨K, h', T', hh', overObjects.hom_ext ?_ ?_, fun k => ?_⟩
  · rw [Category.assoc, overObjects.mk_base, ι₀_fst_assoc]
    exact hq'.symm
  · rw [overObjects.homotopy_comp, overObjects.homotopy_mk]
    exact Eq.trans (by ext _ ⟨b, t⟩; rfl) hMH
  · refine ⟨q.app _ k, hqS k, r k, hr k, ?_, ?_⟩
    · change ((ι₁ ≫ T') ≫ overObjects.base F d).app _ k = _
      rw [Category.assoc, overObjects.mk_base, ι₁_fst_assoc]
    · rw [show SSet.yonedaEquiv.symm ((ι₁ ≫ T').app _ k) = SSet.const k ≫ ι₁ ≫ T' by
        rw [← SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_comp],
        overObjects.homotopy_comp, overObjects.homotopy_comp, overObjects.homotopy_mk, ← hΦ₁ k]
      ext m ⟨p, t⟩
      exact (congrArg (fun φ : ((constantSimplices K : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ D =>
        φ.app m ((⟨K.map _ k, k, rfl⟩, t), endSimplex m 1)) hMA).trans (hG m k _)

/-- **The comma categories of a functor out of a presentable infinity-category that preserves
small colimits have final objects.** -/
theorem exists_isStronglyFinal_overObjects (hC : IsPresentable.{w} C)
    (hD : HasSmallFillers.{w} D) (F : C ⟶ D)
    (hF : ∀ (K : SSet.{u}), (∀ n, Small.{w} (K.obj n)) → PreservesColimitsOfShape K F)
    (d : D _⦋0⦌) : ∃ u : (overObjects F d) _⦋0⦌, IsStronglyFinal u := by
  obtain ⟨κ, S, -, hSmall, -, hgen⟩ := hC.2.2
  refine exists_isStronglyFinal_overObjects_of_generators (hasSmallFillers_of_locallySmall hC.2.1)
    (fun K hK => hC.hasColimitsOfShape hK) S (fun x => ?_) hD F hF d
  obtain ⟨K, hK, q, c, -, hqS, hc, hcx⟩ := hgen x
  refine ⟨K, coconeCylinder c, hK, ?_, fun k => ?_⟩
  · rw [← hcx]
    exact isColimitCocone_of_sset hc
  · rw [ι₀_coconeCylinder]
    exact hqS k

end InfinityCat
