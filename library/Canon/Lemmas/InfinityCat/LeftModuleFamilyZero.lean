import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.LeftModuleFamily.ModuleEnrichment
import Canon.Lemmas.InfinityCat.LeftModuleFamilyLift
import Canon.Lemmas.InfinityCat.LeftModuleFamilyZeroSteps
import Canon.Lemmas.InfinityCat.NervePairArrow
import Canon.Lemmas.Quasicategory.NerveArrows

/-!
# Left modules over the set without points

A left module in a module `(s, r)` over the set without further points is a family over the steps
with two families of coCartesian edges, one to the algebra and one to the object of `V` without
members.

See more: Lurie, *Higher algebra*, Section 4.2.1.

## Main results

* `InfinityCat.NFin.edge_ext_of_tgt_zero`, `InfinityCat.NFin.arrows_ext_of_end_zero`: edges of
  pointed finite sets to the set without points are given by their sources.
* `InfinityCat.leftModuleFamily.exists_vertex_zero`: the left module given by a family.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry)

namespace InfinityCat

/-- An edge of pointed finite sets to the set without points is given by its source. -/
theorem NFin.edge_ext_of_tgt_zero {e e' : NFin.{u} _⦋1⦌} (h : NFin.{u}.δ 1 e = NFin.{u}.δ 1 e')
    (h₀ : NFin.{u}.δ 0 e = NFin.pt 0) (h₀' : NFin.{u}.δ 0 e' = NFin.pt 0) : e = e' := by
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨x', y', f', rfl⟩ := ComposableArrows.mk₁_surjective e'
  obtain rfl : x = x' := congrArg (fun s : ComposableArrows FinPtd.{u} 0 => s.obj 0) h
  obtain rfl : y = FinPtd.of 0 := congrArg (fun s : ComposableArrows FinPtd.{u} 0 => s.obj 0) h₀
  obtain rfl : y' = FinPtd.of 0 := congrArg (fun s : ComposableArrows FinPtd.{u} 0 => s.obj 0) h₀'
  exact congrArg ComposableArrows.mk₁ (funext fun i => Subsingleton.elim (α := Option (Fin 0)) _ _)

/-- A family of edges of pointed finite sets to the set without points is given by its sources. -/
theorem NFin.arrows_ext_of_end_zero {T : SSet.{u}}
    {a b : T ⟶ (ihom (Δ[1] : SSet.{u})).obj NFin.{u}}
    (h : a ≫ arrowEnd _ 0 = b ≫ arrowEnd _ 0) (ha : a ≫ arrowEnd _ 1 = SSet.const (NFin.pt 0))
    (hb : b ≫ arrowEnd _ 1 = SSet.const (NFin.pt 0)) : a = b := by
  have hv : ∀ (c : T ⟶ (ihom (Δ[1] : SSet.{u})).obj NFin.{u}) (i : Fin 2)
      {d : SimplexCategoryᵒᵖ} (t : T.obj d),
      (uncurry c).app d ((SSet.const (stdSimplex.obj₀Equiv.symm i) : T ⟶ Δ[1]).app d t, t) =
        (c ≫ arrowEnd _ i).app d t := fun c i d t =>
    congrArg (fun φ : T ⟶ NFin.{u} => φ.app d t) (lift_const_uncurry c i)
  have h0 : ∀ v : (Δ[1] ⊗ T : SSet.{u}) _⦋0⦌, (uncurry a).app _ v = (uncurry b).app _ v := by
    rintro ⟨w, t⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective w
    have hw := const_app_vertex (X := T) (stdSimplex.obj₀Equiv.symm i) t
    rw [← hw]
    refine (hv a i t).trans (Eq.trans ?_ (hv b i t).symm)
    fin_cases i
    · exact congrArg (fun φ : T ⟶ NFin.{u} => φ.app _ t) h
    · exact congrArg (fun φ : T ⟶ NFin.{u} => φ.app _ t) (ha.trans hb.symm)
  refine MonoidalClosed.uncurry_injective (nerve.hom_ext_of_edges h0 ?_)
  rintro ⟨w, t⟩
  obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective ((Δ[1] : SSet.{u}).δ 0 w)
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · have hw : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : T ⟶ Δ[1]).app (op ⦋1⦌) t = w := by
      have h1 : stdSimplex.asOrderHom w 1 = 0 :=
        (congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ => stdSimplex.asOrderHom z 0) hi).symm
      refine SSet.stdSimplex.ext _ _ fun k => ?_
      exact (Fin.le_zero_iff.1 (((stdSimplex.asOrderHom w).monotone (Fin.le_last k)).trans
        h1.le)).symm
    rw [← hw]
    exact (hv a 0 t).trans ((congrArg (fun φ : T ⟶ NFin.{u} => φ.app _ t) h).trans (hv b 0 t).symm)
  · have h1 : ∀ c : T ⟶ (ihom (Δ[1] : SSet.{u})).obj NFin.{u},
        c ≫ arrowEnd _ 1 = SSet.const (NFin.pt 0) →
          NFin.{u}.δ 0 ((uncurry c).app (op ⦋1⦌) (w, t)) = NFin.pt 0 := fun c hc => by
      refine (δ_naturality_apply (uncurry c) 0 (w, t)).symm.trans ?_
      change (uncurry c).app (op ⦋0⦌) ((Δ[1] : SSet.{u}).δ 0 w, T.δ 0 t) = _
      rw [← hi, ← const_app_vertex (X := T) (stdSimplex.obj₀Equiv.symm 1) (T.δ 0 t)]
      exact (hv c 1 _).trans ((congrArg (fun φ : T ⟶ NFin.{u} => φ.app _ _) hc).trans
        (const_app_vertex _ _))
    exact NFin.edge_ext_of_tgt_zero ((δ_naturality_apply (uncurry a) 1 (w, t)).symm.trans
      ((h0 _).trans (δ_naturality_apply (uncurry b) 1 (w, t)))) (h1 a ha) (h1 b hb)

namespace leftModuleFamily

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  {A : (algebraObjects (associativeMonoidal q)) _⦋0⦌}

/-- A family of the module over the steps that sends the inclusions of intervals keeping the last
vertex to coCartesian edges, with coCartesian edges from its image to the algebra and to an object
over the set without points, is a left module over that set. -/
theorem exists_vertex_zero (hM : IsCommutativeModule q s r) (G : NDelta.{u} 1 ⟶ M) (c : V _⦋0⦌)
    (e₁ e₂ : NDelta.{u} 1 ⟶ (coCartesianArrows q : SSet.{u})) (hG : G ≫ s = NMarked.cut)
    (h₁ : e₁ ≫ edgeSides q =
      lift (G ≫ r) (lift (curry (snd _ _ ≫ NDelta.cut 1)) (algebraFamily q A)))
    (hc : q.app _ c = NFin.pt 0)
    (h₂ : e₂ ≫ (coCartesianArrows q).ι ≫ lift (arrowEnd V 0) (arrowEnd V 1) =
      lift (G ≫ r) (SSet.const c))
    (hcart : ∀ e, NDelta.IsLastVertexEdge e → IsCoCartesianEdge s (G.app _ e)) :
    ∃ L : (leftModuleFamily q s r A) _⦋0⦌, (toBase q s r A).app _ L = NMarked.pt 0 ∧
      (toAlgebra q s r A).app _ L = c ∧
        lift (𝟙 _) (SSet.const L) ≫ evaluation q s r A =
          lift G (lift (e₁ ≫ (coCartesianArrows q).ι) (e₂ ≫ (coCartesianArrows q).ι)) := by
  have hg : ∀ {Y : SSet.{u}} (φ : NDelta.{u} 1 ⊗ NMarked.{u} Unit ⟶ Y),
      (NDelta.{u} 1 ◁ (SSet.const (NMarked.pt 0) : 𝟙_ SSet.{u} ⟶ NMarked.{u} Unit)) ≫ φ =
        fst _ _ ≫ lift (𝟙 _) (SSet.const (NMarked.pt 0)) ≫ φ := fun φ => by
    rw [← Category.assoc (fst _ _)]
    refine congrArg (· ≫ φ) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [whiskerLeft_fst, Category.assoc, lift_fst, Category.comp_id]
    · rw [whiskerLeft_snd, Category.assoc, lift_snd, comp_const, comp_const]
  have hk := (hg (nervePairArrow (MarkedFin.keepSteps.{u} ()))).trans
    (congrArg (fst _ _ ≫ ·) const_nervePairArrow_keepSteps)
  have hf := hg (nervePairArrow (MarkedFin.forgetSteps.{u} ()))
  have h₁₀ : e₁ ≫ (coCartesianArrows q).ι ≫ arrowEnd V 0 = G ≫ r := by
    simpa [edgeSides] using congrArg (· ≫ fst _ _) h₁
  have h₁q : e₁ ≫ (coCartesianArrows q).ι ≫ (ihom (Δ[1] : SSet.{u})).map q =
      curry (snd _ _ ≫ NDelta.cut 1) := by
    simpa [edgeSides] using congrArg (· ≫ snd _ _ ≫ fst _ _) h₁
  have h₂₀ : e₂ ≫ (coCartesianArrows q).ι ≫ arrowEnd V 0 = G ≫ r := by
    simpa using congrArg (· ≫ fst _ _) h₂
  have h₂₁ : e₂ ≫ (coCartesianArrows q).ι ≫ arrowEnd V 1 = SSet.const c := by
    simpa using congrArg (· ≫ snd _ _) h₂
  have hcut : G ≫ r ≫ q = NDelta.cut 1 := by
    rw [← Category.assoc, ← h₁₀, Category.assoc, Category.assoc, ← map_arrowEnd, reassoc_of% h₁q,
      curry_arrowEnd, lift_snd_assoc, Category.id_comp]
  have h₂q : e₂ ≫ (coCartesianArrows q).ι ≫ (ihom (Δ[1] : SSet.{u})).map q =
      lift (𝟙 (NDelta.{u} 1)) (SSet.const (NMarked.pt 0)) ≫
        nervePairArrow (MarkedFin.forgetSteps.{u} ()) := by
    refine NFin.arrows_ext_of_end_zero ?_ ?_ ?_
    · rw [Category.assoc, Category.assoc, map_arrowEnd, reassoc_of% h₂₀, hcut]
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_
        (congrArg (_ ≫ ·) (nervePairArrow_arrowEnd_zero (MarkedFin.forgetSteps.{u} ()))).symm
      exact (NMarked.cut_collapse.symm.trans (congrArg (· ≫ NMarked.collapse)
        (NMarked.const_addSteps.symm.trans (congrArg (_ ≫ ·) uncurry_addSteps))))
    · rw [Category.assoc, Category.assoc, map_arrowEnd, reassoc_of% h₂₁, const_comp, hc]
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (nervePairArrow_arrowEnd_one (MarkedFin.forgetSteps.{u} ()))).trans ?_)
      ext d x
      exact Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (funext fun i => i.elim0)
  obtain ⟨h, hb, ha, he⟩ := exists_lift (A := A) (K := 𝟙_ SSet.{u}) hM.isWeakEnrichment
    (SSet.const (NMarked.pt 0)) (SSet.const c) (fst _ _ ≫ G) (fst _ _ ≫ e₁) (fst _ _ ≫ e₂)
    (by rw [const_comp, const_comp, hc]; rfl)
    (by rw [hg, NMarked.const_addSteps, Category.assoc, hG])
    (by
      refine (Category.assoc _ _ _).trans ((congrArg (fst _ _ ≫ ·) h₁).trans ?_)
      refine Eq.trans ?_ (congrArg (fun φ => lift _ (lift φ _)) hk.symm)
      simp only [comp_lift, Category.assoc]
      rfl)
    (by
      refine Eq.trans ?_ (congrArg (fun φ => lift _ (lift φ _)) (hf.trans
        (congrArg (fst _ _ ≫ ·) h₂q.symm)).symm)
      simp only [edgeSides, comp_lift, Category.assoc, h₂₀, h₂₁, comp_const]
      rfl)
    fun k e he => hcart e he
  let k : (𝟙_ SSet.{u}) _⦋0⦌ := PUnit.unit
  refine ⟨h.app _ k, ?_, ?_, ?_⟩
  · exact (congrArg (fun φ => φ.app _ k) hb).trans (const_app_vertex _ _)
  · exact (congrArg (fun φ => φ.app _ k) ha).trans (const_app_vertex _ _)
  · rw [← const_comp, ← Category.id_comp (𝟙 (NDelta.{u} 1)), ← lift_whiskerLeft, Category.id_comp,
      Category.assoc, he]
    simp [comp_lift]

end leftModuleFamily

end InfinityCat
