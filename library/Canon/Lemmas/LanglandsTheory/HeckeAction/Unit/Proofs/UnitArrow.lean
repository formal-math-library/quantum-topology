import Canon.Lemmas.DerivedGeometry.PerfectStacks.LineBundleDual
import Canon.Lemmas.DerivedGeometry.SmoothDescent.Bridge
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.InfinityCat.CoCartesianFamiliesFibration
import Canon.Lemmas.InfinityCat.RestrictionDescent
import Canon.Lemmas.InfinityCat.MarkedDescent.Homotopy
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.TensorOfUnit
import Canon.Lemmas.InfinityCat.UnitVertexObject
import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.IdempotentSheaf
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.InsertionUnit

/-!
# The arrow of a sheaf with the class one

A sheaf with the class one is a unit, so it is the end of a coCartesian edge from the empty tuple.
As a family on the dg points this is an arrow from the empty tuple to the family of the sheaf, all
edges coCartesian.  The dg points may be replaced by an isomorphic space over the algebras.

## Main results

* `LanglandsTheory.exists_unitArrow_of_sheafClass_eq_one`, `LanglandsTheory.exists_unitArrow`
* `LanglandsTheory.exists_sheaf_eq_map`: a family of modules over one point as a sheaf.
* `LanglandsTheory.sheafClass_eq_one_of_idempotent_values`: the criterion for the class one.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsTheory

/-- **An arrow of coCartesian sections with coCartesian components has all edges coCartesian.** -/
theorem isCoCartesianEdge_uncurry_of_components {A B T X : SSet.{u}} [Quasicategory B]
    {q : X ⟶ B} (hq : InnerFibration q) {g : A ⊗ T ⟶ B}
    (f : (Δ[1] : SSet.{u}) ⟶ (coCartesianSections q g : SSet.{u}))
    (hf : ∀ a : A _⦋0⦌, IsCoCartesianEdge q
      ((MonoidalClosed.uncurry (f ≫ (coCartesianSections q g).ι ≫ fst _ _)).app (op ⦋1⦌)
        (A.σ 0 a, stdSimplex.objEquiv.symm (𝟙 _))))
    (z : (A ⊗ Δ[1] : SSet.{u}) _⦋1⦌) :
    IsCoCartesianEdge q
      ((MonoidalClosed.uncurry (f ≫ (coCartesianSections q g).ι ≫ fst _ _)).app _ z) := by
  obtain ⟨a, s⟩ := z
  have hflat : ∀ w : (Δ[1] : SSet.{u}) _⦋0⦌, IsCoCartesianEdge q
      ((MonoidalClosed.uncurry (f ≫ (coCartesianSections q g).ι ≫ fst _ _)).app _
        (a, (Δ[1] : SSet.{u}).σ 0 w)) :=
    isCoCartesianEdge_uncurry_coCartesianSections f a
  set F := MonoidalClosed.uncurry (f ≫ (coCartesianSections q g).ι ≫ fst _ _)
  let e : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  obtain rfl | ⟨w, rfl⟩ : s = e ∨ ∃ w, s = (Δ[1] : SSet.{u}).σ 0 w := by
    obtain ⟨φ, rfl⟩ := stdSimplex.objEquiv.symm.surjective s
    have h := φ.toOrderHom.monotone (Fin.zero_le 1)
    by_cases hφ : φ.toOrderHom 0 = φ.toOrderHom 1
    · refine Or.inr ⟨stdSimplex.obj₀Equiv.symm (φ.toOrderHom 0),
        SSet.stdSimplex.ext (n := 1) (d := 1) _ _ fun i => ?_⟩
      fin_cases i
      · rfl
      · exact hφ.symm
    · refine Or.inl (SSet.stdSimplex.ext (n := 1) (d := 1) _ _ fun i => ?_)
      obtain ⟨h₀, h₁⟩ := (show ∀ a b : Fin 2, a ≤ b → ¬ a = b → a = 0 ∧ b = 1 by decide) _ _ h hφ
      fin_cases i
      · exact h₀
      · exact h₁
  · let t : (A ⊗ Δ[1] : SSet.{u}) _⦋2⦌ := (A.σ 0 a, (Δ[1] : SSet.{u}).σ 1 e)
    have h₁ : X.δ 1 (F.app _ t) = F.app _ (a, e) := by
      rw [← δ_naturality_apply]
      refine congrArg (F.app _) (Prod.ext ?_ ?_)
      · exact ConcreteCategory.congr_hom
          (SimplicialObject.δ_comp_σ_succ A (i := (0 : Fin 2))) a
      · exact ConcreteCategory.congr_hom
          (SimplicialObject.δ_comp_σ_self (Δ[1] : SSet.{u}) (i := (1 : Fin 2))) e
    rw [← h₁]
    refine IsCoCartesianEdge.long_of_triangle hq _ ?_ ?_
    · rw [← δ_naturality_apply]
      refine (congrArg (fun z => IsCoCartesianEdge q (F.app _ z)) (Prod.ext ?_ ?_)).mpr
        (hf (A.δ 1 a))
      · exact ConcreteCategory.congr_hom
          (SimplicialObject.δ_comp_σ_of_gt A (i := (1 : Fin 2)) (j := (0 : Fin 1))
            Nat.zero_lt_one) a
      · exact ConcreteCategory.congr_hom
          (SimplicialObject.δ_comp_σ_succ (Δ[1] : SSet.{u}) (i := (1 : Fin 2))) e
    · rw [← δ_naturality_apply]
      refine (congrArg (fun z => IsCoCartesianEdge q (F.app _ z)) (Prod.ext ?_ ?_)).mpr
        (hflat ((Δ[1] : SSet.{u}).δ 0 e))
      · exact ConcreteCategory.congr_hom
          (SimplicialObject.δ_comp_σ_self A (i := (0 : Fin 2))) a
      · exact ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_of_le (Δ[1] : SSet.{u})
          (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl) e
  · exact hflat w

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] DivisionRing.toRatAlgebra

/-- **A sheaf with the class one receives an arrow from the empty tuple** on the dg points. -/
theorem exists_unitArrow_of_sheafClass_eq_one {Y : Prestack k}
    (x : (QCoh Y : SSet.{u + 1}) _⦋0⦌) (h : sheafClass x = 1) :
    ∃ Θ : Δ[1] ⊗ (dgPoints Y : SSet.{u + 1}) ⟶ moduleFamily k,
      Θ ≫ moduleFamilyProj k =
          lift (snd _ _ ≫ dgPoints.algebra Y) (fst _ _ ≫ InsertionData.emptyToOne) ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 _) ≫ Θ =
          (homVertexEquiv _ _).symm x.1.1.1 ∧
      ∀ e, IsCoCartesianEdge (moduleFamilyProj k) (Θ.app (op ⦋1⦌) e) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have hC := isSymmetricMonoidal_qcohProj hq Y
  have hi : InnerFibration (qcohProj Y) := hC.isCoCartesianFibration.1
  have : Quasicategory (QCoh Y : SSet.{u + 1}) := quasicategory_fibre (qcohProj Y) _
  let C := PerfectStacks.qcohTensorCategory Y (isSymmetricMonoidal_qcoh Y)
  have hO : sheafClass (structureSheaf Y) = 1 := CategoryTheory.toSkeleton_eq_toSkeleton_iff.2
    (InfinityCat.Operators.nonempty_iso_unit_of_isTensorOf (C := C)
      ((congrArg (fun y => InfinityCat.IsTensorOf (qcohProj Y) y (structureSheaf Y).1)
        (funext fun i : Fin 0 => i.elim0)).mp
        ((isUnitVertex_structureSheaf Y).isTensorOf_const hC.isCoCartesianFibration 0))
      (InfinityCat.Operators.underlyingColour (C := C) (structureSheaf Y)).2)
  obtain ⟨i⟩ := sheafClass_eq_iff.1 (h.trans hO.symm)
  obtain ⟨f, hf⟩ := TwoCells.exists_homMk_eq (E := (QCoh Y : SSet.{u + 1})) i.hom
  have hfi : IsInvertibleEdge f :=
    (isInvertibleEdge_iff_isIso_class f).2 (by rw [hf]; exact i.isIso_hom)
  obtain ⟨e, hep, hec, he₀⟩ :=
    IsUnitVertex.of_isInvertibleEdge hi (isUnitVertex_structureSheaf Y) hfi
  let E := SSet.yonedaEquiv.symm e
  let F := MonoidalClosed.uncurry (E ≫ (QCohTensor Y).ι ≫ fst _ _)
  have hF : F ≫ moduleFamilyProj k = lift (fst _ _ ≫ dgPoints.algebra Y)
      (snd _ _ ≫ InsertionData.emptyToOne) := by
    refine (uncurry_coCartesianSections_comp E).trans ?_
    have hsnd : E ≫ (QCohTensor Y).ι ≫ snd _ _ = InsertionData.emptyToOne := by
      refine (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm ?_)
      exact hep.trans (congrArg ComposableArrows.mk₁ (funext fun i => i.elim0))
    change (dgPoints Y : SSet.{u + 1}) ◁ (E ≫ (QCohTensor Y).ι ≫ snd _ _) ≫ _ = _
    rw [hsnd]
    ext d z <;> rfl
  have hcomp : ∀ y, IsCoCartesianEdge (moduleFamilyProj k)
      (F.app (op ⦋1⦌) ((dgPoints Y : SSet.{u + 1}).σ 0 y, stdSimplex.objEquiv.symm (𝟙 _))) :=
    fun y => by
    refine (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) ?_).mpr
      ((hq.1.isCoCartesianEdge_familiesProj_iff e).1 hec y)
    have hFE : F = (dgPoints Y : SSet.{u + 1}) ◁ E ≫ familiesMap (moduleFamilyProj k)
        (dgPoints.algebra Y ▷ NFin.{u + 1}) := MonoidalClosed.uncurry_natural_left _ _
    rw [hFE]
    refine (NatTrans.comp_app_apply _ _ _ _).trans ?_
    exact congrArg ((familiesMap (moduleFamilyProj k) _).app _)
      (Prod.ext rfl ((SSet.yonedaEquiv_symm_app_objEquiv_symm e (𝟙 _)).trans
        (ConcreteCategory.congr_hom ((QCohTensor Y : SSet.{u + 1}).map_id _) e)))
  refine ⟨(β_ _ _).hom ≫ F, ?_, ?_, fun z => ?_⟩
  · rw [Category.assoc, hF, comp_lift]
    simp
  · rw [← Category.assoc, lift_braiding_hom]
    refine (homVertexEquiv_symm_app_eq_lift_comp_uncurry _ _).symm.trans ?_
    have hE : E.app _ (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) = x.1 := ?_
    · exact congrArg (fun v : (QCohTensor Y : SSet.{u + 1}) _⦋0⦌ =>
        (homVertexEquiv _ _).symm v.1.1) hE
    refine Eq.trans ?_ he₀
    refine (SSet.yonedaEquiv_symm_app_objEquiv_symm e _).trans ?_
    refine congrArg (fun g : ⦋0⦌ ⟶ ⦋1⦌ => (QCohTensor Y : SSet.{u + 1}).map g.op e) ?_
    ext i
    fin_cases i
    rfl
  · exact isCoCartesianEdge_uncurry_of_components hq.1.1 E hcomp _

/-- **The arrow of a unit on a space isomorphic to dg points**, from the class one. -/
theorem exists_unitArrow {Y : Prestack k} {T : SSet.{u + 1}}
    (ψ : (dgPoints Y : SSet.{u + 1}) ≅ T) {β : T ⟶ DGAlgebra k}
    (hψ : ψ.hom ≫ β = dgPoints.algebra Y) {V : T ⟶ moduleFamily k}
    (x : (QCoh Y : SSet.{u + 1}) _⦋0⦌) (hx : (homVertexEquiv _ _).symm x.1.1.1 = ψ.hom ≫ V)
    (h : sheafClass x = 1) :
    ∃ Θ : Δ[1] ⊗ T ⟶ moduleFamily k,
      Θ ≫ moduleFamilyProj k = lift (snd _ _ ≫ β) (fst _ _ ≫ InsertionData.emptyToOne) ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 _) ≫ Θ = V ∧
      ∀ e, IsCoCartesianEdge (moduleFamilyProj k) (Θ.app (op ⦋1⦌) e) := by
  obtain ⟨Θ, hΘ, hΘ₁, hΘc⟩ := exists_unitArrow_of_sheafClass_eq_one x h
  refine ⟨(Δ[1] : SSet.{u + 1}) ◁ ψ.inv ≫ Θ, ?_, ?_, fun e => hΘc _⟩
  · rw [Category.assoc, hΘ, comp_lift, whiskerLeft_snd_assoc, whiskerLeft_fst_assoc, ← hψ,
      Iso.inv_hom_id_assoc]
  · rw [← Category.assoc, lift_whiskerLeft, Category.id_comp]
    calc _ = ψ.inv ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 _) ≫ Θ := by
          rw [← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
      _ = V := by rw [hΘ₁, hx, Iso.inv_hom_id_assoc]

/-- **A family of modules over one point with all edges coCartesian is a sheaf** on dg points. -/
theorem exists_sheaf_eq_map {Y : Prestack k} {T : SSet.{u + 1}}
    (ψ : (dgPoints Y : SSet.{u + 1}) ⟶ T) {β : T ⟶ DGAlgebra k}
    (hψ : ψ ≫ β = dgPoints.algebra Y) {V : T ⟶ moduleFamily k}
    (hV : V ≫ moduleFamilyProj k = lift β (SSet.const InsertionData.onePoint))
    (hVc : ∀ e, IsCoCartesianEdge (moduleFamilyProj k) (V.app (op ⦋1⦌) e)) :
    ∃ x : (QCoh Y : SSet.{u + 1}) _⦋0⦌, (homVertexEquiv _ _).symm x.1.1.1 = ψ ≫ V := by
  have h₁ : (ψ ≫ V) ≫ moduleFamilyToAlgebra k = dgPoints.algebra Y := by
    have h := hV =≫ fst _ _
    rw [Category.assoc, moduleFamilyProj, lift_fst, lift_fst] at h
    rw [Category.assoc, h, hψ]
  have h₂ : (ψ ≫ V) ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := by
    have h := hV =≫ snd _ _
    rw [Category.assoc, moduleFamilyProj, lift_snd, lift_snd] at h
    rw [Category.assoc, h, SSet.comp_const]
    rfl
  exact ⟨⟨⟨_, vertex_mem_QCohTensor Y (ψ ≫ V) _ h₁ h₂ fun e => hVc _⟩,
    (InfinityCat.vertex_mem_fibre_iff _ _ _).2 rfl⟩, Equiv.symm_apply_apply _ _⟩

/-- **An idempotent sheaf with the values of the structure sheaf has the class one.** -/
theorem sheafClass_eq_one_of_idempotent_values {Y : Prestack k}
    (x : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (hx : ∀ y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌,
      Nonempty (hoObj ((InfinityCat.underlyingMap (evaluation Y y)
          (evaluation_proj Y y)).app _ x) ≅
        hoObj ((InfinityCat.underlyingMap (evaluation Y y)
          (evaluation_proj Y y)).app _ (structureSheaf Y))))
    (h : sheafClass x * sheafClass x = sheafClass x) : sheafClass x = 1 := by
  have := quasicategory_dgPoints Y
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  refine sheafClass_eq_one_of_idempotent (j := 𝟙 _)
    (isEquivalence_coCartesianSectionsRestrict_of_descends hq.1 _ _
      fun _ => MarkedPair.descends_id hq.1.1 _) hx h

end LanglandsTheory

end
