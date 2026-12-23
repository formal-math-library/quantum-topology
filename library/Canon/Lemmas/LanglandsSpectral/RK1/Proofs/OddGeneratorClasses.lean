import Canon.Lemmas.DerivedGeometry.EtaleLift.SquareZeroShift
import Canon.Lemmas.DerivedGeometry.FlatDescent.ConerveModel
import Canon.Lemmas.DerivedGeometry.Postnikov.DiscreteModels
import Canon.Lemmas.LanglandsSpectral.LS.ModelLifts

/-!
# Classes out of `k ⊕ k[1]`

The algebra `k ⊕ k[1]` is semifree on one generator of degree one.  Classes of edges between the
animated algebras of connective dg algebras, the first of them semifree, are those of maps of dg
algebras.

## Main results

* `LanglandsSpectral.isSemifree_squareZeroShift_one`.
* `LanglandsSpectral.exists_resolvedClass_eq`.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat DerivedGeometry CommDGAlgCat
open SSet (hoObj)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsSpectral

/-- **`k ⊕ k[1]` is semifree** on one odd generator. -/
theorem isSemifree_squareZeroShift_one (k : Type u) [CommRing k] :
    IsSemifree (squareZeroShift k k k 1) := by
  classical
  let E := {e : PUnit.{u + 1} →₀ ℕ // ∀ i, Odd ((fun _ => 1) i : ℕ) → e i ≤ 1}
  refine ⟨PUnit.{u + 1}, inferInstance, fun _ => (TrivSqZeroExt.inr 1 : TrivSqZeroExt k k),
    fun _ => 1, fun _ => ⟨fun _ => rfl, fun h => absurd rfl h⟩, fun _ _ =>
      TrivSqZeroExt.inr_mul_inr k 1 1, ?_⟩
  let e₀ : E := ⟨0, fun _ _ => Nat.zero_le _⟩
  let e₁ : E := ⟨Finsupp.single PUnit.unit 1, fun _ _ => by simp⟩
  have h01 : ∀ e : E, e = e₀ ∨ e = e₁ := fun e => by
    rcases (Nat.le_one_iff_eq_zero_or_eq_one.1 (e.2 PUnit.unit odd_one)) with h | h
    · exact Or.inl (Subtype.ext (Finsupp.ext fun _ => h))
    · exact Or.inr (Subtype.ext (Finsupp.ext fun _ => by simpa [e₁] using h))
  let σ : Fin 2 ≃ E := Equiv.ofBijective ![e₀, e₁]
    ⟨fun a b hab => by
      have h := DFunLike.congr_fun (congrArg Subtype.val hab) PUnit.unit
      fin_cases a <;> fin_cases b <;> simp [e₀, e₁] at h ⊢,
    fun e => (h01 e).elim (fun h => ⟨0, h.symm⟩) fun h => ⟨1, h.symm⟩⟩
  let v : TrivSqZeroExt k k ≃ₗ[k] (Fin 2 → k) :=
    { toFun := fun x => ![x.fst, x.snd]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp
      invFun := fun f => TrivSqZeroExt.inl (f 0) + TrivSqZeroExt.inr (f 1)
      left_inv := fun x => TrivSqZeroExt.inl_fst_add_inr_snd_eq x
      right_inv := fun f => by ext i; fin_cases i <;> simp }
  suffices h : ∃ b : Module.Basis E k (TrivSqZeroExt k k),
      ∀ e, b e = orderedMonomial (fun _ => (TrivSqZeroExt.inr 1 : TrivSqZeroExt k k)) e.1 from h
  refine ⟨(Module.Basis.ofEquivFun v).reindex σ, fun e => ?_⟩
  obtain ⟨i, rfl⟩ := σ.surjective e
  rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.coe_ofEquivFun]
  fin_cases i
  · refine Eq.trans ?_ (show orderedMonomial (fun _ => (TrivSqZeroExt.inr 1 : TrivSqZeroExt k k))
      (0 : PUnit.{u + 1} →₀ ℕ) = 1 by simp [orderedMonomial]).symm
    change (TrivSqZeroExt.inl _ + TrivSqZeroExt.inr _ : TrivSqZeroExt k k) = _
    exact TrivSqZeroExt.ext (by simp) (by simp)
  · refine Eq.trans ?_ (show orderedMonomial (fun _ => (TrivSqZeroExt.inr 1 : TrivSqZeroExt k k))
      (Finsupp.single PUnit.unit 1) = TrivSqZeroExt.inr 1 by
        simp [orderedMonomial, Finsupp.support_single]).symm
    change (TrivSqZeroExt.inl _ + TrivSqZeroExt.inr _ : TrivSqZeroExt k k) = _
    exact TrivSqZeroExt.ext (by simp) (by simp)

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **Classes out of a semifree algebra are those of maps.** -/
theorem exists_resolvedClass_eq (hT : InfinityCat.IsEquivalence (toAnimated k))
    {A B : CommDGAlgCat.{u} k} (hA : IsSemifree A) (hB : ∀ i < 0, B.obj.deg i = ⊥)
    (c : hoObj (resolvedPoint A) ⟶ hoObj (resolvedPoint B)) :
    ∃ g : A ⟶ B, resolvedClass g = c := by
  have : SSet.Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) :=
    quasicategory_dgAlgebra k
  have : SSet.Quasicategory (DGAlgebra k) := this
  obtain ⟨f, rfl⟩ :=
    exists_modelledMap_eq hT (X := resolvedAlgebra A) (Y := resolvedAlgebra B) c
  have hA' : ∀ i < 0, A.obj.deg i = ⊥ := fun i hi => (Submodule.eq_bot_iff _).2 fun x hx =>
    eq_zero_of_isSemifree_of_neg hA i hi x hx
  let X := resolvedAlgebra A
  let A₀ : (semifreeAlgebras k).Obj := ⟨A, hA⟩
  let p : X.1 ⟶ A₀.1 := resolutionProj A
  have hp : IsHomologyBijective p := isHomologyBijective_of_surjective _
    (surjective_resolutionProj A fun i hi a ha => (Submodule.mem_bot k).1 (hA' i hi ▸ ha))
    (resolutionProj_exists_primitive A)
  have : IsIso (classOfHom (homOfMap (X := X) (Y := A₀) p)) :=
    (isInvertibleEdge_iff_isIso_class _).1 hp.isInvertibleEdge
  obtain ⟨s, -, r, hr₁, hr₀⟩ := hp.exists_rightInverse
  have hsp : classOfHom (homOfMap (X := A₀) (Y := X) s) ≫
      classOfHom (homOfMap (X := X) (Y := A₀) p) = 𝟙 _ := by
    rw [classOfHom_comp, (homMk_edgeOfHom_eq_iff _ _).2 ⟨r, hr₁, hr₀⟩, classOfHom,
      edgeOfHom_id]
    exact HomotopyCategory.homMk_id _
  have hps : classOfHom (homOfMap (X := X) (Y := X) (p ≫ s)) =
      classOfHom (homOfMap (X := X) (Y := X) (𝟙 X.1)) := by
    rw [homOfMap_comp, ← classOfHom_comp, homOfMap_id, classOfHom, classOfHom, classOfHom,
      edgeOfHom_id]
    refine (?_ : _ = 𝟙 _).trans (HomotopyCategory.homMk_id _).symm
    exact (cancel_mono (classOfHom (homOfMap (X := X) (Y := A₀) p))).1
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hsp).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm)))
  obtain ⟨H, h₀, h₁⟩ := exists_path_of_classOfHom_eq hps
  refine ⟨s ≫ f ≫ resolutionProj B, congrArg (hoToAnimated k).map ?_⟩
  let q : X.1 ⟶ B := f ≫ resolutionProj B
  have hmap : ∀ v, PathForms.map q ≫ PathForms.eval B v = PathForms.eval X.1 v ≫ q := fun v =>
    ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun y => PathForms.eval_map q v y))
  refine classOfHom_eq_of_path_over (q := resolutionProj B)
    (surjective_resolutionProj B fun i hi a ha => (Submodule.mem_bot k).1 (hB i hi ▸ ha))
    (resolutionProj_exists_primitive B) (H ≫ PathForms.map q) ?_ ?_
  · rw [Category.assoc, hmap, ← Category.assoc, h₀, resolutionMap_proj]
    simp only [Category.assoc, q, p]
  · rw [Category.assoc, hmap, ← Category.assoc, h₁, Category.id_comp]

end LanglandsSpectral

end
