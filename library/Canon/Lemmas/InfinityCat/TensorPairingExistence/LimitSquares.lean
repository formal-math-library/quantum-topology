import Canon.Lemmas.InfinityCat.CartesianEdgeDual
import Canon.Lemmas.InfinityCat.TensorPairingExistence.Family
import Canon.Lemmas.FurtherNotions.ModuleTensor.UnmarkedEdges

/-!
# The families of the pairing as limits

Along maps of sets that send no point to the marked one, no object of `q` acts on a module.  So an
edge of the module over a coCartesian edge of `q` is coCartesian exactly when it is the upper side
of a limit square relative to the marked sets.  The families `(c, A, …, A, N, m)`, which are limits
by definition, are therefore given by natural coCartesian edges, and so they exist.

## Main results

* `InfinityCat.hasLimitSquares_iff`
* `InfinityCat.isLimitFamily_iff`
* `InfinityCat.pairingPairs.exists_isLimitFamily`
* `InfinityCat.IsLimitFamily.isCoCartesianEdge`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {K V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  {A : (algebraObjects (associativeMonoidal q)) _⦋0⦌}

/-- **Over maps that send no point to the marked one, limit squares with coCartesian lower side are
natural coCartesian edges.** -/
theorem hasLimitSquares_iff (h : IsCommutativeModule q s r) {F G : K ⟶ M}
    {φ : K ⟶ (ihom (Δ[1] : SSet.{u})).obj (NMarked.{u} Unit)}
    {e : K ⟶ (ihom (Δ[1] : SSet.{u})).obj V}
    (hφ : ∀ (k : K _⦋0⦌) (m n : ℕ) (f : (MarkedFin.of m : MarkedFin.{u} Unit) ⟶ MarkedFin.of n),
      ihomEdge (φ.app _ k) = (nerve.edgeMk f).edge → ∀ i, f i ≠ MarkedPos.marked ())
    (he : ∀ k : K _⦋0⦌, IsCoCartesianEdge q (ihomEdge (e.app _ k))) :
    HasLimitSquares h F G φ e ↔ HasCoCartesianEdges s r F G φ e := by
  refine exists_congr fun ε => and_congr_left fun ⟨_, _, hs, hr⟩ => forall_congr' fun k => ?_
  have hu : FurtherNotions.IsUnmarkedEdge (s.app _ (ihomEdge (ε.app _ k))) := by
    rw [← ihomEdge_ihomMap, ← NatTrans.comp_app_apply, hs]
    exact hφ k _ _ (ComposableArrows.hom (C := MarkedFin.{u} Unit) (ihomEdge (φ.app _ k)))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  have hq : IsCoCartesianEdge q (r.app _ (ihomEdge (ε.app _ k))) := by
    rw [← ihomEdge_ihomMap, ← NatTrans.comp_app_apply, hr]
    exact he k
  exact (isCartesianEdge_iff_isCoCartesianEdge_op _).symm.trans
    ⟨fun hε => FurtherNotions.isCoCartesianEdge_of_isCartesianEdge h hε hu hq,
      fun hε => FurtherNotions.isCartesianEdge_toAlgebraOver h hε hu⟩

/-- **The families `(c, A, …, A, N, m)` are the starts of natural coCartesian edges** to `m`, which
forget the left module and then the steps. -/
theorem isLimitFamily_iff (h : IsCommutativeModule q s r) {N : K ⟶ algebraModules q A} {m : K ⟶ M}
    {t : K ⟶ NMarked.{u} (Fin 2)} {F : NDelta.{u} 1 ⊗ K ⟶ M} :
    IsLimitFamily h N m t F ↔ ∃ G : NDelta.{u} 1 ⊗ K ⟶ M,
      HasCoCartesianEdges s r F G
          ((NDelta.{u} 1 ◁ t) ≫
            nervePairArrow (Functor.whiskerLeft (MarkedFin.addSteps 0) MarkedFin.forgetPromoted))
          ((NDelta.{u} 1 ◁ N) ≫ algebraModules.markedEdge q A) ∧
        HasCoCartesianEdges s r G (snd _ _ ≫ m)
          ((NDelta.{u} 1 ◁ t) ≫ nervePairArrow MarkedFin.forgetStepsRight)
          ((NDelta.{u} 1 ◁ N) ≫ algebraModules.coefficientEdge q A) :=
  exists_congr fun _ => and_congr
    (hasLimitSquares_iff h
      (fun _ => pairingPairs.ne_marked_of_app pairingPairs.forgetPromoted_ne_marked _)
      fun _ => (algebraModules.isCoCartesianEdge_edges q A _).1)
    (hasLimitSquares_iff h
      (fun _ => pairingPairs.ne_marked_of_app pairingPairs.forgetStepsRight_ne_marked _)
      fun _ => (algebraModules.isCoCartesianEdge_edges q A _).2)

variable (A) in
/-- **The families `(c, A, …, A, N, m)` exist.** -/
theorem pairingPairs.exists_isLimitFamily (h : IsCommutativeModule q s r) :
    ∃ F, IsLimitFamily h (module q s r A) (object q s r A) (set q s r A) F := by
  have : Quasicategory (NDelta.{u} 1 ⊗ NMarked.{u} (Fin 2) : SSet.{u}) :=
    @quasicategory_tensorObj _ _
      (inferInstanceAs (Quasicategory (nerve (DeltaN.{u} 1)ᵒᵖ)))
      (inferInstanceAs (Quasicategory (nerve (MarkedFin.{u} (Fin 2)))))
  let τ : NDelta.{u} 1 ⊗ pairingPairs q s r A ⟶ NDelta.{u} 1 ⊗ NMarked.{u} (Fin 2) :=
    NDelta.{u} 1 ◁ set q s r A
  let g₁ : NDelta.{u} 1 ⊗ NMarked.{u} (Fin 2) ⟶ (ihom (Δ[1] : SSet.{u})).obj (NMarked.{u} Unit) :=
    nervePairArrow (Functor.whiskerLeft (MarkedFin.addSteps 0) MarkedFin.forgetPromoted)
  let g₂ : NDelta.{u} 1 ⊗ NMarked.{u} (Fin 2) ⟶ (ihom (Δ[1] : SSet.{u})).obj (NMarked.{u} Unit) :=
    nervePairArrow MarkedFin.forgetStepsRight
  have hn : (NDelta.{u} 1 ◁ module q s r A) ≫ (NDelta.{u} 1 ◁
      leftModuleFamily.toBase q (selfModule.toBase q) (selfModule.toAlgebra q) A) =
        τ ≫ (NDelta.{u} 1 ◁ NMarked.relabel NMarked.keepFst) := by
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, module_toBase]
  obtain ⟨hq₂, h₂₀, h₂₁⟩ := algebraModules.coefficientEdge_sides q A
  -- add the steps to the object
  obtain ⟨G, hG⟩ := h.exists_hasCoCartesianEdges (g := g₂)
    (ne_marked_of_app forgetStepsRight_ne_marked) τ
    ((NDelta.{u} 1 ◁ module q s r A) ≫ algebraModules.coefficientEdge q A)
    (snd _ _ ≫ object q s r A)
    (by
      rw [Category.assoc, hq₂]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn).trans
        ((Category.assoc _ _ _).trans
          (congrArg (τ ≫ ·) (forgetStepsRight_collapse _ (by simp [NMarked.keepFst]))))))
    (fun k => (algebraModules.isCoCartesianEdge_edges q A _).2)
    (by
      rw [Category.assoc, (object_comp q s r A).1]
      exact ((congrArg (τ ≫ ·) ((nervePairArrow_arrowEnd_one _).trans (nervePairMap_fst _))).trans
        (whiskerLeft_snd_assoc _ _ _)).symm)
    (by
      rw [Category.assoc, (object_comp q s r A).2, Category.assoc, h₂₁]
      exact (whiskerLeft_snd_assoc _ _ _).symm)
  -- add the left module
  obtain ⟨F, hF⟩ := h.exists_hasCoCartesianEdges (g := g₁)
    (ne_marked_of_app forgetPromoted_ne_marked) τ
    ((NDelta.{u} 1 ◁ module q s r A) ≫ algebraModules.markedEdge q A) G
    (by
      rw [Category.assoc, algebraModules.markedEdge_map]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) hn).trans (Category.assoc _ _ _)))).trans ((Category.assoc _ _ _).trans
          (congrArg (τ ≫ ·) forgetPromoted_collapse.symm))))
    (fun k => (algebraModules.isCoCartesianEdge_edges q A _).1)
    (by
      rw [hG.comp_base.1, Category.assoc]
      exact congrArg (τ ≫ ·)
        ((nervePairArrow_arrowEnd_zero _).trans (nervePairArrow_arrowEnd_one _).symm))
    (by rw [hG.comp_algebra.1, Category.assoc, h₂₀, Category.assoc])
  exact ⟨F, (isLimitFamily_iff h).2 ⟨G, hF, hG⟩⟩

/-- **Along an edge with coCartesian left module and coCartesian object, the family
`(c, A, …, A, N, m)` is coCartesian.** -/
theorem IsLimitFamily.isCoCartesianEdge (h : IsCommutativeModule q s r)
    {N : K ⟶ algebraModules q A} {m : K ⟶ M} {t : K ⟶ NMarked.{u} (Fin 2)}
    {F : NDelta.{u} 1 ⊗ K ⟶ M} (hF : IsLimitFamily h N m t F) (w : Δ[1] ⟶ NDelta.{u} 1 ⊗ K)
    (hN : IsCoCartesianEdge (selfModule.toBase q) (SSet.yonedaEquiv
      (w ≫ (NDelta.{u} 1 ◁ N) ≫ algebraModules.evaluation q A ≫ fst _ _)))
    (hm : IsCoCartesianEdge s (SSet.yonedaEquiv (w ≫ snd _ _ ≫ m))) :
    IsCoCartesianEdge s (SSet.yonedaEquiv (w ≫ F)) := by
  have hq := h.isSymmetricMonoidal.isCoCartesianFibration
  have : Quasicategory (nerve (DeltaN.{u} 1)ᵒᵖ ⊗ nerve (MarkedFin.{u} (Fin 2)) : SSet.{u}) :=
    @quasicategory_tensorObj _ _
      (inferInstanceAs (Quasicategory (nerve (DeltaN.{u} 1)ᵒᵖ)))
      (inferInstanceAs (Quasicategory (nerve (MarkedFin.{u} (Fin 2)))))
  obtain ⟨-, h₂₀, -⟩ := algebraModules.coefficientEdge_sides q A
  obtain ⟨G, hFG, hG⟩ := (isLimitFamily_iff h).1 hF
  refine hFG.isCoCartesianEdge_start h
    (pairingPairs.ne_marked_of_app pairingPairs.forgetPromoted_ne_marked) w ?_
    (hG.isCoCartesianEdge_start h
      (pairingPairs.ne_marked_of_app pairingPairs.forgetStepsRight_ne_marked) w ?_ hm)
  · have := (selfModule.isCoCartesianEdge_toBase_iff hq _).1 hN
    rw [← SSet.yonedaEquiv_comp] at this
    simpa only [algebraModules.markedEdge, Category.assoc] using this
  · have := selfModule.isCoCartesianEdge_toAlgebra hq hN
    rw [← SSet.yonedaEquiv_comp] at this
    rw [Category.assoc, h₂₀, algebraModules.markedEdge]
    simp only [Category.assoc] at this ⊢
    exact this

end InfinityCat
