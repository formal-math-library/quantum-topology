import Canon.Lemmas.InfinityCat.ModuleUnit.SelfDomain
import Canon.Lemmas.InfinityCat.TensorPairingExistence.PairingData

/-!
# The families of the pairing along edges

A family of edges of a simplicial set is a homotopy between its ends.  Along an edge of pairs
on which the left module in `q` is coCartesian over the marked sets and the object of the module
is coCartesian, the family `(c, A, …, A, N, m)` is coCartesian (Lurie, *Higher algebra*,
Definition 4.5.1.3: it is read off its image in `q` and the ends of its edges).

## Main definitions and results

* `InfinityCat.arrowHomotopy`
* `InfinityCat.hasCoCartesianEdges_iff`
* `InfinityCat.leftModuleFamily.isCoCartesianEdge_evaluation_fst`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed

namespace InfinityCat

variable {K L X Y : SSet.{u}}

/-- A family of edges as a homotopy between its ends. -/
noncomputable def arrowHomotopy (y : K ⟶ (ihom (Δ[1] : SSet.{u})).obj X) : K ⊗ Δ[1] ⟶ X :=
  lift (snd _ _) (fst _ _) ≫ uncurry y

/-- The homotopy of a family is natural in the parameters. -/
theorem whiskerRight_arrowHomotopy (w : L ⟶ K) (y : K ⟶ (ihom (Δ[1] : SSet.{u})).obj X) :
    w ▷ Δ[1] ≫ arrowHomotopy y = arrowHomotopy (w ≫ y) := by
  rw [arrowHomotopy, arrowHomotopy, uncurry_natural_left, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ uncurry y) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp

/-- The homotopy of a family is natural in the values. -/
theorem arrowHomotopy_comp (y : K ⟶ (ihom (Δ[1] : SSet.{u})).obj X) (f : X ⟶ Y) :
    arrowHomotopy y ≫ f = arrowHomotopy (y ≫ (ihom (Δ[1] : SSet.{u})).map f) := by
  rw [arrowHomotopy, arrowHomotopy, uncurry_natural_right, Category.assoc]

/-- The homotopy of a family starts at its starts. -/
theorem ι₀_arrowHomotopy (y : K ⟶ (ihom (Δ[1] : SSet.{u})).obj X) :
    ι₀ ≫ arrowHomotopy y = y ≫ arrowEnd X 0 := by
  rw [arrowHomotopy, ← lift_const_uncurry y 0, ← Category.assoc]
  refine congrArg (· ≫ uncurry y) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp

/-- The homotopy of a family ends at its ends. -/
theorem ι₁_arrowHomotopy (y : K ⟶ (ihom (Δ[1] : SSet.{u})).obj X) :
    ι₁ ≫ arrowHomotopy y = y ≫ arrowEnd X 1 := by
  rw [arrowHomotopy, ← lift_const_uncurry y 1, ← Category.assoc]
  refine congrArg (· ≫ uncurry y) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp

/-- A component of the homotopy of a family is its edge. -/
theorem yonedaEquiv_arrowHomotopy (y : K ⟶ (ihom (Δ[1] : SSet.{u})).obj X) (k : K _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ arrowHomotopy y) =
      ihomEdge (y.app _ k) := by
  rw [ihomEdge_app, arrowHomotopy, ← Category.assoc, comp_lift, lift_snd, lift_fst]

/-- A homotopy comes from the family of its components. -/
theorem curry_arrowHomotopy (y : K ⟶ (ihom (Δ[1] : SSet.{u})).obj X) :
    curry (lift (snd _ _) (fst _ _) ≫ arrowHomotopy y) = y := by
  rw [arrowHomotopy, ← Category.assoc, comp_lift, lift_snd, lift_fst, lift_fst_snd,
    Category.id_comp, curry_uncurry]

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  {A : (algebraObjects (associativeMonoidal q)) _⦋0⦌}

/-- The family of a left module sends the inclusions of intervals keeping the last vertex to
coCartesian edges. -/
theorem leftModuleFamily.isCoCartesianEdge_evaluation_fst
    (k : (leftModuleFamily q s r A : SSet.{u}) _⦋0⦌) {e : (NDelta.{u} 1) _⦋1⦌}
    (he : NDelta.IsLastVertexEdge e) :
    IsCoCartesianEdge s
      ((leftModuleFamily.evaluation q s r A ≫ fst _ _).app _
        (e, (leftModuleFamily q s r A : SSet.{u}).σ 0 k)) := by
  have h := ((vertex_mem_fullSubcomplex_iff _).1 k.2).2 e he
  rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, ← MonoidalClosed.curry_uncurry
    (leftModuleData.sections q s r A)] at h
  simp only [MonoidalClosed.uncurry_curry, NatTrans.comp_app_apply, lift_id_const_app_one] at h
  rw [leftModuleFamily.evaluation, Category.assoc, lift_fst]
  exact h

/-- Natural coCartesian edges are a homotopy with coCartesian components. -/
theorem hasCoCartesianEdges_iff {F G : K ⟶ M}
    {φ : K ⟶ (ihom (Δ[1] : SSet.{u})).obj (NMarked.{u} Unit)}
    {e : K ⟶ (ihom (Δ[1] : SSet.{u})).obj V} :
    HasCoCartesianEdges s r F G φ e ↔ ∃ H : K ⊗ Δ[1] ⟶ M,
      (∀ k, IsCoCartesianEdge s (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H))) ∧
        ι₀ ≫ H = F ∧ ι₁ ≫ H = G ∧ H ≫ s = arrowHomotopy φ ∧ H ≫ r = arrowHomotopy e := by
  constructor
  · rintro ⟨ε, hε, rfl, rfl, rfl, rfl⟩
    exact ⟨arrowHomotopy ε, fun k => (yonedaEquiv_arrowHomotopy ε k).symm ▸ hε k,
      ι₀_arrowHomotopy _, ι₁_arrowHomotopy _, arrowHomotopy_comp _ _, arrowHomotopy_comp _ _⟩
  · rintro ⟨H, hH, rfl, rfl, hs, hr⟩
    obtain ⟨ε, rfl⟩ : ∃ ε : K ⟶ (ihom (Δ[1] : SSet.{u})).obj M, arrowHomotopy ε = H :=
      ⟨curry (lift (snd _ _) (fst _ _) ≫ H), by
        rw [arrowHomotopy, uncurry_curry, ← Category.assoc, comp_lift, lift_snd, lift_fst,
          lift_fst_snd, Category.id_comp]⟩
    refine ⟨ε, fun k => yonedaEquiv_arrowHomotopy ε k ▸ hH k, (ι₀_arrowHomotopy ε).symm,
      (ι₁_arrowHomotopy ε).symm, ?_, ?_⟩
    · rw [← curry_arrowHomotopy (ε ≫ _), ← arrowHomotopy_comp, hs, curry_arrowHomotopy]
    · rw [← curry_arrowHomotopy (ε ≫ _), ← arrowHomotopy_comp, hr, curry_arrowHomotopy]

/-- Along an edge of parameters, the start of natural coCartesian edges that send no point to the
marked one is coCartesian if its image in `q` and the end are. -/
theorem HasCoCartesianEdges.isCoCartesianEdge_start {W K : SSet.{u}} [Quasicategory W]
    (h : IsCommutativeModule q s r) {g : W ⟶ (ihom (Δ[1] : SSet.{u})).obj (NMarked.{u} Unit)}
    (hg : ∀ (w : W _⦋0⦌) (m n : ℕ) (f : (MarkedFin.of m : MarkedFin.{u} Unit) ⟶ MarkedFin.of n),
      ihomEdge (g.app _ w) = (nerve.edgeMk f).edge → ∀ i, f i ≠ MarkedPos.marked ())
    {τ : K ⟶ W} {F G : K ⟶ M} {e : K ⟶ (ihom (Δ[1] : SSet.{u})).obj V}
    (hFG : HasCoCartesianEdges s r F G (τ ≫ g) e) (w : Δ[1] ⟶ K)
    (h₀ : IsCoCartesianEdge q (SSet.yonedaEquiv (w ≫ e ≫ arrowEnd V 0)))
    (h₁ : IsCoCartesianEdge s (SSet.yonedaEquiv (w ≫ G))) :
    IsCoCartesianEdge s (SSet.yonedaEquiv (w ≫ F)) := by
  obtain ⟨ε, hε, rfl, rfl, hs, rfl⟩ := hFG
  rw [← Category.assoc]
  refine h.isCoCartesianEdge_start hg (w ≫ τ) (w ≫ ε) ?_ (fun x => hε _) ?_ ?_
  · rw [Category.assoc, hs, Category.assoc]
  · rwa [Category.assoc, map_arrowEnd] at h₀
  · rwa [Category.assoc]

end InfinityCat
