import Canon.Lemmas.InfinityCat.Filtered.CylinderSolvable
import Canon.Lemmas.InfinityCat.Filtered.LexElements
import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.Lemmas.SSet.CoconeSpaceAltSlice

/-!
# Cones on finite diagrams and filtered colimits

The opposite of a quasicategory `L` is filtered exactly when every finite diagram in `L` has a
cone. If every finite diagram in the stages of a filtered family of left fibrations with colimit
`L` has a cone, so has every finite diagram in `L`, as it comes from a stage.

## Main results

* `SSet.isCardinalFiltered_op_of_cones`: cones give filteredness of the opposite.
* `SSet.exists_cone_of_isCardinalFiltered_op`: the converse.
* `SSet.Eventual.exists_cone_of_stages`: the closure under filtered colimits.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open InfinityCat

namespace SSet

attribute [local instance] opFunctor_isEquivalence opFunctor_monoidalClosedFunctor

/-- The cylinder on an opposite as the opposite of the cylinder, the interval reversed. -/
noncomputable def opCylinder (N : SSet.{u}) : N.op ⊗ Δ[1] ⟶ (N ⊗ Δ[1]).op :=
  N.op ◁ (stdSimplexOpIso.{u} 1).inv ≫
    inv (CartesianMonoidalCategory.prodComparison opFunctor.{u} N Δ[1])

/-- The comparison of cylinders is an isomorphism. -/
instance (N : SSet.{u}) : IsIso (opCylinder N) := by
  unfold opCylinder
  infer_instance

/-- The comparison of cylinders reverses the ends. -/
lemma lift_const_opCylinder (N : SSet.{u}) (i : Fin 2) :
    lift (𝟙 N.op) (const (stdSimplex.obj₀Equiv.symm i)) ≫ opCylinder N =
      opFunctor.map (lift (𝟙 N) (const (stdSimplex.obj₀Equiv.symm i.rev))) := by
  rw [opCylinder, ← Category.assoc, IsIso.comp_inv_eq]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, whiskerLeft_fst, lift_fst, Category.assoc,
      CartesianMonoidalCategory.prodComparison_fst, ← Functor.map_comp, lift_fst]
    exact (opFunctor.map_id N).symm
  · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, Category.assoc,
      CartesianMonoidalCategory.prodComparison_snd, ← Functor.map_comp, lift_snd, const_comp,
      opFunctor_map_const]
    refine congrArg const ?_
    have h := congrArg ((stdSimplexOpIso.{u} 1).inv.app (op ⦋0⦌))
      (stdSimplexOpIso_hom_vertex.{u} 1 i.rev)
    rw [Fin.rev_rev, Iso.hom_inv_id_app_apply] at h
    exact h.symm

/-- At the end `0` the comparison of cylinders is the opposite of the end `1`. -/
@[reassoc]
lemma ι₀_opCylinder (N : SSet.{u}) :
    (ι₀ : N.op ⟶ _) ≫ opCylinder N = opFunctor.map (ι₁ : N ⟶ N ⊗ Δ[1]) :=
  lift_const_opCylinder N 0

/-- At the end `1` the comparison of cylinders is the opposite of the end `0`. -/
@[reassoc]
lemma ι₁_opCylinder (N : SSet.{u}) :
    (ι₁ : N.op ⟶ _) ≫ opCylinder N = opFunctor.map (ι₀ : N ⟶ N ⊗ Δ[1]) :=
  lift_const_opCylinder N 1

/-- If every finite diagram in a quasicategory has a cone, its opposite is filtered. -/
theorem isCardinalFiltered_op_of_cones {L : SSet.{u}} [Quasicategory L]
    (h : ∀ (N : SSet.{u}) [N.Finite] (v : N ⟶ L), ∃ (y : L _⦋0⦌) (H : N ⊗ Δ[1] ⟶ L),
      ι₀ ≫ H = const y ∧ ι₁ ≫ H = v) :
    IsCardinalFiltered.{w} Cardinal.aleph0 L.op := by
  refine ⟨JoyalHorn.quasicategory_op, fun A p hA => ?_⟩
  have := finite_of_lift_mk_lt hA
  obtain ⟨N, _, v, hN, hv⟩ := LeftExactCone.exists_opFunctor_map_eq A p
  subst hN
  rw [eqToHom_refl, Category.id_comp] at hv
  subst hv
  obtain ⟨y, H, hH₀, hH₁⟩ := h N v
  obtain ⟨c, -, -⟩ := exists_coconeCylinder_eq (p := opFunctor.map v)
    (opCylinder N ≫ opFunctor.map H) (opObjEquiv.symm y)
    (by rw [ι₀_opCylinder_assoc, ← Functor.map_comp, hH₁])
    (by rw [ι₁_opCylinder_assoc, ← Functor.map_comp, hH₀, opFunctor_map_const])
  exact ⟨c⟩

/-- A finite simplicial set has few nondegenerate simplices. -/
theorem lift_mk_lt_of_finite (A : SSet.{u}) [A.Finite] :
    Cardinal.lift.{w} (Cardinal.mk (Σ n : ℕ, A.nonDegenerate n)) <
      Cardinal.lift.{u} Cardinal.aleph0.{w} := by
  rw [Cardinal.lift_aleph0, Cardinal.lift_lt_aleph0, Cardinal.lt_aleph0_iff_finite]
  exact Finite.of_injective (fun t : Σ n : ℕ, A.nonDegenerate n => SSet.N.mk t.2.1 t.2.2)
    fun ⟨n, x, hx⟩ ⟨m, y, hy⟩ h => by
      obtain rfl : n = m := congrArg (fun z : A.N => z.dim) h
      have hxy : x = y := by simpa [SSet.N.mk] using h
      subst hxy
      rfl

/-- If the opposite of a quasicategory is filtered, every finite diagram in it has a cone. -/
theorem exists_cone_of_isCardinalFiltered_op {L : SSet.{u}}
    (hL : IsCardinalFiltered.{w} Cardinal.aleph0 L.op) (N : SSet.{u}) [N.Finite] (v : N ⟶ L) :
    ∃ (y : L _⦋0⦌) (H : N ⊗ Δ[1] ⟶ L), ι₀ ≫ H = const y ∧ ι₁ ≫ H = v := by
  have := finite_op N
  obtain ⟨c⟩ := hL.2 N.op (opFunctor.map v) (lift_mk_lt_of_finite N.op)
  let H := opFunctor.preimage (inv (opCylinder N) ≫ coconeCylinder c)
  have hH : opFunctor.map H = inv (opCylinder N) ≫ coconeCylinder c := opFunctor.map_preimage _
  refine ⟨opObjEquiv (coconeApex c), H, opFunctor.map_injective ?_, opFunctor.map_injective ?_⟩
  · rw [Functor.map_comp, hH, ← ι₁_opCylinder, Category.assoc, IsIso.hom_inv_id_assoc,
      ι₁_coconeCylinder, opFunctor_map_const]
    rfl
  · rw [Functor.map_comp, hH, ← ι₀_opCylinder, Category.assoc, IsIso.hom_inv_id_assoc,
      ι₀_coconeCylinder]

namespace Eventual

/-- If the finite diagrams in the stages of a filtered family of left fibrations have cones, so
have those in the colimit. -/
theorem exists_cone_of_stages {S L K Z : SSet.{u}} {z : Z ⟶ (S ⊗ K) ⊗ Δ[1]} {g : L ⟶ S}
    {e : L ⊗ K ⟶ Z} (hz : leftFibrations z) (hg : leftFibrations g)
    (sq : IsPullback e (g ▷ K) z ι₁)
    (hK : ∀ (A : SSet.{u}) [A.Finite] (s : A ⟶ K), ∃ (v : K _⦋0⦌) (H : A ⊗ Δ[1] ⟶ K),
      ι₀ ≫ H = s ∧ ι₁ ≫ H = const v)
    (hX : ∀ c : S _⦋0⦌, HigherCat.IsWeakEquivalence (pullback.fst
      (pullback.snd z ((const c : Δ[0] ⟶ S) ▷ K ▷ Δ[1])) ι₀))
    (hstage : ∀ (k : K _⦋0⦌) (N : SSet.{u}) [N.Finite]
      (s : N ⟶ pullback z (ι₀ : S ⊗ K ⟶ _)), s ≫ pullback.snd _ _ ≫ snd S K = const k →
        ∃ (y : (pullback z (ι₀ : S ⊗ K ⟶ _)) _⦋0⦌) (H : N ⊗ Δ[1] ⟶ pullback z ι₀),
          ι₀ ≫ H = const y ∧ ι₁ ≫ H = s)
    (N : SSet.{u}) [N.Finite] (v : N ⟶ L) :
    ∃ (y : L _⦋0⦌) (H : N ⊗ Δ[1] ⟶ L), ι₀ ≫ H = const y ∧ ι₁ ≫ H = v := by
  obtain ⟨k, w, hw⟩ := exists_lift_pathEnd hz hg sq hK hX v
  obtain ⟨y, H, hH₀, hH₁⟩ := hstage k N (w ≫ pathStart z) (by
    rw [Category.assoc, reassoc_of% (pathStart_snd (z := z)), ← pathEnd_base sq, Category.assoc,
      whiskerRight_snd, reassoc_of% hw, lift_snd])
  have htriv := rlp_pathStart hz
  have := htriv (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
    (MorphismProperty.monomorphisms.infer_property _)
  have sq₀ : CommSq (Subcomplex.isInitialBot.to _) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
      (pathStart z) (const y) := ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  let y' := yonedaEquiv sq₀.lift
  have hy' : (const y' : N ⟶ pathSpace z) ≫ pathStart z = const y := by
    rw [const_comp]
    refine congrArg const ?_
    rw [← yonedaEquiv_comp, sq₀.fac_right, yonedaEquiv_const]
  obtain ⟨f, hf₀, hf₁, -⟩ := exists_glueEnds (⊥ : N.Subcomplex)
    (fst _ Δ[1] ≫ Subcomplex.isInitialBot.to _) (const y') w
    (Subcomplex.isInitialBot.hom_ext _ _) (Subcomplex.isInitialBot.hom_ext _ _)
  have hends : ∀ (d : SimplexCategoryᵒᵖ) (x : N.obj d) (j : Fin 2), (x, endSimplex d j) ∈
      ((⊥ : N.Subcomplex).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj d := fun d x j =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  have := htriv ((⊥ : N.Subcomplex).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).ι
    (MorphismProperty.monomorphisms.infer_property _)
  have sq₁ : CommSq f ((⊥ : N.Subcomplex).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).ι
      (pathStart z) H := ⟨by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨x, t⟩, hxt⟩ => ?_
    change (pathStart z).app d (f.app d _) = H.app d (x, t)
    obtain h | h := (Subcomplex.mem_unionProd_iff _ _ _).1 hxt
    · obtain ⟨j, rfl⟩ := exists_eq_endSimplex_of_mem_boundary h
      fin_cases j
      · refine (congrArg ((pathStart z).app d) (hf₀ d _ rfl)).trans ?_
        exact (congrArg (fun φ : N ⟶ pullback z ι₀ => φ.app d x) hy').trans
          (congrArg (fun φ : N ⟶ pullback z ι₀ => φ.app d x) hH₀).symm
      · refine (congrArg ((pathStart z).app d) (hf₁ d _ rfl)).trans ?_
        exact (congrArg (fun φ : N ⟶ pullback z ι₀ => φ.app d x) hH₁).symm
    · exact h.elim⟩
  have h₀ : ι₀ ≫ sq₁.lift = const y' := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    exact (congrArg (fun φ => φ.app d ⟨(x, endSimplex d 0), hends d x 0⟩) sq₁.fac_left).trans
      (hf₀ d _ rfl)
  have h₁ : ι₁ ≫ sq₁.lift = w := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    exact (congrArg (fun φ => φ.app d ⟨(x, endSimplex d 1), hends d x 1⟩) sq₁.fac_left).trans
      (hf₁ d _ rfl)
  refine ⟨(pathEnd z sq ≫ fst L K).app _ y', sq₁.lift ≫ pathEnd z sq ≫ fst L K, ?_, ?_⟩
  · rw [← Category.assoc, h₀, const_comp]
  · rw [← Category.assoc, h₁, reassoc_of% hw, lift_fst]

end Eventual

end SSet
