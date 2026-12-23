/-
Homology cylinders that do not commute.
-/
import Canon.FiniteTypeFoundations.Cobordism.Composition
import Canon.Lemmas.FiniteTypeFoundations.Examples.MappingCylinder
import Canon.Lemmas.FiniteTypeFoundations.Topology.LoopWinding
import Canon.Lemmas.FiniteTypeFoundations.Topology.SurfaceType
import Canon.Lemmas.FurtherTheory.JohnsonPush

/-!
# Homology cylinders that do not commute

In genus two and more the pushes of the boundary circle along two loops act trivially on the first
homology.  They act on the loops of the capped surface as conjugations by the two loops, so they
do not commute, and their mapping cylinders are homology cylinders whose two composites differ.

## Main results

* `FurtherTheory.HomologyCylinders.exists_push_standardSurface`: the pushes along all loops.
* `FurtherTheory.HomologyCylinders.exists_torelli_not_homotopic`: the two homeomorphisms.
* `FurtherTheory.HomologyCylinders.exists_comp_ne`: the two composites of homology cylinders.
-/

open FiniteTypeFoundations Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.HomologyCylinders

open JohnsonPush

variable {g : ℕ}

/-- The images of the generators: `x` and `y` for the first handle, `y` and `x` for the second. -/
def pairImages {P : Type*} [Group P] (x y : P) : Fin g ⊕ Fin g → P :=
  Sum.elim (fun i => if (i : ℕ) = 0 then x else if (i : ℕ) = 1 then y else 1)
    fun i => if (i : ℕ) = 0 then y else if (i : ℕ) = 1 then x else 1

/-- The commutators of the first two handles are inverse to each other. -/
theorem lift_pairImages_surfaceRelator (hg : 2 ≤ g) {P : Type*} [Group P] (x y : P) :
    FreeGroup.lift (pairImages x y) (Surface.surfaceRelator g) = 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hg
  rw [Surface.surfaceRelator, map_list_prod, List.map_ofFn, List.ofFn_succ, List.ofFn_succ,
    List.prod_cons, List.prod_cons, List.prod_eq_one (l := List.ofFn _), mul_one]
  · simp [pairImages, mul_assoc]
  · intro z hz
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hz
    simp [pairImages]

/-- A homomorphism that reads the generators of the first two handles as `x`, `y` and `y`, `x`
turns a map that conjugates by the first generator, modulo the surface word, into the conjugation
by `x`. -/
theorem lift_pairImages_conj (hg : 2 ≤ g) {P G : Type*} [Group P] [Group G]
    (μ : P ≃* FreeGroup (Fin g ⊕ Fin g)) (x y : G) {α : P →* P} {u : P}
    (hα : ∀ w, α w * (u * w * u⁻¹)⁻¹ ∈
      Subgroup.normalClosure {μ.symm (Surface.surfaceRelator g)}) (w : P) :
    FreeGroup.lift (pairImages x y) (μ (α w)) = FreeGroup.lift (pairImages x y) (μ u) *
      FreeGroup.lift (pairImages x y) (μ w) * (FreeGroup.lift (pairImages x y) (μ u))⁻¹ := by
  let f : P →* G := (FreeGroup.lift (pairImages x y)).comp μ.toMonoidHom
  have hf : f (α w * (u * w * u⁻¹)⁻¹) = 1 :=
    MonoidHom.mem_ker.1 (Subgroup.normalClosure_le_normal (N := f.ker)
      (singleton_subset_iff.2 (MonoidHom.mem_ker.2 ((congrArg _ (μ.apply_symm_apply _)).trans
        (lift_pairImages_surfaceRelator hg x y)))) (hα w))
  rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul, map_inv] at hf
  exact hf

/-- Two maps that conjugate by the generators of the first handle, modulo the surface word, do not
commute. -/
theorem comp_ne_comp_of_conj (hg : 2 ≤ g) {P : Type*} [Group P]
    (μ : P ≃* FreeGroup (Fin g ⊕ Fin g)) {α β : P →* P}
    (hα : ∀ w, α w * (μ.symm (.of (.inl ⟨0, by omega⟩)) * w *
      (μ.symm (.of (.inl ⟨0, by omega⟩)))⁻¹)⁻¹ ∈
        Subgroup.normalClosure {μ.symm (Surface.surfaceRelator g)})
    (hβ : ∀ w, β w * (μ.symm (.of (.inr ⟨0, by omega⟩)) * w *
      (μ.symm (.of (.inr ⟨0, by omega⟩)))⁻¹)⁻¹ ∈
        Subgroup.normalClosure {μ.symm (Surface.surfaceRelator g)}) :
    α.comp β ≠ β.comp α := by
  intro h
  have ha := lift_pairImages_conj hg μ (.swap 0 1 : Equiv.Perm (Fin 3)) (.swap 1 2) hα
  have hb := lift_pairImages_conj hg μ (.swap 0 1 : Equiv.Perm (Fin 3)) (.swap 1 2) hβ
  have hc : FreeGroup.lift (pairImages (.swap 0 1 : Equiv.Perm (Fin 3)) (.swap 1 2))
        (μ (α (β (μ.symm (.of (.inl ⟨0, by omega⟩)))))) =
      FreeGroup.lift (pairImages (.swap 0 1 : Equiv.Perm (Fin 3)) (.swap 1 2))
        (μ (β (α (μ.symm (.of (.inl ⟨0, by omega⟩)))))) :=
    congrArg _ (congrArg μ (DFunLike.congr_fun h _))
  rw [ha, hb, hb, ha, μ.apply_symm_apply, μ.apply_symm_apply, FreeGroup.lift_apply_of,
    FreeGroup.lift_apply_of] at hc
  simp only [pairImages, Sum.elim_inl, Sum.elim_inr, if_true] at hc
  exact absurd hc (by decide)

/-- A map that keeps the classes of the loops at a point is the identity on the first homology. -/
theorem firstHomologyMap_eq_id {X : Type} [TopologicalSpace X] [PathConnectedSpace X] {x : X}
    {f : C(X, X)} (hx : f x = x)
    (hf : ∀ w, loopCls x (Additive.ofMul (FundamentalGroup.mapOfEq f hx w)) =
      loopCls x (Additive.ofMul w)) :
    firstHomologyMap f = LinearMap.id := by
  refine LinearMap.ext fun c => ?_
  obtain ⟨w, rfl⟩ := Hurewicz.loopClass_surjective (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x c
  exact (loopCls_mapOfEq f hx w.toMul).symm.trans (hf w.toMul)

/-- A homeomorphism carried over to another space acts trivially on homology if it does. -/
theorem firstHomologyMap_conj {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    {f : Y ≃ₜ Y} (hf : firstHomologyMap (f : C(Y, Y)) = LinearMap.id) :
    firstHomologyMap (((e.trans f).trans e.symm : X ≃ₜ X) : C(X, X)) = LinearMap.id := by
  refine LinearMap.ext fun c => ?_
  refine (SingularHomology.integralH1.map_comp_apply (e.symm : C(Y, X))
    ((e.trans f : X ≃ₜ Y) : C(X, Y)) c).trans ?_
  refine (congrArg _ (SingularHomology.integralH1.map_comp_apply (f : C(Y, Y)) (e : C(X, Y))
    c)).trans ?_
  refine (congrArg _ (LinearMap.congr_fun hf _)).trans ?_
  exact firstHomologyMap_leftInverse (fun x => e.symm_apply_apply x) c

/-- **Pushes of the rim.**  In positive genus some point of the rim of `F_g` has a free system of
loops in which every loop is pushed: some homeomorphism fixes the rim, acts trivially on the first
homology and conjugates by the loop, modulo the surface word. -/
theorem exists_push_standardSurface (hg : 1 ≤ g) :
    ∃ (p : standardSurface g) (hp : max |(p : Space) 0| |(p : Space) 1| = 1)
      (μ : FundamentalGroup (standardSurface g) p ≃* FreeGroup (Fin g ⊕ Fin g)),
      ∀ u, ∃ (φ : standardSurface g ≃ₜ standardSurface g) (hφ : FixesRim φ),
        firstHomologyMap (φ : C(standardSurface g, standardSurface g)) = LinearMap.id ∧
          ∀ w, FundamentalGroup.mapOfEq (φ : C(standardSurface g, standardSurface g)) (hφ p hp) w *
            (u * w * u⁻¹)⁻¹ ∈ Subgroup.normalClosure {μ.symm (Surface.surfaceRelator g)} := by
  obtain ⟨S, _, _, _, _, o, γ, hx, μ, hS, -, -, hζ, hpush, -⟩ := exists_push g hg
  obtain ⟨e⟩ := Surface.nonempty_homeomorph_of_isOfType (isOfType_standardSurface g) hS
  have := pathConnectedSpace_standardSurface g
  have : PathConnectedSpace S := e.surjective.pathConnectedSpace e.continuous
  have hrim : ∀ y : standardSurface g,
      max |(y : Space) 0| |(y : Space) 1| = 1 ↔ e y ∈ (𝓡∂ 2).boundary S := fun y => by
    rw [Surface.boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin,
      mem_ofPred_eq, Surface.isPlanarAt_homeomorph_iff]
    exact (Set.ext_iff.1 ((boundary_standardSurface g).symm.trans
      (isOfType_standardSurface g).topManifold_boundary_eq_setOf_not_isPlanarAt) y)
  have he : (e : C(standardSurface g, S)) (e.symm (γ 1)) = γ 1 := e.apply_symm_apply _
  let E : FundamentalGroup (standardSurface g) (e.symm (γ 1)) ≃* FundamentalGroup S (γ 1) :=
    MulEquiv.ofBijective (FundamentalGroup.mapOfEq (e : C(standardSurface g, S)) he)
      (FundamentalGroup.bijective_mapOfEq_of_homotopicRel _ (e.symm : C(S, standardSurface g)) he
        rfl (by rw [show (e.symm : C(S, standardSurface g)).comp (e : C(standardSurface g, S)) =
            ContinuousMap.id _ from ContinuousMap.ext e.symm_apply_apply]; exact .refl _)
        (by rw [show (e : C(standardSurface g, S)).comp (e.symm : C(S, standardSurface g)) =
            ContinuousMap.id _ from ContinuousMap.ext e.apply_symm_apply]; exact .refl _))
  refine ⟨e.symm (γ 1), (hrim _).2 (by rwa [e.apply_symm_apply]), E.trans μ, fun u => ?_⟩
  obtain ⟨f, hf⟩ := hpush (E u)
  have hfix : ∀ y ∈ (𝓡∂ 2).boundary S, (f : S ≃ₜ S) y = y := f.2.1.2
  refine ⟨(e.trans (f : S ≃ₜ S)).trans e.symm,
    fun y hy => (congrArg e.symm (hfix _ ((hrim y).1 hy))).trans (e.symm_apply_apply y),
    firstHomologyMap_conj e (firstHomologyMap_eq_id (hfix _ hx) (loopCls_mapOfEq_of_push
      (hfx := fun f => f.2.1.2 _ hx) f (loopCls_eq_zero_of_relator μ hζ) hf)), fun w => ?_⟩
  -- the homeomorphism carries the conjugation over
  have hE : ∀ h', E (FundamentalGroup.mapOfEq
      (((e.trans (f : S ≃ₜ S)).trans e.symm : standardSurface g ≃ₜ standardSurface g) :
        C(standardSurface g, standardSurface g)) h' w) =
      FundamentalGroup.mapOfEq ((f : S ≃ₜ S) : C(S, S)) (hfix _ hx) (E w) := fun h' => by
    have h1 := DFunLike.congr_fun (FundamentalGroup.mapOfEq_comp
      (((e.trans (f : S ≃ₜ S)).trans e.symm : standardSurface g ≃ₜ standardSurface g) :
        C(standardSurface g, standardSurface g)) (e : C(standardSurface g, S)) h' he
      ((congrArg e h').trans he)) w
    have h2 := DFunLike.congr_fun (FundamentalGroup.mapOfEq_comp (e : C(standardSurface g, S))
      ((f : S ≃ₜ S) : C(S, S)) he (hfix _ hx) ((congrArg f.1 he).trans (hfix _ hx))) w
    refine h1.trans (Eq.trans ?_ h2.symm)
    congr 2
    exact ContinuousMap.ext fun y => e.apply_symm_apply _
  have hmem := Subgroup.mem_map_of_mem E.symm.toMonoidHom (hf (E w))
  rw [Subgroup.map_normalClosure _ _ E.symm.surjective, image_singleton,
    ← hE ((congrArg e.symm (hfix _ ((hrim _).1 ((hrim _).2 (he.symm ▸ hx))))).trans
      (e.symm_apply_apply _)), ← map_inv E, ← map_mul E, ← map_mul E, ← map_inv E,
    ← map_mul E] at hmem
  rw [← hζ]
  change E.symm (E _) ∈ _ at hmem
  rw [E.symm_apply_apply] at hmem
  have hμ : (E.trans μ).symm (μ (FundamentalGroup.circleClass γ)) =
      E.symm.toMonoidHom (FundamentalGroup.circleClass γ) :=
    congrArg E.symm (μ.symm_apply_apply _)
  rw [hμ]
  exact hmem

/-- **Two homeomorphisms acting trivially on homology that do not commute**, not even up to
homotopy relative to the rim, in genus two and more. -/
theorem exists_torelli_not_homotopic (hg : 2 ≤ g) :
    ∃ φ ψ : standardSurface g ≃ₜ standardSurface g, FixesRim φ ∧ FixesRim ψ ∧
      firstHomologyMap (φ : C(standardSurface g, standardSurface g)) = LinearMap.id ∧
      firstHomologyMap (ψ : C(standardSurface g, standardSurface g)) = LinearMap.id ∧
      ∀ H : C(unitInterval × standardSurface g, standardSurface g),
        (∀ x, H (0, x) = ψ (φ x)) → (∀ x, H (1, x) = φ (ψ x)) →
          ∃ (t : unitInterval) (x : standardSurface g),
            max |(x : Space) 0| |(x : Space) 1| = 1 ∧ H (t, x) ≠ x := by
  obtain ⟨p, hp, μ, hpush⟩ := exists_push_standardSurface (g := g) (by omega)
  obtain ⟨φ, hφ, h1, hα⟩ := hpush (μ.symm (.of (.inl ⟨0, by omega⟩)))
  obtain ⟨ψ, hψ, h2, hβ⟩ := hpush (μ.symm (.of (.inr ⟨0, by omega⟩)))
  refine ⟨φ, ψ, hφ, hψ, h1, h2, fun H h0 h1 => ?_⟩
  by_contra! hr
  have hG : ((ψ : C(standardSurface g, standardSurface g)).comp
      (φ : C(standardSurface g, standardSurface g))).HomotopicRel
        ((φ : C(standardSurface g, standardSurface g)).comp
          (ψ : C(standardSurface g, standardSurface g))) {p} :=
    ⟨{  toContinuousMap := H
        map_zero_left := h0
        map_one_left := h1
        prop' := fun t y hy => by
          rw [mem_singleton_iff] at hy
          subst hy
          simp [hr t y hp, hφ y hp, hψ y hp] }⟩
  have key := FundamentalGroup.mapOfEq_eq_of_homotopicRel hG
    ((congrArg ψ (hφ p hp)).trans (hψ p hp)) ((congrArg φ (hψ p hp)).trans (hφ p hp))
  rw [← FundamentalGroup.mapOfEq_comp _ _ (hφ p hp) (hψ p hp),
    ← FundamentalGroup.mapOfEq_comp _ _ (hψ p hp) (hφ p hp)] at key
  exact comp_ne_comp_of_conj hg μ hα hβ key.symm

open Cobordism in
/-- **Homology cylinders do not commute**: in genus two and more two of them have different
composites in the two orders. -/
theorem exists_comp_ne (hg : 2 ≤ g) :
    ∃ M N : Cobordism g g, M.IsHomologyCylinder ∧ N.IsHomologyCylinder ∧
      CobordismClass.comp (CobordismClass.mk M) (CobordismClass.mk N) ≠
        CobordismClass.comp (CobordismClass.mk N) (CobordismClass.mk M) := by
  obtain ⟨φ, ψ, hφ, hψ, h1, h2, h⟩ := exists_torelli_not_homotopic hg
  refine ⟨mappingCylinder φ hφ, mappingCylinder ψ hψ, isHomologyCylinder_mappingCylinder hφ h1,
    isHomologyCylinder_mappingCylinder hψ h2, fun he => ?_⟩
  rw [CobordismClass.comp_mk (isComposite_mappingCylinder hφ hψ),
    CobordismClass.comp_mk (isComposite_mappingCylinder hψ hφ)] at he
  obtain ⟨H, H0, H1, hr⟩ := (Cobordism.equivalent_of_mk_eq he).exists_homotopy
  obtain ⟨t, x, hx, hne⟩ := h H H0 H1
  exact hne (hr t x hx)

end FurtherTheory.HomologyCylinders

end
