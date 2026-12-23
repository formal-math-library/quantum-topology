import Canon.InfinityFoundations.MappingSpace
import Canon.Lemmas.SatakeTheory.DisjointAction.SliceFibration

/-!
# The slice of a quasicategory under a vertex

The projection `C_{x/} ⟶ C` takes a simplex of `C` with first vertex `x` to the face opposite to
this vertex.  It is a left fibration when `C` is a quasicategory: a left horn in the slice is an
inner horn in `C`, one dimension higher.  For the nerve of a category the slice is the nerve of
the category of objects under `x`, with the forgetful functor as projection.

See more: Lurie, *Higher topos theory*, Proposition 2.1.2.1.

## Main results

* `leftFibrations_sliceUnderVertexForget`: the projection is a left fibration.
* `exists_iso_nerve_under`: the slice of a nerve.
-/

universe v u

open CategoryTheory MonoidalCategory Limits Simplicial Opposite
open AugmentedSimplexCategory (inl' inr' tensorObjOf)
open FoundationalLemmas.CoCartesianSlice
open InfinityFoundations

namespace FurtherNotions.SliceUnder

section Quasicategory

variable {C : SSet.{u}} (x : C _⦋0⦌)

/-- The cone of a simplex under a vertex. -/
theorem simplex_eq_coneUnder {n : SimplexCategory}
    (η : (SSet.sliceUnderVertex x).obj (op n)) : simplex (SSet.const x) η = coneUnder η :=
  congrArg (η.1.app (op (WithInitial.of ⦋0⦌))) (SSet.stdSimplex.objEquiv.injective
    (Subsingleton.elim _ _))

/-- The inclusion of the second summand into the ordinal sum with a first point. -/
theorem inr'_sum₀ (n : SimplexCategory) :
    inr' ⦋0⦌ n ≫ (sum₀ n).inv = SimplexCategory.δ (0 : Fin (n.len + 2)) := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ Fin.ext ?_))
  change ((inr' ⦋0⦌ n).toOrderHom i : ℕ) = ((0 : Fin (n.len + 2)).succAbove i : ℕ)
  rw [AugmentedSimplexCategory.inr'_eval]
  simp
  omega

/-- The projection of a simplex under a vertex is the face opposite to the vertex. -/
theorem forget_eq_δ {n : SimplexCategory} (η : (SSet.sliceUnderVertex x).obj (op n)) :
    (sliceUnderVertexForget x).app (op n) η = C.δ 0 (leg₀ (SSet.const x) η) := by
  refine (coneUnder_base η).trans ?_
  change C.map (inr' ⦋0⦌ n).op (coneUnder η) = C.map (SimplexCategory.δ (0 : Fin (n.len + 2))).op
    (C.map (sum₀ n).hom.op (simplex (SSet.const x) η))
  rw [simplex_eq_coneUnder, ← Functor.map_comp_apply, ← op_comp, ← inr'_sum₀, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The faces of a simplex under a vertex are the faces that contain the vertex. -/
theorem leg₀_δ {n : ℕ} (j : Fin (n + 2)) (η : (SSet.sliceUnderVertex x) _⦋n + 1⦌) :
    leg₀ (n := ⦋n⦌) (SSet.const x) ((SSet.sliceUnderVertex x).δ j η) =
      C.δ j.succ (leg₀ (n := ⦋n + 1⦌) (SSet.const x) η) :=
  (leg₀_map (n := ⦋n + 1⦌) _ (SimplexCategory.δ j) η).trans (by rw [extend₀_δ]; rfl)

/-- **The projection from the slice of a quasicategory under a vertex is a left fibration.** -/
theorem leftFibrations_sliceUnderVertexForget [SSet.Quasicategory C] :
    SSet.leftFibrations (sliceUnderVertexForget x) := by
  rintro _ _ _ ⟨i, hi⟩
  rename_i n
  constructor
  intro u v sq
  let b : C _⦋n + 1⦌ := SSet.yonedaEquiv v
  let η : ∀ j, j ≠ i → (SSet.sliceUnderVertex x).obj (op ⦋n⦌) :=
    fun j hj => SSet.yonedaEquiv (SSet.horn.ι i j hj ≫ u)
  let B : Fin (n + 2) → C _⦋n + 1⦌ := fun j => if hj : j = i then b else leg₀ _ (η j hj)
  have hB : ∀ j (hj : j ≠ i), B j = leg₀ _ (η j hj) := fun j hj => dif_neg hj
  have hBb : ∀ j, j ≠ i → C.δ 0 (B j) = C.δ j b := fun j hj => by
    rw [hB j hj]
    refine (forget_eq_δ x (η j hj)).symm.trans ?_
    rw [← SSet.yonedaEquiv_comp, Category.assoc, sq.w, SSet.horn.ι_ι_assoc,
      InfinityCat.yonedaEquiv_δ_comp]
  have hBB : ∀ j k (_ : j ≠ i) (_ : k ≠ i) (h : j < k), C.δ k (B j) =
      C.δ (j.succ.castPred (Fin.ne_last_of_lt (Fin.succ_lt_succ_iff.2 h))) (B k) := by
    intro j k hj hk h
    obtain _ | n := n
    · exact absurd hk (by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all)
    obtain ⟨k, rfl⟩ := k.eq_succ_of_ne_zero (Fin.ne_zero_of_lt h)
    obtain ⟨j, rfl⟩ := j.eq_castSucc_of_ne_last (Fin.ne_last_of_lt h)
    have e : (SSet.sliceUnderVertex x).δ k (η j.castSucc hj) =
        (SSet.sliceUnderVertex x).δ j (η k.succ hk) := by
      have := SSet.horn.IsCompatible.of_hom u j.castSucc k.succ hj hk h
      rw [← InfinityCat.yonedaEquiv_δ_comp, ← InfinityCat.yonedaEquiv_δ_comp]
      exact congrArg SSet.yonedaEquiv this
    rw [hB _ hj, hB _ hk]
    exact (leg₀_δ x k (η j.castSucc hj)).symm.trans
      ((congrArg (leg₀ (n := ⦋n⦌) (SSet.const x)) e).trans (leg₀_δ x j (η k.succ hk)))
  obtain ⟨σ, hσ, -⟩ := SatakeTheory.DisjointAction.exists_simplex_of_faces
    (p := SSet.stdSimplex.isTerminalObj₀.from C) (i := i.succ)
    (Fin.cases b B) (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))
    (fun j k hj hk h => by
      obtain ⟨k, rfl⟩ := k.eq_succ_of_ne_zero (Fin.ne_zero_of_lt h)
      have hk' : k ≠ i := fun e => hk (congrArg Fin.succ e)
      rw [Fin.pred_succ]
      induction j using Fin.cases with
      | zero => exact (hBb k hk').symm
      | succ j => exact hBB j k (fun e => hj (congrArg Fin.succ e)) hk' (Fin.succ_lt_succ_iff.1 h))
    (fun j hj => SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _))
    fun σ₀ _ _ => by
      obtain ⟨σ, hσ⟩ := SSet.Quasicategory.hornFilling (Fin.succ_pos i)
        (Fin.succ_lt_succ_iff.2 hi) σ₀
      exact ⟨σ, hσ.symm, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hσB : ∀ j, j ≠ i → C.δ j.succ σ = B j := fun j hj =>
    hσ _ fun e => hj (Fin.succ_injective _ e)
  have hσx : C.map (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ 0).op σ =
      SSet.yonedaEquiv (SSet.const x) := by
    obtain ⟨j, hj⟩ := exists_ne i
    have e : SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0 ≫ SimplexCategory.δ j.succ =
        SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ 0 :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ Fin.succ_succAbove_zero j))
    rw [← e, op_comp, Functor.map_comp_apply]
    refine (congrArg (C.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op)
      ((hσB j hj).trans (hB j hj))).trans ?_
    exact map_first_leg₀ _ (η j hj)
  let l : (SSet.sliceUnderVertex x) _⦋n + 1⦌ := ofLeg₀ (n := ⦋n + 1⦌) _ σ hσx
  have hl : leg₀ (n := ⦋n + 1⦌) (SSet.const x) l = σ := leg₀_ofLeg₀ _ σ hσx
  have hη : ∀ j hj, (SSet.sliceUnderVertex x).δ j l = η j hj := fun j hj =>
    leg₀_injective _ ((leg₀_δ x j l).trans (by rw [hl]; exact (hσB j hj).trans (hB j hj)))
  refine ⟨⟨{ l := SSet.yonedaEquiv.symm l, fac_left := SSet.horn.hom_ext' fun j hj =>
      SSet.yonedaEquiv.injective ?_, fac_right := SSet.yonedaEquiv.injective ?_ }⟩⟩
  · rw [SSet.horn.ι_ι_assoc, InfinityCat.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact hη j hj
  · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    refine (forget_eq_δ x l).trans ?_
    rw [hl]
    exact hσ 0 (Fin.succ_ne_zero i).symm

/-- The map classifying a vertex gives the vertex back. -/
theorem yonedaEquiv_const : SSet.yonedaEquiv (SSet.const x : Δ[0] ⟶ C) = x := by
  rw [← yonedaEquiv_symm_vertex, Equiv.apply_symm_apply]

end Quasicategory

section Nerve

variable {D : Type u} [Category.{v} D] (d : D)

/-- The chain of morphisms that starts at `d` and goes on with a chain of objects under `d`. -/
def coneChain {n : ℕ} (σ : ComposableArrows (Under d) n) : ComposableArrows D (n + 1) :=
  ComposableArrows.precomp (X := d) (σ ⋙ Under.forget d) σ.left.hom

/-- A map of simplices extended by a first vertex keeps the face opposite to this vertex. -/
theorem δ_zero_extend₀ {m n : SimplexCategory} (θ : m ⟶ n) :
    SimplexCategory.δ (0 : Fin (m.len + 2)) ≫ extend₀ θ =
      θ ≫ SimplexCategory.δ (0 : Fin (n.len + 2)) :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ extend₀_succ θ i))

/-- The value of a functor on a relation only depends on the two elements. -/
theorem map_homOfLE_eq {P : Type*} [Preorder P] (T : P ⥤ D) {a a' b b' : P} (h : a ≤ b)
    (ha : a = a') (hb : b = b') :
    T.map (homOfLE h) = eqToHom (congrArg T.obj ha) ≫ T.map (homOfLE (ha ▸ hb ▸ h)) ≫
      eqToHom (congrArg T.obj hb.symm) := by
  subst ha hb
  simp

/-- The morphism of the chain from its first object to another one. -/
theorem coneChain_map_zero {n : ℕ} (σ : ComposableArrows (Under d) n) (i : Fin (n + 1)) :
    (coneChain d σ).map (homOfLE (Fin.zero_le i.succ)) = (σ.obj i).hom := by
  refine Eq.trans ?_ (Under.w (σ.map (homOfLE (Fin.zero_le i))))
  obtain ⟨_ | i, hi⟩ := i
  · exact ((congrArg (fun k ↦ (σ.obj 0).hom ≫ Under.Hom.right k) (σ.map_id 0)).trans
      (Category.comp_id _)).symm
  · rfl

/-- The chains are natural in the simplex. -/
theorem coneChain_map {m n : SimplexCategory} (θ : m ⟶ n) (σ : (nerve (Under d)).obj (op n)) :
    (nerve D).map (extend₀ θ).op (coneChain (n := n.len) d σ) =
      coneChain (n := m.len) d ((nerve (Under d)).map θ.op σ) := by
  refine ComposableArrows.ext_succ (congrArg (coneChain (n := n.len) d σ).obj (extend₀_zero θ))
    ?_ ?_
  · refine (Functor.map_comp_apply (nerve D) (extend₀ θ).op
      (SimplexCategory.δ 0).op _).symm.trans ?_
    rw [← op_comp, δ_zero_extend₀, op_comp]
    exact Functor.map_comp_apply (nerve D) _ _ _
  · refine (map_homOfLE_eq (coneChain (n := n.len) d σ) ((extend₀ θ).toOrderHom.monotone
      (Fin.zero_le _)) (extend₀_zero θ) (extend₀_succ θ 0)).trans ?_
    exact congrArg (eqToHom _ ≫ · ≫ eqToHom _) ((coneChain_map_zero d σ _).trans
      (coneChain_map_zero (n := m.len) d ((nerve (Under d)).map θ.op σ) 0).symm)

/-- The chain of objects under `d` given by a chain of morphisms that starts at `d`. -/
def underChain {n : ℕ} (T : ComposableArrows D (n + 1)) (h : T.obj 0 = d) :
    ComposableArrows (Under d) n where
  obj i := Under.mk (eqToHom h.symm ≫ T.map (homOfLE (Fin.zero_le i.succ)))
  map f := Under.homMk (T.map (homOfLE (Fin.succ_le_succ_iff.2 (leOfHom f))))
    ((Category.assoc _ _ _).trans (congrArg (eqToHom h.symm ≫ ·) (T.map_comp _ _).symm))
  map_id _ := Under.UnderMorphism.ext (T.map_id _)
  map_comp _ _ := Under.UnderMorphism.ext (T.map_comp (homOfLE _) (homOfLE _))

theorem underChain_coneChain {n : ℕ} (σ : ComposableArrows (Under d) n) :
    underChain d (coneChain d σ) rfl = σ := by
  have h (i : Fin (n + 1)) : (underChain d (coneChain d σ) rfl).obj i = σ.obj i :=
    congrArg Under.mk ((Category.id_comp _).trans (coneChain_map_zero d σ i))
  refine CategoryTheory.Functor.ext h fun i j f ↦ Under.UnderMorphism.ext ?_
  rw [Under.comp_right, Under.comp_right, Under.eqToHom_right, Under.eqToHom_right]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

theorem coneChain_underChain {n : ℕ} (T : ComposableArrows D (n + 1)) (h : T.obj 0 = d) :
    coneChain d (underChain d T h) = T :=
  ComposableArrows.ext_succ h.symm rfl (congrArg (eqToHom h.symm ≫ ·) (Category.comp_id _).symm)

theorem coneChain_injective {n : ℕ} : Function.Injective (coneChain d (n := n)) := by
  suffices h : ∀ (T T' : ComposableArrows D (n + 1)) (h : T.obj 0 = d) (h' : T'.obj 0 = d),
      T = T' → underChain d T h = underChain d T' h' from fun σ τ e ↦
    (underChain_coneChain d σ).symm.trans ((h _ _ rfl rfl e).trans (underChain_coneChain d τ))
  rintro T _ h h' rfl
  rfl

/-- The chain starts at the object. -/
theorem coneChain_vertex {n : SimplexCategory} (σ : (nerve (Under d)).obj (op n)) :
    (nerve D).map (SimplexCategory.const ⦋0⦌ ⦋n.len + 1⦌ 0).op (coneChain (n := n.len) d σ) =
      SSet.yonedaEquiv (SSet.const (nerveEquiv.symm d) : Δ[0] ⟶ nerve D) :=
  (ComposableArrows.ext₀ rfl).trans (yonedaEquiv_const (C := nerve D) (nerveEquiv.symm d)).symm

/-- The map from the nerve of the category under `d` to the slice of the nerve under `d`. -/
noncomputable def nerveUnderMap :
    nerve (Under d) ⟶ SSet.sliceUnderVertex (C := nerve D) (nerveEquiv.symm d) where
  app n := ↾fun σ ↦ ofLeg₀ (SSet.const _) (coneChain (n := n.unop.len) d σ) (coneChain_vertex d σ)
  naturality n m θ := by
    refine ConcreteCategory.hom_ext _ _ fun σ ↦ leg₀_injective _ ?_
    refine (leg₀_ofLeg₀ _ _ (coneChain_vertex d ((nerve (Under d)).map θ σ))).trans ?_
    refine (coneChain_map d θ.unop σ).symm.trans ?_
    refine Eq.trans ?_ (leg₀_map _ θ.unop (ofLeg₀ _ _ (coneChain_vertex d σ))).symm
    exact congrArg _ (leg₀_ofLeg₀ _ _ (coneChain_vertex d σ)).symm

theorem leg₀_nerveUnderMap {n : SimplexCategory} (σ : (nerve (Under d)).obj (op n)) :
    leg₀ (C := nerve D) (SSet.const (nerveEquiv.symm d)) (n := n)
      ((nerveUnderMap d).app (op n) σ) = coneChain (n := n.len) d σ :=
  leg₀_ofLeg₀ _ _ (coneChain_vertex d σ)

/-- **The slice of a nerve under an object is the nerve of the category under this object**, and
its projection is the nerve of the forgetful functor. -/
theorem exists_iso_nerve_under :
    ∃ e : nerve (Under d) ≅ SSet.sliceUnderVertex (C := nerve D) (nerveEquiv.symm d),
      ∀ (n : ℕ) (σ : ComposableArrows (Under d) n),
        (sliceUnderVertexForget (C := nerve D) (nerveEquiv.symm d)).app (op ⦋n⦌)
          (e.hom.app (op ⦋n⦌) σ) = σ ⋙ Under.forget d := by
  have h (n : SimplexCategoryᵒᵖ) : IsIso ((nerveUnderMap d).app n) := by
    rw [isIso_iff_bijective]
    refine ⟨fun σ τ h ↦ coneChain_injective d ?_, fun η ↦ ?_⟩
    · have e := congrArg (leg₀ (n := n.unop) _) h
      rwa [leg₀_nerveUnderMap, leg₀_nerveUnderMap] at e
    · let T : ComposableArrows D (n.unop.len + 1) := leg₀ (n := n.unop) _ η
      have hT : T.obj 0 = d := congrArg (fun F : ComposableArrows D 0 ↦ F.obj 0)
        ((map_first_leg₀ (n := n.unop) _ η).trans
          (yonedaEquiv_const (C := nerve D) (nerveEquiv.symm d)))
      exact ⟨underChain d T hT, leg₀_injective (n := n.unop) _
        ((leg₀_nerveUnderMap d _).trans (coneChain_underChain d T hT))⟩
  have := NatIso.isIso_of_isIso_app (nerveUnderMap d)
  refine ⟨asIso (nerveUnderMap d), fun n σ ↦ (forget_eq_δ (C := nerve D) _ _).trans ?_⟩
  exact congrArg ((nerve D).δ 0) (leg₀_nerveUnderMap (n := ⦋n⦌) d σ)

end Nerve

end FurtherNotions.SliceUnder
