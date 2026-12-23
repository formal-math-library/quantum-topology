import Canon.InfinityCat.CoCartesianMorphism
import Canon.AlgebraicTopology.Quasicategory.Basic
import Canon.Lemmas.FoundationalLemmas.CoCartesianSlice.EdgeSlices
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# CoCartesian morphisms through slices

An edge `f : c₁ ⟶ c₂` of `C` has the horn-filling property for `p : C ⟶ D` exactly when the map
`C_{f/} ⟶ C_{c₁/} ×_{D_{p c₁/}} D_{p f/}` is a trivial Kan fibration (Lurie, Higher Topos
Theory, Remark 2.4.1.4).

## Main results

* `FoundationalLemmas.CoCartesianSlice.trivialFibrations_sliceMap_iff`
* `FoundationalLemmas.CoCartesianSlice.isCoCartesianMorphism_iff`
-/

open CategoryTheory Limits Simplicial Opposite

universe u

noncomputable section

namespace FoundationalLemmas.CoCartesianSlice

variable {C D : SSet.{u}} {p : C ⟶ D} {f : C _⦋1⦌}

/-- The edge from `0` to `1` of a simplex of positive dimension. -/
def initialEdge (n : ℕ) : ⦋1⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.mkOfLe 0 1 (Fin.zero_le _)

/-- The edge from `0` to `1` of the last face is the edge from `0` to `1`. -/
theorem initialEdge_δ (n : ℕ) :
    initialEdge n ≫ SimplexCategory.δ (Fin.last (n + 2)) = firstEdge n := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))
  change (Fin.last (n + 2)).succAbove _ = _
  rw [Fin.succAbove_last]
  fin_cases i <;> rfl

/-- Extensions by a first edge keep that edge. -/
theorem firstEdge_extend₁ {n' n : SimplexCategory} (θ : n' ⟶ n) :
    firstEdge n'.len ≫ extend₁ θ = firstEdge n.len := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))
  fin_cases i
  · exact extend₁_zero θ
  · exact extend₁_one θ

/-- Extending by a first edge respects composition. -/
theorem extend₁_comp {a b c : SimplexCategory} (θ : a ⟶ b) (φ : b ⟶ c) :
    extend₁ (θ ≫ φ) = extend₁ θ ≫ extend₁ φ := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))
  change _ = (extend₁ φ).toOrderHom ((extend₁ θ).toOrderHom i)
  induction i using Fin.cases with
  | zero => rw [extend₁_zero θ, extend₁_zero φ, extend₁_zero (θ ≫ φ)]
  | succ i =>
    induction i using Fin.cases with
    | zero => exact (extend₁_one _).trans ((congrArg _ (extend₁_one θ)).trans (extend₁_one φ)).symm
    | succ i =>
      exact (extend₁_succ _ i).trans
        ((congrArg _ (extend₁_succ θ i)).trans (extend₁_succ φ _)).symm

/-- The face omitting the vertex `1` commutes with the extensions. -/
theorem δ_one_extend₁ {n' n : SimplexCategory} (θ : n' ⟶ n) :
    SimplexCategory.δ (1 : Fin (n'.len + 3)) ≫ extend₁ θ =
      extend₀ θ ≫ SimplexCategory.δ (1 : Fin (n.len + 3)) := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))
  change (extend₁ θ).toOrderHom ((Fin.succ 0).succAbove i) =
    (Fin.succ 0).succAbove ((extend₀ θ).toOrderHom i)
  induction i using Fin.cases with
  | zero => rw [extend₀_zero, Fin.succ_succAbove_zero, Fin.succ_succAbove_zero, extend₁_zero]
  | succ i =>
    rw [extend₀_succ, Fin.succ_succAbove_succ, Fin.succ_succAbove_succ, Fin.succAbove_zero,
      Fin.succAbove_zero]
    exact extend₁_succ θ i

/-- The horn filler of an edge, from its faces. -/
theorem exists_filler (h : InfinityCat.IsCoCartesianEdge p f) {n : ℕ} (A : C _⦋n + 1⦌)
    (B : Fin (n + 1) → C _⦋n + 1⦌) (T : D _⦋n + 2⦌)
    (hAB : ∀ i, C.δ i.succ A = C.δ 1 (B i))
    (hBB : ∀ (i l : Fin (n + 1)) (hil : i < l),
      C.δ l.succ (B i) =
        C.δ (i.succ.succ.castPred
          (Fin.ne_last_of_lt (Fin.succ_lt_succ_iff.2 (Fin.succ_lt_succ_iff.2 hil)))) (B l))
    (hf : C.map (initialEdge n).op (B (Fin.last n)) = f)
    (hA : p.app _ A = D.δ 1 T) (hB : ∀ i, p.app _ (B i) = D.δ i.succ.succ T) :
    ∃ σ : C _⦋n + 2⦌, C.δ 1 σ = A ∧ (∀ i, C.δ i.succ.succ σ = B i) ∧ p.app _ σ = T ∧
      C.map (firstEdge n).op σ = f := by
  let F : ∀ j : Fin (n + 3), j ≠ 0 → ((Δ[n + 1] : SSet.{u}) ⟶ C) :=
    fun j hj ↦ SSet.yonedaEquiv.symm (Fin.cases A B (j.pred hj))
  have hF : SSet.horn.IsCompatible F := by
    intro j k hj hk hjk
    apply SSet.yonedaEquiv.injective
    obtain ⟨j, rfl⟩ := j.eq_succ_of_ne_zero hj
    obtain ⟨k, rfl⟩ := k.eq_succ_of_ne_zero hk
    simp only [InfinityCat.yonedaEquiv_δ_comp, F, Equiv.apply_symm_apply, Fin.pred_succ]
    induction j using Fin.cases with
    | zero =>
      obtain ⟨l, rfl⟩ := k.eq_succ_of_ne_zero (by rintro rfl; exact lt_irrefl _ hjk)
      exact hAB l
    | succ i =>
      obtain ⟨l, rfl⟩ := k.eq_succ_of_ne_zero (by
        rintro rfl; exact absurd (Fin.succ_lt_succ_iff.1 hjk) (Fin.not_lt.2 (Fin.zero_le _)))
      exact hBB i l (Fin.succ_lt_succ_iff.1 (Fin.succ_lt_succ_iff.1 hjk))
  obtain ⟨σ₀, hσ₀⟩ := hF.exists_desc
  have hτ : σ₀ ≫ p = Λ[n + 2, 0].ι ≫ SSet.yonedaEquiv.symm T := by
    refine SSet.horn.hom_ext' fun j hj ↦ SSet.yonedaEquiv.injective ?_
    rw [← Category.assoc, hσ₀, SSet.horn.ι_ι_assoc, InfinityCat.yonedaEquiv_δ_comp,
      SSet.yonedaEquiv_comp]
    obtain ⟨j, rfl⟩ := j.eq_succ_of_ne_zero hj
    simp only [F, Equiv.apply_symm_apply, Fin.pred_succ]
    induction j using Fin.cases with
    | zero => exact hA
    | succ i => exact hB i
  have hedge : σ₀.app _ (InfinityCat.hornInitialEdge n) = f := by
    have he : InfinityCat.hornInitialEdge.{u} n =
        (SSet.horn.ι.{u} 0 (Fin.last (n + 2)) (by simp [Fin.ext_iff])).app _
          (SSet.stdSimplex.objEquiv.symm (initialEdge n)) := by
      refine Subtype.ext (SSet.stdSimplex.objEquiv.injective ?_)
      refine (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))).trans
        (initialEdge_δ n).symm
      fin_cases i <;> rfl
    rw [he, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hσ₀]
    exact hf
  obtain ⟨σ, hσ, hσp⟩ := h n σ₀ (SSet.yonedaEquiv.symm T) hτ hedge
  have key : ∀ j (hj : j ≠ 0), C.δ j (SSet.yonedaEquiv σ) = Fin.cases A B (j.pred hj) :=
    fun j hj ↦ by
      rw [← InfinityCat.yonedaEquiv_δ_comp, ← SSet.horn.ι_ι 0 j hj, Category.assoc, hσ, hσ₀]
      exact Equiv.apply_symm_apply _ _
  refine ⟨SSet.yonedaEquiv σ, ?_, fun i ↦ ?_, ?_, ?_⟩
  · exact key 1 (by simp)
  · exact key i.succ.succ (Fin.succ_ne_zero _)
  · rw [← SSet.yonedaEquiv_comp, hσp, Equiv.apply_symm_apply]
  · rw [← initialEdge_δ, op_comp, Functor.map_comp_apply]
    refine Eq.trans ?_ hf
    exact congrArg (C.map (initialEdge n).op) (key (Fin.last (n + 1)).succ (Fin.succ_ne_zero _))

/-- The first component of the map of slices omits the vertex `1`. -/
theorem leg₀_fst_sliceMap {n : SimplexCategory}
    (η : (SSet.sliceUnder (SSet.yonedaEquiv.symm f)).obj (op n)) :
    leg₀ _ ((pullback.fst (vertexMap p f) (sourceMap p f)).app _ ((sliceMap p f).app _ η)) =
      C.δ 1 (leg₁ _ η) :=
  (congrArg (fun g : SSet.sliceUnder (SSet.yonedaEquiv.symm f) ⟶ _ ↦
    leg₀ _ (g.app (op n) η)) (pullback.lift_fst (f := vertexMap p f) (g := sourceMap p f)
      _ _ _)).trans (leg₀_restrict (δ_comp_edge f) η)

/-- The second component of the map of slices composes with `p`. -/
theorem leg₁_snd_sliceMap {n : SimplexCategory}
    (η : (SSet.sliceUnder (SSet.yonedaEquiv.symm f)).obj (op n)) :
    leg₁ _ ((pullback.snd (vertexMap p f) (sourceMap p f)).app _ ((sliceMap p f).app _ η)) =
      p.app _ (leg₁ _ η) :=
  (congrArg (fun g : SSet.sliceUnder (SSet.yonedaEquiv.symm f) ⟶ _ ↦
    leg₁ _ (g.app (op n) η)) (pullback.lift_snd (f := vertexMap p f) (g := sourceMap p f)
      _ _ _)).trans (leg₁_push p (edge_comp p f) η)

/-- The two components of a simplex of the fibre product agree in `D`. -/
theorem leg_condition {n : SimplexCategory}
    (z : (pullback (vertexMap p f) (sourceMap p f)).obj (op n)) :
    p.app _ (leg₀ _ ((pullback.fst (vertexMap p f) (sourceMap p f)).app _ z)) =
      D.δ 1 (leg₁ _ ((pullback.snd (vertexMap p f) (sourceMap p f)).app _ z)) := by
  have h : (vertexMap p f).app _ ((pullback.fst (vertexMap p f) (sourceMap p f)).app _ z) =
      (sourceMap p f).app _ ((pullback.snd (vertexMap p f) (sourceMap p f)).app _ z) :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := vertexMap p f) (g := sourceMap p f)) (op n)) z
  have h₀ := leg₀_push (r := SSet.const (C.δ 1 f)) p (SSet.const_comp _ _)
    ((pullback.fst (vertexMap p f) (sourceMap p f)).app (op n) z)
  have h₁ := leg₀_restrict (r := SSet.yonedaEquiv.symm (p.app _ f))
    ((δ_comp_edge _).trans (congrArg SSet.const (NatTrans.naturality_apply p _ f).symm))
    ((pullback.snd (vertexMap p f) (sourceMap p f)).app (op n) z)
  exact h₀.symm.trans ((congrArg (leg₀ (SSet.const (p.app _ (C.δ 1 f)))) h).trans h₁)

/-- The faces of the first component of a simplex of the fibre product. -/
theorem leg₀_fst_δ {k : ℕ} (i : Fin (k + 2))
    (z : (pullback (vertexMap p f) (sourceMap p f)) _⦋k + 1⦌) :
    leg₀ _ ((pullback.fst (vertexMap p f) (sourceMap p f)).app _
        ((pullback (vertexMap p f) (sourceMap p f)).δ i z)) =
      C.δ i.succ (leg₀ _ ((pullback.fst (vertexMap p f) (sourceMap p f)).app _ z) :
        C _⦋k + 2⦌) :=
  (congrArg (leg₀ (SSet.const (C.δ 1 f))) (NatTrans.naturality_apply
    (pullback.fst (vertexMap p f) (sourceMap p f)) (SimplexCategory.δ i).op z)).trans
    ((leg₀_map _ (SimplexCategory.δ i) _).trans
      (congrArg (fun g : ⦋k + 1⦌ ⟶ ⦋k + 2⦌ ↦ C.map g.op _) (extend₀_δ i)))

/-- The faces of the second component of a simplex of the fibre product. -/
theorem leg₁_snd_δ {k : ℕ} (i : Fin (k + 2))
    (z : (pullback (vertexMap p f) (sourceMap p f)) _⦋k + 1⦌) :
    leg₁ _ ((pullback.snd (vertexMap p f) (sourceMap p f)).app _
        ((pullback (vertexMap p f) (sourceMap p f)).δ i z)) =
      D.δ i.succ.succ (leg₁ _ ((pullback.snd (vertexMap p f) (sourceMap p f)).app _ z) :
        D _⦋k + 3⦌) :=
  (congrArg (leg₁ (SSet.yonedaEquiv.symm (p.app _ f))) (NatTrans.naturality_apply
    (pullback.snd (vertexMap p f) (sourceMap p f)) (SimplexCategory.δ i).op z)).trans
    ((leg₁_map _ (SimplexCategory.δ i) _).trans
      (congrArg (fun g : ⦋k + 2⦌ ⟶ ⦋k + 3⦌ ↦ D.map g.op _) (extend₁_δ i)))

/-- The image of a simplex under the map of slices is fixed by the two components. -/
theorem sliceMap_app_eq {n : SimplexCategory}
    (η : (SSet.sliceUnder (SSet.yonedaEquiv.symm f)).obj (op n))
    (z : (pullback (vertexMap p f) (sourceMap p f)).obj (op n))
    (h₀ : C.δ 1 (leg₁ _ η) =
      leg₀ _ ((pullback.fst (vertexMap p f) (sourceMap p f)).app _ z))
    (h₁ : p.app _ (leg₁ _ η) =
      leg₁ _ ((pullback.snd (vertexMap p f) (sourceMap p f)).app _ z)) :
    (sliceMap p f).app _ η = z := by
  apply SSet.yonedaEquiv.symm.injective
  refine pullback.hom_ext ?_ ?_ <;>
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp] <;>
    refine congrArg SSet.yonedaEquiv.symm ?_
  · exact leg₀_injective _ ((leg₀_fst_sliceMap η).trans h₀)
  · exact leg₁_injective _ ((leg₁_snd_sliceMap η).trans h₁)

/-- A coCartesian edge gives surjectivity on vertices. -/
theorem hasLiftingProperty_sliceMap_zero (h : InfinityCat.IsCoCartesianEdge p f) :
    HasLiftingProperty (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).ι (sliceMap p f) := by
  constructor
  intro u v sq
  let a := (pullback.fst (vertexMap p f) (sourceMap p f)).app _ (SSet.yonedaEquiv v)
  let b := (pullback.snd (vertexMap p f) (sourceMap p f)).app _ (SSet.yonedaEquiv v)
  have hsrc : C.δ (Fin.succ 0 : Fin 2) (leg₀ _ a : C _⦋1⦌) = C.δ 1 f := by
    refine Eq.trans ?_ ((map_first_leg₀ _ a).trans (SSet.yonedaEquiv_const _))
    exact congrArg (fun g : ⦋0⦌ ⟶ ⦋1⦌ ↦ C.map g.op (leg₀ _ a))
      (SimplexCategory.Hom.ext_zero_left _ _ rfl)
  have hedge : p.app _ f = D.δ ((0 : Fin 1).succ.succ) (leg₁ _ b : D _⦋2⦌) := by
    refine (Equiv.apply_symm_apply _ _).symm.trans ((map_firstEdge_leg₁ _ b).symm.trans ?_)
    exact congrArg (fun g : ⦋1⦌ ⟶ ⦋2⦌ ↦ D.map g.op (leg₁ _ b))
      (SimplexCategory.Hom.ext_one_left _ _ rfl rfl)
  obtain ⟨σ, h₁, -, h₃, h₄⟩ := exists_filler h (n := 0) (leg₀ _ a) (fun _ ↦ f) (leg₁ _ b)
    (fun i ↦ by fin_cases i; exact hsrc)
    (fun i l hil ↦ absurd hil (by fin_cases i; fin_cases l; exact lt_irrefl _))
    (by
      rw [show initialEdge 0 = 𝟙 _ from SimplexCategory.Hom.ext_one_left _ _ rfl rfl]
      simp)
    (leg_condition _) (fun i ↦ by fin_cases i; exact hedge)
  let η := ofLeg₁ (n := ⦋0⦌) _ σ (h₄.trans (Equiv.apply_symm_apply _ _).symm)
  refine ⟨⟨{ l := SSet.yonedaEquiv.symm η, fac_left := SSet.boundary.hom_ext₀,
             fac_right := SSet.yonedaEquiv.injective ?_ }⟩⟩
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact sliceMap_app_eq η _ (by rw [leg₁_ofLeg₁]; exact h₁) (by rw [leg₁_ofLeg₁]; exact h₃)

/-- Faces of a compatible family of simplices of the slice under an edge. -/
theorem δ_leg₁_boundary {k : ℕ} {r : Δ[1] ⟶ C}
    (u : (∂Δ[k + 1] : SSet.{u}) ⟶ SSet.sliceUnder r) (i l : Fin (k + 1))
    (hil : i ≤ l) :
    C.δ l.succ.succ (leg₁ r (SSet.yonedaEquiv (SSet.boundary.ι i.castSucc ≫ u))) =
      C.δ (i.succ.succ : Fin (k + 3)) (leg₁ r (SSet.yonedaEquiv (SSet.boundary.ι l.succ ≫ u))) := by
  obtain _ | k := k
  · obtain rfl : i = 0 := by fin_cases i; rfl
    obtain rfl : l = 0 := by fin_cases l; rfl
    have e : SimplexCategory.δ ((0 : Fin 1).succ.succ) = firstEdge 0 :=
      SimplexCategory.Hom.ext_one_left _ _ rfl rfl
    exact ((congrArg (fun g : ⦋1⦌ ⟶ ⦋2⦌ ↦ C.map g.op _) e).trans
      (map_firstEdge_leg₁ _ _)).trans
      ((congrArg (fun g : ⦋1⦌ ⟶ ⦋2⦌ ↦ C.map g.op _) e).trans (map_firstEdge_leg₁ _ _)).symm
  · rw [SimplicialObject.δ_def, SimplicialObject.δ_def, ← extend₁_δ, ← extend₁_δ]
    refine (leg₁_map _ _ _).symm.trans ((congrArg (leg₁ _) ?_).trans (leg₁_map _ _ _))
    rw [← SimplicialObject.δ_def, ← SimplicialObject.δ_def,
      ← InfinityCat.yonedaEquiv_δ_comp, ← InfinityCat.yonedaEquiv_δ_comp]
    congr 1
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    rw [← cancel_mono (SSet.Subcomplex.ι _), Category.assoc, Category.assoc,
      SSet.boundary.ι_ι, SSet.boundary.ι_ι]
    exact (SSet.stdSimplex.δ_comp_δ hil).symm

/-- A coCartesian edge gives the lifts against the boundaries of positive dimension. -/
theorem hasLiftingProperty_sliceMap_succ (h : InfinityCat.IsCoCartesianEdge p f) (k : ℕ) :
    HasLiftingProperty (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).ι (sliceMap p f) := by
  constructor
  intro u v sq
  let a := (pullback.fst (vertexMap p f) (sourceMap p f)).app _ (SSet.yonedaEquiv v)
  let b := (pullback.snd (vertexMap p f) (sourceMap p f)).app _ (SSet.yonedaEquiv v)
  let η : Fin (k + 2) → (SSet.sliceUnder (SSet.yonedaEquiv.symm f)).obj (op ⦋k⦌) :=
    fun i ↦ SSet.yonedaEquiv (SSet.boundary.ι i ≫ u)
  have hη : ∀ i, (sliceMap p f).app _ (η i) =
      (pullback (vertexMap p f) (sourceMap p f)).δ i (SSet.yonedaEquiv v) := fun i ↦ by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, sq.w, SSet.boundary.ι_ι_assoc,
      InfinityCat.yonedaEquiv_δ_comp]
  have hη₀ : ∀ i, C.δ i.succ (leg₀ _ a : C _⦋k + 2⦌) = C.δ 1 (leg₁ _ (η i)) := fun i ↦ by
    refine Eq.trans ?_ (leg₀_fst_sliceMap (p := p) (η i))
    rw [hη]
    exact (leg₀_fst_δ i _).symm
  have hη₁ : ∀ i, p.app _ (leg₁ _ (η i)) = D.δ i.succ.succ (leg₁ _ b : D _⦋k + 3⦌) := fun i ↦ by
    refine (leg₁_snd_sliceMap (p := p) (η i)).symm.trans ?_
    rw [hη]
    exact leg₁_snd_δ i _
  obtain ⟨σ, h₁, h₂, h₃, h₄⟩ := exists_filler h (n := k + 1) (leg₀ _ a) (fun i ↦ leg₁ _ (η i))
    (leg₁ _ b) hη₀ (fun i l hil ↦ by
      obtain ⟨l, rfl⟩ := l.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hil)
      obtain ⟨i, rfl⟩ := i.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hil)
      refine (δ_leg₁_boundary u i l (Fin.castSucc_lt_succ_iff.1 hil)).trans ?_
      exact congrArg (fun j : Fin (k + 3) ↦ C.δ j (leg₁ _ (η l.succ))) (Fin.ext rfl))
    ((map_firstEdge_leg₁ _ (η (Fin.last _))).trans (Equiv.apply_symm_apply _ _))
    (leg_condition _) hη₁
  let l := ofLeg₁ (n := ⦋k + 1⦌) _ σ (h₄.trans (Equiv.apply_symm_apply _ _).symm)
  refine ⟨⟨{ l := SSet.yonedaEquiv.symm l, fac_left := SSet.boundary.hom_ext fun i ↦
      SSet.yonedaEquiv.injective (leg₁_injective _ ?_),
             fac_right := SSet.yonedaEquiv.injective ?_ }⟩⟩
  · rw [SSet.boundary.ι_ι_assoc, InfinityCat.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
      SimplicialObject.δ_def, leg₁_map, leg₁_ofLeg₁, extend₁_δ]
    exact h₂ i
  · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact sliceMap_app_eq l _ (by rw [leg₁_ofLeg₁]; exact h₁) (by rw [leg₁_ofLeg₁]; exact h₃)

/-- The simplices of the horn obtained by extending those of the boundary by the first edge. -/
theorem extend₁_mem_horn {n d : ℕ} (x : (∂Δ[n] : SSet.{u}) _⦋d⦌) :
    SSet.stdSimplex.objEquiv.symm (extend₁ (SSet.stdSimplex.objEquiv x.1)) ∈
      (SSet.horn.{u} (n + 2) 0).obj (op ⦋d + 2⦌) := by
  obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range x.1).1 x.2
  refine (SSet.mem_horn_iff_notMem_range _ _).2 ⟨j.succ.succ, Fin.succ_ne_zero _, ?_⟩
  rintro ⟨i, hi⟩
  change (extend₁ (SSet.stdSimplex.objEquiv x.1)).toOrderHom i = j.succ.succ at hi
  induction i using Fin.cases with
  | zero => exact (Fin.succ_ne_zero _) (hi.symm.trans (extend₁_zero _))
  | succ i =>
    induction i using Fin.cases with
    | zero => exact (Fin.succ_ne_zero _) (Fin.succ_injective _ (hi.symm.trans (extend₁_one _)))
    | succ i =>
      exact hj ⟨i, Fin.succ_injective _ (Fin.succ_injective _ ((extend₁_succ _ i).symm.trans hi))⟩

/-- Lifts against all the boundaries give the horn fillers. -/
theorem isCoCartesianEdge_of_hasLiftingProperty
    (h : ∀ n, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι (sliceMap p f)) :
    InfinityCat.IsCoCartesianEdge p f := by
  intro n σ₀ τ hτ hedge
  have hcomp : ∀ {d : ℕ} (x : (Λ[n + 2, 0] : SSet.{u}) _⦋d⦌),
      p.app _ (σ₀.app _ x) = D.map (SSet.stdSimplex.objEquiv x.1).op (SSet.yonedaEquiv τ) :=
    fun x ↦ by
      refine (congrArg (fun g : (Λ[n + 2, 0] : SSet.{u}) ⟶ D ↦ g.app _ x) hτ).trans ?_
      refine Eq.trans ?_ (NatTrans.naturality_apply τ (SSet.stdSimplex.objEquiv x.1).op _)
      exact congrArg (τ.app _)
        (SSet.stdSimplex.objEquiv.injective (Category.comp_id (SSet.stdSimplex.objEquiv x.1)).symm)
  have hnat : ∀ {d d' : ℕ} (g : ⦋d'⦌ ⟶ ⦋d⦌) (x : (Λ[n + 2, 0] : SSet.{u}) _⦋d⦌)
      (y : (Λ[n + 2, 0] : SSet.{u}) _⦋d'⦌),
      SSet.stdSimplex.objEquiv y.1 = g ≫ SSet.stdSimplex.objEquiv x.1 →
      C.map g.op (σ₀.app _ x) = σ₀.app _ y := fun g x y hy ↦ by
    rw [← NatTrans.naturality_apply]
    exact congrArg (σ₀.app _) (Subtype.ext (SSet.stdSimplex.objEquiv.injective hy).symm)
  have hfirst : SSet.stdSimplex.objEquiv (InfinityCat.hornInitialEdge.{u} n).1 = firstEdge n := by
    refine SimplexCategory.Hom.ext_one_left _ _ ?_ ?_ <;> rfl
  let face₁ : (Λ[n + 2, 0] : SSet.{u}) _⦋n + 1⦌ :=
    (SSet.horn.ι.{u} 0 1 (by simp)).app _ (SSet.stdSimplex.objEquiv.symm (𝟙 _))
  have hface₁ : SSet.stdSimplex.objEquiv face₁.1 = SimplexCategory.δ 1 :=
    Category.id_comp (SimplexCategory.δ (1 : Fin (n + 3)))
  have ha : C.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op (σ₀.app _ face₁) =
      SSet.yonedaEquiv (SSet.const (C.δ 1 f)) := by
    rw [SSet.yonedaEquiv_const, ← hedge, SimplicialObject.δ_def]
    refine (hnat _ face₁ (InfinityCat.hornVertex n 0 0) ?_).trans
      (hnat _ (InfinityCat.hornInitialEdge n) (InfinityCat.hornVertex n 0 0) ?_).symm
    · rw [hface₁]
      exact SimplexCategory.Hom.ext_zero_left _ _ rfl
    · rw [hfirst]
      exact SimplexCategory.Hom.ext_zero_left _ _ rfl
  let a : (SSet.sliceUnderVertex (C.δ 1 f)).obj (op ⦋n⦌) := ofLeg₀ _ (σ₀.app _ face₁) ha
  have hb : D.map (firstEdge n).op (SSet.yonedaEquiv τ) =
      SSet.yonedaEquiv (SSet.yonedaEquiv.symm (p.app _ f)) := by
    rw [Equiv.apply_symm_apply, ← hedge, hcomp, hfirst]
  let b := ofLeg₁ (n := ⦋n⦌) (SSet.yonedaEquiv.symm (p.app _ f)) (SSet.yonedaEquiv τ) hb
  let joined {d : ℕ} (x : (∂Δ[n] : SSet.{u}) _⦋d⦌) : (Λ[n + 2, 0] : SSet.{u}) _⦋d + 2⦌ :=
    ⟨_, extend₁_mem_horn x⟩
  have hjoined : ∀ {d : ℕ} (x : (∂Δ[n] : SSet.{u}) _⦋d⦌),
      SSet.stdSimplex.objEquiv (joined x).1 = extend₁ (SSet.stdSimplex.objEquiv x.1) :=
    fun x ↦ Equiv.apply_symm_apply _ _
  have hjedge : ∀ {d : ℕ} (x : (∂Δ[n] : SSet.{u}) _⦋d⦌), C.map (firstEdge d).op
      (σ₀.app _ (joined x)) = SSet.yonedaEquiv (SSet.yonedaEquiv.symm f) := fun x ↦ by
    rw [Equiv.apply_symm_apply, ← hedge]
    refine hnat _ _ _ ?_
    rw [hjoined, hfirst]
    exact (firstEdge_extend₁ _).symm
  let u : (∂Δ[n] : SSet.{u}) ⟶ SSet.sliceUnder (SSet.yonedaEquiv.symm f) :=
    { app := fun d ↦ ↾fun x ↦ ofLeg₁ _ (σ₀.app _ (joined (d := d.unop.len) x)) (hjedge _)
      naturality := fun d d' θ ↦ by
        ext x
        refine leg₁_injective _ ((leg₁_ofLeg₁ _ _ (hjedge _)).trans ?_)
        refine Eq.trans ?_ (leg₁_map _ θ.unop (ofLeg₁ _ _ (hjedge x))).symm
        rw [leg₁_ofLeg₁]
        refine (hnat _ _ _ ?_).symm
        rw [hjoined, hjoined]
        exact extend₁_comp θ.unop (SSet.stdSimplex.objEquiv x.1) }
  have hu : ∀ {d : ℕ} (x : (∂Δ[n] : SSet.{u}) _⦋d⦌),
      leg₁ _ (u.app _ x) = σ₀.app _ (joined x) := fun x ↦ leg₁_ofLeg₁ _ _ (hjedge x)
  have hab : SSet.yonedaEquiv.symm a ≫ vertexMap p f =
      SSet.yonedaEquiv.symm b ≫ sourceMap p f := by
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
    refine congrArg SSet.yonedaEquiv.symm (leg₀_injective _ ?_)
    refine (leg₀_push p (SSet.const_comp _ _) a).trans (Eq.symm ((leg₀_restrict _ b).trans ?_))
    rw [leg₀_ofLeg₀, leg₁_ofLeg₁, hcomp, hface₁]
    rfl
  let v := pullback.lift _ _ hab
  have sq : CommSq u (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι (sliceMap p f) v := by
    constructor
    refine NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    obtain ⟨d⟩ := d
    induction d using SimplexCategory.rec with | _ d =>
    refine sliceMap_app_eq (u.app (op ⦋d⦌) x) (v.app (op ⦋d⦌) x.1) ?_ ?_
    · rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, pullback.lift_fst]
      refine Eq.trans ?_ (leg₀_map _ (SSet.stdSimplex.objEquiv x.1) a).symm
      rw [leg₀_ofLeg₀, hu]
      have mem : SSet.stdSimplex.objEquiv.symm
          (extend₀ (SSet.stdSimplex.objEquiv x.1) ≫ SimplexCategory.δ (1 : Fin (n + 3))) ∈
          (SSet.horn.{u} (n + 2) 0).obj (op ⦋d + 1⦌) := by
        have := ((Λ[n + 2, 0] : SSet.{u}).map
          (extend₀ (SSet.stdSimplex.objEquiv x.1)).op face₁).2
        refine (congrArg (· ∈ (SSet.horn.{u} (n + 2) 0).obj (op ⦋d + 1⦌)) ?_).mp this
        exact SSet.stdSimplex.objEquiv.injective ((congrArg
          (extend₀ (SSet.stdSimplex.objEquiv x.1) ≫ ·) hface₁).trans
            (Equiv.apply_symm_apply _ _).symm)
      refine (hnat (SimplexCategory.δ (1 : Fin (d + 3))) _ ⟨_, mem⟩ ?_).trans
        (hnat _ _ ⟨_, mem⟩ ?_).symm
      · rw [hjoined, Equiv.apply_symm_apply]
        exact (δ_one_extend₁ _).symm
      · rw [hface₁, Equiv.apply_symm_apply]
    · rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, pullback.lift_snd]
      refine Eq.trans ?_ (leg₁_map _ (SSet.stdSimplex.objEquiv x.1) b).symm
      rw [leg₁_ofLeg₁, hu, hcomp, hjoined]
  obtain ⟨⟨l⟩⟩ := (h n).sq_hasLift sq
  let σ : C _⦋n + 2⦌ := leg₁ _ (SSet.yonedaEquiv l.l)
  have hl : (sliceMap p f).app _ (SSet.yonedaEquiv l.l) = SSet.yonedaEquiv v := by
    rw [← SSet.yonedaEquiv_comp, l.fac_right]
  have hσa : C.δ 1 σ = σ₀.app _ face₁ := by
    refine (leg₀_fst_sliceMap (p := p) _).symm.trans ?_
    rw [hl, ← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
    exact leg₀_ofLeg₀ _ _ _
  have hσb : p.app _ σ = SSet.yonedaEquiv τ := by
    refine (leg₁_snd_sliceMap (p := p) _).symm.trans ?_
    rw [hl, ← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
    exact leg₁_ofLeg₁ _ _ _
  refine ⟨SSet.yonedaEquiv.symm σ, SSet.horn.hom_ext' fun j hj ↦ SSet.yonedaEquiv.injective ?_,
    by rw [SSet.yonedaEquiv_symm_comp, hσb, Equiv.symm_apply_apply]⟩
  rw [SSet.horn.ι_ι_assoc, InfinityCat.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
    SSet.yonedaEquiv_comp]
  obtain ⟨j, rfl⟩ := j.eq_succ_of_ne_zero hj
  induction j using Fin.cases with
  | zero => exact hσa
  | succ i =>
    obtain _ | k := n
    · obtain rfl : i = 0 := by fin_cases i; rfl
      have e : SimplexCategory.δ (2 : Fin 3) = firstEdge 0 :=
        SimplexCategory.Hom.ext_one_left _ _ rfl rfl
      refine ((congrArg (fun g : ⦋1⦌ ⟶ ⦋2⦌ ↦ C.map g.op σ) e).trans
        ((map_firstEdge_leg₁ _ _).trans ((Equiv.apply_symm_apply _ _).trans hedge.symm))).trans ?_
      refine congrArg (σ₀.app _) (Subtype.ext (SSet.stdSimplex.objEquiv.injective ?_))
      exact hfirst.trans (e.symm.trans (Category.id_comp _).symm)
    · let x := SSet.yonedaEquiv (SSet.boundary.ι.{u} i)
      have hx : SSet.stdSimplex.objEquiv x.1 = SimplexCategory.δ i :=
        Category.id_comp (SimplexCategory.δ i)
      have := congrArg (fun z ↦ leg₁ _ (SSet.yonedaEquiv z))
        (SSet.boundary.ι i ≫= l.fac_left)
      rw [SSet.boundary.ι_ι_assoc, InfinityCat.yonedaEquiv_δ_comp, SimplicialObject.δ_def,
        leg₁_map, extend₁_δ, SSet.yonedaEquiv_comp, hu] at this
      refine this.trans (congrArg (σ₀.app _) (Subtype.ext
        (SSet.stdSimplex.objEquiv.injective ?_)))
      rw [hjoined, hx, extend₁_δ]
      exact (Category.id_comp (SimplexCategory.δ (i.succ.succ : Fin (k + 4)))).symm

/-- An edge has the horn-filling property exactly when the map of slices is a trivial Kan
fibration. -/
theorem trivialFibrations_sliceMap_iff (p : C ⟶ D) (f : C _⦋1⦌) :
    SSet.trivialFibrations (sliceMap p f) ↔ InfinityCat.IsCoCartesianEdge p f := by
  rw [SSet.trivialFibrations, SSet.rlp_monomorphisms]
  constructor
  · exact fun h ↦ isCoCartesianEdge_of_hasLiftingProperty fun n ↦
      h _ (SSet.modelCategoryQuillen.boundary_ι_mem_I n)
  · rintro h _ _ _ ⟨n⟩
    cases n with
    | zero => exact hasLiftingProperty_sliceMap_zero h
    | succ k => exact hasLiftingProperty_sliceMap_succ h k

/-- A morphism is `p`-coCartesian exactly when `p` is an inner fibration and the map
`C_{f/} ⟶ C_{c₁/} ×_{D_{p c₁/}} D_{p f/}` is a trivial Kan fibration. -/
theorem isCoCartesianMorphism_iff (p : C ⟶ D) (f : C _⦋1⦌) :
    InfinityCat.IsCoCartesianMorphism p f ↔
      SSet.InnerFibration p ∧ SSet.trivialFibrations (sliceMap p f) := by
  rw [trivialFibrations_sliceMap_iff]
  rfl

end FoundationalLemmas.CoCartesianSlice
