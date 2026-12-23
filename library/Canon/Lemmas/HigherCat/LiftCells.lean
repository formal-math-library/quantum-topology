import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.CategoryTheory.LiftingProperties.Basic

/-!
# Lifting along a filtration by cells over a simplicial set

Let `π : X ⟶ N` be a map of simplicial sets and `M` a subcomplex of `X`. Suppose that for every
nondegenerate simplex `σ` of `N` there is a cell `c σ : Z σ ⟶ X` whose simplices lie over the
faces and degeneracies of `σ`, and which is a bijection from its simplices outside the part lying
in `M` or over lower dimensions onto the corresponding simplices of `X` over `σ`. Then the
inclusion of `M` lifts against a map `p` as soon as every cell, relative to that part, does.

## Main result

* `HigherCat.hasLiftingProperty_ι_of_cells`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {X N E B : SSet.{u}} (π : X ⟶ N) (M : X.Subcomplex)

/-- The part of `X` that lies in `M` or over the simplices of `N` of dimension less than `n`. -/
noncomputable def cellStage (n : ℕ) : X.Subcomplex :=
  M ⊔ (N.skeleton n).preimage π

theorem mem_cellStage_iff {n : ℕ} {k : SimplexCategoryᵒᵖ} (x : X.obj k) :
    x ∈ (cellStage π M n).obj k ↔ x ∈ M.obj k ∨ π.app k x ∈ (N.skeleton n).obj k :=
  Iff.rfl

theorem cellStage_mono {m n : ℕ} (h : m ≤ n) : cellStage π M m ≤ cellStage π M n :=
  sup_le_sup_left (fun k _ hx => N.skeleton.monotone h k hx) M

/-- A simplex of `X` outside a stage that lies in the next one lies over a degeneracy of a
nondegenerate simplex of the dimension of that stage. -/
theorem exists_of_mem_cellStage_succ {n k : ℕ} {x : X _⦋k⦌}
    (hx : x ∈ (cellStage π M (n + 1)).obj _) (hx' : x ∉ (cellStage π M n).obj _) :
    ∃ (σ : N.nonDegenerate n) (f : ⦋k⦌ ⟶ ⦋n⦌), Epi f ∧ π.app _ x = N.map f.op σ.1 := by
  rw [mem_cellStage_iff, not_or] at hx'
  obtain ⟨m, f, hf, σ, e⟩ := N.exists_nonDegenerate (π.app _ x)
  have hσ : ∀ l, σ.1 ∈ (N.skeleton l).obj _ ↔ π.app _ x ∈ (N.skeleton l).obj _ := by
    intro l
    refine ⟨fun h => e ▸ (N.skeleton l).map f.op h, fun h => ?_⟩
    have : IsSplitEpi f := isSplitEpi_of_epi f
    have h' := (N.skeleton l).map (section_ f).op (e ▸ h)
    rwa [Set.mem_preimage, ← Functor.map_comp_apply, ← op_comp, IsSplitEpi.id, op_id,
      Functor.map_id_apply] at h'
  have h₁ : m < n + 1 :=
    (N.mem_skeleton_obj_iff_of_nonDegenerate σ _).1
      ((hσ _).2 (((mem_cellStage_iff π M x).1 hx).resolve_left hx'.1))
  have h₂ : ¬ m < n := fun h =>
    hx'.2 ((hσ _).1 ((N.mem_skeleton_obj_iff_of_nonDegenerate σ _).2 h))
  obtain rfl : m = n := by omega
  exact ⟨σ, f, hf, e⟩

/-- A simplex over a simplex `σ` of dimension `n` outside the stage `n` lies over a degeneracy of
`σ`: the operator from `σ` to it is an epimorphism. -/
theorem epi_of_notMem_cellStage {n k : ℕ} {x : X _⦋k⦌} (σ : N _⦋n⦌) (f : ⦋k⦌ ⟶ ⦋n⦌)
    (e : π.app _ x = N.map f.op σ) (hx : x ∉ (cellStage π M n).obj _) : Epi f := by
  by_contra hf
  refine hx (Or.inr ?_)
  change π.app _ x ∈ (N.skeleton n).obj _
  rw [e, ← Limits.image.fac f, op_comp, Functor.map_comp_apply]
  refine (N.skeleton n).map _ ?_
  have key : ∀ (m : SimplexCategory) (y : N.obj (op m)), m.len < n →
      y ∈ (N.skeleton n).obj (op m) := by
    intro m
    induction m using SimplexCategory.rec with | _ m => exact fun y hm => N.mem_skeleton y hm
  have hlt : (Limits.image f).len < n := by
    refine lt_of_le_of_ne (SimplexCategory.len_le_of_mono (Limits.image.ι f)) fun h => hf ?_
    have : IsIso (Limits.image.ι f) := SimplexCategory.isIso_of_bijective (by
      have hinj : Function.Injective (Limits.image.ι f).toOrderHom :=
        SimplexCategory.mono_iff_injective.1 inferInstance
      exact (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp [h]⟩)
    rw [← Limits.image.fac f]
    infer_instance
  exact key _ _ hlt

variable {Z : ∀ {n : ℕ}, N.nonDegenerate n → SSet.{u}}
  (c : ∀ {n : ℕ} (σ : N.nonDegenerate n), Z σ ⟶ X) (p : E ⟶ B)

/-- The cells of the nondegenerate simplices of `N` are attached one dimension at a time: `M`
lifts against `p` when every cell does so, relative to the part of it in the earlier stage. -/
theorem hasLiftingProperty_ι_of_cells
    (hproj : ∀ {n : ℕ} (σ : N.nonDegenerate n) {k : ℕ} (z : (Z σ) _⦋k⦌),
      ∃ f : ⦋k⦌ ⟶ ⦋n⦌, π.app _ ((c σ).app _ z) = N.map f.op σ.1)
    (hsurj : ∀ {n : ℕ} (σ : N.nonDegenerate n) {k : ℕ} (x : X _⦋k⦌) (f : ⦋k⦌ ⟶ ⦋n⦌) [Epi f],
      π.app _ x = N.map f.op σ.1 → ∃ z, (c σ).app _ z = x)
    (hinj : ∀ {n : ℕ} (σ : N.nonDegenerate n) {k : ℕ} (z z' : (Z σ) _⦋k⦌),
      (c σ).app _ z ∉ (cellStage π M n).obj _ → (c σ).app _ z = (c σ).app _ z' → z = z')
    (hlift : ∀ {n : ℕ} (σ : N.nonDegenerate n),
      HasLiftingProperty ((cellStage π M n).preimage (c σ)).ι p) :
    HasLiftingProperty M.ι p := by
  refine ⟨fun {a b} sq => ?_⟩
  -- a map on a stage extends to the next stage
  have step : ∀ (n : ℕ) (g : (cellStage π M n : SSet.{u}) ⟶ E),
      g ≫ p = (cellStage π M n).ι ≫ b →
      ∃ g' : (cellStage π M (n + 1) : SSet.{u}) ⟶ E,
        g' ≫ p = (cellStage π M (n + 1)).ι ≫ b ∧
          SSet.Subcomplex.homOfLE (cellStage_mono π M n.le_succ) ≫ g' = g := by
    intro n g hg
    have sql : ∀ σ : N.nonDegenerate n, CommSq
        ((cellStage π M n).fromPreimage (c σ) ≫ g)
        ((cellStage π M n).preimage (c σ)).ι p (c σ ≫ b) := fun σ => ⟨by
      rw [Category.assoc, hg]
      rfl⟩
    have (σ : N.nonDegenerate n) : HasLiftingProperty ((cellStage π M n).preimage (c σ)).ι p :=
      hlift σ
    let l : ∀ σ, Z σ ⟶ E := fun σ => (sql σ).lift
    have hl₀ : ∀ (σ : N.nonDegenerate n) {k : SimplexCategoryᵒᵖ} (z : (Z σ).obj k)
        (hz : (c σ).app k z ∈ (cellStage π M n).obj k),
        (l σ).app k z = g.app k ⟨(c σ).app k z, hz⟩ := fun σ k z hz =>
      congrArg (fun φ : ((cellStage π M n).preimage (c σ) : SSet.{u}) ⟶ E => φ.app k ⟨z, hz⟩)
        (sql σ).fac_left
    let R : ∀ (k : SimplexCategoryᵒᵖ), X.obj k → E.obj k → Prop := fun k x e =>
      (∀ h : x ∈ (cellStage π M n).obj k, e = g.app k ⟨x, h⟩) ∧
        ∀ (σ : N.nonDegenerate n) (z : (Z σ).obj k), (c σ).app k z = x → e = (l σ).app k z
    have R_mem : ∀ (k : SimplexCategoryᵒᵖ) (x : X.obj k) (h : x ∈ (cellStage π M n).obj k),
        R k x (g.app k ⟨x, h⟩) := by
      refine fun k x h => ⟨fun _ => rfl, fun σ z hz => ?_⟩
      subst hz
      exact (hl₀ σ z h).symm
    have R_cell : ∀ (σ : N.nonDegenerate n) (k : SimplexCategoryᵒᵖ) (z : (Z σ).obj k),
        R k ((c σ).app k z) ((l σ).app k z) := by
      intro σ k z
      by_cases h : (c σ).app k z ∈ (cellStage π M n).obj k
      · rw [hl₀ σ z h]
        exact R_mem k _ h
      · refine ⟨fun h' => absurd h' h, fun σ' z' e => ?_⟩
        induction k using Opposite.rec with | _ k => ?_
        induction k using SimplexCategory.rec with | _ k => ?_
        obtain ⟨f, hf⟩ := hproj σ z
        obtain ⟨f', hf'⟩ := hproj σ' z'
        rw [e] at hf'
        have := epi_of_notMem_cellStage π M _ f hf h
        obtain rfl : σ = σ' := N.unique_nonDegenerate_simplex _ f σ hf f' σ' hf'
        rw [hinj σ z z' h e.symm]
    have R_unique : ∀ (k : SimplexCategoryᵒᵖ) (x : X.obj k),
        x ∈ (cellStage π M (n + 1)).obj k → ∃! e, R k x e := by
      intro k x hx
      by_cases h : x ∈ (cellStage π M n).obj k
      · exact ⟨_, R_mem k x h, fun e he => he.1 h⟩
      · induction k using Opposite.rec with | _ k => ?_
        induction k using SimplexCategory.rec with | _ k => ?_
        obtain ⟨σ, f, _, e⟩ := exists_of_mem_cellStage_succ π M hx h
        obtain ⟨z, hz⟩ := hsurj σ x f e
        exact ⟨(l σ).app _ z, hz ▸ R_cell σ _ z, fun e' he' => he'.2 σ z hz⟩
    let val : ∀ k, (cellStage π M (n + 1) : SSet.{u}).obj k → E.obj k :=
      fun k x => (R_unique k x.1 x.2).choose
    have hval : ∀ k x (e : E.obj k), R k x.1 e → val k x = e := fun k x e he =>
      ((R_unique k x.1 x.2).choose_spec.2 e he).symm
    have hcases : ∀ (k : SimplexCategoryᵒᵖ) (x : (cellStage π M (n + 1) : SSet.{u}).obj k),
        (x.1 ∈ (cellStage π M n).obj k) ∨
          ∃ (σ : N.nonDegenerate n) (z : (Z σ).obj k), (c σ).app k z = x.1 := by
      intro k x
      by_cases h : x.1 ∈ (cellStage π M n).obj k
      · exact Or.inl h
      · induction k using Opposite.rec with | _ k => ?_
        induction k using SimplexCategory.rec with | _ k => ?_
        obtain ⟨σ, f, _, e⟩ := exists_of_mem_cellStage_succ π M x.2 h
        exact Or.inr ⟨σ, hsurj σ x.1 f e⟩
    refine ⟨{ app := fun k => ↾(val k), naturality := fun k k' θ => ?_ }, ?_, ?_⟩
    · ext x
      change val k' ((cellStage π M (n + 1) : SSet.{u}).map θ x) = E.map θ (val k x)
      obtain h | ⟨σ, z, hz⟩ := hcases k x
      · exact (hval k' _ _ (R_mem k' _ ((cellStage π M n).map θ h))).trans
          ((NatTrans.naturality_apply g θ _).trans
            (congrArg (E.map θ) (hval k x _ (R_mem k _ h))).symm)
      · refine (hval k' _ ((l σ).app k' ((Z σ).map θ z)) ?_).trans
          ((NatTrans.naturality_apply (l σ) θ z).trans
            (congrArg (E.map θ) (hval k x _ (hz ▸ R_cell σ k z))).symm)
        change R k' (X.map θ x.1) _
        rw [← hz, ← NatTrans.naturality_apply (c σ) θ]
        exact R_cell σ k' _
    · ext k x
      change p.app k (val k x) = b.app k x.1
      obtain h | ⟨σ, z, hz⟩ := hcases k x
      · rw [hval k x _ (R_mem k _ h)]
        exact congrArg (fun φ : (cellStage π M n : SSet.{u}) ⟶ B => φ.app k ⟨x.1, h⟩) hg
      · rw [hval k x _ (hz ▸ R_cell σ k z), ← hz]
        exact congrArg (fun φ : Z σ ⟶ B => φ.app k z) (sql σ).fac_right
    · ext k x
      exact hval k _ _ (R_mem k x.1 x.2)
  -- the compatible maps on all stages
  have h₀ : cellStage π M 0 ≤ M := by
    rintro k x (hx | hx)
    · exact hx
    · simp [SSet.skeleton_zero] at hx
  choose next hnext₁ hnext₂ using step
  let G : ∀ n, { g : (cellStage π M n : SSet.{u}) ⟶ E // g ≫ p = (cellStage π M n).ι ≫ b } :=
    fun n => Nat.rec
      ⟨SSet.Subcomplex.homOfLE h₀ ≫ a, by rw [Category.assoc, sq.w]; rfl⟩
      (fun n g => ⟨next n g.1 g.2, hnext₁ n g.1 g.2⟩) n
  have hG : ∀ n (k : SimplexCategoryᵒᵖ) (x : X.obj k) (h : x ∈ (cellStage π M n).obj k)
      (m : ℕ) (hm : n ≤ m),
      (G m).1.app k ⟨x, cellStage_mono π M hm k h⟩ = (G n).1.app k ⟨x, h⟩ := by
    intro n k x h m hm
    induction hm with
    | refl => rfl
    | @step m hm ih =>
      exact (congrArg (fun φ : (cellStage π M m : SSet.{u}) ⟶ E =>
        φ.app k ⟨x, cellStage_mono π M hm k h⟩) (hnext₂ m (G m).1 (G m).2)).trans ih
  have top : ∀ (k : SimplexCategoryᵒᵖ) (x : X.obj k),
      x ∈ (cellStage π M (k.unop.len + 1)).obj k := fun k x =>
    Or.inr (N.mem_skeleton (i := k.unop.len) _ (Nat.lt_succ_self _))
  let val : ∀ k, X.obj k → E.obj k := fun k x => (G _).1.app k ⟨x, top k x⟩
  have hval : ∀ k x n (h : x ∈ (cellStage π M n).obj k), val k x = (G n).1.app k ⟨x, h⟩ := by
    intro k x n h
    rcases le_total n (k.unop.len + 1) with hn | hn
    · exact hG n k x h _ hn
    · exact (hG _ k x (top k x) _ hn).symm
  refine CommSq.HasLift.mk'
    { l := { app := fun k => ↾(val k), naturality := fun k k' θ => ?_ }
      fac_left := ?_
      fac_right := ?_ }
  · ext x
    change val k' (X.map θ x) = E.map θ (val k x)
    rw [hval k' _ _ ((cellStage π M _).map θ (top k x))]
    exact NatTrans.naturality_apply (G _).1 θ ⟨x, top k x⟩
  · ext k x
    exact hval k x.1 0 (Or.inl x.2)
  · ext k x
    exact congrArg (fun φ : (cellStage π M _ : SSet.{u}) ⟶ B => φ.app k ⟨x, top k x⟩) (G _).2

end HigherCat
