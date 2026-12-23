import Canon.Lemmas.CobordismGeneral.Localisation.InvertibleExtension
import Canon.Lemmas.InfinityCat.FreeSections.DiscreteRim
import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.Lemmas.InfinityCat.SubcomplexGlue
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# Cylinders on a simplex with a collapsed end

In a quasicategory let a cylinder `Δ[n + 1] ⊗ Δ[1] ⟶ C` agree, on the cylinder over the boundary
and on the end `0`, with a horn `Λ[n + 2, 0] ⟶ C` read along the collapse of the end `0` to a
point.  Then the horn has a filler whose face opposite to `0` is the end `1` of the cylinder.
The section of the collapse gives such a filler up to one face; this face is moved to that of the
horn along the simplices of the shuffles, one inner horn at a time (compare Lurie, *Higher topos
theory*, Proposition 4.2.1.2).

## Main results

* `FurtherTheory.AugmentedCechNerve.exists_horn_filler_of_cylinder`: the filler.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open CobordismGeneral.Localisation InfinityCat

noncomputable section

namespace FurtherTheory.AugmentedCechNerve

variable {C : SSet.{u}} {n : ℕ}

/-- Two simplices are the ends of a cylinder that is constant over the boundary. -/
def IsHomotopicRelBoundary (x y : Δ[n] ⟶ C) : Prop :=
  ∃ H : Δ[n] ⊗ Δ[1] ⟶ C, ι₀ ≫ H = x ∧ ι₁ ≫ H = y ∧
    ∀ d (z : (Δ[n] : SSet.{u}).obj d) s,
      z ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj d → H.app d (z, s) = x.app d z

theorem IsHomotopicRelBoundary.refl (x : Δ[n] ⟶ C) : IsHomotopicRelBoundary x x :=
  ⟨fst _ _ ≫ x, by simp, by simp, fun _ _ _ _ => rfl⟩

/-- A simplex that misses a vertex lies in the boundary. -/
theorem mem_boundary_of_ne {d : SimplexCategoryᵒᵖ} {z : (Δ[n] : SSet.{u}).obj d} (l : Fin (n + 1))
    (h : ∀ i, stdSimplex.asOrderHom z i ≠ l) :
    z ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj d :=
  fun hs => (hs l).elim fun i hi => h i hi

/-- A face that lies in another face lies in the boundary. -/
theorem mem_boundary_of_δ {d : SimplexCategoryᵒᵖ} {i j : Fin (n + 2)} (hij : i ≠ j)
    {z z' : (Δ[n] : SSet.{u}).obj d}
    (h : (stdSimplex.δ i : (Δ[n] : SSet.{u}) ⟶ _).app d z = (stdSimplex.δ j).app d z') :
    z ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj d := by
  obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hij.symm
  refine mem_boundary_of_ne l fun k hk => ?_
  have e : i.succAbove (stdSimplex.asOrderHom z k) = j.succAbove (stdSimplex.asOrderHom z' k) :=
    congrArg (fun w => stdSimplex.asOrderHom w k) h
  rw [hk, hl] at e
  exact Fin.succAbove_ne _ _ e.symm

/-- An end lies in the boundary of the interval. -/
theorem end_mem_boundary (d : SimplexCategoryᵒᵖ) (ε : Fin 2) :
    (endSimplex d ε : (Δ[1] : SSet.{u}).obj d) ∈
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj d :=
  (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])

/-- The two ends of the interval differ. -/
theorem endSimplex_injective (d : SimplexCategoryᵒᵖ) {ε ε' : Fin 2}
    (h : (endSimplex d ε : (Δ[1] : SSet.{u}).obj d) = endSimplex d ε') : ε = ε' :=
  congrArg (fun w => stdSimplex.asOrderHom w 0) h

/-- **An inner face of a pair of simplices that agree away from it and from one other face.** -/
theorem IsHomotopicRelBoundary.inner_face [Quasicategory C] {t i : Fin (n + 2)} (h₀ : 0 < t)
    (h₁ : t < Fin.last (n + 1)) {a b : Δ[n + 1] ⟶ C}
    (hab : ∀ j, j ≠ t → j ≠ i → stdSimplex.δ j ≫ a = stdSimplex.δ j ≫ b)
    (h : IsHomotopicRelBoundary (stdSimplex.δ i ≫ a) (stdSimplex.δ i ≫ b)) :
    IsHomotopicRelBoundary (stdSimplex.δ t ≫ a) (stdSimplex.δ t ≫ b) := by
  classical
  obtain ⟨H, hH₀, hH₁, hH⟩ := h
  let P : {j // j ≠ t} ⊕ Fin 2 → SSet.{u} := Sum.elim (fun _ => Δ[n] ⊗ Δ[1]) fun _ => Δ[n + 1]
  let p : ∀ k, P k ⟶ Δ[n + 1] ⊗ Δ[1]
    | .inl j => stdSimplex.δ j.1 ▷ Δ[1]
    | .inr 0 => ι₀
    | .inr 1 => ι₁
  let g : ∀ k, P k ⟶ C
    | .inl j => if j.1 = i then H else fst _ _ ≫ stdSimplex.δ j.1 ≫ a
    | .inr 0 => a
    | .inr 1 => b
  have hg : ∀ j : {j // j ≠ t}, j.1 ≠ i → g (.inl j) = fst _ _ ≫ stdSimplex.δ j.1 ≫ a :=
    fun j hj => if_neg hj
  have hgi : ∀ j : {j // j ≠ t}, j.1 = i → ∀ d (x : (Δ[n] ⊗ Δ[1] : SSet.{u}).obj d),
      (g (.inl j)).app d x = H.app d x :=
    fun j hj d x => congrArg (fun φ : Δ[n] ⊗ Δ[1] ⟶ C => φ.app d x) (if_pos hj)
  -- a face in two faces
  have hface : ∀ (j : {j // j ≠ t}) (j' : Fin (n + 2)), j.1 ≠ j' →
      ∀ d (z z' : (Δ[n] : SSet.{u}).obj d) (s : (Δ[1] : SSet.{u}).obj d),
      (stdSimplex.δ j.1 : (Δ[n] : SSet.{u}) ⟶ _).app d z = (stdSimplex.δ j').app d z' →
        (g (.inl j)).app d (z, s) = a.app d ((stdSimplex.δ j.1).app d z) := by
    intro j j' hj d z z' s e
    by_cases hji : j.1 = i
    · refine (hgi j hji d (z, s)).trans ((hH d z s (mem_boundary_of_δ hj e)).trans ?_)
      rw [hji]
      rfl
    · rw [hg j hji]
      rfl
  -- a face at an end
  have hend : ∀ (j : {j // j ≠ t}) (ε : Fin 2) d (z : (Δ[n] : SSet.{u}).obj d),
      (g (.inl j)).app d (z, endSimplex d ε) =
        (g (.inr ε)).app d ((stdSimplex.δ j.1).app d z) := by
    intro j ε d z
    by_cases hji : j.1 = i
    · refine (hgi j hji d (z, endSimplex d ε)).trans ?_
      rw [hji]
      fin_cases ε
      · exact congrArg (fun φ : (Δ[n] : SSet.{u}) ⟶ C => φ.app d z) hH₀
      · exact congrArg (fun φ : (Δ[n] : SSet.{u}) ⟶ C => φ.app d z) hH₁
    · rw [hg j hji]
      fin_cases ε
      · rfl
      · exact congrArg (fun φ : (Δ[n] : SSet.{u}) ⟶ C => φ.app d z) (hab j.1 j.2 hji)
  obtain ⟨G, hG⟩ := exists_desc_of_family p g (by
      rintro (j | ε) (j' | ε') d x y hxy
      · obtain ⟨z, s⟩ := x
        obtain ⟨z', s'⟩ := y
        obtain ⟨e, rfl⟩ : (stdSimplex.δ j.1 : (Δ[n] : SSet.{u}) ⟶ _).app d z =
            (stdSimplex.δ j'.1).app d z' ∧ s = s' := Prod.ext_iff.1 hxy
        by_cases hj : j = j'
        · subst hj
          obtain rfl : z = z' := stdSimplex.ext _ _ fun k => Fin.succAbove_right_injective
            (congrArg (fun w => stdSimplex.asOrderHom w k) e)
          rfl
        · exact (hface j j'.1 (Subtype.coe_ne_coe.2 hj) d z z' s e).trans
            ((congrArg (a.app d) e).trans
            (hface j' j.1 (Subtype.coe_ne_coe.2 (Ne.symm hj)) d z' z s e.symm).symm)
      · obtain ⟨z, s⟩ := x
        fin_cases ε'
        · obtain ⟨rfl, rfl⟩ : (stdSimplex.δ j.1 : (Δ[n] : SSet.{u}) ⟶ _).app d z = y ∧
            s = endSimplex d 0 := Prod.ext_iff.1 hxy
          exact hend j 0 d z
        · obtain ⟨rfl, rfl⟩ : (stdSimplex.δ j.1 : (Δ[n] : SSet.{u}) ⟶ _).app d z = y ∧
            s = endSimplex d 1 := Prod.ext_iff.1 hxy
          exact hend j 1 d z
      · obtain ⟨z, s⟩ := y
        fin_cases ε
        · obtain ⟨rfl, rfl⟩ : x = (stdSimplex.δ j'.1 : (Δ[n] : SSet.{u}) ⟶ _).app d z ∧
            endSimplex d 0 = s := Prod.ext_iff.1 hxy
          exact (hend j' 0 d z).symm
        · obtain ⟨rfl, rfl⟩ : x = (stdSimplex.δ j'.1 : (Δ[n] : SSet.{u}) ⟶ _).app d z ∧
            endSimplex d 1 = s := Prod.ext_iff.1 hxy
          exact (hend j' 1 d z).symm
      · fin_cases ε <;> fin_cases ε'
        · exact congrArg (a.app d) (Prod.ext_iff.1 hxy).1
        · exact absurd (endSimplex_injective d (Prod.ext_iff.1 hxy).2) (by decide)
        · exact absurd (endSimplex_injective d (Prod.ext_iff.1 hxy).2) (by decide)
        · exact congrArg (b.app d) (Prod.ext_iff.1 hxy).1)
    ((Λ[n + 1, t] : (Δ[n + 1] : SSet.{u}).Subcomplex).unionProd
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex))
    (by
      rintro d ⟨y, s⟩ hys
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hys with hs | hy
      · obtain ⟨ε, rfl⟩ := exists_eq_endSimplex_of_mem_boundary hs
        fin_cases ε
        · exact ⟨.inr 0, y, rfl⟩
        · exact ⟨.inr 1, y, rfl⟩
      · obtain ⟨⟨m⟩⟩ := d
        obtain ⟨j, hj, hj'⟩ := (mem_horn_iff_notMem_range y t).1 hy
        obtain ⟨z, hz⟩ := FreeSections.exists_app_δ_eq j y fun k hk => hj' ⟨k, hk⟩
        exact ⟨.inl ⟨j, hj⟩, (z, s), Prod.ext hz rfl⟩)
  obtain ⟨K, hK⟩ := exists_inner_extension
    (innerAnodyneExtensions_unionProd_ι' (Λ[n + 1, t] : (Δ[n + 1] : SSet.{u}).Subcomplex) _
      (.horn_ι h₀ h₁)) G
  have key : ∀ k d (x : (P k).obj d) (hx : (p k).app d x ∈
      ((Λ[n + 1, t] : (Δ[n + 1] : SSet.{u}).Subcomplex).unionProd
        (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj d),
      K.app d ((p k).app d x) = (g k).app d x := fun k d x hx =>
    (congrArg (fun φ => φ.app d ⟨_, hx⟩) hK).trans (hG k d x hx)
  refine ⟨stdSimplex.δ t ▷ Δ[1] ≫ K, ?_, ?_, fun d z s hz => ?_⟩
  · ext d z
    exact key (.inr 0) d ((stdSimplex.δ t).app d z)
      ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (end_mem_boundary d 0)))
  · ext d z
    exact key (.inr 1) d ((stdSimplex.δ t).app d z)
      ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (end_mem_boundary d 1)))
  obtain ⟨l, hl⟩ := not_forall.1 hz
  have hjt : t.succAbove l ≠ t := Fin.succAbove_ne _ _
  obtain ⟨z', hz'⟩ := FreeSections.exists_app_δ_eq (t.succAbove l)
    ((stdSimplex.δ t : (Δ[n] : SSet.{u}) ⟶ _).app d z) fun k hk =>
      hl ⟨k, Fin.succAbove_right_injective hk⟩
  change K.app d ((stdSimplex.δ t).app d z, s) = a.app d ((stdSimplex.δ t).app d z)
  rw [← hz']
  refine (key (.inl ⟨_, hjt⟩) d (z', s) ?_).trans (hface ⟨_, hjt⟩ t hjt d z' z s hz')
  refine (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ?_)
  obtain ⟨⟨m⟩⟩ := d
  exact (mem_horn_iff_notMem_range _ t).2 ⟨_, hjt, fun ⟨k, hk⟩ => Fin.succAbove_ne _ _ hk⟩

/-- Two values have one image in the degeneracy at `t` only if they are `t` and `t + 1`. -/
theorem eq_or_eq_of_predAbove_eq {m : ℕ} {t : Fin (m + 1)} {i j : Fin (m + 2)}
    (h : t.predAbove i = t.predAbove j) (hij : i ≠ j) : j = t.castSucc ∨ j = t.succ := by
  obtain ⟨t, ht⟩ := t
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  simp only [Fin.predAbove, Fin.lt_def, Fin.ext_iff, apply_dite Fin.val, Fin.val_pred,
    Fin.castSucc_mk, Fin.succ_mk, Fin.coe_castPred, ne_eq] at *
  split_ifs at h <;> omega

/-- Away from `p + 1`, the degeneracies at `p + 1` and at `p` agree. -/
theorem predAbove_succ_eq {m : ℕ} (p : Fin (m + 1)) {i : Fin (m + 3)}
    (h : i ≠ p.succ.castSucc) : p.succ.predAbove i = p.castSucc.predAbove i := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨i, hi⟩ := i
  simp only [Fin.predAbove, Fin.lt_def, Fin.ext_iff, apply_dite Fin.val, Fin.val_pred,
    Fin.castSucc_mk, Fin.succ_mk, Fin.coe_castPred, ne_eq] at *
  split_ifs <;> omega

variable (n) in
/-- The collapse of the end `0` of a cylinder on a simplex to the vertex `0`. -/
def collapseEnd : (Δ[n + 1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[n + 2] :=
  mapOfPair ⟨fun x => if x.2 = 0 then 0 else x.1.succ, fun x y h => by
    dsimp only
    split_ifs with hx hy hy
    · exact le_rfl
    · exact Fin.zero_le _
    · exact absurd (le_antisymm (h.2.trans hy.le) (Fin.zero_le _)) hx
    · exact Fin.succ_le_succ_iff.2 h.1⟩

/-- The shuffle of the cylinder on a simplex that changes ends at the vertex `t`. -/
def shuffle (t : Fin (n + 2)) : (Δ[n + 2] : SSet.{u}) ⟶ Δ[n + 1] ⊗ Δ[1] :=
  lift (SSet.stdSimplex.map (SimplexCategory.Hom.mk ⟨t.predAbove, Fin.predAbove_right_monotone t⟩))
    (SSet.stdSimplex.map (SimplexCategory.Hom.mk
      ⟨fun i => if i ≤ t.castSucc then (0 : Fin 2) else 1, fun i j h => by
        dsimp only
        split_ifs with hi hj hj
        · exact le_rfl
        · exact Fin.zero_le _
        · exact absurd (h.trans hj) hi
        · exact le_rfl⟩))

/-- The face between two shuffles, in the earlier one. -/
abbrev wall (p : Fin (n + 2)) : (Δ[n + 1] : SSet.{u}) ⟶ Δ[n + 1] ⊗ Δ[1] :=
  stdSimplex.δ p.succ ≫ shuffle p

/-- The collapsed wall misses the vertex `1`. -/
theorem asOrderHom_collapseEnd_wall_ne (p : Fin (n + 2)) {d : SimplexCategoryᵒᵖ}
    (z : (Δ[n + 1] : SSet.{u}).obj d) (k : Fin (d.unop.len + 1)) :
    stdSimplex.asOrderHom ((wall p ≫ collapseEnd n).app d z) k ≠ 1 := by
  let i := p.succ.succAbove (stdSimplex.asOrderHom z k)
  change (if (if i ≤ p.castSucc then (0 : Fin 2) else 1) = 0 then (0 : Fin (n + 3))
    else (p.predAbove i).succ) ≠ 1
  by_cases hi : i ≤ p.castSucc
  · rw [if_pos hi, if_pos rfl]
    exact zero_ne_one
  rw [if_neg hi, if_neg (by decide)]
  have h₁ : p.castSucc < i := not_le.1 hi
  intro h
  rw [Fin.predAbove_of_castSucc_lt _ _ h₁, Fin.succ_pred] at h
  have h₂ : p.succ ≠ i := (Fin.succAbove_ne _ _).symm
  rw [h] at h₁ h₂
  exact h₂ (le_antisymm (Fin.castSucc_lt_iff_succ_le.1 h₁) (Fin.le_def.2 (by simp)))

variable (n) in
/-- The first shuffle is a section of the collapse. -/
theorem shuffle_zero_comp_collapseEnd :
    shuffle 0 ≫ collapseEnd n = 𝟙 (Δ[n + 2] : SSet.{u}) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => stdSimplex.ext _ _ fun m => ?_
  change (if (if stdSimplex.asOrderHom z m ≤ (0 : Fin (n + 2)).castSucc then (0 : Fin 2) else 1) =
      0 then (0 : Fin (n + 3))
        else ((0 : Fin (n + 2)).predAbove (stdSimplex.asOrderHom z m)).succ) =
    stdSimplex.asOrderHom z m
  generalize stdSimplex.asOrderHom z m = i
  rcases eq_or_ne i 0 with rfl | h₀
  · simp
  · have hi : ¬ i ≤ (0 : Fin (n + 2)).castSucc := not_le.2 (Fin.pos_of_ne_zero h₀)
    rw [if_neg hi, if_neg (by decide : ¬ (1 : Fin 2) = 0),
      Fin.predAbove_of_castSucc_lt _ _ (Fin.pos_of_ne_zero h₀), Fin.succ_pred]

/-- A horn read on a wall. -/
def wallFace (h : (Λ[n + 2, 0] : SSet.{u}) ⟶ C) (p : Fin (n + 2)) : Δ[n + 1] ⟶ C :=
  Subcomplex.lift (wall p ≫ collapseEnd n) (by
    rintro ⟨⟨m⟩⟩ _ ⟨z, rfl⟩
    exact (mem_horn_iff_notMem_range _ _).2
      ⟨1, one_ne_zero, fun ⟨k, hk⟩ => asOrderHom_collapseEnd_wall_ne p z k hk⟩) ≫ h

variable {h : (Λ[n + 2, 0] : SSet.{u}) ⟶ C} {F : Δ[n + 1] ⊗ Δ[1] ⟶ C}
  (hF : ∀ d (x : (Δ[n + 1] ⊗ Δ[1] : SSet.{u}).obj d)
    (hx : (collapseEnd n).app d x ∈ (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj d),
    x.1 ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj d ∨
      (∀ k, stdSimplex.asOrderHom x.2 k = 0) → F.app d x = h.app d ⟨_, hx⟩)

include hF in
/-- **The walls of the cylinder are those of the horn up to homotopy relative to the boundary.** -/
theorem isHomotopicRelBoundary_wall [Quasicategory C] (p : Fin (n + 2)) :
    IsHomotopicRelBoundary (wallFace h p) (wall p ≫ F) := by
  induction p using Fin.reverseInduction with
  | last =>
    have e : wallFace h (Fin.last (n + 1)) = wall (Fin.last (n + 1)) ≫ F := by
      ext d z
      refine (hF d _ _ (Or.inr fun k => ?_)).symm
      change (if (Fin.last (n + 1)).succ.succAbove (stdSimplex.asOrderHom z k) ≤
        (Fin.last (n + 1)).castSucc then (0 : Fin 2) else 1) = 0
      refine if_pos ?_
      have h₁ := Fin.succAbove_ne (Fin.last (n + 1)).succ (stdSimplex.asOrderHom z k)
      rw [Fin.succ_last] at h₁
      refine Fin.le_def.2 ?_
      have := Fin.val_lt_last h₁
      simp only [Fin.val_castSucc, Fin.val_last, Fin.succ_last] at this ⊢
      omega
    rw [e]
    exact IsHomotopicRelBoundary.refl _
  | cast p ih =>
    let t : Fin (n + 2) := p.succ
    let a : Δ[n + 2] ⟶ C := Subcomplex.lift (shuffle t ≫ collapseEnd n) (by
      rintro ⟨⟨m⟩⟩ _ ⟨z, rfl⟩
      refine (mem_horn_iff_notMem_range _ _).2 ⟨1, one_ne_zero, ?_⟩
      rintro ⟨k, hk⟩
      let i := stdSimplex.asOrderHom z k
      change (if (if i ≤ t.castSucc then (0 : Fin 2) else 1) = 0 then (0 : Fin (n + 3))
        else (t.predAbove i).succ) = 1 at hk
      by_cases hi : i ≤ t.castSucc
      · rw [if_pos hi, if_pos rfl] at hk
        exact zero_ne_one hk
      rw [if_neg hi, if_neg (by decide),
        Fin.predAbove_of_castSucc_lt _ _ (not_le.1 hi), Fin.succ_pred] at hk
      rw [hk, Fin.le_def] at hi
      simp [t] at hi) ≫ h
    have hface : (stdSimplex.δ t.castSucc ≫ shuffle t : Δ[n + 1] ⟶ _) =
        (wall p.castSucc : (Δ[n + 1] : SSet.{u}) ⟶ _) := by
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
      have e : t.castSucc = p.castSucc.succ := (Fin.succ_castSucc p).symm
      refine Prod.ext (stdSimplex.ext _ _ fun k => ?_) (stdSimplex.ext _ _ fun k => ?_)
      · change t.predAbove (t.castSucc.succAbove _) =
          p.castSucc.predAbove (p.castSucc.succ.succAbove _)
        rw [← e]
        exact predAbove_succ_eq p (Fin.succAbove_ne _ _)
      · change (if t.castSucc.succAbove (stdSimplex.asOrderHom z k) ≤ t.castSucc then (0 : Fin 2)
            else 1) =
          if p.castSucc.succ.succAbove (stdSimplex.asOrderHom z k) ≤ p.castSucc.castSucc then 0
            else 1
        rw [← e]
        congr 1
        have hne := Fin.val_ne_iff.2
          (Fin.succAbove_ne t.castSucc (stdSimplex.asOrderHom z k))
        simp only [t, Fin.val_castSucc, Fin.val_succ] at hne
        simp only [t, Fin.le_def, Fin.val_castSucc, Fin.val_succ]
        exact propext ⟨fun hle => by omega, fun hle => by omega⟩
    have H : IsHomotopicRelBoundary (stdSimplex.δ t.castSucc ≫ a)
        (stdSimplex.δ t.castSucc ≫ shuffle t ≫ F) := by
      refine IsHomotopicRelBoundary.inner_face (i := t.succ) (Fin.castSucc_pos_iff.2 p.succ_pos)
        (Fin.castSucc_lt_last t) (fun j hj hj' => ?_) ih
      ext d z
      refine (hF d _ _ (Or.inl (mem_boundary_of_ne (t.predAbove j) fun k hk => ?_))).symm
      change t.predAbove (j.succAbove (stdSimplex.asOrderHom z k)) = t.predAbove j at hk
      rcases eq_or_eq_of_predAbove_eq hk (Fin.succAbove_ne _ _) with e | e
      exacts [hj e, hj' e]
    have hb : stdSimplex.δ t.castSucc ≫ shuffle t ≫ F = wall p.castSucc ≫ F := by
      rw [← Category.assoc, hface]
    rw [hb] at H
    have ha : wallFace h p.castSucc = stdSimplex.δ t.castSucc ≫ a := by
      simp only [a, wallFace]
      rw [← Category.assoc]
      refine congrArg (· ≫ h) ((cancel_mono (Λ[n + 2, 0] :
        (Δ[n + 2] : SSet.{u}).Subcomplex).ι).1 ?_)
      exact ((congrArg (· ≫ collapseEnd n) hface.symm).trans (Category.assoc _ _ _)).trans
        (by rw [Category.assoc, Subcomplex.lift_ι])
    rwa [ha]

include hF in
/-- **A horn at the vertex `0` that a cylinder reads along the collapse has a filler whose face
opposite to `0` is the end `1` of the cylinder.** -/
theorem exists_horn_filler_of_cylinder [Quasicategory C] :
    ∃ g : Δ[n + 2] ⟶ C, (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι ≫ g = h ∧
      stdSimplex.δ 0 ≫ g = ι₁ ≫ F := by
  classical
  obtain ⟨H, hH₀, hH₁, hH⟩ := isHomotopicRelBoundary_wall hF 0
  let g' : Δ[n + 2] ⟶ C := shuffle 0 ≫ F
  let k : Fin (n + 3) → (Δ[1] ⊗ Δ[n + 1] ⟶ C) := fun j =>
    if j = 1 then lift (snd _ _) (fst _ _) ≫ H else snd _ _ ≫ stdSimplex.δ j ≫ g'
  have hk : ∀ j : Fin (n + 3), j ≠ 1 → k j = snd _ _ ≫ stdSimplex.δ j ≫ g' := fun j hj => if_neg hj
  have hk₁ : k 1 = lift (snd _ _) (fst _ _) ≫ H := if_pos rfl
  have hconst : ∀ d (z : (Δ[n + 1] : SSet.{u}).obj d) s,
      z ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj d →
        H.app d (z, s) = g'.app d ((stdSimplex.δ 1).app d z) := fun d z s hz =>
    (hH d z s hz).trans ((congrArg (fun φ : (Δ[n + 1] : SSet.{u}) ⟶ C => φ.app d z) hH₀).symm.trans
      ((hH d z (endSimplex d 0) hz).trans ((hH d z (endSimplex d 1) hz).symm.trans
        (congrArg (fun φ : (Δ[n + 1] : SSet.{u}) ⟶ C => φ.app d z) hH₁))))
  have hin : ∀ j j' : Fin (n + 3), j ≠ j' → ∀ d (z z' : (Δ[n + 1] : SSet.{u}).obj d) s,
      (stdSimplex.δ j : (Δ[n + 1] : SSet.{u}) ⟶ _).app d z = (stdSimplex.δ j').app d z' →
        (k j).app d (s, z) = g'.app d ((stdSimplex.δ j).app d z) := by
    intro j j' hjj d z z' s e
    by_cases hj : j = 1
    · subst hj
      rw [hk₁]
      exact hconst d z s (mem_boundary_of_δ hjj e)
    · rw [hk j hj]
      rfl
  obtain ⟨K, hK, -, -⟩ := exists_homotopy_extension (fun j : Fin (n + 3) =>
      (stdSimplex.δ j : (Δ[n + 1] : SSet.{u}) ⟶ Δ[n + 2])) k g'
    (fun i j l s z z' e => by
      by_cases hij : i = j
      · subst hij
        obtain rfl : z = z' := stdSimplex.ext _ _ fun m => Fin.succAbove_right_injective
          (congrArg (fun w => stdSimplex.asOrderHom w m) e)
        rfl
      · exact (hin i j hij l z z' s e).trans ((congrArg (g'.app l) e).trans
          (hin j i (Ne.symm hij) l z' z s e.symm).symm))
    (fun i l s z hs => by
      by_cases hi : i = 1
      · subst hi
        rw [hk₁]
        obtain rfl : s = endSimplex l 1 := stdSimplex.ext _ _ fun m => hs m
        exact congrArg (fun φ : (Δ[n + 1] : SSet.{u}) ⟶ C => φ.app l z) hH₁
      · rw [hk i hi]
        rfl)
    (fun i z => by
      have e : (k i).app _ (interval, (Δ[n + 1] : SSet.{u}).map
          (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z) =
          C.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
            (g'.app _ ((stdSimplex.δ i).app _ z)) := by
        rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
        by_cases hi : i = 1
        · subst hi
          rw [hk₁]
          exact hconst _ _ _ ((∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).map _
            (by simp [boundary_obj_eq_univ]))
        · rw [hk i hi]
          rfl
      rw [e]
      exact isInvertibleEdge_map_const C _)
  let g : Δ[n + 2] ⟶ C := lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ K
  have hgf : ∀ j, stdSimplex.δ j ≫ g =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ k j := fun j => by
    rw [← hK j]
    ext d z
    rfl
  refine ⟨g, horn.hom_ext' fun j hj => ?_, ?_⟩
  · rw [horn.ι_ι_assoc, hgf]
    by_cases h₁ : j = 1
    · subst h₁
      rw [hk₁]
      ext d z
      refine (congrArg (fun φ : (Δ[n + 1] : SSet.{u}) ⟶ C => φ.app d z) hH₀).trans ?_
      refine congrArg (h.app d) (Subtype.ext ?_)
      refine Eq.trans (congrArg (fun φ : (Δ[n + 2] : SSet.{u}) ⟶ Δ[n + 2] =>
        φ.app d ((stdSimplex.δ 1).app d z)) (shuffle_zero_comp_collapseEnd n)) ?_
      exact (congrArg (fun φ : (Δ[n + 1] : SSet.{u}) ⟶ _ => φ.app d z) (horn.ι_ι 0 1 hj)).symm
    · rw [hk j h₁]
      ext d z
      have e : (collapseEnd n).app d ((shuffle 0).app d ((stdSimplex.δ j).app d z)) =
          (stdSimplex.δ j : (Δ[n + 1] : SSet.{u}) ⟶ _).app d z :=
        congrArg (fun φ : (Δ[n + 2] : SSet.{u}) ⟶ Δ[n + 2] => φ.app d ((stdSimplex.δ j).app d z))
          (shuffle_zero_comp_collapseEnd n)
      refine (hF d _ ?_ (Or.inl ?_)).trans (congrArg (h.app d) (Subtype.ext ?_))
      · exact Set.mem_of_eq_of_mem (e.trans (congrArg
          (fun φ : (Δ[n + 1] : SSet.{u}) ⟶ _ => φ.app d z) (horn.ι_ι 0 j hj)).symm)
          ((horn.ι 0 j hj).app d z).2
      · obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hj
        refine mem_boundary_of_ne l fun m hm => ?_
        change (0 : Fin (n + 2)).predAbove (l.succ.succAbove (stdSimplex.asOrderHom z m)) = l at hm
        rcases eq_or_eq_of_predAbove_eq (hm.trans (Fin.predAbove_zero_succ (i := l)).symm)
          (Fin.succAbove_ne _ _) with e' | e'
        exacts [Fin.succ_ne_zero l e', h₁ (e'.trans Fin.succ_zero_eq_one)]
      · exact e.trans (congrArg (fun φ : (Δ[n + 1] : SSet.{u}) ⟶ _ => φ.app d z)
          (horn.ι_ι 0 j hj)).symm
  · rw [hgf, hk 0 zero_ne_one]
    ext d z
    change F.app d ((shuffle 0).app d ((stdSimplex.δ 0).app d z)) = F.app d (z, endSimplex d 1)
    refine congrArg (F.app d) (Prod.ext (stdSimplex.ext _ _ fun m => ?_)
      (stdSimplex.ext _ _ fun m => ?_))
    · change (0 : Fin (n + 2)).predAbove ((0 : Fin (n + 3)).succAbove _) = _
      rw [Fin.succAbove_zero, Fin.predAbove_zero_succ]
      rfl
    · change (if (0 : Fin (n + 3)).succAbove (stdSimplex.asOrderHom z m) ≤
        (0 : Fin (n + 2)).castSucc then (0 : Fin 2) else 1) = 1
      exact if_neg fun hle => Fin.succAbove_ne _ _ (le_antisymm hle (Fin.zero_le _))

end FurtherTheory.AugmentedCechNerve
