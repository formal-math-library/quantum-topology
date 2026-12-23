import Canon.Lemmas.InfinityCat.MarkedCellExtension
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

/-!
# Extending coCartesian sections simplex by simplex over a base

Let `π : Z ⟶ K` be a map and `A` a simplicial subset of `Z`.  If coCartesian sections extend from
`A` to all of `Z` over every simplex of `K`, they extend from `A` to `Z`: the preimages of the
skeleta are added one after the other, each cell by cancelling the boundary.

## Main results

* `InfinityCat.MarkedPair.Extends.of_forall_simplex`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.MarkedPair

variable {X S C : SSet.{u}} {p : X ⟶ S} {v : C ⟶ S}

variable {Z K : SSet.{u}}

/-- The part of `Z` over a simplex of `K`. -/
abbrev simplexPart (π : Z ⟶ K) {n : ℕ} (σ : K _⦋n⦌) : (Z ⊗ Δ[n]).Subcomplex where
  obj Δ := {x | π.app Δ x.1 = K.map (stdSimplex.objEquiv x.2).op σ}
  map {Δ Δ'} θ x hx := by
    change π.app Δ' (Z.map θ x.1) = K.map (stdSimplex.objEquiv ((Δ[n] : SSet.{u}).map θ x.2)).op σ
    refine (NatTrans.naturality_apply π θ x.1).trans ((congrArg (K.map θ) hx).trans ?_)
    exact (Functor.map_comp_apply K _ _ σ).symm

/-- The projection of the part over a simplex to `Z`. -/
noncomputable abbrev simplexPartFst (π : Z ⟶ K) {n : ℕ} (σ : K _⦋n⦌) :
    (simplexPart π σ : SSet.{u}) ⟶ Z :=
  (simplexPart π σ).ι ≫ fst Z Δ[n]

/-- The projection of the part over a simplex to the simplex. -/
noncomputable abbrev simplexPartSnd (π : Z ⟶ K) {n : ℕ} (σ : K _⦋n⦌) :
    (simplexPart π σ : SSet.{u}) ⟶ Δ[n] :=
  (simplexPart π σ).ι ≫ snd Z Δ[n]

/-- A simplex of `Δ[n]` outside the skeleton of dimensions below `n` is surjective on vertices. -/
theorem epi_objEquiv_of_notMem_skeleton {n m : ℕ} {a : (Δ[n] : SSet.{u}) _⦋m⦌}
    (ha : a ∉ ((Δ[n] : SSet.{u}).skeleton n).obj (op ⦋m⦌)) :
    Epi (stdSimplex.objEquiv a) := by
  rw [SimplexCategory.epi_iff_surjective]
  by_contra hns
  obtain _ | n := n
  · exact hns fun i => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩
  · obtain ⟨i, θ', hθ⟩ := SimplexCategory.eq_comp_δ_of_not_surjective (stdSimplex.objEquiv a) hns
    refine ha ?_
    have h : a = (Δ[n + 1] : SSet.{u}).map θ'.op
        (stdSimplex.objEquiv.symm (SimplexCategory.δ i)) :=
      stdSimplex.objEquiv.injective hθ
    rw [h]
    exact ((Δ[n + 1] : SSet.{u}).skeleton (n + 1)).map _ (SSet.mem_skeleton _ _ (Nat.lt_succ_self n))

/-- A nondegenerate simplex pulled back along an epimorphism avoids the skeleton below it. -/
theorem notMem_skeleton_of_epi {n m : ℕ} (σ : K.nonDegenerate n) (α : ⦋m⦌ ⟶ ⦋n⦌) [Epi α] :
    K.map α.op σ.1 ∉ (K.skeleton n).obj (op ⦋m⦌) := fun h => by
  obtain ⟨⟨s⟩⟩ := isSplitEpi_of_epi α
  have h' := (K.skeleton n).map s.section_.op h
  rw [Set.mem_preimage, ← Functor.map_comp_apply, ← op_comp, s.id, op_id,
    Functor.map_id_apply] at h'
  exact lt_irrefl n ((SSet.mem_skeleton_obj_iff_of_nonDegenerate K σ n).1 h')

/-- A map of simplicial sets carries skeleta to skeleta. -/
theorem map_mem_skeleton {L : SSet.{u}} (φ : L ⟶ K) {n : ℕ} {Δ : SimplexCategoryᵒᵖ} {x : L.obj Δ}
    (hx : x ∈ (L.skeleton n).obj Δ) : φ.app Δ x ∈ (K.skeleton n).obj Δ := by
  refine (show L.skeleton n ≤ (K.skeleton n).preimage φ from ?_) _ hx
  refine iSup_le fun i => iSup_le fun y => ?_
  exact (Subcomplex.ofSimplex_le_iff _ _).2 (SSet.mem_skeleton _ _ i.2 : φ.app _ y.1 ∈ _)

/-- The step of the induction: the part over the skeleton below `n` is reached. -/
theorem extends_skeleton [Quasicategory S] (hp : IsCoCartesianFibration p) (j : ℕ) :
    ∀ {Z K : SSet.{u}} (π : Z ⟶ K) (v : Z ⟶ S) (A : Z.Subcomplex),
      (∀ (n : ℕ) (σ : K _⦋n⦌),
        Extends p (simplexPartFst π σ ≫ v) (A.preimage (simplexPartFst π σ)) ⊤) →
      Extends p v A (A ⊔ (K.skeleton j).preimage π) := by
  induction j with
  | zero =>
    intro Z K π v A _
    have h : A ⊔ (K.skeleton 0).preimage π = A :=
      le_antisymm (sup_le le_rfl fun Δ z hz => by
        rw [SSet.skeleton_zero] at hz
        exact absurd hz (fun h => h)) le_sup_left
    rw [h]
    exact Extends.refl A
  | succ j ih =>
    intro Z K π v A H
    refine (ih π v A H).trans ?_
    let P := A ⊔ (K.skeleton j).preimage π
    let R : K.nonDegenerate j → Z.Subcomplex := fun σ =>
      (⊤ : (simplexPart π σ.1 : SSet.{u}).Subcomplex).image (simplexPartFst π σ.1)
    have hR : ∀ (σ : K.nonDegenerate j) (Δ : SimplexCategoryᵒᵖ)
        (x : (simplexPart π σ.1 : SSet.{u}).obj Δ),
        π.app Δ ((simplexPartFst π σ.1).app Δ x) =
          K.map (stdSimplex.objEquiv x.1.2).op σ.1 := fun σ Δ x => x.2
    -- outside the skeleton below `j` the coordinate in the simplex is an epimorphism
    have hout : ∀ (σ : K.nonDegenerate j) (m : ℕ) (x : (simplexPart π σ.1 : SSet.{u}) _⦋m⦌),
        (simplexPartFst π σ.1).app _ x ∉ P.obj (op ⦋m⦌) →
        x.1.2 ∉ ((Δ[j] : SSet.{u}).skeleton j).obj (op ⦋m⦌) := by
      intro σ m x hx hs
      refine hx (Or.inr ?_)
      change π.app _ _ ∈ (K.skeleton j).obj _
      rw [hR]
      exact map_mem_skeleton (SSet.yonedaEquiv.symm σ.1) hs
    have hcell : ∀ σ, Extends p v P (P ⊔ R σ) := by
      intro σ
      let πσ := simplexPartSnd π σ.1
      let vσ := simplexPartFst π σ.1 ≫ v
      let Aσ := A.preimage (simplexPartFst π σ.1)
      have hσ : ∀ (n : ℕ) (τ : (Δ[j] : SSet.{u}) _⦋n⦌),
          Extends p (simplexPartFst πσ τ ≫ vσ) (Aσ.preimage (simplexPartFst πσ τ)) ⊤ := by
        intro n τ
        let τ' : K _⦋n⦌ := K.map (stdSimplex.objEquiv τ).op σ.1
        let φ : (simplexPart π τ' : SSet.{u}) ⟶ (simplexPart πσ τ : SSet.{u}) :=
          Subcomplex.lift (lift (Subcomplex.lift (lift (simplexPartFst π τ')
            (simplexPartSnd π τ' ≫ SSet.yonedaEquiv.symm τ)) (by
              rintro Δ _ ⟨x, rfl⟩
              refine (show π.app Δ x.1.1 = _ from x.2).trans ?_
              change K.map _ (K.map _ σ.1) = K.map _ σ.1
              rw [← Functor.map_comp_apply, ← op_comp]
              rfl))
            (simplexPartSnd π τ')) (by
              rintro Δ _ ⟨x, rfl⟩
              rfl)
        refine Extends.image φ (P' := A.preimage (simplexPartFst π τ')) (Q' := ⊤) ?_
          (fun _ _ hx => hx.2) (fun _ _ hx => hx) ?_ (H n τ')
        · refine le_antisymm (fun Δ y _ => Or.inr ?_) le_top
          have h₂ : y.1.1.1.2 = (Δ[j] : SSet.{u}).map (stdSimplex.objEquiv y.1.2).op τ := y.2
          refine ⟨⟨(y.1.1.1.1, y.1.2), ?_⟩, Set.mem_univ _, ?_⟩
          · change π.app Δ _ = K.map _ (K.map _ σ.1)
            refine (show π.app Δ _ = _ from y.1.1.2).trans ?_
            rw [← Functor.map_comp_apply, ← op_comp, h₂]
            rfl
          · refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl ?_)) rfl)
            exact h₂.symm
        · intro Δ x y _ _ h _
          exact Subtype.ext (Prod.ext
            (congrArg (fun w : (simplexPart πσ τ : SSet.{u}).obj Δ => w.1.1.1.1) h)
            (congrArg (fun w : (simplexPart πσ τ : SSet.{u}).obj Δ => w.1.2) h))
      have hsk : Extends p vσ (Aσ ⊔ ((Δ[j] : SSet.{u}).skeleton j).preimage πσ) ⊤ :=
        (ih πσ vσ Aσ hσ).cancel hp (H j σ.1) le_top
      refine Extends.image (simplexPartFst π σ.1)
        (P' := Aσ ⊔ ((Δ[j] : SSet.{u}).skeleton j).preimage πσ) (Q' := ⊤) rfl ?_ ?_ ?_ hsk
      · rintro ⟨⟨m⟩⟩ x ⟨-, hx | hx⟩
        · exact Or.inl hx
        · refine Or.inr ?_
          by_contra hs
          exact @notMem_skeleton_of_epi _ _ _ σ _ (epi_objEquiv_of_notMem_skeleton hs)
            (Set.mem_of_eq_of_mem (hR σ _ x).symm hx)
      · intro Δ x hx
        rcases hx with hx | hx
        · exact Or.inl hx
        · refine Or.inr ?_
          change π.app _ _ ∈ (K.skeleton j).obj _
          rw [hR]
          exact map_mem_skeleton (SSet.yonedaEquiv.symm σ.1) hx
      · rintro ⟨⟨m⟩⟩ x y _ _ hxy hx
        have hs : x.1.2 ∉ ((Δ[j] : SSet.{u}).skeleton j).obj (op ⦋m⦌) := fun h =>
          hx (Or.inr h)
        have := epi_objEquiv_of_notMem_skeleton hs
        have he := K.unique_nonDegenerate_map (π.app _ ((simplexPartFst π σ.1).app _ x))
          (stdSimplex.objEquiv x.1.2) σ (hR σ _ x) (stdSimplex.objEquiv y.1.2) σ
          ((congrArg (π.app _) hxy).trans (hR σ _ y))
        exact Subtype.ext (Prod.ext hxy (stdSimplex.objEquiv.injective he))
    have hpair : ∀ σ σ', σ ≠ σ' → R σ ⊓ R σ' ≤ P := by
      rintro σ σ' hne ⟨⟨m⟩⟩ z ⟨⟨x, -, rfl⟩, y, -, hxy⟩
      by_contra hz
      have := epi_objEquiv_of_notMem_skeleton (hout σ m x hz)
      exact hne (K.unique_nonDegenerate_simplex (π.app _ ((simplexPartFst π σ.1).app _ x))
        (stdSimplex.objEquiv x.1.2) σ (hR σ _ x) (stdSimplex.objEquiv y.1.2) σ'
        ((congrArg (π.app _) hxy.symm).trans (hR σ' _ y)))
    have htop : A ⊔ (K.skeleton (j + 1)).preimage π = P ⊔ ⨆ σ, R σ := by
      refine le_antisymm (sup_le (le_sup_left.trans le_sup_left) ?_) (sup_le ?_ (iSup_le ?_))
      · intro Δ z hz
        have hz' : π.app Δ z ∈ (K.skeleton (j + 1)).obj Δ := hz
        rw [SSet.skeleton_succ] at hz'
        rcases hz' with h | h
        · exact Or.inl (Or.inr h)
        · simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at h
          obtain ⟨σ, hσ⟩ := h
          obtain ⟨θ, hθ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hσ
          refine Or.inr (le_iSup R σ _ ?_)
          let y : (Δ[j] : SSet.{u}).obj Δ := stdSimplex.objEquiv.symm θ
          refine ⟨⟨(z, y), ?_⟩, Set.mem_univ _, rfl⟩
          change π.app Δ z = K.map
            (stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.{u}.symm θ)).op σ.1
          rw [Equiv.apply_symm_apply, hθ]
      · exact sup_le_sup_left (fun Δ z hz => (K.skeleton.monotone j.le_succ) _ hz) A
      · rintro σ Δ _ ⟨x, -, rfl⟩
        refine Or.inr ?_
        change π.app _ _ ∈ (K.skeleton (j + 1)).obj _
        rw [hR]
        exact (K.skeleton (j + 1)).map _ (SSet.mem_skeleton _ _ j.lt_succ_self)
    rw [htop]
    exact Extends.sup_iSup hcell hpair

/-- CoCartesian sections extend from `A` to `Z` when they do over every simplex of `K`. -/
theorem Extends.of_forall_simplex [Quasicategory S] (hp : IsCoCartesianFibration p)
    (π : Z ⟶ K) (v : Z ⟶ S) (A : Z.Subcomplex)
    (H : ∀ (n : ℕ) (σ : K _⦋n⦌),
      Extends p (simplexPartFst π σ ≫ v) (A.preimage (simplexPartFst π σ)) ⊤) :
    Extends p v A ⊤ := by
  have h : Extends p v (A ⊔ (K.skeleton 0).preimage π)
      (⨆ j, A ⊔ (K.skeleton j).preimage π) :=
    Extends.iSup_nat (Q := fun j => A ⊔ (K.skeleton j).preimage π) fun j =>
      (extends_skeleton hp j π v A H).cancel hp (extends_skeleton hp (j + 1) π v A H)
        (sup_le_sup_left (fun Δ z hz => (K.skeleton.monotone j.le_succ) _ hz) A)
  have h' := (extends_skeleton hp 0 π v A H).trans h
  have htop : (⨆ j, A ⊔ (K.skeleton j).preimage π) = ⊤ := by
    refine top_le_iff.1 fun Δ z _ => ?_
    obtain ⟨⟨m⟩⟩ := Δ
    exact le_iSup (fun j => A ⊔ (K.skeleton j).preimage π) (m + 1) _
      (Or.inr (SSet.mem_skeleton _ _ m.lt_succ_self))
  rwa [htop] at h'

end InfinityCat.MarkedPair
