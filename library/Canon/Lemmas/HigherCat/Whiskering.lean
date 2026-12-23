import Canon.HigherCat.Adjoints
import Canon.HigherCat.NFold
import Canon.Lemmas.FurtherTheory.FusionLoops.Pinned.Cover
import Canon.Lemmas.HigherCat.ArrowsOfSides

/-!
# Horizontal composites with an identity 1-morphism

The horizontal composite of two 2-morphisms (`HigherCat.AdmitsAdjoints.IsHorizontalComposite`) is a
relation, since the middle object may move round a loop. In an n-fold Segal space the loop makes no
difference when one of the four 1-morphisms is an identity: it moves to the other end of this
1-morphism, where the class of the composite does not see it. So the whiskerings of a unit and of a
counit, which are all that `HigherCat.AdmitsAdjoints.IsAdjunctionCell` uses, have one value.

## Main results

* `HigherCat.AdmitsAdjoints.IsHorizontalComposite.unique_of_identity`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {N j : ℕ} {X : NUpleSimplicialSpace.{u} N}

/-- In an n-fold Segal space the row of objects of the cells is constant up to homotopy: each vertex
of its arrows is a weak equivalence. -/
theorem IsNFoldSegal.isWeakEquivalence_cells_vertex (hX : IsNFoldSegal X) (h₀ : 0 < j) (hj : j < N)
    (i : Fin 2) : IsWeakEquivalence
      (((X.cells j) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op) := by
  let F := Prod.sectR ⦋0⦌ SimplexCategory ⋙ cellIndexFunctor j N
  let p : Fin N := ⟨j - 1, by omega⟩
  have e : F ⋙ freezeFunctor p (F.obj ⦋0⦌) = F := by
    refine Functor.pi_ext _ _ fun i => ?_
    rw [Functor.assoc, freezeFunctor, Functor.pi'_eval]
    by_cases hi : p < i
    · rw [if_neg hi.le.not_gt, if_neg hi.ne']
    · have h : F ⋙ Pi.eval (fun _ : Fin N => SimplexCategory) i = Prod.sectR ⦋0⦌ SimplexCategory ⋙
          (cellIndexFunctor j N ⋙ Pi.eval _ i) := rfl
      have hi' : (i : ℕ) ≤ j - 1 := not_lt.1 hi
      rw [h, cellIndexFunctor, Functor.pi'_eval]
      simp only [F, p, Functor.comp_obj, cellIndexFunctor, Functor.pi'_obj, Fin.lt_def,
        Fin.ext_iff]
      split_ifs <;> first | rfl | omega
  let G := (freezeFunctor p (F.obj ⦋0⦌)).op ⋙ X
  have hs : IsWeakEquivalence ((F.op ⋙ G).map (SimplexCategory.σ 0 : ⦋1⦌ ⟶ ⦋0⦌).op) := by
    refine IsWeakEquivalence.of_comp_left (hX.2 p (F.obj ⦋0⦌) (F.obj ⦋0⦌)) ?_
    have := hX.2 p (F.obj ⦋0⦌) (F.obj ⦋1⦌)
    rw [show toZero (F.obj ⦋1⦌) = F.map (SimplexCategory.σ 0) ≫ toZero (F.obj ⦋0⦌) from
      funext fun _ => Subsingleton.elim _ _, op_comp, Functor.map_comp] at this
    exact this
  have hs' : IsWeakEquivalence ((F.op ⋙ X).map (SimplexCategory.σ 0 : ⦋1⦌ ⟶ ⦋0⦌).op) := by
    have : F.op ⋙ G = F.op ⋙ X := congrArg (fun K => Functor.op K ⋙ X) e
    rwa [← this]
  refine IsWeakEquivalence.of_comp_left hs' ?_
  change IsWeakEquivalence ((F.op ⋙ X).map _ ≫ (F.op ⋙ X).map _)
  rw [← Functor.map_comp, ← op_comp, show SimplexCategory.const ⦋0⦌ ⦋1⦌ i ≫ SimplexCategory.σ 0 =
    𝟙 _ from Subsingleton.elim _ _, op_id, CategoryTheory.Functor.map_id]
  exact isWeakEquivalence_id _

namespace AdmitsAdjoints

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}

/-- The triangles of a bisimplicial space with Segal columns are the composable pairs. -/
theorem isHomotopyPullback_triangle (hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))
    (b : SimplexCategoryᵒᵖ) : IsHomotopyPullback ((Y.δ (2 : Fin 3)).app b) ((Y.δ (0 : Fin 3)).app b)
      ((Y.δ (0 : Fin 2)).app b) ((Y.δ (1 : Fin 2)).app b) := by
  have h := (hc b).2 1 1
  rwa [show SimplexCategory.subinterval (n := 1 + 1) 0 1 (by omega) = SimplexCategory.δ 2 by decide,
    show SimplexCategory.subinterval (n := 1 + 1) 1 1 le_rfl = SimplexCategory.δ 0 by decide,
    show SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1) = SimplexCategory.δ (0 : Fin 2) by decide,
    show SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2) = SimplexCategory.δ (1 : Fin 2) by decide] at h

/-- Let the columns of `Y` be Segal spaces and its row of objects constant up to homotopy. Then two
2-morphisms have at most one horizontal composite when one of the four 1-morphisms is an
identity. -/
theorem IsHorizontalComposite.eq_of_identity
    {s t : ((Y _⦋2⦌) _⦋0⦌) _⦋0⦌} {α β γ γ' : HoArrow (Y _⦋1⦌)}
    (h : IsHorizontalComposite Y s t α β γ) (h' : IsHorizontalComposite Y s t α β γ')
    (hk : ∀ a b, SSet.KanComplex ((Y.obj a).obj b))
    (hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))
    (h₀ : ∀ i : Fin 2, IsWeakEquivalence ((Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op))
    (x : ((Y _⦋0⦌) _⦋0⦌) _⦋0⦌) (hx : ((Y.σ 0).app (op ⦋0⦌)).app (op ⦋0⦌) x = α.src ∨
      ((Y.σ 0).app (op ⦋0⦌)).app (op ⦋0⦌) x = α.tgt ∨
      ((Y.σ 0).app (op ⦋0⦌)).app (op ⦋0⦌) x = β.src ∨
      ((Y.σ 0).app (op ⦋0⦌)).app (op ⦋0⦌) x = β.tgt) : γ = γ' := by
  obtain ⟨W, hs, ht, rfl, rfl, rfl⟩ := h
  obtain ⟨W', hs', ht', h₂, h₁, rfl⟩ := h'
  have := hk (op ⦋2⦌) (op ⦋0⦌)
  have := hk (op ⦋1⦌) (op ⦋0⦌)
  have := hk (op ⦋0⦌) (op ⦋0⦌)
  have hσ₀ : Y.σ (0 : Fin 1) ≫ Y.δ (0 : Fin 2) = 𝟙 _ := Y.δ_comp_σ_self (i := 0)
  have hσ₁ : Y.σ (0 : Fin 1) ≫ Y.δ (1 : Fin 2) = 𝟙 _ := Y.δ_comp_σ_succ (i := 0)
  have hl := fun z hz => hasLoopsOfSides_of_section (z := z) (c := x)
    (isHomotopyPullback_triangle hc (op ⦋0⦌))
    (.inl ⟨_, congrArg (fun k => NatTrans.app k (op ⦋0⦌)) hσ₀, hz⟩)
  have hr := fun z hz => hasLoopsOfSides_of_section (z := z) (c := x)
    (isHomotopyPullback_triangle hc (op ⦋0⦌))
    (.inr ⟨_, congrArg (fun k => NatTrans.app k (op ⦋0⦌)) hσ₁, hz⟩)
  rw [hoArrow_eq_of_sides (hk _) (hk _) (hk _) (hk _) (isHomotopyPullback_triangle hc) h₀
    (hs.trans hs'.symm) (ht.trans ht'.symm) h₂.symm h₁.symm ?_]
  obtain hx | hx | hx | hx := hx
  exacts [.inl (hl _ hx), .inr (hl _ hx), .inl (hr _ hx), .inr (hr _ hx)]

/-- **Horizontal composites with an identity 1-morphism are unique.** In an n-fold Segal space two
2-morphisms have at most one horizontal composite when one of the four 1-morphisms is an identity,
as the source of a unit and the target of a counit are. -/
theorem IsHorizontalComposite.unique_of_identity {s t : (((X.cells j) _⦋2⦌) _⦋0⦌) _⦋0⦌}
    {α β γ γ' : HoArrow ((X.cells j) _⦋1⦌)} (h : IsHorizontalComposite (X.cells j) s t α β γ)
    (h' : IsHorizontalComposite (X.cells j) s t α β γ') (hX : IsNFoldSegal X) (h₀ : 0 < j)
    (hj : j < N) {n : ℕ} {ω : (((X.cells j) _⦋n⦌) _⦋0⦌) _⦋0⦌} {a : Fin (n + 1)}
    (hω : edgeOf (X.cells j) ω a a ∈ ({α.src, α.tgt, β.src, β.tgt} : Set _)) : γ = γ' := by
  have e : edgeOf (X.cells j) ω a a = (((X.cells j).σ 0).app (op ⦋0⦌)).app (op ⦋0⦌)
      ((((X.cells j).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ a).op).app (op ⦋0⦌)).app (op ⦋0⦌) ω) := by
    rw [edgeOf, show SimplexCategory.mkOfLe a (a ⊔ a) le_sup_left =
      SimplexCategory.σ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋n⦌ a by
        ext i; fin_cases i <;> simp [SimplexCategory.mkOfLe], op_comp, Functor.map_comp]
    rfl
  rw [e] at hω
  exact h.eq_of_identity h' (fun a b => hX.1.kanComplex_obj ⟨j, hj⟩ _)
    (FurtherTheory.FusionLoops.HigherCat.IsNUpleSegal.isSegalSpace_cells_column hX.1 h₀ hj)
    (hX.isWeakEquivalence_cells_vertex h₀ hj) _ hω

end AdmitsAdjoints

end HigherCat
