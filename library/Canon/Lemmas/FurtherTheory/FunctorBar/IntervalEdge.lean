import Canon.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CylinderNerve

/-!
# The interval over an edge of a nerve

Let `f` be an edge, from `a` to `b`, of a nerve.  If the only edge from `b` to itself is the
identity and `f` has no left inverse, then the interval is mapped by `f` to the nerve in such a way
that its edge is coCartesian.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

namespace FurtherTheory.MappingCylinder

/-- A vertex of the horn. -/
def hornVertex (n : ℕ) (j : Fin (n + 3)) : (Λ[n + 2, 0] : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm j, by simp⟩

/-- A map from a horn to the interval is determined by its values on the vertices. -/
theorem horn_app_apply {n : ℕ} (l : (Λ[n + 2, 0] : SSet.{u}) ⟶ Δ[1]) {k : ℕ}
    (x : (Λ[n + 2, 0] : SSet.{u}) _⦋k⦌) (i : Fin (k + 1)) :
    l.app _ x i = l.app _ (hornVertex n (x.1 i)) 0 := by
  have h : (Λ[n + 2, 0] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i).op x =
      hornVertex n (x.1 i) := Subtype.ext (stdSimplex.ext _ _ fun _ => rfl)
  rw [← h, NatTrans.naturality_apply]
  rfl

/-- A simplex of a standard simplex with first vertex `0`, of dimension `1`, lies in the horn. -/
theorem mem_horn_of_zero {n : ℕ} (e : (Δ[n + 2] : SSet.{u}) _⦋1⦌) (h : e 0 = 0) :
    e ∈ (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) := by
  rw [mem_horn_iff_notMem_range]
  have h2 : ∃ j : Fin (n + 3), j ≠ 0 ∧ j ≠ e 1 := by
    by_cases h1 : e 1 = 1
    · exact ⟨⟨2, by lia⟩, fun h' => by simpa using congrArg Fin.val h',
        fun h' => by simpa [h1] using congrArg Fin.val h'⟩
    · exact ⟨1, by simp, fun h' => h1 h'.symm⟩
  obtain ⟨j, hj, hj'⟩ := h2
  refine ⟨j, hj, ?_⟩
  rintro ⟨i, rfl⟩
  fin_cases i
  · exact hj h
  · exact hj' rfl

/-- The edge of the interval is coCartesian for the map of the interval to a nerve that is given by
an edge without left inverse, whose end has no other edge to itself than the identity. -/
theorem isCoCartesianEdge_interval {X : SSet.{u}} [X.IsStrictSegal] (f : X _⦋1⦌)
    (h₁ : ∀ e : X _⦋1⦌, X.δ 1 e = X.δ 0 f → X.δ 0 e = X.δ 0 f → e = X.σ 0 (X.δ 0 f))
    (h₂ : ∀ t : X _⦋2⦌, X.δ 2 t = f → X.δ 1 t ≠ X.σ 0 (X.δ 1 f)) :
    IsCoCartesianEdge (yonedaEquiv.symm f) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
  intro n l τ hl h01
  have hτ (k : ℕ) (x : (Λ[n + 2, 0] : SSet.{u}) _⦋k⦌) :
      τ.app (op ⦋k⦌) x.1 = X.map (stdSimplex.objEquiv (l.app _ x)).op f :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋k⦌)) x).symm
  let v (j : Fin (n + 3)) : Fin 2 := l.app _ (hornVertex n j) 0
  have hv₀ : v 0 = 0 := by
    have h := congrArg (fun y : (Δ[1] : SSet.{u}) _⦋1⦌ => y 0) h01
    dsimp only at h
    rw [horn_app_apply] at h
    exact h
  have hv₁ (j : Fin (n + 3)) (hj : j ≠ 0) : v j = 1 := by
    refine Fin.eq_one_of_ne_zero _ fun h0 => ?_
    have hj' : 1 ≤ j := Fin.one_le_of_ne_zero hj
    let s : (Δ[n + 2] : SSet.{u}) _⦋2⦌ := stdSimplex.objMk ⟨![0, 1, j], by
      rw [Fin.monotone_iff_le_succ]
      intro i
      fin_cases i
      · exact Fin.zero_le _
      · exact hj'⟩
    refine h₂ (τ.app _ s) ?_ ?_
    · rw [← δ_naturality_apply]
      have hs : (Δ[n + 2] : SSet.{u}).δ 2 s = (hornInitialEdge.{u} n).1 :=
        stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
      rw [hs, hτ, h01]
      exact Functor.map_id_apply X _ f
    · rw [← δ_naturality_apply]
      have he : (Δ[n + 2] : SSet.{u}).δ 1 s ∈
          (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) :=
        mem_horn_of_zero _ rfl
      rw [hτ 1 ⟨_, he⟩]
      have hc : stdSimplex.objEquiv (l.app _ ⟨_, he⟩) =
          SimplexCategory.σ 0 ≫ SimplexCategory.δ (1 : Fin 2) := by
        ext i : 3
        refine (horn_app_apply l _ i).trans ?_
        fin_cases i
        · exact hv₀
        · exact h0
      rw [hc]
      exact Functor.map_comp_apply X _ _ f
  let ρ : ⦋n + 2⦌ ⟶ ⦋1⦌ := SimplexCategory.mkHom ⟨v, fun i j hij => by
    rcases eq_or_ne i 0 with rfl | hi
    · exact hv₀.le.trans (Fin.zero_le _)
    · exact (hv₁ i hi).le.trans (hv₁ j (Fin.pos_iff_ne_zero.1
        ((Fin.pos_iff_ne_zero.2 hi).trans_le hij))).ge⟩
  have hρ (k : ℕ) (x : (Λ[n + 2, 0] : SSet.{u}) _⦋k⦌) :
      (stdSimplex.map ρ).app _ x.1 = l.app _ x :=
    stdSimplex.ext _ _ fun i => (horn_app_apply l x i).symm
  refine ⟨stdSimplex.map ρ, ?_, hom_ext_of_app_one fun e => ?_⟩
  · ext ⟨k⟩ x
    exact hρ k.len x
  · change X.map (stdSimplex.objEquiv ((stdSimplex.map ρ).app _ e)).op f = τ.app _ e
    by_cases h : e 0 = 0
    · rw [hρ 1 ⟨e, mem_horn_of_zero e h⟩]
      exact (hτ 1 ⟨e, mem_horn_of_zero e h⟩).symm
    · have h' : e 1 ≠ 0 := fun h' => h (Fin.le_zero_iff.1
        ((stdSimplex.monotone_apply e (Fin.zero_le 1)).trans h'.le))
      have hc : stdSimplex.objEquiv ((stdSimplex.map ρ).app _ e) =
          SimplexCategory.σ 0 ≫ SimplexCategory.δ (0 : Fin 2) := by
        ext i : 3
        fin_cases i
        · exact hv₁ _ h
        · exact hv₁ _ h'
      have hd (j : Fin (n + 3)) (hj : j ≠ 0) : τ.app _ (stdSimplex.obj₀Equiv.symm j) = X.δ 0 f := by
        refine (hτ 0 (hornVertex n j)).trans ?_
        have hc : stdSimplex.objEquiv (l.app _ (hornVertex n j)) =
            SimplexCategory.δ (0 : Fin 2) := by
          ext i : 3
          fin_cases i
          exact hv₁ j hj
        rw [hc]
        rfl
      rw [hc]
      refine (Functor.map_comp_apply X _ _ f).trans (h₁ _ ?_ ?_).symm
      · rw [← δ_naturality_apply, ← hd _ h]
        exact congrArg (τ.app _) (stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
      · rw [← δ_naturality_apply, ← hd _ h']
        exact congrArg (τ.app _) (stdSimplex.ext _ _ fun i => by fin_cases i; rfl)

end FurtherTheory.MappingCylinder
