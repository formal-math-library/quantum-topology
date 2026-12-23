import Canon.Lemmas.HigherCat.LocallyTrivial
import Canon.Lemmas.HigherCat.ObjectSquares
import Canon.Lemmas.HigherCat.SigmaWeakEquivalence

/-!
# Simplicial spaces with a set of objects

## Main definitions

* `HigherCat.SpacesWithVertices S`: spaces for all families of vertices in `S`, with restrictions.
* `HigherCat.SpacesWithVertices.total`: the simplicial space that they form.
* `HigherCat.SpacesWithVertices.vertexPowerIso`: the families of its objects.

## Main results

* `HigherCat.isSharp_of_forall_vertex`: maps to discrete simplicial sets are sharp.
* `HigherCat.SpacesWithVertices.hasSegalSquares`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

namespace HigherCat

open AdditionalLemmas.PBordSegal Published2.SharpMap

/-- A map to a simplicial set whose simplices are all degeneracies of vertices is sharp. -/
theorem isSharp_of_forall_vertex {X B : SSet.{u}} (q : X ⟶ B) (h : ∀ ⦃n : ℕ⦄ (b : Δ[n] ⟶ B),
    ∃ v : Δ[0] ⟶ B, SSet.stdSimplex.isTerminalObj₀.from Δ[n] ≫ v = b) : IsSharp q := by
  refine isSharp_of_isPullback_tensor fun n b => ?_
  obtain ⟨v, rfl⟩ := h b
  have sq : IsPullback (fst (pullback q v) Δ[n]) (snd _ _) (pullback.snd q v)
      (SSet.stdSimplex.isTerminalObj₀.from Δ[n]) := by
    rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (pullback.snd q v)
      (SSet.stdSimplex.isTerminalObj₀.from _)]
    exact IsPullback.of_is_product' (tensorProductIsBinaryProduct _ _)
      SSet.stdSimplex.isTerminalObj₀
  exact ⟨_, _, sq.flip.paste_vert (IsPullback.of_hasPullback q v).flip |>.flip⟩

/-- Spaces of simplices with given vertices in a set `S`, and their restrictions along the operators
of the simplex. -/
structure SpacesWithVertices (S : Type u) where
  /-- The space of the simplices with given vertices. -/
  obj : ∀ {n : ℕ}, (Fin (n + 1) → S) → SSet.{u}
  /-- The restriction along an operator. -/
  map : ∀ {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) (D : Fin (n + 1) → S), obj D ⟶ obj (D ∘ θ)
  map_id : ∀ {n : ℕ} (D : Fin (n + 1) → S), map OrderHom.id D = 𝟙 (obj D)
  map_comp : ∀ {l m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) (φ : Fin (l + 1) →o Fin (m + 1))
    (D : Fin (n + 1) → S), map (θ.comp φ) D = map θ D ≫ map φ (D ∘ θ)

namespace SpacesWithVertices

variable {S : Type u} (K : SpacesWithVertices S)

/-- The simplicial space of all simplices with vertices in `S`. -/
def total : SimplicialObject SSet.{u} where
  obj N := sigmaSSet fun D : Fin (N.unop.len + 1) → S => K.obj D
  map θ := sigmaDesc fun D => K.map θ.unop.toOrderHom D ≫
    sigmaInj (fun D : Fin _ → S => K.obj D) (D ∘ θ.unop.toOrderHom)
  map_id N := by
    ext L x : 4
    exact congrArg (Sigma.mk x.1) (congrArg (fun f => f.app L x.2) (K.map_id x.1))
  map_comp θ φ := by
    ext L x : 4
    exact congrArg (Sigma.mk _) (congrArg (fun f => f.app L x.2)
      (K.map_comp θ.unop.toOrderHom φ.unop.toOrderHom x.1))

/-- **The Segal condition over a set of objects.**  The simplicial space satisfies the Segal
condition if there is one simplex of dimension zero for every vertex and if, for given vertices, the
simplices are, up to weak equivalence, the pairs of a simplex on all vertices but the last one and
of an arrow between the last two. -/
theorem hasSegalSquares (h₀ : ∀ (D : Fin (0 + 1) → S) (L : SimplexCategoryᵒᵖ),
      Nonempty (Unique ((K.obj D).obj L)))
    (h : ∀ (m : ℕ) (D : Fin (m + 1 + 1) → S), IsWeakEquivalence (CartesianMonoidalCategory.lift
      (K.map (SimplexCategory.subinterval (n := m + 1) 0 m (by omega)).toOrderHom D)
      (K.map (SimplexCategory.subinterval (n := m + 1) m 1 le_rfl).toOrderHom D))) :
    HasSegalSquares K.total := by
  have ext₀ : ∀ {L : SimplexCategoryᵒᵖ} {a b : (K.total.obj (op ⦋0⦌)).obj L},
      a.1 = b.1 → a = b := by
    rintro L ⟨a, x⟩ ⟨b, y⟩ (rfl : a = b)
    obtain ⟨_⟩ := h₀ a L
    exact congrArg (Sigma.mk a) (Subsingleton.elim x y)
  refine hasSegalSquares_of_forall_one fun m => ?_
  have hs : IsSharp (K.total.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) := by
    refine isSharp_of_forall_vertex _ fun n b => ?_
    let s : (K.total.obj (op ⦋0⦌)).obj (op ⦋n⦌) := SSet.yonedaEquiv b
    obtain ⟨x⟩ := h₀ s.1 (op ⦋0⦌)
    exact ⟨SSet.yonedaEquiv.symm ⟨s.1, x.default⟩, SSet.yonedaEquiv.injective (ext₀ rfl)⟩
  let α := (SimplexCategory.subinterval (n := m + 1) 0 m (by omega)).toOrderHom
  let β := (SimplexCategory.subinterval (n := m + 1) m 1 le_rfl).toOrderHom
  have hβ₀ : β 0 = (Fin.last m).castSucc := Fin.ext (Nat.add_comm 0 m)
  have hβ₁ : β 1 = Fin.last (m + 1) := Fin.ext (Nat.add_comm 1 m)
  let P : SSet.{u} := sigmaSSet fun D : Fin (m + 1 + 1) → S => K.obj (D ∘ α) ⊗ K.obj (D ∘ β)
  let p : P ⟶ K.total.obj (op ⦋m⦌) := sigmaDesc fun D =>
    fst _ _ ≫ sigmaInj (fun D : Fin (m + 1) → S => K.obj D) (D ∘ α)
  let q : P ⟶ K.total.obj (op ⦋1⦌) := sigmaDesc fun D =>
    snd _ _ ≫ sigmaInj (fun D : Fin (1 + 1) → S => K.obj D) (D ∘ β)
  have sq : IsPullback p q (K.total.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      (K.total.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) := by
    refine .of_forall_isPullback_app fun L => (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
    · ext ⟨D, x, y⟩
      exact ext₀ (funext fun i => congrArg D (Fin.ext (Nat.add_comm m 0)))
    · rintro ⟨D, x, y⟩ ⟨D', x', y'⟩ ⟨h₁, h₂⟩
      obtain ⟨hα, hx⟩ := Sigma.mk.inj_iff.1 h₁
      obtain ⟨hβ, hy⟩ := Sigma.mk.inj_iff.1 h₂
      obtain rfl : D = D' := funext (Fin.lastCases (hβ₁ ▸ congrFun hβ 1) fun i => congrFun hα i)
      exact congrArg (Sigma.mk D) (Prod.ext (eq_of_heq hx) (eq_of_heq hy))
    · rintro ⟨A, x⟩ ⟨B, y⟩ hAB
      obtain ⟨D, rfl, rfl⟩ : ∃ D : Fin (m + 1 + 1) → S, D ∘ α = A ∧ D ∘ β = B := by
        have hA := Fin.snoc_castSucc (α := fun _ => S) (B 1) A
        exact ⟨Fin.snoc A (B 1), funext hA, funext (Fin.forall_fin_two.2
          ⟨(congrArg _ hβ₀).trans ((hA _).trans (congrFun (congrArg Sigma.fst hAB) 0)),
            (congrArg _ hβ₁).trans (Fin.snoc_last (α := fun _ => S) _ _)⟩)⟩
      exact ⟨⟨D, x, y⟩, rfl, rfl⟩
  exact (isHomotopyPullback_iff_of_isWeakEquivalence
    (isWeakEquivalence_sigmaMap _ (h m)) (isWeakEquivalence_of_isIso (𝟙 _))
    (isWeakEquivalence_of_isIso (𝟙 _)) (isWeakEquivalence_of_isIso (𝟙 _)) (by rfl) (by rfl)
    (by rfl) (by rfl) (map_subinterval_comp_map_const K.total m 1) sq.w).2
      (isHomotopyPullback_of_isSharp hs sq)

variable {K} in
/-- If there is one simplex of dimension zero for every vertex, families of such simplices are
families of vertices. -/
noncomputable def vertexPowerIso (h₀ : ∀ (D : Fin (0 + 1) → S) (L : SimplexCategoryᵒᵖ),
      Nonempty (Unique ((K.obj D).obj L))) (N : SimplexCategoryᵒᵖ) :
    (vertexPower.obj N).obj (K.total.obj (op ⦋0⦌)) ≅ discrete.obj (Fin (N.unop.len + 1) → S) :=
  NatIso.ofComponents (fun L => Equiv.toIso
    { toFun := fun y v => (y v : Σ D : Fin (0 + 1) → S, (K.obj D).obj L).1 0
      invFun := fun s v => ⟨fun _ => s v, (h₀ _ L).some.default⟩
      left_inv := fun y => funext fun v => by
        have h (z : Σ D : Fin (0 + 1) → S, (K.obj D).obj L) :
            ⟨fun _ => z.1 0, (h₀ _ L).some.default⟩ = z := by
          obtain ⟨D, b⟩ := z
          obtain ⟨V, rfl⟩ : ∃ V, D = fun _ => V :=
            ⟨D 0, funext fun i => congrArg D (Fin.ext (by omega))⟩
          exact congrArg (Sigma.mk _) ((h₀ _ L).some.uniq b).symm
        exact h (y v)
      right_inv := fun _ => rfl }) fun _ => rfl

end SpacesWithVertices

end HigherCat
