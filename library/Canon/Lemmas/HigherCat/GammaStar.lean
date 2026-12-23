import Canon.HigherCat.Gamma
import Canon.Lemmas.HigherCat.ContractibleDiagonal
import Canon.Lemmas.HigherCat.HoPullbackLift
import Canon.Lemmas.HigherCat.KanEdge

/-!
# A functor out of Γ with contractible values that are not all Kan complexes

The simplicial set `GammaStar.star m` is the union of `m` contractible Kan complexes along a
common vertex: its simplices are the sequences in `⟨m⟩ = {0, …, m}` with at most one value other
than `0`. It is contractible for every `m` and a Kan complex for `m = 1`, but not for `m = 2`.
So without any simplicial direction the functor `⟨m⟩ ↦ star m` satisfies the Segal condition, its
value at `⟨1⟩` is complete, and its value at `⟨2⟩` is not.

## Main statements

* `HigherCat.exists_isSymmetricMonoidal_not_isCompleteNFoldSegal_obj_two`
-/

open CategoryTheory Simplicial Opposite Limits MonoidalCategory

namespace HigherCat

namespace GammaStar

/-- The simplicial set whose simplices are the sequences in `⟨m⟩ = {0, …, m}` with at most one
value other than `0`. -/
def star (m : ℕ) : SSet.{0} where
  obj k := {x : Fin (k.unop.len + 1) → Fin (m + 1) // ∀ i j, x i ≠ 0 → x j ≠ 0 → x i = x j}
  map f := ↾fun x => ⟨fun i => x.1 (f.unop.toOrderHom i), fun _ _ => x.2 _ _⟩

/-- The vertex of `star m` given by an element of `⟨m⟩`. -/
def vertex {m : ℕ} (a : Fin (m + 1)) : star m _⦋0⦌ :=
  ⟨fun _ => a, fun _ _ _ _ => rfl⟩

/-- The simplicial set `star m` contracts onto the vertex `0`: along the homotopy the entries of
a simplex are replaced by `0`, from the last one on. -/
noncomputable def contraction (m : ℕ) (f : star m ⟶ Δ[0]) :
    SSet.Homotopy (𝟙 (star m)) (f ≫ SSet.const (vertex 0)) :=
  homotopyOfEnds
    { app k := ↾fun x =>
        ⟨fun i => if SSet.stdSimplex.objEquiv x.2 i = 0 then x.1.1 i else 0, fun i j hi hj => by
          dsimp only at hi hj ⊢
          split_ifs at hi hj ⊢
          · exact x.1.2 i j hi hj
          all_goals first | exact (hj rfl).elim | exact (hi rfl).elim⟩ }
    (by
      ext k x
      refine Subtype.ext (funext fun i => ?_)
      change (if (0 : Fin 2) = 0 then x.1 i else 0) = x.1 i
      exact if_pos rfl)
    (by
      ext k x
      refine Subtype.ext (funext fun i => ?_)
      change (if (1 : Fin 2) = 0 then x.1 i else 0) = 0
      exact if_neg (by decide))

/-- The simplicial set `star 1`, the nerve of the codiscrete category with two objects, is a Kan
complex. -/
theorem kanComplex_star_one : SSet.KanComplex (star 1) := by
  have e : star 1 ≅ nerve (Codiscrete (Fin 2)) :=
    NatIso.ofComponents fun k => Equiv.toIso
      { toFun x := { obj i := Codiscrete.mk (x.1 i), map _ := ⟨⟩ }
        invFun F := ⟨fun i => (F.obj i).as, fun i j hi hj => by
          have h : ∀ a : Fin 2, a ≠ 0 → a = 1 := by decide
          exact (h _ hi).trans (h _ hj).symm⟩ }
  have := kanComplex_nerve_codiscrete (Fin 2)
  exact kanComplex_of_isIso e.hom

/-- The simplicial set `star 2` is not a Kan complex: its vertices `1` and `2` are both joined to
`0`, but not to each other. -/
theorem not_kanComplex_star_two : ¬ SSet.KanComplex (star 2) := fun _ => by
  have h (a : Fin 3) : SSet.π₀.mk (vertex (m := 2) 0) = SSet.π₀.mk (vertex a) :=
    SSet.π₀.sound
      { edge := (⟨![0, a], fun i j hi hj => by
          fin_cases i <;> fin_cases j <;>
            first | rfl | exact (hi rfl).elim | exact (hj rfl).elim⟩ : star 2 _⦋1⦌)
        src_eq := Subtype.ext (funext fun i => by fin_cases i; rfl)
        tgt_eq := Subtype.ext (funext fun i => by fin_cases i; rfl) }
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ ((h 1).symm.trans (h 2))
  have h₀ : e.edge.1 0 = 1 := congrArg (fun v => v.1 0) e.src_eq
  have h₁ : e.edge.1 1 = 2 := congrArg (fun v => v.1 0) e.tgt_eq
  have h₂ := e.edge.2 0 1
  rw [h₀, h₁] at h₂
  exact absurd (h₂ (by decide) (by decide)) (by decide)

/-- The functor `⟨m⟩ ↦ star m`, with values in simplicial spaces without any simplicial
direction. -/
def starGamma : SegalGamma ⥤ NUpleSimplicialSpace.{0} 0 where
  obj m := (Functor.const _).obj (star m)
  map f := (Functor.const _).map
    { app k := ↾fun x => ⟨fun i => f.hom.toFun (x.1 i), fun i j hi hj => by
        have h (a) (ha : f.hom.toFun (x.1 a) ≠ 0) : x.1 a ≠ 0 := fun h₀ =>
          ha ((congrArg f.hom.toFun h₀).trans f.hom.map_point)
        exact congrArg f.hom.toFun (x.2 i j (h i hi) (h j hj))⟩ }

/-- The functor `starGamma` is a symmetric monoidal 0-fold Segal space: all its values are
contractible. -/
theorem isSymmetricMonoidal_starGamma : IsSymmetricMonoidal starGamma :=
  ⟨fun _ => ⟨fun i => i.elim0, fun i => i.elim0⟩, fun m _ =>
    IsWeakEquivalence.of_comp_right (g := SSet.stdSimplex.isTerminalObj₀.from _)
      (isWeakEquivalence_of_contraction _ _ (piContraction (ι := Fin m) _ _
        (contraction 1 (SSet.stdSimplex.isTerminalObj₀.from _)) _))
      (isWeakEquivalence_of_contraction _ _ (contraction m _))⟩

end GammaStar

/-- For `n = 0` completeness of the underlying space does not pass to the other values of a
symmetric monoidal n-fold Segal space: the underlying space can be a Kan complex while the value at
`⟨2⟩` is not one. -/
theorem exists_isSymmetricMonoidal_not_isCompleteNFoldSegal_obj_two :
    ∃ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 0, IsSymmetricMonoidal A ∧
      IsCompleteNFoldSegal (A.obj (1 : ℕ)) ∧ ¬ IsCompleteNFoldSegal (A.obj (2 : ℕ)) :=
  ⟨GammaStar.starGamma, GammaStar.isSymmetricMonoidal_starGamma,
    ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, fun _ => GammaStar.kanComplex_star_one,
      fun i => i.elim0⟩,
    fun h => GammaStar.not_kanComplex_star_two (h.2.1 fun i => i.elim0)⟩

end HigherCat
