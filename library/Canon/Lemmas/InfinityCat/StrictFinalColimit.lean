import Canon.InfinityCat.StronglyInitial
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.Lemmas.InfinityCat.StronglyFinal
import Canon.Lemmas.SSet.CoconeSpaceAltSlice

/-!
# Colimits of diagrams with a strictly final value

If every vertex that receives an edge from one value of a diagram is strongly final, every cocone
on the diagram is a colimit cocone: all the data of cocones live among the strongly final
vertices, where boundaries fill.  In the opposite of the spaces this says that a product with an
empty factor is empty.

## Main results

* `InfinityCat.isColimitCocone_of_edge_strictlyFinal`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {K X : SSet.{u}}

/-- A strongly final vertex is final over the point. -/
theorem IsStronglyFinal.isFinalOver_point {x : X _⦋0⦌} (hx : IsStronglyFinal x) :
    IsFinalOver (stdSimplex.isTerminalObj₀.from X) x := fun n σ _ _ hσ =>
  (hx n σ hσ).imp fun _ h => ⟨h, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

/-- When every vertex with an edge from the value at `k₀` is strongly final, every cocone is a
colimit cocone. -/
theorem isColimitCocone_of_edge_strictlyFinal {p : K ⟶ X} (k₀ : K _⦋0⦌)
    (hk : ∀ y, Edge (p.app _ k₀) y → IsStronglyFinal y) (c : (coconeSpace p) _⦋0⦌) :
    SSet.IsColimitCocone c := by
  refine IsColimitCocone.sset ⟨ι₁_coconeCylinder c, fun m σ _ => ?_⟩
  obtain ⟨G, v, h₀, h₁, rfl⟩ := altSlice.exists_lift_eq σ
  have h₀' : ι₀ ≫ G = fst K (∂Δ[m + 1] : SSet.{u}) ≫ p := by rw [h₀, ι₀_coconeCylinder]
  -- the apexes are strongly final, the legs at `k₀` ending at them
  have hv : ∀ j, IsStronglyFinal (v.app (op ⦋0⦌) j) := fun j => hk _ (by
    let e := SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (SSet.const ((k₀, j) : (K ⊗ _) _⦋0⦌)) (𝟙 Δ[1]) ≫ G)
    exact Edge.mk e
      (by
        refine (δ_one_component G _).trans ?_
        rw [h₀']
        rfl)
      (by
        refine (δ_zero_component G _).trans ?_
        rw [h₁]
        rfl))
  obtain ⟨w, hw⟩ := hv (boundaryVertex m (Fin.last (m + 1))) m v rfl
  have hwv : ∀ a : (Δ[m + 1] : SSet.{u}) _⦋0⦌, IsStronglyFinal (w.app _ a) := fun a => by
    obtain ⟨j, rfl⟩ : ∃ j : (∂Δ[m + 1] : SSet.{u}) _⦋0⦌, ∂Δ[m + 1].ι.app _ j = a :=
      ⟨⟨a, by simp [boundary_obj_eq_univ]⟩, rfl⟩
    have h := congrArg (fun φ => φ.app (op ⦋0⦌) j) hw
    exact (h : w.app _ (∂Δ[m + 1].ι.app _ j) = v.app _ j) ▸ hv j
  -- what is prescribed on the cylinder
  let S : (K ⊗ Δ[m + 1]).Subcomplex :=
    (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).preimage (snd K Δ[m + 1])
  let φ : (S : SSet.{u}) ⟶ K ⊗ (∂Δ[m + 1] : SSet.{u}) :=
    CartesianMonoidalCategory.lift (S.ι ≫ fst _ _) (Subcomplex.lift (S.ι ≫ snd _ _) (by
      rintro d _ ⟨y, rfl⟩
      exact y.2))
  obtain ⟨f, hf₀, hf₁, hfS⟩ := exists_glueEnds S (φ ▷ Δ[1] ≫ G) (fst K Δ[m + 1] ≫ p)
    (snd K Δ[m + 1] ≫ w)
    (by
      rw [ι₀_comp_assoc, h₀']
      rfl)
    (by
      rw [ι₁_comp_assoc, h₁, ← hw]
      rfl)
  let U : ((K ⊗ Δ[m + 1]) ⊗ Δ[1]).Subcomplex :=
    S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have hU : ∀ b, b ∈ U.obj (op ⦋0⦌) := fun b =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ]))
  obtain ⟨H, hH, -⟩ := IsFinalOver.exists_extension U hU f (stdSimplex.isTerminalObj₀.from _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) fun n b _ hb => by
      refine IsStronglyFinal.isFinalOver_point ?_
      obtain ⟨i, hi⟩ : ∃ i : Fin (n + 2), b.2 i = 1 := by
        by_contra hne
        push Not at hne
        refine hb ((Subcomplex.mem_unionProd_iff _ _ b).2 (Or.inl fun hs => ?_))
        obtain ⟨i, hi⟩ := hs 1
        exact hne i hi
      have hlast : ((((K ⊗ Δ[m + 1]) ⊗ Δ[1] : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op b)).2 = endSimplex _ 1 :=
        stdSimplex.ext _ _ fun _ => le_antisymm (Fin.le_last _)
          (hi.symm.le.trans (stdSimplex.monotone_apply b.2 (Fin.le_last i)))
      erw [hf₁ _ _ hlast]
      exact hwv _
  have hend : ∀ (i : Fin 2) d (z : (K ⊗ Δ[m + 1]).obj d), (z, endSimplex d i) ∈ U.obj d :=
    fun i d z => (Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inl ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  refine ⟨altSlice.lift H w ?_ ?_, ?_⟩
  · ext d z
    exact (congrArg (fun ψ : (U : SSet.{u}) ⟶ X => ψ.app d ⟨_, hend 0 d z⟩) hH).trans
      ((hf₀ d ⟨_, hend 0 d z⟩ rfl).trans
        (congrArg (fun ψ => (fst K Δ[m + 1] ≫ ψ).app d z) (ι₀_coconeCylinder c).symm))
  · ext d z
    exact (congrArg (fun ψ : (U : SSet.{u}) ⟶ X => ψ.app d ⟨_, hend 1 d z⟩) hH).trans
      (hf₁ d ⟨_, hend 1 d z⟩ rfl)
  · rw [altSlice.comp_lift]
    congr 1
    ext d ⟨⟨k, a⟩, t⟩
    have hS : (k, a.1) ∈ S.obj d := a.2
    have hmem : ((k, a.1), t) ∈ U.obj d :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hS)
    exact (congrArg (fun ψ : (U : SSet.{u}) ⟶ X => ψ.app d ⟨_, hmem⟩) hH).trans
      (hfS d ⟨_, hmem⟩ hS)

end InfinityCat
