import Canon.Lemmas.InfinityCat.ColimitSkeleta.Finite
import Canon.Lemmas.InfinityCat.PointedObjectsZero

/-!
# Pointwise final diagrams

A diagram all of whose values are strongly final is strongly final among the diagrams of any full
part that contains it.

## Main result

* `InfinityCat.isStronglyFinal_fullSubcomplex_of_app`.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite SSet

noncomputable section

namespace InfinityCat

/-- A diagram with strongly final values is strongly final in every full part of the diagrams
that contains it. -/
theorem isStronglyFinal_fullSubcomplex_of_app {K C : SSet.{u}}
    (P : Set (((ihom K).obj C) _⦋0⦌))
    (x : (fullSubcomplex ((ihom K).obj C) P : SSet.{u}) _⦋0⦌)
    (hx : ∀ a, IsStronglyFinal ((homOfVertex x.1).app (op ⦋0⦌) a)) : IsStronglyFinal x := by
  intro n σ hσ
  let F := fullSubcomplex ((ihom K).obj C) P
  have hbd : ∀ b : (Δ[n + 1] : SSet.{u}) _⦋0⦌,
      b ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := fun b ↦ by
    rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    exact Set.mem_univ _
  let G : (∂Δ[n + 1] : SSet.{u}) ⊗ K ⟶ C :=
    lift (snd _ _) (fst _ _ ≫ σ ≫ F.ι) ≫ (ihom.ev K).app C
  let A : ((Δ[n + 1] : SSet.{u}) ⊗ K).Subcomplex :=
    (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).prod ⊤
  obtain ⟨G', hG'⟩ := exists_extension_of_isStronglyFinal A (fun b ↦ ⟨hbd b.1, trivial⟩)
      (prodTopProj _ ≫ G) fun m b _ hbA ↦ by
    have hb : b.1 ∉ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋m + 1⦌) :=
      fun h ↦ hbA ⟨h, trivial⟩
    let v := (Δ[n + 1] : SSet.{u}).map
      (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op b.1
    let k := K.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op b.2
    have hv : (⟨v, hbd v⟩ : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌) = boundaryVertex n (Fin.last (n + 1)) :=
      Subtype.ext (SSet.stdSimplex.ext _ _ fun _ ↦ last_of_notMem_boundary b.1 hb)
    refine Eq.mpr (congrArg IsStronglyFinal ((ev_app_vertex k _).trans
      (congrArg (fun z ↦ (homOfVertex (σ.app _ z).1).app _ k) hv))) ?_
    rw [hσ]
    exact hx k
  let τ : (Δ[n + 1] : SSet.{u}) ⟶ (ihom K).obj C :=
    curry (lift (snd _ _) (fst _ _) ≫ G')
  have hτ : ∂Δ[n + 1].ι ≫ τ = σ ≫ F.ι := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_eq]
    ext m y
    exact congrArg (fun φ ↦ φ.app m
      (⟨(y.2.1, y.1), y.2.2, trivial⟩ : (A : SSet.{u}).obj m)) hG'
  have hτP : Subcomplex.range τ ≤ F := by
    rintro m _ ⟨y, rfl⟩ v
    rw [← NatTrans.naturality_apply]
    generalize (Δ[n + 1] : SSet.{u}).map v.op y = z
    have e := congrArg (fun φ ↦ φ.app (op ⦋0⦌) (⟨z, hbd z⟩ : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌)) hτ
    change τ.app _ z = _ at e
    rw [e]
    exact (vertex_mem_fullSubcomplex_iff _).1 (σ.app _ _).2
  exact ⟨Subcomplex.lift τ hτP, by rw [← cancel_mono F.ι]; exact hτ⟩

end InfinityCat

end
