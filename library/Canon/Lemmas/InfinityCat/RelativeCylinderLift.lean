import Canon.Lemmas.InfinityCat.RelativelyInitial
import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.Lemmas.InfinityCat.StronglyFinal

/-!
# Lifting cylinders with ends that are final or initial over the base

A homotopy in the base whose two ends are lifted, compatibly with a lift on a simplicial subset,
lifts as a whole if the end `1` takes the last vertices of the other simplices to vertices that
are final over the base, or if the end `0` takes their first vertices to vertices that are
initial over it.

## Main results

* `InfinityCat.IsFinalOver.exists_cylinder_lift`, `InfinityCat.IsInitialOver.exists_cylinder_lift`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {B Z T : SSet.{u}} {π : Z ⟶ T}

/-- The ends of a cylinder lie in the boundary part of it. -/
theorem mem_unionProd_endSimplex (S : B.Subcomplex) {k : SimplexCategoryᵒᵖ} (c : B.obj k)
    (i : Fin 2) : (c, endSimplex k i) ∈ (S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj k :=
  (Subcomplex.mem_unionProd_iff _ _ _).2
    (Or.inl ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))

/-- A simplex of the interval outside the boundary runs from `0` to `1`. -/
theorem endpoints_of_notMem_boundary {k : ℕ} {t : (Δ[1] : SSet.{u}) _⦋k⦌}
    (ht : t ∉ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋k⦌)) :
    t 0 = 0 ∧ t (Fin.last k) = 1 := by
  have hsurj : Function.Surjective (stdSimplex.asOrderHom t) := by
    by_contra h
    exact ht h
  obtain ⟨i, hi⟩ := hsurj 0
  obtain ⟨j, hj⟩ := hsurj 1
  exact ⟨le_antisymm (((stdSimplex.asOrderHom t).monotone (Fin.zero_le i)).trans hi.le)
      (Fin.zero_le _),
    le_antisymm (Fin.le_last _)
      (hj.symm.le.trans ((stdSimplex.asOrderHom t).monotone (Fin.le_last j)))⟩

/-- Glued data on a cylinder over a homotopy of the base. -/
theorem exists_glued_cylinder (S : B.Subcomplex) (GS : (S : SSet.{u}) ⊗ Δ[1] ⟶ Z)
    (g₀ g₁ : B ⟶ Z) (h₀ : ι₀ ≫ GS = S.ι ≫ g₀) (h₁ : ι₁ ≫ GS = S.ι ≫ g₁) (v : B ⊗ Δ[1] ⟶ T)
    (hGS : GS ≫ π = (S.ι ▷ Δ[1]) ≫ v) (hg₀ : g₀ ≫ π = ι₀ ≫ v) (hg₁ : g₁ ≫ π = ι₁ ≫ v) :
    ∃ e : (S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ Z,
      e ≫ π = Subfunctor.ι _ ≫ v ∧
      (∀ d y, y.1.2 = endSimplex d 0 → e.app d y = g₀.app d y.1.1) ∧
      (∀ d y, y.1.2 = endSimplex d 1 → e.app d y = g₁.app d y.1.1) ∧
      (∀ F : B ⊗ Δ[1] ⟶ Z, Subfunctor.ι _ ≫ F = e →
        (S.ι ▷ Δ[1]) ≫ F = GS ∧ ι₀ ≫ F = g₀ ∧ ι₁ ≫ F = g₁) := by
  obtain ⟨e, he₀, he₁, heS⟩ := exists_glueEnds S GS g₀ g₁ h₀ h₁
  refine ⟨e, ?_, he₀, he₁, fun F hF => ⟨?_, ?_, ?_⟩⟩
  · ext k ⟨⟨c, t⟩, ht⟩
    change π.app k (e.app k _) = v.app k (c, t)
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 ht with h | h
    · obtain ⟨j, rfl⟩ := exists_eq_endSimplex_of_mem_boundary h
      fin_cases j
      · exact (congrArg (π.app k) (he₀ _ _ rfl)).trans (congrArg (fun φ => φ.app k c) hg₀)
      · exact (congrArg (π.app k) (he₁ _ _ rfl)).trans (congrArg (fun φ => φ.app k c) hg₁)
    · exact (congrArg (π.app k) (heS _ _ h)).trans
        (congrArg (fun φ => φ.app k (⟨c, h⟩, t)) hGS)
  · ext k ⟨⟨c, hc⟩, t⟩
    exact (congrArg (fun φ => φ.app k ⟨(c, t), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hc)⟩)
      hF).trans (heS _ _ hc)
  · ext k c
    exact (congrArg (fun φ => φ.app k ⟨(c, endSimplex k 0), mem_unionProd_endSimplex S c 0⟩)
      hF).trans (he₀ _ _ rfl)
  · ext k c
    exact (congrArg (fun φ => φ.app k ⟨(c, endSimplex k 1), mem_unionProd_endSimplex S c 1⟩)
      hF).trans (he₁ _ _ rfl)

variable (S : B.Subcomplex) (GS : (S : SSet.{u}) ⊗ Δ[1] ⟶ Z) {g₀ g₁ : B ⟶ Z}
  (h₀ : ι₀ ≫ GS = S.ι ≫ g₀) (h₁ : ι₁ ≫ GS = S.ι ≫ g₁) (v : B ⊗ Δ[1] ⟶ T)
  (hGS : GS ≫ π = (S.ι ▷ Δ[1]) ≫ v) (hg₀ : g₀ ≫ π = ι₀ ≫ v) (hg₁ : g₁ ≫ π = ι₁ ≫ v)

include h₀ h₁ hGS hg₀ hg₁

/-- A homotopy lifts relative to its ends and a simplicial subset when the last vertices of the
other simplices go at the end `1` to vertices final over the base. -/
theorem IsFinalOver.exists_cylinder_lift (hfin : ∀ (k : ℕ) (c : B _⦋k⦌), c ∉ S.obj (op ⦋k⦌) →
      IsFinalOver π (g₁.app _ (B.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ (Fin.last k)).op c))) :
    ∃ F : B ⊗ Δ[1] ⟶ Z, (S.ι ▷ Δ[1]) ≫ F = GS ∧ ι₀ ≫ F = g₀ ∧ ι₁ ≫ F = g₁ ∧ F ≫ π = v := by
  obtain ⟨e, hev, -, he₁, hext⟩ := exists_glued_cylinder S GS g₀ g₁ h₀ h₁ v hGS hg₀ hg₁
  obtain ⟨F, hF, hFπ⟩ := IsFinalOver.exists_extension (S.unionProd ∂Δ[1])
    (fun y => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ])))
    e v hev fun k s _ hs => by
      have hd : (IsFinalOver π) _ := hfin _ s.1 fun h =>
        hs ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h))
      refine Eq.mpr (congrArg (IsFinalOver π) (he₁ _ _ ?_)) hd
      exact stdSimplex.ext _ _ fun _ => (endpoints_of_notMem_boundary fun h =>
        hs ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h))).2
  exact ⟨F, (hext F hF).1, (hext F hF).2.1, (hext F hF).2.2, hFπ⟩

/-- A homotopy lifts relative to its ends and a simplicial subset when the first vertices of the
other simplices go at the end `0` to vertices initial over the base. -/
theorem IsInitialOver.exists_cylinder_lift (hinit : ∀ (k : ℕ) (c : B _⦋k⦌), c ∉ S.obj (op ⦋k⦌) →
      IsInitialOver π (g₀.app _ (B.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ 0).op c))) :
    ∃ F : B ⊗ Δ[1] ⟶ Z, (S.ι ▷ Δ[1]) ≫ F = GS ∧ ι₀ ≫ F = g₀ ∧ ι₁ ≫ F = g₁ ∧ F ≫ π = v := by
  obtain ⟨e, hev, he₀, -, hext⟩ := exists_glued_cylinder S GS g₀ g₁ h₀ h₁ v hGS hg₀ hg₁
  obtain ⟨F, hF, hFπ⟩ := IsInitialOver.exists_extension (S.unionProd ∂Δ[1])
    (fun y => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ])))
    e v hev fun k s _ hs => by
      have hd : (IsInitialOver π) _ := hinit _ s.1 fun h =>
        hs ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h))
      refine Eq.mpr (congrArg (IsInitialOver π) (he₀ _ _ ?_)) hd
      exact stdSimplex.ext _ _ fun _ => (endpoints_of_notMem_boundary fun h =>
        hs ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h))).1
  exact ⟨F, (hext F hF).1, (hext F hF).2.1, (hext F hF).2.2, hFπ⟩

end InfinityCat
