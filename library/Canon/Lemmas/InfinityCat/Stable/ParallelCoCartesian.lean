import Canon.Lemmas.InfinityCat.PrismLifting
import Canon.Lemmas.InfinityCat.Stable.ConeConverse
import Canon.Lemmas.InfinityCat.Stable.RelativeExtension
import Canon.Lemmas.InfinityCat.Stable.SquarePasting

/-!
# Squares with parallel coCartesian sides

A square over a pushout square two parallel sides of which are coCartesian is a pushout square
(Lurie, *Higher topos theory*, Proposition 4.3.1.9), and a square in a fibre that is a pushout
square in the total space is one in the fibre.

## Main results

* `InfinityCat.isInitialExtension_squareSpan_swap`.
* `InfinityCat.isInitialExtension_of_isCoCartesianEdge_sides`.
* `InfinityCat.isPushoutSquare_fibre`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {X Y : SSet.{u}}

/-- Exchanging the coordinates of a square does not affect initiality along the span. -/
theorem isInitialExtension_squareSpan_swap {z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X}
    (h : IsInitialExtension squareSpan.ι z) :
    IsInitialExtension squareSpan.ι (lift (snd _ _) (fst _ _) ≫ z) := by
  rw [isInitialExtension_iff_unionProd] at h ⊢
  intro n f hf
  let D : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  let U := squareSpan.unionProd D
  let σ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[n + 1] ⟶ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[n + 1] :=
    lift (fst _ _ ≫ lift (snd _ _) (fst _ _)) (snd _ _)
  have hσ : ∀ {d} {x : (((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[n + 1] : SSet.{u}).obj d},
      x ∈ U.obj d → σ.app d x ∈ U.obj d := fun hx =>
    (Subcomplex.mem_unionProd_iff _ _ _).2
      (((Subcomplex.mem_unionProd_iff _ _ _).1 hx).imp id fun h => h.symm)
  let σ' : (U : SSet.{u}) ⟶ U := Subcomplex.lift (U.ι ≫ σ) (by
    rintro d _ ⟨x, rfl⟩
    exact hσ x.2)
  obtain ⟨F, hF⟩ := h n (σ' ≫ f) (by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact congrArg (fun φ => φ.app d ((x.2, x.1) : ((Δ[1] : SSet.{u}) ⊗ Δ[1] : SSet.{u}).obj d))
      hf)
  refine ⟨σ ≫ F, NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)⟩
  refine (congrArg (fun φ => φ.app d (σ'.app d x)) hF).trans ?_
  exact congrArg (f.app d) (Subtype.ext rfl)

/-- **A square with parallel coCartesian sides over a pushout is a pushout.** -/
theorem isInitialExtension_of_isCoCartesianEdge_sides [Quasicategory Y] {p : X ⟶ Y}
    [InnerFibration p] (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (hzp : IsInitialExtension squareSpan.ι (z ≫ p))
    (he : ∀ a : Fin 2, IsCoCartesianEdge p
      (SSet.yonedaEquiv (lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm a)) ≫ z))) :
    IsInitialExtension squareSpan.ι z := by
  rw [isInitialExtension_iff_unionProd]
  intro n f hf
  let E : SSet.{u} := ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[n + 1]
  let B : SSet.{u} := (Δ[1] : SSet.{u}) ⊗ Δ[n + 1]
  let D : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  let U := squareSpan.unionProd D
  obtain ⟨W, hW⟩ := isInitialExtension_iff_unionProd.1 hzp n (f ≫ p) (by rw [← hf]; simp)
  let flat : (Δ[1] : SSet.{u}) ⊗ B ⟶ E :=
    lift (lift (fst _ _) (snd _ _ ≫ fst _ _)) (snd _ _ ≫ snd _ _)
  let first : (Δ[1] : SSet.{u}).Subcomplex :=
    { obj := fun _ => {x | ∀ l, stdSimplex.asOrderHom x l = 0}
      map := fun φ _ hx l => hx (φ.unop.toOrderHom l) }
  let A : B.Subcomplex := first.preimage (fst _ _) ⊔ D.preimage (snd _ _)
  have hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b => Or.inr (by simp [D, boundary_obj_eq_univ])
  let toU : (Δ[1] : SSet.{u}) ⊗ (A : SSet.{u}) ⟶ U :=
    Subcomplex.lift (Δ[1] ◁ A.ι ≫ flat) (by
      rintro d _ ⟨⟨t, x, hx⟩, rfl⟩
      refine (Subcomplex.mem_unionProd_iff _ _ _).2 ?_
      rcases hx with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h)
  let start : B ⟶ U := Subcomplex.lift
    (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 B) ≫ flat) (by
      rintro d _ ⟨x, rfl⟩
      exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (Or.inl fun _ => rfl)))
  obtain ⟨l, hl, hl₀, hlp⟩ := exists_lift_homotopy_zero (p := p) A hA (toU ≫ f) (start ≫ f)
    (flat ≫ W)
    (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x =>
      congrArg (f.app d) (Subtype.ext rfl)))
    (by rw [Category.assoc, ← hW]; rfl)
    (by rw [Category.assoc, ← hW]; rfl)
    (fun m b _ hb => by
      have hs : Function.Surjective (stdSimplex.asOrderHom b.2) := by
        by_contra h
        exact hb (Or.inr h)
      obtain ⟨i, hi⟩ := hs 0
      have h0 : stdSimplex.asOrderHom b.2 0 = 0 :=
        le_antisymm (((stdSimplex.asOrderHom b.2).monotone (Fin.zero_le i)).trans hi.le)
          (Fin.zero_le _)
      refine (congrArg (fun φ => IsCoCartesianEdge p (SSet.yonedaEquiv φ)) ?_).mpr
        (he (stdSimplex.asOrderHom b.1 0))
      rw [← hf]
      refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun t => ?_)
      refine congrArg (f.app d) (Subtype.ext (Prod.ext (Prod.ext rfl ?_) ?_))
      · exact SSet.stdSimplex.ext _ _ fun _ => rfl
      · exact SSet.stdSimplex.ext _ _ fun _ => h0)
  refine ⟨lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _)) ≫ l, ?_⟩
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  obtain ⟨⟨⟨t, a⟩, y⟩, hx⟩ := x
  by_cases hy : ((a, y) : B.obj d) ∈ A.obj d
  · refine (congrArg (fun φ => φ.app d (t, ⟨(a, y), hy⟩)) hl).trans ?_
    exact congrArg (f.app d) (Subtype.ext rfl)
  · rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hx with h | h
    · exact absurd (Or.inr h) hy
    · rcases h with h | h
      · have e : t = ((const (stdSimplex.obj₀Equiv.symm 0) : B ⟶ Δ[1]).app d (a, y)) :=
          SSet.stdSimplex.ext _ _ fun l => h l
        subst e
        refine (congrArg (fun φ => φ.app d (a, y)) hl₀).trans ?_
        exact congrArg (f.app d) (Subtype.ext rfl)
      · exact absurd (Or.inl h) hy

/-- **A square in a fibre that is a pushout square of the total space is one of the fibre.** -/
theorem isPushoutSquare_fibre [Quasicategory Y] {p : X ⟶ Y} [InnerFibration p] {c : Y _⦋0⦌}
    (R : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (fibre p c : SSet.{u}))
    (h : IsInitialExtension squareSpan.ι (R ≫ (fibre p c).ι))
    (hc : IsInitialExtension squareSpan.ι (const c : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Y)) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map R) ((unitSquareTriangle 1 0).map R) := by
  have := quasicategory_fibre p c
  rw [isPushoutSquare_iff_isInitialExtension, isInitialExtension_iff_unionProd]
  intro n f hf
  obtain ⟨F, hF, hFp⟩ := h.exists_extension_over (p := p)
    (by rw [Category.assoc, fibre_ι_comp, comp_const]; exact hc) (f ≫ (fibre p c).ι)
    (by rw [← hf]; rfl) (const c) (by rw [Category.assoc, fibre_ι_comp, comp_const, comp_const])
  refine ⟨Subcomplex.lift F (range_le_fibre p c F hFp), ?_⟩
  rw [← cancel_mono (fibre p c).ι, Category.assoc, Subcomplex.lift_ι, hF]

end InfinityCat
