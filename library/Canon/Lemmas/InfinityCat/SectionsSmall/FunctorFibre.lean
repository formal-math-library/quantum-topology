import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.PresentableTensor.FunctorLocallySmall
import Canon.Lemmas.InfinityCat.SectionsSmall.Extensions
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-!
# Small fillers of quasicategories of lifts

Let `p : E ⟶ D` be an inner fibration of quasicategories with small fillers and `K` a simplicial
set with small sets of simplices.  A simplex of the fibre of `Fun(K, E) ⟶ Fun(K, D)` over a map
`K ⟶ D` is a lift of that map on a product with `K`, so the fibre has small fillers as well.  The
quasicategories of sections and the fibres of forgetful maps between them are of this kind.

## Main results

* `InfinityCat.hasSmallFillers_functorFibre`: small fillers of the quasicategory of lifts.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

namespace InfinityCat

variable {K E D : SSet.{u}}

/-- The quasicategory of lifts to `E` of a map `K ⟶ D` has small fillers. -/
theorem hasSmallFillers_functorFibre [Quasicategory E] [Quasicategory D] (p : E ⟶ D)
    [InnerFibration p] (hE : HasSmallFillers.{w} E) (hD : HasSmallFillers.{w} D)
    (hK : ∀ d, Small.{w} (K.obj d)) (s : ((ihom K).obj D) _⦋0⦌) :
    HasSmallFillers.{w} (fibre ((ihom K).map p) s : SSet.{u}) := by
  intro n σ
  let F : ((ihom K).obj E).Subcomplex := fibre ((ihom K).map p) s
  let P : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  let B : SSet.{u} := K ⊗ Δ[n + 1]
  let A : B.Subcomplex := P.preimage (snd K Δ[n + 1])
  have hP : ∀ v : (Δ[n + 1] : SSet.{u}) _⦋0⦌, v ∈ P.obj (op ⦋0⦌) := fun v => by
    simp [P, boundary_obj_eq_univ]
  have hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b => hP b.2
  have hB : ∀ d, Small.{w} (B.obj d) := fun d => by
    have := hK d
    obtain ⟨⟨m⟩⟩ := d
    have : Small.{w} ((Δ[n + 1] : SSet.{u}) _⦋m⦌) := Countable.toSmall _
    exact small_prod (α := K _⦋m⦌) (β := (Δ[n + 1] : SSet.{u}) _⦋m⦌)
  let incl : (A : SSet.{u}) ⟶ K ⊗ (P : SSet.{u}) :=
    lift (A.ι ≫ fst K Δ[n + 1]) (Subcomplex.lift (A.ι ≫ snd K Δ[n + 1]) (by
      rintro d _ ⟨x, rfl⟩
      exact x.2))
  have hincl : incl ≫ K ◁ P.ι = A.ι := rfl
  let g : B ⟶ D := fst K Δ[n + 1] ≫ homOfVertex s
  have hover : ∀ {Z : SSet.{u}} (φ : K ⊗ Z ⟶ E), φ ≫ p = fst K Z ≫ homOfVertex s →
      Subcomplex.range (MonoidalClosed.curry φ) ≤ F := fun φ hφ => range_le_fibre _ _ _ (by
    rw [← curry_natural_right, hφ, ← uncurry_const_homOfVertex, curry_uncurry])
  obtain ⟨R, hR, hRa, hRcov⟩ :=
    exists_small_lifts (p := p) hE hD hB A hA (incl ≫ uncurry (σ ≫ F.ι)) g
  let mk : R → (Δ[n + 1] ⟶ (F : SSet.{u})) := fun r =>
    Subcomplex.lift (curry r.1) (hover r.1 (hRa _ r.2).2)
  have hcomm : ∀ φ : Δ[n + 1] ⟶ (ihom K).obj E,
      P.ι ≫ φ = σ ≫ F.ι ↔ A.ι ≫ uncurry φ = incl ≫ uncurry (σ ≫ F.ι) := fun φ => by
    rw [← hincl, Category.assoc, ← uncurry_natural_left]
    refine ⟨fun h => by rw [h], fun h => uncurry_injective ?_⟩
    ext d ⟨k, b⟩
    exact congrArg (fun ψ : (A : SSet.{u}) ⟶ E => ψ.app d ⟨(k, b.1), b.2⟩) h
  refine ⟨Set.range mk, small_range mk, ?_, fun f hf => ?_⟩
  · rintro _ ⟨r, rfl⟩
    rw [← cancel_mono F.ι, Category.assoc, Subcomplex.lift_ι, hcomm, uncurry_curry]
    exact (hRa _ r.2).1
  have hfP : P.ι ≫ f ≫ F.ι = σ ≫ F.ι := by rw [← Category.assoc, hf]
  have hfg : uncurry (f ≫ F.ι) ≫ p = g := by
    rw [← uncurry_natural_right, Category.assoc, fibre_ι_comp, comp_const,
      uncurry_const_homOfVertex]
  obtain ⟨r, hr, L, L₀, L₁, LA, Lp⟩ := hRcov _ ((hcomm _).1 hfP) hfg
  let assoc' : K ⊗ (Δ[n + 1] ⊗ Δ[1]) ⟶ B ⊗ Δ[1] :=
    lift (lift (fst _ _) (snd _ _ ≫ fst _ _)) (snd _ _ ≫ snd _ _)
  have hLF : (assoc' ≫ L) ≫ p = fst K (Δ[n + 1] ⊗ Δ[1]) ≫ homOfVertex s := by
    rw [Category.assoc, Lp]
    rfl
  let H : Δ[n + 1] ⊗ Δ[1] ⟶ (F : SSet.{u}) := Subcomplex.lift _ (hover _ hLF)
  refine ⟨mk ⟨r, hr⟩, ⟨_, rfl⟩, H, ?_, ?_, ?_⟩
  · rw [← cancel_mono F.ι, Category.assoc, Subcomplex.lift_ι, ← curry_natural_left,
      ← Category.assoc, show K ◁ ι₀ ≫ assoc' = ι₀ from rfl, L₀, curry_uncurry]
  · rw [← cancel_mono F.ι, Category.assoc, Subcomplex.lift_ι, ← curry_natural_left,
      ← Category.assoc, show K ◁ ι₁ ≫ assoc' = ι₁ from rfl, L₁, Subcomplex.lift_ι]
  · rw [← cancel_mono F.ι, Category.assoc, Subcomplex.lift_ι]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    simp only [Category.assoc]
    rw [uncurry_natural_left, uncurry_natural_left]
    ext d ⟨k, ⟨b, t⟩⟩
    exact congrArg (fun ψ : (A : SSet.{u}) ⊗ Δ[1] ⟶ E => ψ.app d (⟨(k, b.1), b.2⟩, t)) LA

end InfinityCat
