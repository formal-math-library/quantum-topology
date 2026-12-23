import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.InfinityCat.Stable.DiagramExtension
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.Staircase

/-!
# The tower of an invertible loop functor

If evaluation at the upper left corner is a trivial fibration on the loop squares of `X`, as it is
for a stable `∞`-category, then so is evaluation at the first term on the limit of the tower of
loop functors: the terms and their squares are lifted one after another, and glue along the
staircase.

## Main results

* `InfinityFoundations.pre_comp_evalAt`: evaluation after restriction of diagrams.
* `InfinityFoundations.spectra.objects.hasLiftingProperty_evalAt_zero`: evaluation of spectrum
  objects at the first term lifts against boundary inclusions.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace InfinityFoundations

variable {A B T X : SSet.{u}}

/-- Evaluation after restriction along `f` is evaluation at the image. -/
theorem pre_comp_evalAt (f : A ⟶ B) (a : A _⦋0⦌) :
    (MonoidalClosed.pre f).app X ≫ evalAt X a = evalAt X (f.app _ a) := by
  rw [InfinityCat.comp_evalAt, MonoidalClosed.uncurry_pre, lift_whiskerRight_assoc, const_comp]
  rfl

/-- A family of diagrams at one object of the shape, read on maps of two variables. -/
theorem const_whiskerRight_uncurry (g : T ⟶ (ihom A).obj X) (a : A _⦋0⦌) :
    (const a : Δ[0] ⟶ A) ▷ T ≫ MonoidalClosed.uncurry g = snd _ _ ≫ g ≫ evalAt X a := by
  rw [InfinityCat.comp_evalAt, ← Category.assoc]
  congr 1

namespace spectra.objects

/-- If loop squares are determined by their first corner, by lifting against boundary
inclusions, then so are spectrum objects by their first term. -/
theorem hasLiftingProperty_evalAt_zero
    (h : ∀ n : ℕ, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      ((loopDiagrams X).ι ≫ evalAt X (unitSquareVertex 0 0))) (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      ((spectra.objects X).ι ≫ evalAt X (staircaseVertex 0)) := by
  refine ⟨fun {σ τ} sq => ?_⟩
  let D : (Δ[n] : SSet.{u}).Subcomplex := ∂Δ[n]
  have hmem : ∀ k, Subcomplex.range
      (σ ≫ (spectra.objects X).ι ≫ (MonoidalClosed.pre (staircaseSquare k)).app X) ≤
        loopDiagrams X := fun k ↦ by
    rintro m _ ⟨z, rfl⟩ v
    have hv := ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1
      (σ.app _ ((D : SSet.{u}).map v.op z)).2 k) (𝟙 _)
    rw [op_id, Functor.map_id_apply] at hv
    rw [← NatTrans.naturality_apply]
    exact hv
  let σk : ∀ _ : ℕ, (D : SSet.{u}) ⟶ (loopDiagrams X : SSet.{u}) := fun k ↦
    Subcomplex.lift _ (hmem k)
  have hσk : ∀ k (i j : Fin 2), σk k ≫ (loopDiagrams X).ι ≫ evalAt X (unitSquareVertex i j) =
      σ ≫ (spectra.objects X).ι ≫
        evalAt X ((staircaseSquare k).app _ (unitSquareVertex i j)) := fun k i j ↦ by
    rw [← pre_comp_evalAt]
    exact (Subcomplex.lift_ι_assoc _ (hmem k) _).trans (by simp only [Category.assoc])
  have hnext : ∀ k, (staircaseSquare.{u} k).app _ (unitSquareVertex 1 1) =
      (staircaseSquare (k + 1)).app _ (unitSquareVertex 0 0) := fun k ↦
    staircase.ext (fun _ ↦ rfl) (fun _ ↦ rfl)
  have step : ∀ (k : ℕ) (t : Δ[n] ⟶ X),
      σk k ≫ (loopDiagrams X).ι ≫ evalAt X (unitSquareVertex 0 0) = D.ι ≫ t →
      ∃ L : Δ[n] ⟶ (loopDiagrams X : SSet.{u}), D.ι ≫ L = σk k ∧
        L ≫ (loopDiagrams X).ι ≫ evalAt X (unitSquareVertex 0 0) = t := fun k t w ↦
    have := h n
    have s : CommSq (σk k) D.ι ((loopDiagrams X).ι ≫ evalAt X (unitSquareVertex 0 0)) t := ⟨w⟩
    ⟨s.lift, s.fac_left, s.fac_right⟩
  choose L hL₀ hL₁ using step
  let Q := fun (k : ℕ) ↦ { t : Δ[n] ⟶ X //
    σk k ≫ (loopDiagrams X).ι ≫ evalAt X (unitSquareVertex 0 0) = D.ι ≫ t }
  let next : ∀ k, Q k → Q (k + 1) := fun k q ↦
    ⟨L k q.1 q.2 ≫ (loopDiagrams X).ι ≫ evalAt X (unitSquareVertex 1 1), by
      rw [← Category.assoc D.ι, hL₀, hσk, hσk, hnext]⟩
  have h0 : (staircaseSquare.{u} 0).app _ (unitSquareVertex 0 0) = staircaseVertex 0 :=
    staircase.ext (fun _ ↦ rfl) (fun _ ↦ rfl)
  let q : ∀ k, Q k := fun k ↦ Nat.rec ⟨τ, by rw [hσk, h0]; exact sq.w⟩ next k
  let l : ∀ _ : ℕ, Δ[n] ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj X := fun k ↦
    L k (q k).1 (q k).2 ≫ (loopDiagrams X).ι
  obtain ⟨G, hG⟩ := staircase.exists_desc (fun k ↦ MonoidalClosed.uncurry (l k)) fun k ↦ by
    rw [const_whiskerRight_uncurry, const_whiskerRight_uncurry]
    congr 1
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (hL₁ (k + 1) (q (k + 1)).1 _)).symm
    exact Category.assoc _ _ _
  let g : Δ[n] ⟶ (ihom (staircase.{u} : SSet.{u})).obj X := MonoidalClosed.curry G
  have hg : ∀ k, g ≫ (MonoidalClosed.pre (staircaseSquare k)).app X = l k := fun k ↦
    MonoidalClosed.uncurry_injective (by
      rw [InfinityCat.uncurry_comp_pre, MonoidalClosed.uncurry_curry, hG])
  have hgmem : Subcomplex.range g ≤ spectra.objects X :=
    InfinityCat.range_le_fullSubcomplex _ fun y k ↦ by
      have e := congrArg (fun φ : Δ[n] ⟶ _ ↦ φ.app _ y) (hg k)
      exact e.symm ▸ ((L k (q k).1 (q k).2).app _ y).2
  refine ⟨⟨⟨Subcomplex.lift g hgmem, ?_, ?_⟩⟩⟩
  · rw [← cancel_mono (spectra.objects X).ι, Category.assoc, Subcomplex.lift_ι]
    refine MonoidalClosed.uncurry_injective (staircase.hom_ext fun k ↦ ?_)
    rw [← InfinityCat.uncurry_comp_pre, ← InfinityCat.uncurry_comp_pre]
    congr 1
    rw [Category.assoc, hg, ← Category.assoc D.ι, hL₀, Subcomplex.lift_ι, Category.assoc]
  · rw [Subcomplex.lift_ι_assoc, ← h0, ← pre_comp_evalAt, ← Category.assoc, hg]
    exact (Category.assoc _ _ _).trans (hL₁ 0 τ _)

end spectra.objects

end InfinityFoundations
