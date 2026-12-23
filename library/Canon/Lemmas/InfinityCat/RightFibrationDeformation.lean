/-
Extending maps into right fibrations along deformations.
-/
import Canon.Lemmas.InfinityCat.RightAnodyne
import Canon.Lemmas.InfinityCat.SubcomplexGlue

/-!
# Extension of maps into right fibrations along deformations

Let `q : X ⟶ B` be a right fibration and `A` a simplicial subset of `T`.  Maps over the base
from `A` extend to `T` if they do so up to a homotopy over the base, and so they do if `T`
deforms into `A` with `A` staying inside: forwards over any motion of the base, or backwards
with the base kept.  The second case needs that homotopies over the base can be reversed.

## Main results

* `InfinityCat.exists_reverse_homotopy`: homotopies over the base are reversed.
* `InfinityCat.exists_extension_of_homotopy`: extension from extension up to homotopy.
* `InfinityCat.exists_extension_of_push`, `InfinityCat.exists_extension_of_pull`: extension
  along a deformation forwards and backwards.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {T X B : SSet.{u}} {q : X ⟶ B}

/-- A homotopy over the base in a right fibration has a reverse. -/
theorem exists_reverse_homotopy (hq : IsRightFibration q) {U : SSet.{u}} (b : U ⟶ B)
    (u : U ⊗ Δ[1] ⟶ X) (hu : u ≫ q = fst _ _ ≫ b) :
    ∃ u' : U ⊗ Δ[1] ⟶ X, u' ≫ q = fst _ _ ≫ b ∧ ι₀ ≫ u' = ι₁ ≫ u ∧ ι₁ ≫ u' = ι₀ ≫ u := by
  let D₀ : (U ⊗ Δ[1]).Subcomplex := Subcomplex.range ι₀
  let D₁ : (U ⊗ Δ[1]).Subcomplex := Subcomplex.range ι₁
  let W₀ : ((U ⊗ Δ[1]) ⊗ Δ[1]).Subcomplex := D₀.preimage (fst _ _)
  let W₁ : ((U ⊗ Δ[1]) ⊗ Δ[1]).Subcomplex := D₁.preimage (fst _ _)
  obtain ⟨G, hG₀, hG₁⟩ := exists_glue W₀ W₁ ((D₀ ⊔ D₁).preimage (fst _ _))
    (fun d x hx => hx.imp id id) (W₀.ι ≫ fst _ _ ≫ fst _ _ ≫ ι₁ ≫ u)
    (W₁.ι ≫ (fst U Δ[1] ▷ Δ[1]) ≫ u) fun d x hA hB => by
      obtain ⟨a, ha⟩ := hA
      obtain ⟨c, hc⟩ := hB
      have h : (Prod.snd (ι₀.app d a) : (Δ[1] : SSet.{u}).obj d) = Prod.snd (ι₁.app d c) :=
        congrArg Prod.snd (ha.trans hc.symm)
      have h₀ := congrArg (fun s => (stdSimplex.objEquiv s).toOrderHom 0) h
      exact absurd h₀ (show (0 : Fin 2) ≠ 1 from by decide)
  let ρ : ((D₀ ⊔ D₁ : (U ⊗ Δ[1]).Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶
      (((D₀ ⊔ D₁).preimage (fst _ _) : ((U ⊗ Δ[1]) ⊗ Δ[1]).Subcomplex) : SSet.{u}) :=
    Subcomplex.lift ((D₀ ⊔ D₁).ι ▷ Δ[1]) (by
      rintro d _ ⟨x, rfl⟩
      exact x.1.2)
  have key : ∀ (d : SimplexCategoryᵒᵖ) (x : ((D₀ ⊔ D₁ : (U ⊗ Δ[1]).Subcomplex) : SSet.{u}).obj d)
      (s : (Δ[1] : SSet.{u}).obj d),
      ((ρ ≫ G).app d (x, s) = (ι₁ ≫ u).app d x.1.1 ∧ x.1 ∈ D₀.obj d) ∨
        ((ρ ≫ G).app d (x, s) = u.app d (x.1.1, s) ∧ x.1 ∈ D₁.obj d) := fun d x s => by
    obtain h | h := x.2
    · exact Or.inl ⟨hG₀ d (x.1, s) x.2 h, h⟩
    · exact Or.inr ⟨hG₁ d (x.1, s) x.2 h, h⟩
  obtain ⟨L, hL, hLu, -⟩ := exists_homotopy_lift hq (D₀ ⊔ D₁).ι (fst _ _ ≫ fst _ _ ≫ b) (ρ ≫ G)
    (fst _ _ ≫ ι₁ ≫ u) (by
      ext d ⟨x, s⟩
      obtain ⟨h, -⟩ | ⟨h, -⟩ := key d x s
      · exact (congrArg (q.app d) h).trans (ConcreteCategory.congr_hom (congr_app hu d) _)
      · exact (congrArg (q.app d) h).trans (ConcreteCategory.congr_hom (congr_app hu d) _))
    (by rw [Category.assoc, Category.assoc, hu, ι₁_fst_assoc, ι₁_fst_assoc])
    (by
      ext d x
      obtain ⟨h, -⟩ | ⟨h, h'⟩ := key d x ((ι₁ (X := U)).app d x.1.1).2
      · exact h.symm
      · exact h.symm)
  refine ⟨ι₀ ≫ L, by rw [Category.assoc, hL, ι₀_fst_assoc], ?_, ?_⟩
  · ext d x
    have hx : (ι₀ (X := U)).app d x ∈ D₀.obj d := ⟨x, rfl⟩
    exact (ConcreteCategory.congr_hom (congr_app hLu d)
      ((⟨_, Or.inl hx⟩, ((ι₀ (X := U)).app d x).2) :
        (((D₀ ⊔ D₁ : (U ⊗ Δ[1]).Subcomplex) : SSet.{u}) ⊗ Δ[1]).obj d)).trans
      (hG₀ d _ (Or.inl hx) hx)
  · ext d x
    have hx : (ι₁ (X := U)).app d x ∈ D₁.obj d := ⟨x, rfl⟩
    exact (ConcreteCategory.congr_hom (congr_app hLu d)
      ((⟨_, Or.inr hx⟩, ((ι₀ (X := U)).app d x).2) :
        (((D₀ ⊔ D₁ : (U ⊗ Δ[1]).Subcomplex) : SSet.{u}) ⊗ Δ[1]).obj d)).trans
      (hG₁ d _ (Or.inr hx) hx)

variable {A : T.Subcomplex} {π : T ⟶ B} {a : (A : SSet.{u}) ⟶ X}

/-- A map over the base on a simplicial subset extends if it is homotopic over the base to one
that does. -/
theorem exists_extension_of_homotopy (hq : IsRightFibration q) (g : T ⟶ X) (hg : g ≫ q = π)
    (u : (A : SSet.{u}) ⊗ Δ[1] ⟶ X) (hu : u ≫ q = fst _ _ ≫ A.ι ≫ π) (h₀ : ι₀ ≫ u = a)
    (h₁ : ι₁ ≫ u = A.ι ≫ g) : ∃ g' : T ⟶ X, g' ≫ q = π ∧ A.ι ≫ g' = a := by
  obtain ⟨L, hL, hLu, -⟩ := exists_homotopy_lift hq A.ι (fst _ _ ≫ π) u g
    (by rw [hu, whiskerRight_fst_assoc]) (by rw [hg, ι₁_fst_assoc]) h₁.symm
  refine ⟨ι₀ ≫ L, by rw [Category.assoc, hL, ι₀_fst_assoc], ?_⟩
  rw [← ι₀_comp_assoc, hLu, h₀]

variable (H : T ⊗ Δ[1] ⟶ T)
  (hA : ∀ (d : SimplexCategoryᵒᵖ) (x : T.obj d) (t : (Δ[1] : SSet.{u}).obj d),
    x ∈ A.obj d → H.app d (x, t) ∈ A.obj d)
include hA

/-- A simplicial set that deforms forwards into a simplicial subset, which stays inside, has
extension of lifts of any map to the base. -/
theorem exists_extension_of_push (hq : IsRightFibration q) (h₀ : ι₀ ≫ H = 𝟙 T)
    (h₁ : ∀ (d : SimplexCategoryᵒᵖ) (x : T.obj d), (ι₁ ≫ H).app d x ∈ A.obj d)
    (ha : a ≫ q = A.ι ≫ π) : ∃ g : T ⟶ X, g ≫ q = π ∧ A.ι ≫ g = a := by
  let ρ : (A : SSet.{u}) ⊗ Δ[1] ⟶ (A : SSet.{u}) := Subcomplex.lift ((A.ι ▷ Δ[1]) ≫ H) (by
    rintro d _ ⟨⟨x, t⟩, rfl⟩
    exact hA d x.1 t x.2)
  let r : T ⟶ (A : SSet.{u}) := Subcomplex.lift (ι₁ ≫ H) (by
    rintro d _ ⟨x, rfl⟩
    exact h₁ d x)
  have hρ : ρ ≫ A.ι = (A.ι ▷ Δ[1]) ≫ H := Subcomplex.lift_ι _ _
  have hr : r ≫ A.ι = ι₁ ≫ H := Subcomplex.lift_ι _ _
  obtain ⟨L, hL, hLu, -⟩ := exists_homotopy_lift hq A.ι (H ≫ π) (ρ ≫ a) (r ≫ a)
    (by rw [Category.assoc, ha, reassoc_of% hρ])
    (by rw [Category.assoc, ha, reassoc_of% hr])
    (by
      rw [← Category.assoc, ← Category.assoc]
      congr 1)
  refine ⟨ι₀ ≫ L, by rw [Category.assoc, hL, reassoc_of% h₀], ?_⟩
  have e : ι₀ ≫ ρ = 𝟙 _ := by
    rw [← cancel_mono A.ι, Category.assoc, hρ, ι₀_comp_assoc, h₀, Category.comp_id,
      Category.id_comp]
  rw [← ι₀_comp_assoc, hLu, reassoc_of% e]

/-- A simplicial set that deforms backwards over the base into a simplicial subset, which stays
inside, has extension of lifts. -/
theorem exists_extension_of_pull (hq : IsRightFibration q) (h₁ : ι₁ ≫ H = 𝟙 T)
    (h₀ : ∀ (d : SimplexCategoryᵒᵖ) (x : T.obj d), (ι₀ ≫ H).app d x ∈ A.obj d)
    (hπ : H ≫ π = fst _ _ ≫ π) (ha : a ≫ q = A.ι ≫ π) :
    ∃ g : T ⟶ X, g ≫ q = π ∧ A.ι ≫ g = a := by
  let ρ : (A : SSet.{u}) ⊗ Δ[1] ⟶ (A : SSet.{u}) := Subcomplex.lift ((A.ι ▷ Δ[1]) ≫ H) (by
    rintro d _ ⟨⟨x, t⟩, rfl⟩
    exact hA d x.1 t x.2)
  let r : T ⟶ (A : SSet.{u}) := Subcomplex.lift (ι₀ ≫ H) (by
    rintro d _ ⟨x, rfl⟩
    exact h₀ d x)
  have hρ : ρ ≫ A.ι = (A.ι ▷ Δ[1]) ≫ H := Subcomplex.lift_ι _ _
  have hr : r ≫ A.ι = ι₀ ≫ H := Subcomplex.lift_ι _ _
  obtain ⟨u, hu, hu₀, hu₁⟩ := exists_reverse_homotopy hq (A.ι ≫ π) (ρ ≫ a)
    (by rw [Category.assoc, ha, reassoc_of% hρ, hπ, whiskerRight_fst_assoc])
  refine exists_extension_of_homotopy hq (r ≫ a)
    (by rw [Category.assoc, ha, reassoc_of% hr, hπ, ι₀_fst_assoc]) u hu ?_ ?_
  · have e : ι₁ ≫ ρ = 𝟙 _ := by
      rw [← cancel_mono A.ι, Category.assoc, hρ, ι₁_comp_assoc, h₁, Category.comp_id,
        Category.id_comp]
    rw [hu₀, reassoc_of% e]
  · have e : ι₀ ≫ ρ = A.ι ≫ r := by
      rw [← cancel_mono A.ι, Category.assoc, hρ, ι₀_comp_assoc, Category.assoc, hr]
    rw [hu₁, reassoc_of% e]

end InfinityCat
