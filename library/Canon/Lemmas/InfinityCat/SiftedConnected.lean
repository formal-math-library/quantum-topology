import Canon.Lemmas.InfinityCat.DiscreteRightFibration
import Canon.Lemmas.InfinityCat.NerveLift
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Sifted simplicial sets are connected

Two sections of a discrete right fibration that agree along a cofinal map are equal.  Applied
to the diagonal of a sifted simplicial set `K` and the projection from the product of `K ⊗ K`
with the constant simplicial set of the connected components of `K`, this shows that any two
vertices of `K` lie in the same component.

## Main definitions and results

* `InfinityCat.IsDiscreteRightFibration.eq_of_homotopy`: homotopic maps to the simplicial set
  of maps over the base into the source of a discrete right fibration are equal.
* `InfinityCat.IsDiscreteRightFibration.section_ext_of_isCofinal`: sections that agree along a
  cofinal map are equal.
* `InfinityCat.toConstπ₀`: the map from a simplicial set to the constant simplicial set of its
  connected components.
* `InfinityCat.isConnected_of_isSifted`: a sifted simplicial set is connected.
* `InfinityCat.not_isSifted_const`: a constant simplicial set with two distinct points is not
  sifted.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {S T X : SSet.{u}}

namespace IsDiscreteRightFibration

variable {q : X ⟶ T}

/-- Homotopic maps to the simplicial set of maps over the base into the source of a discrete
right fibration are equal. -/
lemma eq_of_homotopy (hq : IsDiscreteRightFibration q) (p : S ⟶ T) {Z : SSet.{u}}
    {f₀ f₁ : Z ⟶ mapOver p q} (H : Homotopy f₀ f₁) : f₀ = f₁ := by
  apply mapOver.hom_ext
  let Ψ : (S ⊗ Z) ⊗ Δ[1] ⟶ X := (α_ S Z Δ[1]).hom ≫ (S ◁ H.h) ≫ mapOver.ev p q
  have hΨ : Ψ ≫ q = fst _ _ ≫ (fst S Z ≫ p) := by
    simp only [Ψ, Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc,
      associator_hom_fst_assoc]
  have hends := hq.ι₀_comp_eq_ι₁_comp Ψ _ hΨ
  have e₀ : (ι₀ : S ⊗ Z ⟶ _) ≫ (α_ S Z Δ[1]).hom = S ◁ ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, associator_hom_fst, ι₀_fst_assoc, whiskerLeft_fst]
    · apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, associator_hom_snd_fst, ι₀_fst_assoc,
          whiskerLeft_snd, Category.assoc, ι₀_fst, Category.comp_id]
      · rw [Category.assoc, Category.assoc, associator_hom_snd_snd, ι₀_snd,
          whiskerLeft_snd, Category.assoc, ι₀_snd, comp_const]
  have e₁ : (ι₁ : S ⊗ Z ⟶ _) ≫ (α_ S Z Δ[1]).hom = S ◁ ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, associator_hom_fst, ι₁_fst_assoc, whiskerLeft_fst]
    · apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, associator_hom_snd_fst, ι₁_fst_assoc,
          whiskerLeft_snd, Category.assoc, ι₁_fst, Category.comp_id]
      · rw [Category.assoc, Category.assoc, associator_hom_snd_snd, ι₁_snd,
          whiskerLeft_snd, Category.assoc, ι₁_snd, comp_const]
  have h0 : ι₀ ≫ Ψ = (S ◁ f₀) ≫ mapOver.ev p q := by
    change ι₀ ≫ (α_ S Z Δ[1]).hom ≫ (S ◁ H.h) ≫ mapOver.ev p q = _
    rw [← Category.assoc, e₀, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, H.h₀]
  have h1 : ι₁ ≫ Ψ = (S ◁ f₁) ≫ mapOver.ev p q := by
    change ι₁ ≫ (α_ S Z Δ[1]).hom ≫ (S ◁ H.h) ≫ mapOver.ev p q = _
    rw [← Category.assoc, e₁, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, H.h₁]
  rw [← h0, ← h1, hends]

/-- Two sections of a discrete right fibration that agree along a cofinal map are equal. -/
theorem section_ext_of_isCofinal (hq : IsDiscreteRightFibration q) {p : S ⟶ T}
    (hp : IsCofinal p) {k₁ k₂ : T ⟶ X} (hk₁ : k₁ ≫ q = 𝟙 T) (hk₂ : k₂ ≫ q = 𝟙 T)
    (h : p ≫ k₁ = p ≫ k₂) : k₁ = k₂ := by
  obtain ⟨g, ⟨H⟩, -⟩ := hp X q hq.isRightFibration
  have hid : mapOver.restrict p q ≫ g = 𝟙 _ := hq.eq_of_homotopy (𝟙 T) H
  let β₁ : Δ[0] ⟶ mapOver (𝟙 T) q :=
    mapOver.curry (𝟙 T) q (fst T Δ[0] ≫ k₁) (by rw [Category.assoc, hk₁])
  let β₂ : Δ[0] ⟶ mapOver (𝟙 T) q :=
    mapOver.curry (𝟙 T) q (fst T Δ[0] ≫ k₂) (by rw [Category.assoc, hk₂])
  have hβ₁ : (T ◁ β₁) ≫ mapOver.ev (𝟙 T) q = fst T Δ[0] ≫ k₁ :=
    mapOver.whiskerLeft_curry_ev _ _ _ _
  have hβ₂ : (T ◁ β₂) ≫ mapOver.ev (𝟙 T) q = fst T Δ[0] ≫ k₂ :=
    mapOver.whiskerLeft_curry_ev _ _ _ _
  have hr : β₁ ≫ mapOver.restrict p q = β₂ ≫ mapOver.restrict p q := by
    apply mapOver.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Category.assoc, mapOver.whiskerLeft_restrict_ev, whisker_exchange_assoc,
      whisker_exchange_assoc, hβ₁, hβ₂, whiskerRight_fst_assoc, whiskerRight_fst_assoc, h]
  have hβ : β₁ = β₂ := by
    calc β₁ = β₁ ≫ mapOver.restrict p q ≫ g := by rw [hid, Category.comp_id]
      _ = β₂ ≫ mapOver.restrict p q ≫ g := by rw [← Category.assoc, hr, Category.assoc]
      _ = β₂ := by rw [hid, Category.comp_id]
  have h2 : fst T Δ[0] ≫ k₁ = fst T Δ[0] ≫ k₂ := by rw [← hβ₁, ← hβ₂, hβ]
  have h3 := congrArg (fun f ↦ lift (𝟙 T) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ f) h2
  simpa using h3

end IsDiscreteRightFibration

section Connected

variable (K : SSet.{u})

/-- The map from a simplicial set to the constant simplicial set of its connected components
that sends a simplex to the component of its vertices. -/
def toConstπ₀ : K ⟶ (SimplicialObject.const (Type u)).obj (π₀ K) where
  app n := ↾fun σ ↦ π₀.mk (vertexOf σ 0)
  naturality n m φ := by
    refine ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
    change π₀.mk (vertexOf (K.map φ σ) 0) = π₀.mk (vertexOf σ 0)
    rw [vertexOf_map]
    exact (π₀.sound (edgeOf σ 0 _ (Fin.zero_le _))).symm

/-- The map to the connected components sends a vertex to its component. -/
lemma toConstπ₀_app_zero (x : K _⦋0⦌) : (toConstπ₀ K).app (op ⦋0⦌) x = π₀.mk x :=
  congrArg π₀.mk (vertexOf_zero_self x)

/-- The projection from the product with a constant simplicial set is a discrete right
fibration. -/
lemma isDiscreteRightFibration_fst_const (A : SSet.{u}) (P : Type u) :
    IsDiscreteRightFibration (fst A ((SimplicialObject.const (Type u)).obj P)) := by
  intro n t x hx
  refine ⟨(t, x.2), ⟨rfl, Prod.ext hx.symm rfl⟩, ?_⟩
  rintro ⟨t', z⟩ ⟨ht, hz⟩
  have hz' : z = x.2 := congrArg Prod.snd hz
  exact Prod.ext ht hz'

/-- A sifted simplicial set is connected: the two projections of `K ⊗ K` followed by the map
to the connected components of `K` agree on the diagonal, which is cofinal. -/
theorem isConnected_of_isSifted {K : SSet.{u}} (hK : IsSifted K) : K.IsConnected := by
  have hq := isDiscreteRightFibration_fst_const (K ⊗ K) (π₀ K)
  have h := hq.section_ext_of_isCofinal hK.2
    (k₁ := lift (𝟙 _) (fst K K ≫ toConstπ₀ K)) (k₂ := lift (𝟙 _) (snd K K ≫ toConstπ₀ K))
    (lift_fst _ _) (lift_fst _ _) (by
      rw [comp_lift, comp_lift, lift_fst_assoc, lift_snd_assoc])
  have h' : fst K K ≫ toConstπ₀ K = snd K K ≫ toConstπ₀ K := by
    have := congrArg (· ≫ snd _ _) h
    simpa using this
  have : Subsingleton (π₀ K) := ⟨fun a b ↦ by
    obtain ⟨x, rfl⟩ := π₀.mk_surjective a
    obtain ⟨y, rfl⟩ := π₀.mk_surjective b
    have h2 := congrArg (fun f : K ⊗ K ⟶ _ ↦ f.app (op ⦋0⦌) ((x, y) : (K ⊗ K) _⦋0⦌)) h'
    exact (toConstπ₀_app_zero K x).symm.trans (h2.trans (toConstπ₀_app_zero K y))⟩
  exact (isConnected_iff K).2 ⟨this, hK.1⟩

/-- The connected components of a constant simplicial set are its points: two points in the
same component are equal. -/
lemma π₀_mk_const_injective (P : Type u) :
    Function.Injective (π₀.mk (X := (SimplicialObject.const (Type u)).obj P)) := fun _ _ h ↦
  congrArg (π₀.lift (X := (SimplicialObject.const (Type u)).obj P) (fun x : P ↦ x)
    (fun _ _ e ↦ e.src_eq.symm.trans e.tgt_eq)) h

/-- A constant simplicial set with two distinct points is not connected. -/
theorem not_isConnected_const {P : Type u} {a b : P} (h : a ≠ b) :
    ¬ SSet.IsConnected ((SimplicialObject.const (Type u)).obj P) := fun _ ↦
  h (π₀_mk_const_injective P (Subsingleton.elim _ _))

/-- A constant simplicial set with two distinct points is not sifted, although it is not
empty. -/
theorem not_isSifted_const {P : Type u} {a b : P} (h : a ≠ b) :
    ¬ IsSifted ((SimplicialObject.const (Type u)).obj P) := fun hs ↦
  not_isConnected_const h (isConnected_of_isSifted hs)

end Connected

end InfinityCat
