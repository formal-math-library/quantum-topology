/-
The number of dual vectors of a face.
-/
import Canon.Lemmas.RelativeModular.StateSum.Basic.FaceBases

/-!
# The number of dual vectors of a face

Dual bases of a face have as many vectors as the multiplicity space of the face has dimensions.

* `FurtherTheory.thetaPairing_sum`: the theta pairing is linear in the first vector.
* `FurtherTheory.dim_eq_finrank`: the number of dual vectors.
-/

open CategoryTheory MonoidalCategory StringDiagram RelativeModular PivotalCategoryB
open ModifiedTrace TuraevViro

universe w₁ w v u

namespace FurtherTheory

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G]
  {𝒞 : G → ObjectProperty C} {X : Set G} {d : C → k}

attribute [local instance] leftDualPairing flipPairing flipPairing'

/-- The theta pairing is linear in the first vector when its first colour is generic simple. -/
theorem thetaPairing_sum (hC : IsAmbidextrousSpherical k 𝒞 X d) {e₁ e₂ e₃ : C × Bool}
    (h₁ : IsGenericSimple k 𝒞 X e₁.1) {ι : Type*} (s : Finset ι) (a : ι → k)
    (x : ι → (𝟙_ C ⟶ rowObj (endRow id [e₁, e₂, e₃])))
    (y : 𝟙_ C ⟶ rowObj (endRow id [flipEnd e₃, flipEnd e₂, flipEnd e₁])) :
    thetaPairing k (IsGenericSimple k 𝒞 X) d (∑ i ∈ s, a i • x i) y =
      ∑ i ∈ s, a i * thetaPairing k (IsGenericSimple k 𝒞 X) d (x i) y := by
  have h := hC.isTrivalentAmbidextrous
  let T := mergeFirstEquiv k (A := signedEnd id e₁) (B := signedEnd id e₂) (D := signedEnd id e₃)
    (signedEnd id (flipEnd e₂)) (signedEnd id (flipEnd e₃))
  let S := splitEquiv k (A := signedEnd id (flipEnd e₃)) (B := signedEnd id (flipEnd e₂))
    (D := signedEnd id (flipEnd e₁)) (signedEnd id e₁)
  have key : ∀ x, thetaPairing k (IsGenericSimple k 𝒞 X) d x y =
      h.value (h.signedEnd h₁).1 (S y ≫ T x) := fun x => h.thetaPairing_eq h₁ x y
  rw [key, map_sum, Preadditive.comp_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [key, map_smul, Linear.comp_smul, map_smul, smul_eq_mul]

variable {M : Type*} [TopologicalSpace M] {L : Set M} {H : HTriangulation M L}
  {c : H.tri.Edge → C} {ε : H.EdgeDirection} {π : H.tri.Tet → Equiv.Perm (Fin 4)}

/-- Dual bases of a face have as many vectors as its multiplicity space has dimensions. -/
theorem dim_eq_finrank (hC : IsAmbidextrousSpherical k 𝒞 X d) (B : H.FaceBases k 𝒞 X d c ε π)
    {f : H.tri.Face} {t : H.tri.Tet} {τ : alternatingGroup (Fin 4)}
    (h : H.tri.side (f, false) = (t, π t (τ.1 0)))
    (hI : ∀ a b (hab : a ≠ b),
      IsGenericSimple k 𝒞 X ((H.labelling c ε t (π t)).edgeEnd a b hab).1) :
    B.dim f = Module.finrank k ((H.labelling c ε t (π t)).multiplicitySpace τ) := by
  have hli : LinearIndependent k fun i => B.vec f false i t τ h := by
    refine Fintype.linearIndependent_iff.2 fun a ha j => ?_
    obtain ⟨t', τ', h', h₁, h₂, he, -⟩ := B.dual f j j t τ h
    have hp : ∀ i, thetaPairing k (IsGenericSimple k 𝒞 X) d (B.vec f false i t τ h)
        (B.vec f true j t' τ' h' ≫ eqToHom (congrArg (fun l => rowObj (endRow id l)) he)) =
          if i = j then 1 else 0 := fun i => by
      obtain ⟨t'', τ'', h'', h₁', h₂', he', hp⟩ := B.dual f i j t τ h
      obtain rfl : t' = t'' := congrArg Prod.fst (h'.symm.trans h'')
      obtain rfl : τ' = τ'' := (by decide +kernel : ∀ σ ρ : alternatingGroup (Fin 4),
        σ.1 0 = ρ.1 0 → σ.1 1 = ρ.1 1 → σ.1 2 = ρ.1 2 → σ = ρ) _ _
          ((π t').injective (congrArg Prod.snd (h'.symm.trans h'')))
          ((π t').injective (h₁.trans h₁'.symm)) ((π t').injective (h₂.trans h₂'.symm))
      exact hp
    have hs := thetaPairing_sum hC (hI _ _ _) Finset.univ a (fun i => B.vec f false i t τ h)
      (B.vec f true j t' τ' h' ≫ eqToHom (congrArg (fun l => rowObj (endRow id l)) he))
    have h0 := thetaPairing_sum hC (hI _ _ _) (∅ : Finset (Fin (B.dim f))) a
      (fun i => B.vec f false i t τ h)
      (B.vec f true j t' τ' h' ≫ eqToHom (congrArg (fun l => rowObj (endRow id l)) he))
    rw [Finset.sum_empty, Finset.sum_empty] at h0
    have e := congrArg (fun x => thetaPairing k (IsGenericSimple k 𝒞 X) d x
      (B.vec f true j t' τ' h' ≫ eqToHom (congrArg (fun l => rowObj (endRow id l)) he))) ha
    simpa [hp] using hs.symm.trans (e.trans h0)
  have hspan : ⊤ ≤ Submodule.span k (Set.range fun i => B.vec f false i t τ h) := fun φ _ => by
    obtain ⟨a, ha⟩ := B.span f false _ (HTriangulation.isSymmetrizedSide_extendSide (k := k) h φ)
    have hφ : φ = ∑ i, a i • B.vec f false i t τ h :=
      (TetrahedralLabelling.carry_self (k := k) _ τ rfl φ).symm.trans (ha t τ h)
    rw [hφ]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hspan), Fintype.card_fin]

end FurtherTheory
