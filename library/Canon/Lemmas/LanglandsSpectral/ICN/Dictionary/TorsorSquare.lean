import Canon.Lemmas.LanglandsSpectral.HK.Torsor.CompleteBase
import Mathlib.RingTheory.Smooth.Basic

/-!
# Torsors along a fibre product of bases

Maps into an affine torsor over a fibre product of algebras are the compatible pairs of maps into
its restrictions to the factors, as they are points of an affine scheme of isomorphisms.  For a
smooth group this scheme is smooth, so maps lift along thickenings of the base and a torsor over
one factor, sectioned over the fibre product, glues with every torsor over the other one that
agrees with it on the common quotient.

## Main results

* `HopfAlgebra.AffineTorsor.Hom.existsUnique_of_square`
* `HopfAlgebra.AffineTorsor.Hom.exists_lift_of_smooth`
* `HopfAlgebra.AffineTorsor.exists_torsor_of_square`
-/

noncomputable section

universe u

open TensorProduct RightComodule

namespace HopfAlgebra.AffineTorsor

variable {k H B B₁ B₂ B₀ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B]
  [Algebra k B] [CommRing B₁] [Algebra k B₁] [CommRing B₂] [Algebra k B₂] [CommRing B₀]
  [Algebra k B₀] {f₁ : B →ₐ[k] B₁} {f₂ : B →ₐ[k] B₂} {g₁ : B₁ →ₐ[k] B₀} {g₂ : B₂ →ₐ[k] B₀}

namespace Hom

variable {T U : AffineTorsor k H B} {T₁ : AffineTorsor k H B₁} {T₂ : AffineTorsor k H B₂}
  {T₀ : AffineTorsor k H B₀}

/-- **Maps into a torsor over a fibre product** are the compatible pairs of maps. -/
theorem existsUnique_of_square (hinj : ∀ b b', f₁ b = f₁ b' → f₂ b = f₂ b' → b = b')
    (hglue : ∀ b₁ b₂, g₁ b₁ = g₂ b₂ → ∃ b, f₁ b = b₁ ∧ f₂ b = b₂)
    (r₁ : Hom f₁ T T₁) (r₂ : Hom f₂ T T₂) (q₁ : Hom g₁ T₁ T₀) (q₂ : Hom g₂ T₂ T₀)
    (hq : q₁.toAlgHom.comp r₁.toAlgHom = q₂.toAlgHom.comp r₂.toAlgHom)
    (a₁ : Hom f₁ U T₁) (a₂ : Hom f₂ U T₂)
    (ha : q₁.toAlgHom.comp a₁.toAlgHom = q₂.toAlgHom.comp a₂.toAlgHom) :
    ∃! a : Hom (AlgHom.id k B) U T,
      r₁.toAlgHom.comp a.toAlgHom = a₁.toAlgHom ∧ r₂.toAlgHom.comp a.toAlgHom = a₂.toAlgHom := by
  obtain ⟨φ₁, hφ₁, hφ₁'⟩ := existsUnique_point r₁ a₁
  obtain ⟨φ₂, hφ₂, hφ₂'⟩ := existsUnique_point r₂ a₂
  -- the point of a composed map
  have hcomp : ∀ {C : Type u} [CommRing C] [Algebra k C] {f : B →ₐ[k] C} {T' : AffineTorsor k H C}
      (r : Hom f T T') (a' : Hom f U T') (a : Hom (AlgHom.id k B) U T)
      (φ : isom T U →ₐ[k] B),
      (∀ b, algebraMap B T.A (φ b) =
        pairing (Hom.id T).toAlgHom a.toAlgHom ((Hom.id T).algebraMap_eq a) b) →
      r.toAlgHom.comp a.toAlgHom = a'.toAlgHom → ∀ b, algebraMap C T'.A (f (φ b)) =
        pairing r.toAlgHom a'.toAlgHom (r.algebraMap_eq a') b :=
    fun r a' a φ hφ hra => point_comp hφ r (g := r) (g' := a') rfl hra.symm
  have h₀ : ∀ b, g₁ (φ₁ b) = g₂ (φ₂ b) := fun b => by
    refine injective_algebraMap T₀ ?_
    exact (point_comp hφ₁ q₁ (g := q₁.comp r₁ (χ := g₁.comp f₁) fun _ => rfl)
      (g' := q₁.comp a₁ (χ := g₁.comp f₁) fun _ => rfl) rfl rfl b).trans
      (point_comp hφ₂ q₂ (g := q₁.comp r₁ (χ := g₁.comp f₁) fun _ => rfl)
        (g' := q₁.comp a₁ (χ := g₁.comp f₁) fun _ => rfl) hq ha b).symm
  choose φ hl hr using fun b => hglue _ _ (h₀ b)
  let Φ : isom T U →ₐ[k] B :=
    { toFun := φ
      map_one' := hinj _ _ (by rw [hl, map_one, map_one]) (by rw [hr, map_one, map_one])
      map_mul' := fun x y => hinj _ _ (by rw [hl, map_mul, map_mul, hl, hl])
        (by rw [hr, map_mul, map_mul, hr, hr])
      map_zero' := hinj _ _ (by rw [hl, map_zero, map_zero]) (by rw [hr, map_zero, map_zero])
      map_add' := fun x y => hinj _ _ (by rw [hl, map_add, map_add, hl, hl])
        (by rw [hr, map_add, map_add, hr, hr])
      commutes' := fun x => hinj _ _ (by rw [hl, AlgHom.commutes, AlgHom.commutes])
        (by rw [hr, AlgHom.commutes, AlgHom.commutes]) }
  obtain ⟨a, haΦ⟩ := exists_hom_of_point (Hom.id T) Φ fun b => hinj _ _
    ((hl _).trans (point_algebraMap r₁ a₁ hφ₁ b)) ((hr _).trans (point_algebraMap r₂ a₂ hφ₂ b))
  have e₁ : r₁.toAlgHom.comp a.toAlgHom = a₁.toAlgHom := congrArg Hom.toAlgHom
    (eq_of_point_eq (h := r₁) (h' := r₁.comp a fun _ => rfl) (h'' := a₁) fun b => by
      rw [← hcomp r₁ _ a Φ haΦ rfl b, ← hφ₁]
      exact congrArg _ (hl b))
  have e₂ : r₂.toAlgHom.comp a.toAlgHom = a₂.toAlgHom := congrArg Hom.toAlgHom
    (eq_of_point_eq (h := r₂) (h' := r₂.comp a fun _ => rfl) (h'' := a₂) fun b => by
      rw [← hcomp r₂ _ a Φ haΦ rfl b, ← hφ₂]
      exact congrArg _ (hr b))
  refine ⟨a, ⟨e₁, e₂⟩, fun a' ⟨h₁, h₂⟩ => ?_⟩
  obtain ⟨ψ, hψ, -⟩ := existsUnique_point (Hom.id T) a'
  refine eq_of_point_eq (h := Hom.id T) fun b => ?_
  rw [← hψ, ← haΦ]
  refine congrArg _ (hinj _ _ ((DFunLike.congr_fun (hφ₁' (f₁.comp ψ)
    (hcomp r₁ a₁ a' ψ hψ h₁)) b).trans (hl b).symm)
    ((DFunLike.congr_fun (hφ₂' (f₂.comp ψ) (hcomp r₂ a₂ a' ψ hψ h₂)) b).trans (hr b).symm))

/-- **Maps of torsors lift along thickenings** of the base under a smooth group. -/
theorem exists_lift_of_smooth [Algebra.Smooth k H] {π : B →ₐ[k] B₀}
    (hπ : Function.Surjective π) (hker : IsNilpotent (RingHom.ker π.toRingHom))
    (r : Hom π T T₀) (r' : Hom π U T₀) :
    ∃ a : Hom (AlgHom.id k B) U T, r.toAlgHom.comp a.toAlgHom = r'.toAlgHom := by
  obtain ⟨φ₀, hφ₀, -⟩ := existsUnique_point r r'
  let _ : Algebra B B₀ := π.toRingHom.toAlgebra
  have := LanglandsSpectral.smooth_isom T U
  let t₀ : isom T U →ₐ[B] B₀ :=
    { φ₀.toRingHom with commutes' := point_algebraMap r r' hφ₀ }
  let π' : B →ₐ[B] B₀ := Algebra.ofId B B₀
  have hker' : IsNilpotent (RingHom.ker π'.toRingHom) := hker
  let t : isom T U →ₐ[B] B := Algebra.FormallySmooth.liftOfSurjective t₀ π' hπ hker'
  have ht : ∀ b, π (t b) = φ₀ b := fun b =>
    DFunLike.congr_fun (Algebra.FormallySmooth.comp_liftOfSurjective t₀ π' hπ hker') b
  obtain ⟨a, ha⟩ := exists_hom_of_point (Hom.id T) (t.restrictScalars k) fun b => t.commutes b
  refine ⟨a, congrArg Hom.toAlgHom
    (eq_of_point_eq (h := r) (h' := r.comp a fun _ => rfl) (h'' := r') fun b => ?_)⟩
  rw [← point_comp ha r (g := r) (g' := r.comp a fun _ => rfl) rfl rfl b, ← hφ₀]
  exact congrArg _ (ht b)

end Hom

/-- **Torsors glue along a fibre product with a sectioned factor**: the glued torsor is the
pull back of the one over that factor. -/
theorem exists_torsor_of_square [Algebra.Smooth k H] (s : B₂ →ₐ[k] B) (hs : ∀ b, f₂ (s b) = b)
    (hg : Function.Surjective g₁) (hker : IsNilpotent (RingHom.ker g₁.toRingHom))
    (hcomm : ∀ b, g₁ (f₁ b) = g₂ (f₂ b)) {T₁ : AffineTorsor k H B₁} {T₂ : AffineTorsor k H B₂}
    {T₀ : AffineTorsor k H B₀} (q₁ : Hom g₁ T₁ T₀) (q₂ : Hom g₂ T₂ T₀) :
    ∃ (r₁ : Hom f₁ (T₂.baseChange s) T₁) (r₂ : Hom f₂ (T₂.baseChange s) T₂),
      q₁.toAlgHom.comp r₁.toAlgHom = q₂.toAlgHom.comp r₂.toAlgHom := by
  let T := T₂.baseChange s
  obtain ⟨r₂, -, -⟩ := (T₂.baseChangeHom s).existsUnique_extend (χ := f₂)
    (χ' := AlgHom.id k B₂) (fun b => (hs b).symm) (Hom.id T₂)
  let r := T.baseChangeHom f₁
  obtain ⟨u, hu, -⟩ := r.existsUnique_extend (χ := g₁) (χ' := g₂.comp f₂)
    (fun b => (hcomm b).symm) (q₂.comp r₂ fun _ => rfl)
  obtain ⟨a, ha⟩ := Hom.exists_lift_of_smooth hg hker q₁ u
  refine ⟨a.comp r fun _ => rfl, r₂, ?_⟩
  exact (congrArg (fun m => m.comp r.toAlgHom) ha).trans hu

end HopfAlgebra.AffineTorsor

end
