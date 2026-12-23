import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.DualShifts
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.PoleFamily
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.TorsorSquare

/-!
# Displacements over a field are connections

For a smooth group every torsor over an affine base has an equivariant derivation over each field,
as the identity lifts along the dual numbers.  The displacements of a torsor over `R ⊗ A` from the
inclusion in `R ⊗ A[ε]` to the map of a field `D` are the connections over `D`, and a displacement
is carried to another along a map scaling `ε` by `c` exactly when the connections restrict with
the factor `c`.

## Main definitions

* `LanglandsSpectral.DualDisplacement.IsConnectionOf`: the connection of a displacement.

## Main results

* `LanglandsSpectral.exists_connection_of_smooth`: connections exist.
* `LanglandsSpectral.DualDisplacement.exists_connection`,
  `LanglandsSpectral.DualDisplacement.exists_displacement`: the correspondence.
* `LanglandsSpectral.DualDisplacement.isCarried_iff`: images are restrictions.
-/

noncomputable section

universe u

open CategoryTheory TrivSqZeroExt HopfAlgebra DerivedGeometry
open HopfAlgebra.AffineTorsor (Hom)
open LanglandsSpectral.LocallyTrivialTorsor (Displacement pushObj pushHom retraction pushCarry
  pushHom_pushCarry pushHom_retraction)
open LanglandsSpectral.PoleChart (baseMap baseMap_retract)
open LanglandsStatement.ProjectiveLine (baseDerivation)
open scoped TensorProduct

set_option maxSynthPendingDepth 3

namespace LanglandsSpectral

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- **Connections exist on affine torsors of a smooth group.** -/
theorem exists_connection_of_smooth [Algebra.Smooth k H] {B : Type u} [CommRing B] [Algebra k B]
    (T : AffineTorsor k H B) (d : Derivation k B B) :
    ∃ δ : Derivation k T.A T.A, T.IsConnectionOver d δ := by
  have hret : ∀ b, fstHom k B B (derivationHom d b) = b := fun b ↦ add_zero b
  obtain ⟨r', hr', -⟩ := (T.baseChangeHom (derivationHom d)).existsUnique_extend
    (χ := fstHom k B B) (χ' := AlgHom.id k B) (fun b ↦ (hret b).symm) (Hom.id T)
  have hker : IsNilpotent (RingHom.ker (fstHom k B B).toRingHom) := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro x hx y hy
    rw [RingHom.mem_ker] at hx hy
    rw [Ideal.mem_bot]
    ext
    · simp [show x.fst = 0 from hx]
    · simp [show x.fst = 0 from hx, show y.fst = 0 from hy, TrivSqZeroExt.snd_mul]
  obtain ⟨a, ha⟩ := Hom.exists_lift_of_smooth (fun b ↦ ⟨inl b, fst_inl B b⟩) hker T.dualRetract r'
  obtain ⟨δ, hδ, hd, -⟩ := AffineTorsor.exists_derivation_of_dualHom (d := d)
    (v := derivationHom d) (fun _ ↦ rfl) (a.comp (T.baseChangeHom _) fun _ ↦ rfl)
    fun x ↦ (DFunLike.congr_fun ha _).trans (DFunLike.congr_fun hr' x)
  exact ⟨δ, hδ, hd⟩

variable [Infinite k] [Algebra.Smooth k H] {R : CommAlgCat.{u} k} {A : Type u} [CommRing A]
  [Algebra k A]

/-- The displacements of a torsor from the inclusion in the dual numbers to the map of a field. -/
abbrev DualDisplacement (T : AffineTorsor k H (R ⊗[k] A)) (D : Derivation k A A) : Type u :=
  Displacement (torsorOver T) (baseMap R (inlAlgHom k A A)) (baseMap R (derivationHom D))
    (baseMap R (fstHom k A A)) (baseMap_retract (AlgHom.ext fun a ↦ fst_inl A a))

namespace DualDisplacement

/-- The inclusion of the dual numbers over the parameters. -/
abbrev dualIncl (R : CommAlgCat.{u} k) (A : Type u) [CommRing A] [Algebra k A] :=
  Algebra.TensorProduct.map (AlgHom.id k R) (inlAlgHom k A A)

variable {T : AffineTorsor k H (R ⊗[k] A)} {D : Derivation k A A}

/-- A displacement as a leg into the dual numbers. -/
def leg (m : DualDisplacement T D) :
    Hom (Algebra.TensorProduct.map (AlgHom.id k R) (derivationHom D)) T
      (T.baseChange (dualIncl R A)) where
  toAlgHom := m.hom.map.toAlgHom
  isEquivariant := m.hom.map.isEquivariant
  map_algebraMap x := (m.hom.map.map_algebraMap x).trans
    (congrArg _ (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom m.base_eq) x))

/-- The connection of a displacement. -/
def IsConnectionOf (m : DualDisplacement T D) (δ : Derivation k T.A T.A) : Prop :=
  ∀ a, m.leg.toAlgHom a = (T.baseChangeHom (dualIncl R A)).toAlgHom a +
    algebraMap _ (T.baseChange (dualIncl R A)).A
      (dualEps R (AlgEquiv.refl : DualNumber A ≃ₐ[k] _)) *
      (T.baseChangeHom (dualIncl R A)).toAlgHom (δ a)

/-- The retraction reads off the constant part. -/
theorem retraction_apply (a : T.A) (y : R ⊗[k] DualNumber A) (x : T.A) :
    (retraction (torsorOver T) (baseMap R (inlAlgHom k A A)) (baseMap R (fstHom k A A))
        (baseMap_retract (AlgHom.ext fun a ↦ fst_inl A a))).map.toAlgHom
      ((T.baseChangeHom (dualIncl R A)).toAlgHom a +
        algebraMap _ (T.baseChange (dualIncl R A)).A y *
          (T.baseChangeHom (dualIncl R A)).toAlgHom x) =
      a + algebraMap _ T.A (Algebra.TensorProduct.map (AlgHom.id k R) (fstHom k A A) y) * x := by
  let r := retraction (torsorOver T) (baseMap R (inlAlgHom k A A)) (baseMap R (fstHom k A A))
    (baseMap_retract (AlgHom.ext fun a ↦ fst_inl A a))
  let Q : Hom (Algebra.TensorProduct.map (AlgHom.id k R) (fstHom k A A))
      (T.baseChange (dualIncl R A)) T :=
    ⟨r.map.toAlgHom, r.map.isEquivariant, r.map.map_algebraMap⟩
  have hQ : ∀ z, Q.toAlgHom ((T.baseChangeHom (dualIncl R A)).toAlgHom z) = z := fun z ↦
    DFunLike.congr_fun (congrArg (fun f ↦ f.map.toAlgHom)
      (pushHom_retraction (a := torsorOver T) (σ := baseMap R (inlAlgHom k A A))
        (baseMap R (fstHom k A A)) (baseMap_retract (AlgHom.ext fun a ↦ fst_inl A a)))) z
  show Q.toAlgHom _ = _
  rw [map_add, map_mul, Q.map_algebraMap, hQ, hQ]

omit [Infinite k] [Algebra.Smooth k H] in
/-- The infinitesimal reduces to zero. -/
theorem fst_dualEps :
    Algebra.TensorProduct.map (AlgHom.id k R) (fstHom k A A)
      (dualEps R (AlgEquiv.refl : DualNumber A ≃ₐ[k] _)) = 0 :=
  (congrArg ((1 : R) ⊗ₜ[k] ·) (fst_inr A (1 : A))).trans (TensorProduct.tmul_zero _ _)

/-- **Every displacement has a connection.** -/
theorem exists_connection (m : DualDisplacement T D) :
    ∃ δ, T.IsConnectionOver (baseDerivation R D) δ ∧ IsConnectionOf m δ := by
  obtain ⟨φ, δ, hδ, hφ⟩ := exists_derivation_of_legs
    (s := (AlgEquiv.refl : DualNumber A ≃ₐ[k] _)) (g := inlAlgHom k A A) (fun _ ↦ rfl)
    (g' := derivationHom D) (D := D) (fun _ ↦ rfl) (T.baseChangeHom (dualIncl R A)) m.leg
  have hφ' : ∀ a, φ.toAlgHom a = a := fun a ↦ by
    have := (DFunLike.congr_fun (congrArg (fun f ↦ f.map.toAlgHom) m.comp_retraction)
      (φ.toAlgHom a)).symm.trans ((congrArg _ (hφ a)).trans (retraction_apply a _ (δ a)))
    rw [fst_dualEps, map_zero, zero_mul, add_zero] at this
    exact this
  exact ⟨δ, hδ, fun a ↦ (congrArg m.leg.toAlgHom (hφ' a)).symm.trans (hφ a)⟩

/-- **Every connection has a displacement.** -/
theorem exists_displacement {δ : Derivation k T.A T.A}
    (hδ : T.IsConnectionOver (baseDerivation R D) δ) :
    ∃ m : DualDisplacement T D, IsConnectionOf m δ := by
  let s : DualNumber A ≃ₐ[k] DualNumber A := AlgEquiv.refl
  let v := (dualSplit R s).comp (Algebra.TensorProduct.map (AlgHom.id k R) (derivationHom D))
  obtain ⟨f, hf⟩ := AffineTorsor.exists_dualHom_of_derivation (T := T) (v := v)
    (d := baseDerivation R D) (dualSplit_map_twist (s := s) (g' := derivationHom D) fun _ ↦ rfl)
    δ hδ.isEquivariant hδ.apply_algebraMap
  obtain ⟨p, hp, -⟩ := T.dualHom.existsUnique_extend (χ := dualJoin R s (inlAlgHom k A A))
    (χ' := dualIncl R A) (fun x ↦ (dualJoin_inl (fun _ ↦ rfl) x).symm) (T.baseChangeHom _)
  let ℓ : Hom (Algebra.TensorProduct.map (AlgHom.id k R) (derivationHom D)) T
      (T.baseChange (dualIncl R A)) := p.comp f fun x ↦ (dualJoin_dualSplit (fun _ ↦ rfl) _).symm
  have hε : dualJoin R s (inlAlgHom k A A) (inr 1) = dualEps R s := by
    simp [dualJoin, DualNumber.lift_apply_apply, -DualNumber.inr_eq_smul_eps]
  have hℓ : ∀ a, ℓ.toAlgHom a = (T.baseChangeHom (dualIncl R A)).toAlgHom a +
      algebraMap _ (T.baseChange (dualIncl R A)).A (dualEps R s) *
        (T.baseChangeHom (dualIncl R A)).toAlgHom (δ a) := fun a ↦ by
    refine (congrArg p.toAlgHom (hf a)).trans ?_
    rw [map_add, map_mul, p.map_algebraMap, hε]
    exact congrArg₂ (fun x y ↦ x + algebraMap _ _ (dualEps R s) * y) (DFunLike.congr_fun hp a)
      (DFunLike.congr_fun hp _)
  refine ⟨⟨⟨baseMap R (derivationHom D), ℓ⟩, rfl, DerivedGeometry.LocallyTrivialTorsor.Hom.ext
    (baseMap_retract (AlgHom.ext fun a ↦ add_zero a)) (AlgHom.ext fun a ↦ ?_)⟩, hℓ⟩
  refine (congrArg _ (hℓ a)).trans ((retraction_apply a _ _).trans ?_)
  rw [fst_dualEps, map_zero, zero_mul, add_zero]
  rfl

variable {R' : CommAlgCat.{u} k} {A' : Type u} [CommRing A'] [Algebra k A']
  {T' : AffineTorsor k H (R' ⊗[k] A')} {D' : Derivation k A' A'}

/-- **Images of displacements are restrictions of connections.** -/
theorem isCarried_iff (φ : torsorOver T ⟶ torsorOver T')
    (χ : CommAlgCat.of k (R ⊗[k] DualNumber A) ⟶ CommAlgCat.of k (R' ⊗[k] DualNumber A'))
    (h : baseMap R (inlAlgHom k A A) ≫ χ = φ.base ≫ baseMap R' (inlAlgHom k A' A'))
    (h' : baseMap R (derivationHom D) ≫ χ = φ.base ≫ baseMap R' (derivationHom D'))
    {c : R' ⊗[k] A'}
    (hc : χ.hom (dualEps R (AlgEquiv.refl : DualNumber A ≃ₐ[k] _)) =
      dualIncl R' A' c * dualEps R' (AlgEquiv.refl : DualNumber A' ≃ₐ[k] _))
    {m : DualDisplacement T D} {m' : DualDisplacement T' D'} {δ : Derivation k T.A T.A}
    {δ' : Derivation k T'.A T'.A} (hm : IsConnectionOf m δ) (hm' : IsConnectionOf m' δ') :
    Displacement.IsCarried φ χ h m m' ↔ φ.map.IsRestriction c δ δ' := by
  let G' := T'.baseChangeHom (dualIncl R' A')
  have hG : ∀ a : T.A, (pushCarry φ χ h).map.toAlgHom
      ((T.baseChangeHom (dualIncl R A)).toAlgHom a) = G'.toAlgHom (φ.map.toAlgHom a) :=
    DFunLike.congr_fun (congrArg (fun f ↦ f.map.toAlgHom) (pushHom_pushCarry φ χ h))
  let θ : Hom χ.hom (T.baseChange (dualIncl R A)) (T'.baseChange (dualIncl R' A')) :=
    ⟨(pushCarry φ χ h).map.toAlgHom, (pushCarry φ χ h).map.isEquivariant,
      (pushCarry φ χ h).map.map_algebraMap⟩
  have hθ : ∀ a, θ.toAlgHom (m.leg.toAlgHom a) = G'.toAlgHom (φ.map.toAlgHom a) +
      algebraMap _ (T'.baseChange (dualIncl R' A')).A
          (dualEps R' (AlgEquiv.refl : DualNumber A' ≃ₐ[k] _)) *
        G'.toAlgHom (algebraMap _ T'.A c * φ.map.toAlgHom (δ a)) := fun a ↦ by
    rw [hm a, map_add, map_mul, θ.map_algebraMap, hc, map_mul G'.toAlgHom, G'.map_algebraMap]
    change (pushCarry φ χ h).map.toAlgHom _ + _ * (pushCarry φ χ h).map.toAlgHom _ = _
    rw [hG, hG, map_mul (algebraMap _ (T'.baseChange (dualIncl R' A')).A)]
    exact congrArg₂ (· + ·) rfl ((mul_assoc _ _ _).trans (mul_left_comm _ _ _))
  constructor
  · intro i a
    exact DualShift.eq_of_eps_mul_eq (fun _ ↦ rfl) G' (add_left_cancel (((hm' _).symm.trans
      (DFunLike.congr_fun (congrArg (fun f ↦ f.map.toAlgHom) i) a)).trans (hθ a)))
  · intro i
    refine DerivedGeometry.LocallyTrivialTorsor.Hom.ext ?_ (AlgHom.ext fun a ↦ ?_)
    · change φ.base ≫ m'.hom.base = m.hom.base ≫ χ
      rw [m'.base_eq, m.base_eq]
      exact h'.symm
    · exact (hm' _).trans (Eq.trans
        (congrArg (fun z ↦ G'.toAlgHom (φ.map.toAlgHom a) + algebraMap _ _ (dualEps R'
          (AlgEquiv.refl : DualNumber A' ≃ₐ[k] _)) * G'.toAlgHom z) (i a)) (hθ a).symm)

end DualDisplacement

end LanglandsSpectral

end
