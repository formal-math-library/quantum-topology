import Canon.CharacterStack.Torsor

/-!
# The action of the group on the points of a torsor

The points of an affine group scheme act from the right on the points of a torsor, and simply
transitively on the points over one point of the base.
-/

universe u

open scoped TensorProduct
open AffineGroup

namespace Published2.AffineTorsor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {R : Type u}
  [CommRing R] [Algebra k R] {T : Type u} [CommRing T] [Algebra k T] {P : Torsor k H R}
  {p q : P.carrier →ₐ[k] T}

/-- Let `φ` be the point of `P × G` that `(p, g) ↦ (p, p g)` carries to `(p, q)`.  Its second
component is the only point of the group that carries `p` to `q`. -/
theorem act_eq_iff_of_comp {φ : P.carrier ⊗[k] H →ₐ[k] T} (hφ : φ.comp (canonicalMap P.coact) =
    Algebra.TensorProduct.lift p q fun _ _ => .all _ _) (g : Points k H T) :
    P.act p g = q ↔ g = .of (φ.comp Algebra.TensorProduct.includeRight) := by
  constructor
  · rintro rfl
    have key : Algebra.TensorProduct.lift p g.hom (fun _ _ => .all _ _) = φ := by
      refine AlgHom.cancel_right P.canonicalMap_surjective |>.1 (.trans ?_ hφ.symm)
      ext b
      · simp [canonicalMap]
      · simp [canonicalMap, Torsor.act]
    ext x
    simp [← key]
  · rintro rfl
    have key : Algebra.TensorProduct.lift p (φ.comp Algebra.TensorProduct.includeRight)
        (fun _ _ => .all _ _) = φ := by
      ext b
      · have := DFunLike.congr_fun hφ (b ⊗ₜ 1)
        simpa [canonicalMap] using this.symm
      · simp
    ext b
    have := DFunLike.congr_fun hφ (1 ⊗ₜ b)
    refine (DFunLike.congr_fun key (P.coact b)).trans ?_
    simpa [canonicalMap, ← Algebra.TensorProduct.one_def] using this

/-- The points of the group act from the right. -/
theorem act_mul (p : P.carrier →ₐ[k] T) (g g' : Points k H T) :
    P.act p (g * g') = P.act (P.act p g) g' := by
  let Φ : P.carrier ⊗[k] (H ⊗[k] H) →ₐ[k] T := Algebra.TensorProduct.lift p
    (Algebra.TensorProduct.lift g.hom g'.hom fun _ _ => .all _ _) fun _ _ => .all _ _
  have h₁ : Algebra.TensorProduct.lift p (g * g').hom (fun _ _ => .all _ _) =
      Φ.comp (Algebra.TensorProduct.map (.id k _) (Bialgebra.comulAlgHom k H)) := by
    have h : (g * g').hom = (Algebra.TensorProduct.lift g.hom g'.hom fun _ _ => .all _ _).comp
        (Bialgebra.comulAlgHom k H) := by
      rw [Points.mul_hom, ← AlgHom.comp_assoc]
      congr 1
      ext x <;> simp
    ext x
    · simp [Φ]
    · simp [Φ, h]
  have h₂ : Algebra.TensorProduct.lift (P.act p g) g'.hom (fun _ _ => .all _ _) =
      (Φ.comp (Algebra.TensorProduct.assoc k k k P.carrier H H).toAlgHom).comp
        (Algebra.TensorProduct.map P.coact (.id k H)) := by
    have h : Φ.comp (Algebra.TensorProduct.assoc k k k P.carrier H H).toAlgHom =
        Algebra.TensorProduct.lift (Algebra.TensorProduct.lift p g.hom fun _ _ => .all _ _) g'.hom
          fun _ _ => .all _ _ := by
      ext x <;> simp [Φ, Algebra.TensorProduct.one_def]
    rw [h]
    ext x <;> simp [Torsor.act]
  ext b
  exact (DFunLike.congr_fun h₁ (P.coact b)).trans
    ((congrArg Φ (P.coassoc b).symm).trans (DFunLike.congr_fun h₂ (P.coact b)).symm)

/-- Different points of the group carry a point of the torsor to different points. -/
theorem act_injective (p : P.carrier →ₐ[k] T) : Function.Injective (P.act p) := fun g g' h => by
  have e : (Algebra.TensorProduct.lift p g'.hom fun _ _ => .all _ _).comp (canonicalMap P.coact) =
      Algebra.TensorProduct.lift p (P.act p g') fun _ _ => .all _ _ := by
    ext b
    · simp [canonicalMap]
    · simp [canonicalMap, Torsor.act]
  exact ((act_eq_iff_of_comp e g).1 h).trans ((act_eq_iff_of_comp e g').1 rfl).symm

/-- The unit of the group acts as the identity. -/
theorem act_one (p : P.carrier →ₐ[k] T) : P.act p 1 = p := by
  ext b
  have key : Algebra.TensorProduct.lift p (1 : Points k H T).hom (fun _ _ => .all _ _) =
      (Algebra.TensorProduct.lift p (Algebra.ofId k T) fun _ _ => .all _ _).comp
        (Algebra.TensorProduct.map (.id k _) (Bialgebra.counitAlgHom k H)) := by
    ext x <;> simp
  refine (DFunLike.congr_fun key (P.coact b)).trans ?_
  refine (congrArg (Algebra.TensorProduct.lift p (Algebra.ofId k T) fun _ _ => .all _ _)
    (P.counit b)).trans ?_
  simp

/-- The points of the group preserve the point of the base. -/
theorem act_comp_str (p : P.carrier →ₐ[k] T) (g : Points k H T) :
    (P.act p g).comp P.str = p.comp P.str := by
  ext r
  simp [Torsor.act, P.coact_str]

end Published2.AffineTorsor
