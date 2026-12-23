/-
The matrix model realises its fusion rules: the simple objects and the basis vectors of their
fusion channels form a unital realisation which generates the model and whose F-symbols are
the F-symbols that the model was built from.
-/
import Canon.FusionMat.Monoidal
import Canon.Lemmas.FusionMat.Channel
import Canon.Lemmas.FSymbol.Realization

universe u v

open CategoryTheory

namespace FusionMat

open scoped Classical

attribute [local instance] Obj.fintype

variable {k : Type v} [CommRing k] {S : Type u} [Fintype S] [DecidableEq S]
  {N : S → S → S → Prop} [∀ s t u, Decidable (N s t u)] {F G : S → S → S → S → S → S → k} {e : S}
  (h : Coherent N F G e)

/-- The realisation of the fusion rules in the matrix model by the simple objects and the basis
vectors of the fusion channels. -/
noncomputable def realization :
    @FSymbol.Realization k _ (Obj k S) _ _ _ (monoidalCategory N F G e h) S _ N :=
  letI := monoidalCategory N F G e h
  { X := unitObj
    v := vec N
    w := covec N
    coeff := fun s f => f.1 (star s) (star s)
    v_eq_zero := fun _ _ _ hN => vec_eq_zero N hN
    w_eq_zero := fun _ _ _ hN => covec_eq_zero N hN
    v_w := fun _ _ _ hN => vec_covec N hN
    sum_w_v := sum_covec_vec N
    hom_eq_zero := fun _ _ hst f => unitObj_hom_eq_zero hst f
    eq_coeff_smul := fun s f => unitObj_end_eq_smul s f _ _
    coeff_smul_id := fun s c => unitObj_smul_id_val s c _ _ }

/-- The F-symbols of the matrix model, read off its associativity morphisms in the bases of
the fusion channels, are the F-symbols it was built from. -/
theorem realization_fSymbol :
    letI := monoidalCategory N F G e h
    (realization h).fSymbol = F := by
  let _ := monoidalCategory N F G e h
  funext s t u v x y
  have h1 := vec_assocHom_covec N F s t u v x y
  rw [Category.assoc] at h1
  have h2 : (realization h).fSymbol s t u v x y =
      ((if N s t x ∧ N x u v ∧ N t u y ∧ N s y v then F s t u v x y else 0) •
        𝟙 (unitObj (k := k) v)).1 (star v) (star v) :=
    congrArg (fun f : unitObj (k := k) v ⟶ unitObj v => f.1 (star v) (star v)) h1
  rw [h2, unitObj_smul_id_val]
  split_ifs with hc
  · rfl
  · exact (h.1.eq_zero hc).symm

/-- The realisation of the fusion rules in the matrix model is unital. -/
theorem realization_isUnital :
    letI := monoidalCategory N F G e h
    (realization h).IsUnital e (Iso.refl _) := by
  let _ := monoidalCategory N F G e h
  refine ⟨h.2.2.2.2.1, h.2.2.2.2.2, fun s => ?_, fun s => ?_⟩
  · change vec N e s s = lUnitorInv N e (unitObj s) ≫ tensorHom N (𝟙 (unitObj e)) (𝟙 (unitObj s))
    rw [tensorHom_id, Category.comp_id]
    exact vec_left N e s
  · change vec N s e s = rUnitorInv N e (unitObj s) ≫ tensorHom N (𝟙 (unitObj s)) (𝟙 (unitObj e))
    rw [tensorHom_id, Category.comp_id]
    exact vec_right N e s

/-- The realisation of the fusion rules in the matrix model generates it. -/
theorem realization_generates :
    letI := monoidalCategory N F G e h
    (realization h).Generates :=
  fun Y => exists_decomposition Y

end FusionMat
