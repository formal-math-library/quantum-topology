/-
The quantized algebras of the single arrows of a quiver.
-/
import Canon.Lemmas.FurtherNotions.QuiverTensor.TwoFactors

/-!
# The algebras of the single arrows of a quiver

* `FurtherNotions.QuiverTensor.arrowQuiver a`: the quiver with one arrow `a` and all vertices.
* `FurtherNotions.QuiverTensor.arrowMap q d a`: its algebra maps to that of the quiver.
* `FurtherNotions.QuiverTensor.bijective_algebraMap_of_isEmpty`: without arrows the algebra is `ℂ`.
-/

noncomputable section

open QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver FurtherTheorems.QuiverCentre

namespace FurtherNotions.QuiverTensor

variable (q : ℂˣ) {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [LinearOrder Q.I₁]
  (d : Q.I₀ → ℕ)

/-- The algebra of a quiver without arrows is the field. -/
theorem bijective_algebraMap_of_isEmpty [IsEmpty Q.I₁] :
    Function.Bijective (algebraMap ℂ (QuantumQuiverAlgebra q Q d)) := by
  let G : Q.MatrixFamily d ℂ := fun x => isEmptyElim x
  have hG : IsQuiverFamily q G := ⟨fun a => isEmptyElim a, fun a => isEmptyElim a,
    fun x => isEmptyElim x⟩
  refine ⟨Function.LeftInverse.injective (g := quiverLift G hG) fun r => AlgHom.commutes _ r,
    fun a => ⟨quiverLift G hG a, ?_⟩⟩
  exact DFunLike.congr_fun (f := (Algebra.ofId ℂ _).comp (quiverLift G hG)) (g := AlgHom.id ℂ _)
    (quiverAlgHom_ext fun x => isEmptyElim x) a

/-- The algebras of quivers with the same arrows are isomorphic. -/
theorem bijective_pullQuiverMap {J : Type} [LinearOrder J] {f : J → Q.I₁} (hf : StrictMono f)
    (hs : Function.Surjective f) : Function.Bijective (pullQuiverMap q d hf) := by
  have hs' : ∀ a, (∃ i, f i = a) ∨ ∃ j, (Empty.elim : Empty → Q.I₁) j = a := fun a => .inl (hs a)
  obtain ⟨G, hG, -⟩ := exists_pullFamily hs' hf.injective (Function.injective_of_subsingleton _)
    (fun _ j => j.elim) (QuantumQuiverAlgebra.gen q (pullQuiver Q f) d) fun x => isEmptyElim x
  have hG' : IsQuiverFamily q G := isQuiverFamily_of_pullFamily hs' hf (Subsingleton.strictMono _)
    (fun _ j => j.elim) (hG ▸ isQuiverFamily_gen) ⟨fun a => a.elim, fun a => a.elim,
      fun x => isEmptyElim x⟩ fun _ y => isEmptyElim y
  have hl : ∀ a, quiverLift G hG' (pullQuiverMap q d hf a) = a := fun a => by
    refine DFunLike.congr_fun (f := (quiverLift G hG').comp (pullQuiverMap q d hf))
      (g := AlgHom.id ℂ _) (quiverAlgHom_ext fun x i j => ?_) a
    refine Eq.trans ?_ (congrFun (congrFun (congrFun hG x) i) j)
    rw [AlgHom.comp_apply, pullQuiverMap_gen]
    rcases x with x | x
    exacts [quiverLift_gen G hG' (.inl (f x)) i j, quiverLift_gen G hG' (.inr (f x)) i j]
  have hr : (pullQuiverMap q d hf).comp (quiverLift G hG') = AlgHom.id ℂ _ :=
    quiverAlgHom_ext_of_pullQuiverMap hf (Subsingleton.strictMono _) hs'
      (fun a => congrArg (pullQuiverMap q d hf) (hl a)) fun a => by
        obtain ⟨r, rfl⟩ := (bijective_algebraMap_of_isEmpty q (Q := pullQuiver Q Empty.elim) d).2 a
        rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
  exact Function.bijective_iff_has_inverse.2 ⟨_, hl, DFunLike.congr_fun hr⟩

variable {q d} in
/-- The maps of the algebras of some arrows are functorial. -/
theorem pullQuiverMap_pullQuiverMap {J K : Type} [LinearOrder J] [LinearOrder K] {f : J → Q.I₁}
    {g : K → J} (hf : StrictMono f) (hg : StrictMono g)
    (a : QuantumQuiverAlgebra q (pullQuiver (pullQuiver Q f) g) d) :
    pullQuiverMap q d hf (pullQuiverMap q (Q := pullQuiver Q f) d hg a) =
      pullQuiverMap q d (hf.comp hg) a := by
  refine DFunLike.congr_fun (f := (pullQuiverMap q d hf).comp
    (pullQuiverMap q (Q := pullQuiver Q f) d hg)) (g := pullQuiverMap q d (hf.comp hg))
      (quiverAlgHom_ext fun x i j => ?_) a
  rw [AlgHom.comp_apply, pullQuiverMap_gen, pullQuiverMap_gen]
  rcases x with x | x
  exacts [pullQuiverMap_gen hf (.inl (g x)) i j, pullQuiverMap_gen hf (.inr (g x)) i j]

/-- The quiver with one arrow `a` of `Q` and all vertices. -/
abbrev arrowQuiver (a : Q.I₁) : SourceTargetQuiver.{0, 0} := pullQuiver Q fun _ : Unit => a

/-- The algebra of an arrow maps to that of the quiver: generators go to generators. -/
def arrowMap (a : Q.I₁) :
    QuantumQuiverAlgebra q (arrowQuiver a) d →ₐ[ℂ] QuantumQuiverAlgebra q Q d :=
  pullQuiverMap q d (Subsingleton.strictMono _)

end FurtherNotions.QuiverTensor

end
