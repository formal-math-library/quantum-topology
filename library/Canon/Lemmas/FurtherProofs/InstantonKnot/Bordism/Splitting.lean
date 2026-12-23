/-
Bordisms with one incoming end and two outgoing ends, as trilinear maps.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Action

/-!
# Maps of bordisms which split

## Main definition

* `FurtherProofs.InstantonKnot.FloerSlice.dualPair φ ψ`: a form on each of two homologies.

## Main result

* `FurtherProofs.InstantonKnot.Values.exists_trilinear`: the values of a bordism with one incoming
  end and two outgoing ends.
-/

open Module Function

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {A P B : FloerSlice}

/-- A form on the homology of `A` and a form on that of `P`. -/
def FloerSlice.dualPair (φ : Dual ℂ A.homology) (ψ : Dual ℂ P.homology) (i : Unit ⊕ Unit) :
    Dual ℂ (Sum.elim (fun _ => A) (fun _ => P) i).homology :=
  Sum.rec (fun _ => φ) (fun _ => ψ) i

theorem FloerSlice.update_dualPair_inl (φ φ' : Dual ℂ A.homology) (ψ : Dual ℂ P.homology) :
    update (FloerSlice.dualPair φ ψ) (.inl ()) φ' = FloerSlice.dualPair φ' ψ := by
  funext i
  rcases i with ⟨⟩ | ⟨⟩
  · exact update_self _ _ _
  · exact update_of_ne (by simp) _ _

theorem FloerSlice.update_dualPair_inr (φ : Dual ℂ A.homology) (ψ ψ' : Dual ℂ P.homology) :
    update (FloerSlice.dualPair φ ψ) (.inr ()) ψ' = FloerSlice.dualPair φ ψ' := by
  funext i
  rcases i with ⟨⟩ | ⟨⟩
  · exact update_of_ne (by simp) _ _
  · exact update_self _ _ _

open FloerSlice (dualPair update_dualPair_inl update_dualPair_inr)

/-- The map of a bordism with one incoming end and two outgoing ends is trilinear. -/
theorem Values.exists_trilinear (F : Values)
    (W : Bordism (fun _ : Unit => B) (Sum.elim (fun _ : Unit => A) fun _ : Unit => P)) :
    ∃ w : B.homology →ₗ[ℂ] Dual ℂ A.homology →ₗ[ℂ] Dual ℂ P.homology →ₗ[ℂ] ℂ,
      ∀ z φ ψ, w z φ ψ = F.value W (fun _ => z) (dualPair φ ψ) := by
  let G (z : B.homology) := F.value W fun _ => z
  have hl (z φ φ' ψ) : G z (update (dualPair φ ψ) (.inl ()) φ') = G z (dualPair φ' ψ) :=
    congrArg (G z) (update_dualPair_inl φ φ' ψ)
  have hr (z φ ψ ψ') : G z (update (dualPair φ ψ) (.inr ()) ψ') = G z (dualPair φ ψ') :=
    congrArg (G z) (update_dualPair_inr φ ψ ψ')
  let b (z : B.homology) : Dual ℂ A.homology →ₗ[ℂ] Dual ℂ P.homology →ₗ[ℂ] ℂ :=
    LinearMap.mk₂ ℂ (fun φ ψ => G z (dualPair φ ψ))
      (fun φ φ' ψ => (hl z φ _ ψ).symm.trans (((G z).map_update_add (dualPair φ ψ) (.inl ()) φ
        φ').trans (congrArg₂ (· + ·) (hl z φ φ ψ) (hl z φ φ' ψ))))
      (fun c φ ψ => (hl z φ _ ψ).symm.trans (((G z).map_update_smul (dualPair φ ψ) (.inl ()) c
        φ).trans (congrArg (c • ·) (hl z φ φ ψ))))
      (fun φ ψ ψ' => (hr z φ ψ _).symm.trans (((G z).map_update_add (dualPair φ ψ) (.inr ()) ψ
        ψ').trans (congrArg₂ (· + ·) (hr z φ ψ ψ) (hr z φ ψ ψ'))))
      (fun c φ ψ => (hr z φ ψ _).symm.trans (((G z).map_update_smul (dualPair φ ψ) (.inr ()) c
        ψ).trans (congrArg (c • ·) (hr z φ ψ ψ))))
  let f := (MultilinearMap.ofSubsingleton ℂ B.homology _ ()).symm (F.value W)
  exact ⟨
    { toFun := b
      map_add' z z' := LinearMap.ext₂ fun φ ψ => congrArg (· (dualPair φ ψ)) (f.map_add z z')
      map_smul' c z := LinearMap.ext₂ fun φ ψ => congrArg (· (dualPair φ ψ)) (f.map_smul c z) },
    fun _ _ _ => rfl⟩

end FurtherProofs.InstantonKnot
