/-
Free loops represented by one element.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopBased

/-!
# Free loops represented by one element

## Main results

* `FundamentalGroup.RepresentsLoop.homotopic`
-/

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X]

/-- Two free loops represented by the same element of the fundamental group are freely
homotopic. -/
theorem RepresentsLoop.homotopic {x₀ : X} {g : FundamentalGroup X x₀} {γ γ' : C(Circle, X)}
    (h : RepresentsLoop g γ) (h' : RepresentsLoop g γ') : γ.Homotopic γ' := by
  obtain ⟨p, ℓ, hg, hp, hℓ⟩ := representsLoop_iff_exists_homotopic.1 h
  obtain ⟨p', ℓ', hg', hp', hℓ'⟩ := representsLoop_iff_exists_homotopic.1 h'
  have hpp' : p.Homotopic p' := Path.Homotopic.Quotient.exact (hg.symm.trans hg')
  have hℓℓ' : ℓ.Homotopic ℓ' :=
    homotopic_of_path_homotopic hpp' (fun t => (hp t).symm) (fun t => (hp' t).symm)
  exact (hℓ.symm.trans hℓℓ').trans hℓ'

end FundamentalGroup
