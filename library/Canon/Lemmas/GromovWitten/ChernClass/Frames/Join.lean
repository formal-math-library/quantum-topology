/-
Unordered families put together.
-/
import Canon.Lemmas.GromovWitten.ChernClass.Frames.Classify

/-!
# Unordered families put together

Two unordered families of linear forms on the fibres of a complex vector bundle are joined by a path
of families: the multiples of both, put together.  The subspaces of `ℂ^κ` are subspaces of
`ℂ^(κ ⊕ κ')`.

## Main definitions

* `GromovWitten.Unordered.join`: two families put together.
* `GromovWitten.RepEmbedding`: representations in larger ones.
* `GromovWitten.FrameSpace.along`: the subspaces of a representation as subspaces of a larger one.
* `GromovWitten.inlEmbedding`, `GromovWitten.inrEmbedding`: the case of unordered families.

## Main results

* `GromovWitten.FrameSpace.along_scale`, `GromovWitten.FrameSpace.proj_along`: this is a map of the
  tautological bundles.
-/

open Set Function Topology

noncomputable section

namespace GromovWitten

namespace Unordered

variable {κ κ' : Type}

/-- Two families of numbers put together, with factors. -/
def joinFun (q : (ℂ × ℂ) × (κ → ℂ) × (κ' → ℂ)) : κ ⊕ κ' → ℂ :=
  Sum.elim (q.1.1 • q.2.1) (q.1.2 • q.2.2)

/-- Two families without order, put together, with factors. -/
def join : C((ℂ × ℂ) × Unordered κ × Unordered κ', Unordered (κ ⊕ κ')) where
  toFun q := Quotient.map₂ (sa := unorderedSetoid κ) (sb := unorderedSetoid κ')
    (sc := unorderedSetoid (κ ⊕ κ')) (fun a b => joinFun (q.1, a, b)) (by
      rintro a _ ⟨σ, rfl⟩ b _ ⟨τ, rfl⟩
      exact ⟨σ.sumCongr τ, funext fun k => by cases k <;> rfl⟩) q.2.1 q.2.2
  continuous_toFun := by
    have h : IsOpenQuotientMap (Prod.map (id : ℂ × ℂ → _)
        (Prod.map (mk : C(κ → ℂ, Unordered κ)) (mk : C(κ' → ℂ, Unordered κ')))) :=
      IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_mk.prodMap isOpenQuotientMap_mk)
    refine h.isQuotientMap.continuous_iff.2 (mk.continuous.comp (f := joinFun)
      (continuous_pi fun k => ?_))
    cases k with
    | inl k =>
      exact (by fun_prop : Continuous fun q : (ℂ × ℂ) × (κ → ℂ) × (κ' → ℂ) => q.1.1 * q.2.1 k)
    | inr k =>
      exact (by fun_prop : Continuous fun q : (ℂ × ℂ) × (κ → ℂ) × (κ' → ℂ) => q.1.2 * q.2.2 k)

theorem join_mk (s t : ℂ) (a : κ → ℂ) (b : κ' → ℂ) :
    join ((s, t), mk a, mk b) = mk (Sum.elim (s • a) (t • b)) :=
  rfl

end Unordered

section Along

variable {W W' Γ Γ' : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup W']
  [NormedSpace ℂ W'] [Group Γ] [Group Γ'] {ρ : Γ →* (W ≃L[ℂ] W)} {ρ' : Γ' →* (W' ≃L[ℂ] W')} {v : ℕ}

/-- An injective linear map between representations that is equivariant for some map of the
groups. -/
structure RepEmbedding (ρ : Γ →* (W ≃L[ℂ] W)) (ρ' : Γ' →* (W' ≃L[ℂ] W')) where
  /-- The linear map. -/
  map : W →L[ℂ] W'
  injective : Injective map
  exists_eq : ∀ γ, ∃ γ', ∀ w, ρ' γ' (map w) = map (ρ γ w)

variable (T : RepEmbedding ρ ρ')

/-- An injective map to the larger representation. -/
def RepEmbedding.frame (F : InjectiveMap W v) : InjectiveMap W' v :=
  ⟨T.map.comp F.1, T.injective.comp F.2⟩

namespace FrameSpace

/-- The subspaces of a representation as subspaces of a larger one. -/
def along (κ : Type) : C(FrameSpace ρ v κ, FrameSpace ρ' v κ) where
  toFun := Quotient.map (fun p => (T.frame p.1, p.2)) fun p p' ⟨γ, A, h, hA⟩ =>
    (T.exists_eq γ).elim fun γ' h' => ⟨γ', A, fun y => (h' _).trans (congrArg T.map (h y)), hA⟩
  continuous_toFun := Continuous.quotient_map' (((by fun_prop : Continuous
    fun p : InjectiveMap W v × (κ → Fin v → ℂ) => T.map.comp p.1.1).subtype_mk _).prodMk
      continuous_snd) _

theorem along_mk {κ : Type} (F : InjectiveMap W v) (y : κ → Fin v → ℂ) :
    along T κ (mk ρ F y) = mk ρ' (T.frame F) y :=
  rfl

variable [Finite Γ] [Finite Γ'] [FiniteDimensional ℂ W] [FiniteDimensional ℂ W']

/-- The map of the tautological bundles respects multiples. -/
theorem along_scale (a : ℂ) (x : FrameSpace ρ v Unit) :
    along T Unit ((frameBundle ρ v).scale a x) = (frameBundle ρ' v).scale a (along T Unit x) := by
  obtain ⟨F, y, rfl⟩ := exists_mk x
  rfl

/-- The map of the tautological bundles respects the projections. -/
theorem proj_along (x : FrameSpace ρ v Unit) :
    (frameBundle ρ' v).proj (along T Unit x) = along T Empty ((frameBundle ρ v).proj x) := by
  obtain ⟨F, y, rfl⟩ := exists_mk x
  rfl

/-- The map of the tautological bundles is zero on zero vectors only. -/
theorem scale_zero_eq_of_along {x : FrameSpace ρ v Unit}
    (h : (frameBundle ρ' v).scale 0 (along T Unit x) = along T Unit x) :
    (frameBundle ρ v).scale 0 x = x := by
  obtain ⟨F, y, rfl⟩ := exists_mk x
  obtain ⟨σ, B, -, hB⟩ := mk_eq_mk_iff.1 h
  have h0 : (fun _ : Unit => ∑ i, (0 : ℂ) • y i) = 0 := funext fun _ => by simp
  have hy : B ((fun _ : Unit => ∑ i, (0 : ℂ) • y i) ()) = y () := hB ()
  rw [h0] at hy
  exact congrArg (mk ρ F) (h0.trans (funext fun _ => (map_zero B).symm.trans hy))

end FrameSpace

end Along

variable (κ κ' : Type) [Fintype κ] [Fintype κ']

/-- The families indexed by `κ` as families indexed by `κ ⊕ κ'`. -/
def inlEmbedding : RepEmbedding (permRep κ) (permRep (κ ⊕ κ')) where
  map := LinearMap.toContinuousLinearMap
    { toFun a := Sum.elim a 0
      map_add' a b := by ext k; cases k <;> simp
      map_smul' t a := by ext k; cases k <;> simp }
  injective a b h := funext fun k => congrFun h (.inl k)
  exists_eq σ := ⟨σ.sumCongr 1, fun a => by ext k; cases k <;> rfl⟩

/-- The families indexed by `κ'` as families indexed by `κ ⊕ κ'`. -/
def inrEmbedding : RepEmbedding (permRep κ') (permRep (κ ⊕ κ')) where
  map := LinearMap.toContinuousLinearMap
    { toFun a := Sum.elim 0 a
      map_add' a b := by ext k; cases k <;> simp
      map_smul' t a := by ext k; cases k <;> simp }
  injective a b h := funext fun k => congrFun h (.inr k)
  exists_eq σ := ⟨Equiv.sumCongr 1 σ, fun a => by ext k; cases k <;> rfl⟩

end GromovWitten
