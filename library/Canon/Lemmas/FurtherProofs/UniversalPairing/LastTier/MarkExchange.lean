/-
Marks of two groups that come from a common subgroup.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Kinds

/-!
# Marks of two groups with a common subgroup

Let a group `H` map injectively to two groups.  Marks of the two groups agree over `H` when they
come from one class of elements or one subgroup of `H`.  If the marks which a labelled piece sees
agree with marks of the other group, then the other group has a piece of the same kind which sees
these marks, and both pieces come from one homomorphism to `H`.

For a closed manifold that is the union of two parts, and the one with one part exchanged, `H` is
the fundamental group of the other part with the pieces next to the surface.

## Main definitions

* `UniversalPairing.Mark.Agree f f'`: marks that agree over `H`.

## Main results

* `UniversalPairing.Mark.Agree.unique`: a mark agrees with at most one mark.
* `UniversalPairing.Mark.Agree.exists_comp_eq`: homomorphisms onto solid pieces that agree.
-/

open Function

namespace UniversalPairing

namespace Mark

variable {H Γ Γ' : Type} [Group H] [Group Γ] [Group Γ'] (f : H →* Γ) (f' : H →* Γ')

/-- **Marks that agree over `H`**: they come from one class of elements or one subgroup of `H`. -/
def Agree : Mark Γ → Mark Γ' → Prop
  | fibre c _, fibre c' _ => ∃ d : PowerClass H, d.map f = c ∧ d.map f' = c'
  | rigid K _, rigid K' _ => ∃ L : Subgroup H, L.map f = K ∧ L.map f' = K'
  | torus T _, torus T' _ => ∃ L : Subgroup H, L.map f = T ∧ L.map f' = T'
  | _, _ => False

variable {f f'} {m m₁ : Mark Γ} {m' m₁' : Mark Γ'}

theorem Agree.symm (h : m.Agree f f' m') : m'.Agree f' f m := by
  cases m <;> cases m' <;> first | exact h.elim | exact h.imp fun _ => And.symm

/-- A mark agrees with at most one mark. -/
theorem Agree.unique (hf : Injective f) (h : m.Agree f f' m') (h' : m.Agree f f' m₁') :
    m' = m₁' := by
  cases m <;> cases m' <;> cases m₁' <;> try first | exact h.elim | exact h'.elim
  all_goals
    obtain ⟨d, h1, h2⟩ := h
    obtain ⟨d', h1', h2'⟩ := h'
  · obtain rfl := PowerClass.map_injective hf (h1.trans h1'.symm)
    simp only [fibre.injEq]
    exact h2.symm.trans h2'
  · obtain rfl := Subgroup.map_injective hf (h1.trans h1'.symm)
    simp only [rigid.injEq]
    exact h2.symm.trans h2'
  · obtain rfl := Subgroup.map_injective hf (h1.trans h1'.symm)
    simp only [torus.injEq]
    exact h2.symm.trans h2'

/-- Conjugation by elements of `H` keeps agreement. -/
theorem Agree.map_conj (h : m.Agree f f' m') (x : H) :
    (m.map (MulAut.conj (f x))).Agree f f' (m'.map (MulAut.conj (f' x))) := by
  have key : ∀ {Δ : Type} [Group Δ] (g : H →* Δ),
      g.comp (MulAut.conj x).toMonoidHom = (MulAut.conj (g x)).toMonoidHom.comp g := fun g =>
    MonoidHom.ext fun y => by simp
  have hs : ∀ {Δ : Type} [Group Δ] (g : H →* Δ) (L : Subgroup H),
      (L.map (MulAut.conj x).toMonoidHom).map g = (L.map g).map (MulAut.conj (g x)).toMonoidHom :=
    fun g L => by rw [Subgroup.map_map, Subgroup.map_map, key]
  cases m <;> cases m' <;> try exact h.elim
  · obtain ⟨d, rfl, rfl⟩ := h
    exact ⟨x • d, PowerClass.map_smul f x d, PowerClass.map_smul f' x d⟩
  · obtain ⟨L, rfl, rfl⟩ := h
    exact ⟨_, hs f L, hs f' L⟩
  · obtain ⟨L, rfl, rfl⟩ := h
    exact ⟨_, hs f L, hs f' L⟩

/-- A mark at a subgroup from `H` agrees only with marks at the same subgroup. -/
theorem Agree.isAt (hf : Injective f) (h : m.Agree f f' m') {T : Subgroup H}
    (hm : m.IsAt (T.map f)) : m'.IsAt (T.map f') := by
  cases m <;> cases m' <;> try first | exact h.elim | exact hm.elim
  · obtain ⟨d, rfl, rfl⟩ := h
    obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ := hm
    obtain rfl : PowerClass.mk t = d := PowerClass.map_injective hf e
    exact ⟨f' t, ⟨t, ht, rfl⟩, rfl⟩
  · obtain ⟨L, rfl, rfl⟩ := h
    obtain rfl := Subgroup.map_injective hf hm
    rfl

/-- A mark at a fibre from `H` agrees only with marks at the same fibre. -/
theorem Agree.isFibre (hf : Injective f) (h : m.Agree f f' m') {t : H} (hm : m.IsFibre (f t)) :
    m'.IsFibre (f' t) := by
  obtain ⟨hc, rfl⟩ := hm
  cases m' with
  | fibre c' hc' =>
    obtain ⟨d, h1, rfl⟩ := h
    obtain rfl : d = .mk t := PowerClass.map_injective hf h1
    exact ⟨hc', rfl⟩
  | rigid => exact h.elim
  | torus => exact h.elim

/-- **A homomorphism onto a solid piece** that agrees with a solid piece comes from `H`. -/
theorem Agree.exists_comp_eq (hf : Injective f) (h : m.Agree f f' m') {Q : Type} [Group Q]
    {θ : Q →* Γ} (hm : m.IsRigid θ.range) :
    ∃ η : Q →* H, f.comp η = θ ∧ m'.IsRigid (f'.comp η).range := by
  obtain ⟨hK, rfl⟩ := hm
  cases m' with
  | rigid K' hK' =>
    obtain ⟨L, hL, rfl⟩ := h
    have hθ : ∀ q, θ q ∈ f.range := fun q => Subgroup.map_le_range f L (hL.ge ⟨q, rfl⟩)
    let η : Q →* H := (f.ofInjective hf).symm.toMonoidHom.comp (θ.codRestrict f.range hθ)
    have hη : f.comp η = θ := MonoidHom.ext fun q =>
      congrArg Subtype.val ((f.ofInjective hf).apply_symm_apply ⟨θ q, hθ q⟩)
    obtain rfl : η.range = L := Subgroup.map_injective hf (by
      rw [← MonoidHom.range_comp, hη, hL])
    refine ⟨η, hη, ?_⟩
    simp only [MonoidHom.range_comp]
    exact ⟨hK', rfl⟩
  | fibre => exact h.elim
  | torus => exact h.elim

end Mark

end UniversalPairing
