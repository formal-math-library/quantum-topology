/-
Points of a torsor that are compared by two maps.
-/
import Canon.Lemmas.AffineGroup.Torsor.Pushout

/-!
# Shifts of points of a torsor

Two maps of affine torsors from `P` to `P'`, over different maps of the bases, carry a point of `P'`
to two points of `P`.  If the first is `p`, the element of the group that moves the second to a
given point `y` is the shift from `p` to `y`.

## Main definition

* `HopfAlgebra.AffineTorsor.IsShift`: the shift from a point to another.

## Main results

* `HopfAlgebra.AffineTorsor.existsUnique_isShift`: there is one shift.
* `HopfAlgebra.AffineTorsor.IsShift.apply_mem`: the shift depends on a parameter as the points do.
-/

noncomputable section

open RightComodule WithConv

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B B' S : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] [CommRing S] [Algebra k S] {f₁ f₂ : B →ₐ[k] B'}
  {P : AffineTorsor k H B} {P' : AffineTorsor k H B'}

/-- A point of `P'` over `b` goes to `p` under `h₁`, and to a point that `g` moves to `y` under
`h₂`. -/
def IsShift (h₁ : Hom f₁ P P') (h₂ : Hom f₂ P P') (b : B' →ₐ[k] S) (p y : P →ₐ[k] S)
    (g : WithConv (H →ₐ[k] S)) : Prop :=
  ∃ τ : P' →ₐ[k] S, τ.comp h₁.toAlgHom = p ∧ (∀ c, τ (algebraMap B' P' c) = b c) ∧
    P.isAlgebraCoaction.act (τ.comp h₂.toAlgHom) g = y

variable {h₁ : Hom f₁ P P'} {h₂ : Hom f₂ P P'}

section

variable {b : B' →ₐ[k] S} {p y : P →ₐ[k] S} {g : WithConv (H →ₐ[k] S)}

/-- **There is one shift.** -/
theorem existsUnique_isShift (hp : ∀ c, p (algebraMap B P c) = b (f₁ c))
    (hy : ∀ c, y (algebraMap B P c) = b (f₂ c)) : ∃! g, IsShift h₁ h₂ b p y g := by
  obtain ⟨τ, ⟨hτ, hτb⟩, hu⟩ := h₁.existsUnique_algHom p b hp
  have hb : ∀ c, τ (algebraMap B' P' c) = b c := DFunLike.congr_fun hτb
  obtain ⟨g, hg, hg'⟩ := P.isTorsor.existsUnique_act_eq (τ.comp h₂.toAlgHom) y fun c => by
    rw [AlgHom.comp_apply, h₂.map_algebraMap, hb, hy]
  refine ⟨g, ⟨τ, hτ, hb, hg⟩, ?_⟩
  rintro g' ⟨τ', h1, h2, h3⟩
  obtain rfl : τ' = τ := hu τ' ⟨h1, AlgHom.ext h2⟩
  exact hg' g' h3

/-- The image of a shift under a map of the values. -/
theorem IsShift.map {S' : Type u} [CommRing S'] [Algebra k S'] (h : IsShift h₁ h₂ b p y g)
    (φ : S →ₐ[k] S') :
    IsShift h₁ h₂ (φ.comp b) (φ.comp p) (φ.comp y) (toConv (φ.comp g.ofConv)) := by
  obtain ⟨τ, rfl, hb, rfl⟩ := h
  refine ⟨φ.comp τ, AlgHom.comp_assoc .., fun c => congrArg φ (hb c), ?_⟩
  rw [P.isAlgebraCoaction.comp_act, AlgHom.comp_assoc]

/-- The shift between the images of points under maps of torsors. -/
theorem IsShift.comp {C C' : Type u} [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C']
    {Q : AffineTorsor k H C} {Q' : AffineTorsor k H C'} {f₁' f₂' : C →ₐ[k] C'}
    {h₁' : Hom f₁' Q Q'} {h₂' : Hom f₂' Q Q'} {r : C →ₐ[k] B} {r' : C' →ₐ[k] B'} {i : Hom r Q P}
    {i' : Hom r' Q' P'} (h : IsShift h₁ h₂ b p y g)
    (e₁ : h₁.toAlgHom.comp i.toAlgHom = i'.toAlgHom.comp h₁'.toAlgHom)
    (e₂ : h₂.toAlgHom.comp i.toAlgHom = i'.toAlgHom.comp h₂'.toAlgHom) :
    IsShift h₁' h₂' (b.comp r') (p.comp i.toAlgHom) (y.comp i.toAlgHom) g := by
  obtain ⟨τ, rfl, hb, rfl⟩ := h
  refine ⟨τ.comp i'.toAlgHom, ?_, fun c => ?_, ?_⟩
  · rw [AlgHom.comp_assoc, ← e₁, AlgHom.comp_assoc]
  · rw [AlgHom.comp_apply, i'.map_algebraMap, hb, AlgHom.comp_apply]
  · rw [AlgHom.comp_assoc, ← e₂, ← AlgHom.comp_assoc]
    exact (Q.isAlgebraCoaction.act_comp_of_isEquivariant P.isAlgebraCoaction i.isEquivariant _
      g).symm

/-- The shift between points that are moved. -/
theorem IsShift.mul_eq_mul (h : IsShift h₁ h₂ b p y g) {a a' g' : WithConv (H →ₐ[k] S)}
    (h' : IsShift h₁ h₂ b (P.isAlgebraCoaction.act p a) (P.isAlgebraCoaction.act y a') g') :
    a * g' = g * a' := by
  obtain ⟨τ, rfl, hb, rfl⟩ := h
  obtain ⟨τ', h1, hb', h2⟩ := h'
  have h3 : ∀ {f : B →ₐ[k] B'} (h : Hom f P P'), (P'.isAlgebraCoaction.act τ a).comp h.toAlgHom =
      P.isAlgebraCoaction.act (τ.comp h.toAlgHom) a := fun h =>
    P.isAlgebraCoaction.act_comp_of_isEquivariant P'.isAlgebraCoaction h.isEquivariant τ a
  have h4 : τ' = P'.isAlgebraCoaction.act τ a := h₁.algHom_ext
    (DFunLike.congr_fun (h1.trans (h3 h₁).symm)) fun c => by
      rw [P'.isAlgebraCoaction.act_algebraMap P'.isTorsor.isInvariantOver, hb, hb']
  rw [h4, h3, IsAlgebraCoaction.act_act, IsAlgebraCoaction.act_act] at h2
  exact (P.isTorsor.existsUnique_act_eq (τ.comp h₂.toAlgHom) _ fun c =>
    (P.isAlgebraCoaction.act_algebraMap P.isTorsor.isInvariantOver _ _ c).symm).unique h2 rfl

end

/-- The shift depends on a parameter as the points do. -/
theorem IsShift.apply_mem {X : Type u} {E : Subalgebra k (X → S)} {b : X → B' →ₐ[k] S}
    {p y : X → P →ₐ[k] S} {g : X → WithConv (H →ₐ[k] S)}
    (h : ∀ x, IsShift h₁ h₂ (b x) (p x) (y x) (g x)) (hb : ∀ c, (fun x => b x c) ∈ E)
    (hp : ∀ c, (fun x => p x c) ∈ E) (hy : ∀ c, (fun x => y x c) ∈ E) (f : H) :
    (fun x => (g x).ofConv f) ∈ E := by
  have hp' : ∀ x c, p x (algebraMap B P c) = b x (f₁ c) := fun x c => by
    obtain ⟨τ, h1, h2, -⟩ := h x
    rw [← h1, AlgHom.comp_apply, h₁.map_algebraMap, h2]
  have hy' : ∀ x c, y x (algebraMap B P c) = b x (f₂ c) := fun x c => by
    obtain ⟨τ, -, h2, h3⟩ := h x
    rw [← h3, P.isAlgebraCoaction.act_algebraMap P.isTorsor.isInvariantOver, AlgHom.comp_apply,
      h₂.map_algebraMap, h2]
  obtain ⟨G, hG, -⟩ := existsUnique_isShift (h₁ := h₁) (h₂ := h₂)
    (b := (AlgHom.pi b).codRestrict E hb)
    (p := (AlgHom.pi p).codRestrict E hp)
    (y := (AlgHom.pi y).codRestrict E hy)
    (fun c => Subtype.ext (funext fun x => hp' x c)) fun c => Subtype.ext (funext fun x => hy' x c)
  convert (G.ofConv f).2 using 1
  funext x
  have h1 := hG.map ((Pi.evalAlgHom k (fun _ => S) x).comp E.val)
  rw [(existsUnique_isShift (hp' x) (hy' x)).unique (h x) h1]
  rfl

end HopfAlgebra.AffineTorsor
