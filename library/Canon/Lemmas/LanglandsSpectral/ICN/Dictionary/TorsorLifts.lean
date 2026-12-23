import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.TorsorDiagrams
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.TorsorSquare

/-!
# Twisting diagrams of torsors and lifting their maps

A diagram with the arrows out of a part followed by natural endomorphisms of their targets is a
diagram.  Maps of torsors over one algebra lift along thickenings, and an automorphism of the
target of an arrow is one that reduces to the identity after an automorphism of the source.

## Main definitions

* `LanglandsSpectral.twistedDiagram`: the twisted diagram.
* `LanglandsSpectral.homOfBase`: a map of torsors over a named map of algebras.

## Main results

* `LanglandsSpectral.exists_hom_of_smooth`, `LanglandsSpectral.exists_normalised_endomorphism`
-/

noncomputable section

universe u v w

open CategoryTheory DerivedGeometry
open HopfAlgebra (AffineTorsor)
open LanglandsSpectral.LocallyTrivialTorsor (hom_ext_of_comp exists_hom_comp_eq isIso_of_isIso_base)
open scoped TensorProduct

namespace LanglandsSpectral

section Twist

variable {J : Type w} [Category.{v} J] {C : Type*} [Category C] (G : J ⥤ C) (S : J → Prop)
  (η : ∀ y, G.obj y ⟶ G.obj y) (hS : ∀ {x y : J}, (x ⟶ y) → S y → S x)
  (hη : ∀ {x y z : J}, (x ⟶ y) → ∀ g : y ⟶ z, S x → ¬ S y → G.map g ≫ η z = η y ≫ G.map g)

open Classical in
/-- A diagram with the arrows that leave a part followed by endomorphisms of their targets. -/
def twistedDiagram : J ⥤ C where
  obj := G.obj
  map {x y} f := if S x ∧ ¬ S y then G.map f ≫ η y else G.map f
  map_id x := by rw [if_neg fun h ↦ h.2 h.1, G.map_id]
  map_comp {x y z} f g := by
    by_cases h : S x ∧ ¬ S z
    · rw [if_pos h, G.map_comp, Category.assoc]
      by_cases hy : S y
      · rw [if_neg fun h' ↦ h'.2 hy, if_pos (show S y ∧ ¬ S z from ⟨hy, h.2⟩)]
      · rw [if_pos (show S x ∧ ¬ S y from ⟨h.1, hy⟩), if_neg fun h' ↦ hy h'.1, hη f g h.1 hy]
        simp
    · rw [if_neg h, G.map_comp, if_neg fun h' ↦ h ⟨h'.1, fun hz ↦ h'.2 (hS g hz)⟩,
        if_neg fun h' ↦ h ⟨hS f h'.1, h'.2⟩]

/-- An arrow that leaves the part is twisted. -/
theorem twistedDiagram_map_of_leaves {x y : J} (f : x ⟶ y) (hx : S x) (hy : ¬ S y) :
    (twistedDiagram G S η hS hη).map f = G.map f ≫ η y :=
  if_pos ⟨hx, hy⟩

/-- Other arrows are not twisted. -/
theorem twistedDiagram_map_of_not {x y : J} (f : x ⟶ y) (h : ¬ (S x ∧ ¬ S y)) :
    (twistedDiagram G S η hS hη).map f = G.map f :=
  if_neg h

/-- A transformation out of a diagram that absorbs the twist is one out of the twisted diagram. -/
theorem twistedDiagram_naturality {A : J ⥤ C} (ρ : G ⟶ A) (hρ : ∀ y, η y ≫ ρ.app y = ρ.app y)
    {x y : J} (f : x ⟶ y) :
    (twistedDiagram G S η hS hη).map f ≫ ρ.app y = ρ.app x ≫ A.map f := by
  by_cases h : S x ∧ ¬ S y
  · exact (congrArg (· ≫ ρ.app y) (twistedDiagram_map_of_leaves G S η hS hη f h.1 h.2)).trans
      ((Category.assoc _ _ _).trans ((congrArg (G.map f ≫ ·) (hρ y)).trans (ρ.naturality f)))
  · exact (congrArg (· ≫ ρ.app y) (twistedDiagram_map_of_not G S η hS hη f h)).trans
      (ρ.naturality f)

end Twist

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- A map of torsors as one over a named map of algebras. -/
def homOfBase {a b : LocallyTrivialTorsor k H} (f : a ⟶ b) {ψ : a.base →ₐ[k] b.base}
    (h : f.base.hom = ψ) : AffineTorsor.Hom ψ a.torsor b.torsor :=
  ⟨f.map.toAlgHom, f.map.isEquivariant, fun x ↦ h ▸ f.map.map_algebraMap x⟩

/-- **Maps of torsors over one algebra lift along thickenings.** -/
theorem exists_hom_of_smooth [Algebra.Smooth k H] {u t₀ : LocallyTrivialTorsor k H}
    {T : AffineTorsor k H u.base} {hT : T.IsLocallyTrivial}
    (r : (⟨u.base, T, hT⟩ : LocallyTrivialTorsor k H) ⟶ t₀) (r' : u ⟶ t₀)
    (hb : r.base = r'.base) (hs : Function.Surjective r'.base.hom)
    (hn : IsNilpotent (RingHom.ker r'.base.hom.toRingHom)) :
    ∃ a : u ⟶ (⟨u.base, T, hT⟩ : LocallyTrivialTorsor k H), a.base = 𝟙 _ ∧ a ≫ r = r' := by
  obtain ⟨a, ha⟩ := AffineTorsor.Hom.exists_lift_of_smooth hs hn
    (homOfBase r (congrArg CommAlgCat.Hom.hom hb)) r'.map
  exact ⟨⟨𝟙 _, a⟩, rfl,
    LocallyTrivialTorsor.Hom.ext ((Category.id_comp _).trans hb) ha⟩

/-- **Normalising a second arrow**: it is the first followed by an automorphism of the target
that is the identity after the retraction and over the reductions, after one of the source. -/
theorem exists_normalised_endomorphism {o d U o₀ d₀ U₀ : LocallyTrivialTorsor k H} (e : o ⟶ d)
    (e₀ : o₀ ⟶ d₀) (ρo : o ⟶ o₀) (ρd : d ⟶ d₀) (hρ : e ≫ ρd = ρo ≫ e₀) (Q : d ⟶ U)
    (Q₀ : d₀ ⟶ U₀) (p : U ⟶ U₀) (hQ : Q ≫ p = ρd ≫ Q₀) (ψ : o ⟶ d) (hψb : ψ.base = e.base)
    (hψ : ψ ≫ ρd = e ≫ ρd) [IsIso (e ≫ Q).base] [IsIso (e₀ ≫ Q₀).base] :
    ∃ (c : o ⟶ o) (γ : d ⟶ d), c.base = 𝟙 _ ∧ γ.base = 𝟙 _ ∧ c ≫ ρo = ρo ∧ γ ≫ Q = Q ∧
      γ ≫ ρd = ρd ∧ e ≫ γ = c ≫ ψ := by
  have hb : (ψ ≫ Q).base = (e ≫ Q).base := congrArg (· ≫ Q.base) hψb
  have : IsIso (ψ ≫ Q).base := by rwa [hb]
  have := isIso_of_isIso_base (ψ ≫ Q)
  have := isIso_of_isIso_base (e ≫ Q)
  have := isIso_of_isIso_base (e₀ ≫ Q₀)
  let c : o ⟶ o := (e ≫ Q) ≫ CategoryTheory.inv (ψ ≫ Q)
  have hc : c ≫ ψ ≫ Q = e ≫ Q := by simp [c]
  have hcb : c.base = 𝟙 _ := by
    refine (cancel_mono (ψ ≫ Q).base).1 ?_
    exact (congrArg LocallyTrivialTorsor.Hom.base hc).trans
      (hb.symm.trans (Category.id_comp _).symm)
  have hcρ : c ≫ ρo = ρo := by
    refine (cancel_mono (e₀ ≫ Q₀)).1 ?_
    have key : ρo ≫ e₀ ≫ Q₀ = ψ ≫ Q ≫ p := by
      rw [← reassoc_of% hρ, hQ, ← reassoc_of% hψ]
    rw [Category.assoc, key, reassoc_of% hc, hQ, ← reassoc_of% hψ]
  obtain ⟨γ, hγb, hγ⟩ := exists_hom_comp_eq e (c ≫ ψ) (𝟙 d.base) (by
    refine (Category.comp_id _).trans (Eq.trans ?_ (congrArg (· ≫ ψ.base) hcb).symm)
    exact hψb.symm.trans (Category.id_comp _).symm)
  refine ⟨c, γ, hcb, hγb, hcρ, hom_ext_of_comp e ?_ ?_, hom_ext_of_comp e ?_ ?_, hγ⟩
  · exact (congrArg (· ≫ Q.base) hγb).trans (Category.id_comp _)
  · rw [reassoc_of% hγ, hc]
  · exact (congrArg (· ≫ ρd.base) hγb).trans (Category.id_comp _)
  · rw [reassoc_of% hγ, hψ, hρ, reassoc_of% hcρ]

/-- A map of algebras with nilpotent kernel has one over a tensor factor. -/
theorem isNilpotent_ker_map {R R₀ A : Type u} [CommRing R] [Algebra k R] [CommRing R₀]
    [Algebra k R₀] [CommRing A] [Algebra k A] {π : R →ₐ[k] R₀} (hπ : Function.Surjective π)
    (hn : IsNilpotent (RingHom.ker π.toRingHom)) :
    IsNilpotent (RingHom.ker (Algebra.TensorProduct.map π (AlgHom.id k A)).toRingHom) := by
  obtain ⟨m, hm⟩ := hn
  refine ⟨m, ?_⟩
  have : RingHom.ker (Algebra.TensorProduct.map π (AlgHom.id k A)).toRingHom =
      (RingHom.ker π.toRingHom).map
        (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] A).toRingHom :=
    Algebra.TensorProduct.rTensor_ker π hπ
  rw [this, ← Ideal.map_pow, hm]
  exact Ideal.map_bot

end LanglandsSpectral

end
