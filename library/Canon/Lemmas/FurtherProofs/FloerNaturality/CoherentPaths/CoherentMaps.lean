/-
Coherent maps between families of coherent data, from morphisms at some data.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.CoherentFamily

/-!
# Coherent maps from morphisms at some data

Between two families of coherent data let there be morphisms for some of the data over every point.
If they correspond to each other under the isomorphisms over the point, and do not change along
suitable continuous data over every curve, then they are part of a coherent map.

## Main results

* `FurtherTheory.FloerNaturality.CoherentFamily.exists_isCoherentMap`: the coherent map.
-/

open CategoryTheory Filter Topology

namespace FurtherTheory.FloerNaturality.CoherentFamily

variable {M C : Type*} [Category C] {F G : CoherentFamily M C}

/-- Composites of equal morphisms are equal, when the objects are only equal. -/
theorem sigma_comp_comp_eq {A B B' Z A₀ B₀ B₀' Z₀ : C} {e : A ≅ B} {φ : B ⟶ B'} {g : B' ≅ Z}
    {e₀ : A₀ ≅ B₀} {φ₀ : B₀ ⟶ B₀'} {g₀ : B₀' ≅ Z₀}
    (he : (⟨(A, B), e⟩ : Σ Z : C × C, Z.1 ≅ Z.2) = ⟨(A₀, B₀), e₀⟩)
    (hφ : (⟨(B, B'), φ⟩ : Σ Z : C × C, Z.1 ⟶ Z.2) = ⟨(B₀, B₀'), φ₀⟩)
    (hg : (⟨(B', Z), g⟩ : Σ Z : C × C, Z.1 ≅ Z.2) = ⟨(B₀', Z₀), g₀⟩) :
    (⟨(A, Z), e.hom ≫ φ ≫ g.hom⟩ : Σ Z : C × C, Z.1 ⟶ Z.2) =
      ⟨(A₀, Z₀), e₀.hom ≫ φ₀ ≫ g₀.hom⟩ := by
  obtain ⟨h, he⟩ := Sigma.mk.inj he
  obtain ⟨h', hφ⟩ := Sigma.mk.inj hφ
  obtain ⟨h'', hg⟩ := Sigma.mk.inj hg
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  obtain rfl : B' = B₀' := congrArg Prod.snd h'
  obtain rfl : Z = Z₀ := congrArg Prod.snd h''
  rw [eq_of_heq he, eq_of_heq hφ, eq_of_heq hg]

/-- The isomorphism of a datum with itself is the identity. -/
theorem iso_self (F : CoherentFamily M C) {Z : M} (r : F.Datum Z) : F.iso r r = Iso.refl _ :=
  Iso.ext (by simpa using congrArg (fun e => (F.iso r r).inv ≫ e.hom) (F.iso_trans r r r))

/-- **Coherent maps from morphisms at some data.** -/
theorem exists_isCoherentMap
    (R : ∀ Z (r : F.Datum Z) (q : G.Datum Z), (F.obj r ⟶ G.obj q) → Prop)
    (hex : ∀ Z, ∃ r q φ, R Z r q φ)
    (huniq : ∀ Z (r r' : F.Datum Z) (q q' : G.Datum Z) φ φ', R Z r q φ → R Z r' q' φ' →
      (F.iso r r').hom ≫ φ' = φ ≫ (G.iso q q').hom)
    (hloc : ∀ (c : ℝ → M) (r : ∀ t, F.Datum (c t)) (q : ∀ t, G.Datum (c t)), F.IsContinuous c r →
      G.IsContinuous c q → ∃ (r' : ∀ t, F.Datum (c t)) (q' : ∀ t, G.Datum (c t)),
        F.IsContinuous c r' ∧ G.IsContinuous c q' ∧ ∃ φ₀, R (c 0) (r' 0) (q' 0) φ₀ ∧
          ∀ᶠ t in 𝓝 0, ∃ φ, R (c t) (r' t) (q' t) φ ∧
            (⟨(F.obj (r' t), G.obj (q' t)), φ⟩ : Σ Z : C × C, Z.1 ⟶ Z.2) =
              ⟨(F.obj (r' 0), G.obj (q' 0)), φ₀⟩) :
    ∃ f, F.IsCoherentMap G f ∧ ∀ Z r q φ, R Z r q φ → f Z r q = φ := by
  choose r₀ q₀ φ₀ h₀ using hex
  set f : ∀ Z (r : F.Datum Z) (q : G.Datum Z), F.obj r ⟶ G.obj q := fun Z r q =>
    (F.iso r (r₀ Z)).hom ≫ φ₀ Z ≫ (G.iso (q₀ Z) q).hom with hf
  have hcomp : ∀ Z (r r' : F.Datum Z) (q q' : G.Datum Z),
      (F.iso r r').hom ≫ f Z r' q' ≫ (G.iso q' q).hom = f Z r q := fun Z r r' q q' => by
    simp only [hf, Category.assoc]
    rw [← Iso.trans_hom, G.iso_trans, ← Category.assoc, ← Iso.trans_hom, F.iso_trans]
  have key : ∀ Z r q φ, R Z r q φ → f Z r q = φ := fun Z r q φ h => by
    simp only [hf]
    rw [← Category.assoc, huniq Z r (r₀ Z) q (q₀ Z) φ (φ₀ Z) h (h₀ Z), Category.assoc,
      ← Iso.trans_hom, G.iso_trans, G.iso_self, Iso.refl_hom, Category.comp_id]
  refine ⟨f, ⟨fun Z r r' q => ?_, fun Z r q q' => ?_, fun {c r q} hr hq => ?_⟩, key⟩
  · simpa [iso_self] using hcomp Z r r' q q
  · simpa [iso_self] using hcomp Z r r q' q
  · obtain ⟨r', q', hr', hq', φ₀', h₀', h⟩ := hloc c r q hr hq
    filter_upwards [F.eventually_iso_eq hr hr', G.eventually_iso_eq hq' hq, h]
      with t h1 h2 ⟨φ, hφ, e⟩
    rw [← hcomp (c t) (r t) (r' t) (q t) (q' t), ← hcomp (c 0) (r 0) (r' 0) (q 0) (q' 0),
      key _ _ _ _ hφ, key _ _ _ _ h₀']
    exact sigma_comp_comp_eq h1 e h2

end FurtherTheory.FloerNaturality.CoherentFamily
