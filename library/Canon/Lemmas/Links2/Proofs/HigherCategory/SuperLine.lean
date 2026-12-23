/-
The even and odd lines: the symmetric monoidal category of the proofs and the official one.
-/
import Canon.Lemmas.HigherCat.HoCatLine
import Canon.Lemmas.Links2.Proofs.GammaSpace.SumExchange
import Canon.Lemmas.Links2.SuperLine.Exchange

/-!
# Graded lines

The lines of the proofs are the objects of a homotopy category: each has a degree, even or odd, and
the morphisms are automorphisms with a sign.  The official ones are the graded lines over the
integers, `Published2.SuperLine ℤ`.  The two categories are equivalent as symmetric monoidal
categories, with the sign of Koszul in both exchanges.

The chains of isomorphisms of the proofs are the nerve of the two lines `ℤ`, even and odd, and every
graded line over the integers is isomorphic to one of these.  The proofs make the nerve a simplicial
commutative monoid by the tensor product of chains, and so lose the sign; there the sign is part of
the exchange alone.  The official Γ-space `Published2.SuperLine.chains ℤ` keeps it, and so the two
Γ-spaces are different: no zigzag of weak equivalences connects them.

## Main definitions and results

* `Published2.Links.HigherCategory.lineFunctor`: the equivalence, with its symmetric monoidal
  structure `Published2.Links.HigherCategory.lineFunctorBraided`.
* `Published2.Links.HigherCategory.lineChainsIso`: the simplicial set of the proofs is the nerve of
  the two lines; `Published2.Links.HigherCategory.chain_add`: the sum is the tensor product.
* `Published2.Links.HigherCategory.not_eqvGen_lineChains`: the two Γ-spaces are not equivalent.
-/

universe u

namespace Published2.Links.HigherCategory

open CategoryTheory MonoidalCategory HigherCat SuperLine TensorProduct

/-- The sign with a given exponent. -/
private def sgn (s : ZMod 2) : ℤˣ := (-1) ^ s

private theorem sgn_zero : sgn 0 = 1 := rfl

private theorem sgn_add (s t : ZMod 2) : sgn (s + t) = sgn s * sgn t := uzpow_add _ _ _

private theorem sgn_bijective : Function.Bijective sgn := by decide

section Generators

variable {R : Type u} [CommRing R]

/-- The element `x` generates the line. -/
def Generates {L : SuperLine R} (x : L.line) : Prop := Submodule.span R {x} = ⊤

/-- An isomorphism of lines is determined by its value at a generator. -/
theorem Generates.hom_ext {L M : SuperLine R} {x : L.line} (hx : Generates x) {f g : L ⟶ M}
    (h : f.iso.hom.hom x = g.iso.hom.hom x) : f = g :=
  Hom.ext (Iso.ext (ModuleCat.hom_ext (LinearMap.ext_on hx fun _ hy => hy ▸ h)))

/-- The unit of the ring generates the ring. -/
theorem generates_one {d : ZMod 2} : Generates (L := ofDegree R d) (1 : R) :=
  Ideal.span_singleton_one

/-- The tensor product of two generators is a generator. -/
theorem Generates.tmul {L M : SuperLine R} {x : L.line} {y : M.line} (hx : Generates x)
    (hy : Generates y) : Generates (L := L ⊗ M) (x ⊗ₜ[R] y) := by
  have h := Submodule.map₂_span_span R (TensorProduct.mk R L.line M.line) {x} {y}
  rw [hx, hy, TensorProduct.map₂_mk_top_top_eq_top, Set.image2_singleton] at h
  exact h.symm

end Generators

section Signs

variable {d e : ZMod 2}

/-- The isomorphism of lines given by a sign. -/
def signHom (h : d = e) (s : ℤˣ) : ofDegree ℤ d ⟶ ofDegree ℤ e :=
  ⟨h, (LinearEquiv.smulOfUnit s : ℤ ≃ₗ[ℤ] ℤ).toModuleIso⟩

/-- The isomorphisms of the lines `ℤ` are the two signs. -/
theorem signHom_bijective (h : d = e) : Function.Bijective (signHom h) := by
  subst h
  refine ⟨fun s t hst => Units.ext ?_, fun f => ?_⟩
  · have h : (s * 1 : ℤ) = t * 1 :=
      congrArg (fun f : ofDegree ℤ d ⟶ ofDegree ℤ d => f.iso.hom.hom (1 : ℤ)) hst
    simpa using h
  · obtain ⟨a, ha, -⟩ := existsUnique_unit _ f
    exact ⟨a, generates_one.hom_ext (ha (1 : ℤ)).symm⟩

/-- The sign `1` is the identity. -/
theorem signHom_one (h : d = d) : signHom h 1 = 𝟙 _ :=
  generates_one.hom_ext (one_mul (1 : ℤ))

/-- The composite of two signs is their product. -/
theorem signHom_comp {f : ZMod 2} (h : d = e) (h' : e = f) (s t : ℤˣ) :
    signHom h s ≫ signHom h' t = signHom (h.trans h') (s * t) :=
  generates_one.hom_ext <| by
    change (t * (s * 1) : ℤ) = (s * t : ℤˣ) * 1
    push_cast
    ring

variable (d e) in
/-- The tensor product of two lines `ℤ`. -/
def signTensor : ofDegree ℤ d ⊗ ofDegree ℤ e ≅ ofDegree ℤ (d + e) :=
  (Groupoid.isoEquivHom _ _).symm ⟨rfl, λ_ (𝟙_ (ModuleCat ℤ))⟩

end Signs

/-- The functor from the lines of the proofs to the official ones, which keeps degrees and signs. -/
noncomputable def lineFunctor : hoCat (lineGamma.obj (1 : ℕ)) ⥤ SuperLine ℤ where
  obj p := ofDegree ℤ (lineDeg p)
  map f := signHom (congrArg lineDeg (eq_of_lineHom f)) (sgn (lineSgn 0 f))
  map_id p := by rw [lineSgn_id, sgn_zero, signHom_one]
  map_comp f g := by rw [lineSgn_comp, sgn_add, signHom_comp]

/-- A line is determined by its degree. -/
private theorem eq_of_lineDeg {p q : hoCat (lineGamma.obj (1 : ℕ))} (h : lineDeg p = lineDeg q) :
    p = q :=
  congrArg lineObj (a₁ := lineEl p) (a₂ := lineEl q) (lineTuples_vertex_ext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact h)

instance : lineFunctor.Faithful where
  map_injective h := lineHom_ext (sgn_bijective.1 ((signHom_bijective _).1 h))

instance : lineFunctor.Full where
  map_surjective {p q} f := by
    obtain rfl := eq_of_lineDeg f.degree_eq
    obtain ⟨t, rfl⟩ := (signHom_bijective rfl).2 f
    obtain ⟨s, rfl⟩ := sgn_bijective.2 t
    exact ⟨lineLoop p s, congrArg (fun s => signHom rfl (sgn s)) (lineSgn_lineLoop p s)⟩

instance : lineFunctor.EssSurj where
  mem_essImage L := ⟨lineObj fun _ => (L.degree, 0), (nonempty_iso_ofDegree L).map Iso.symm⟩

/-- The functor from the lines of the proofs to the official ones is an equivalence. -/
instance : lineFunctor.IsEquivalence where

attribute [local instance] lineMonoidal lineSuperSymmetric

/-- The equivalence respects the tensor product of lines. -/
noncomputable instance lineFunctorMonoidal : lineFunctor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun p q => signTensor (lineDeg p) (lineDeg q)
      μIso_hom_natural_left := fun f p => (generates_one.tmul generates_one).hom_ext <| by
        change (sgn (lineSgn 0 f) * 1 * 1 : ℤ) = sgn (lineSgn 0 (f ▷ p)) * (1 * 1)
        rw [lineSgn_whiskerRight, mul_assoc]
      μIso_hom_natural_right := fun p f => (generates_one.tmul generates_one).hom_ext <| by
        change (1 * (sgn (lineSgn 0 f) * 1) : ℤ) = sgn (lineSgn 0 (p ◁ f)) * (1 * 1)
        rw [lineSgn_whiskerLeft, one_mul, one_mul]
      associativity := fun p q r =>
        ((generates_one.tmul generates_one).tmul generates_one).hom_ext <| by
          change (sgn (lineSgn 0 (α_ p q r).hom) * (1 * 1 * 1) : ℤ) = 1 * (1 * 1)
          rw [lineSgn_associator_hom]
          rfl
      left_unitality := fun p => (generates_one.tmul generates_one).hom_ext <| by
        change (1 * 1 : ℤ) = sgn (lineSgn 0 (λ_ p).hom) * (1 * 1)
        rw [lineSgn_leftUnitor_hom]
        rfl
      right_unitality := fun p => (generates_one.tmul generates_one).hom_ext <| by
        change (1 * 1 : ℤ) = sgn (lineSgn 0 (ρ_ p).hom) * (1 * 1)
        rw [lineSgn_rightUnitor_hom]
        rfl }

/-- The equivalence respects the exchange of two lines, with its sign. -/
noncomputable instance lineFunctorBraided : lineFunctor.Braided where
  braided p q := (generates_one.tmul generates_one).hom_ext <| by
    change (sgn (lineSgn 0 (lineSuperBraiding p q).hom) * (1 * 1) : ℤ) =
      (λ_ (𝟙_ (ModuleCat ℤ))).hom.hom
        ((sgn (lineDeg p * lineDeg q) : ℤ) • ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)))
    rw [lineSgn_lineSuperBraiding_hom, map_zsmul]
    rfl

/-! ### Chains of isomorphisms -/

/-- The two lines `ℤ`, even and odd, with the isomorphisms of graded lines. -/
abbrev TwoLines : Type := InducedCategory (SuperLine ℤ) (ofDegree ℤ)

/-- Every graded line over the integers is isomorphic to one of the two. -/
theorem isEquivalence_inducedFunctor :
    (inducedFunctor (ofDegree ℤ) : TwoLines ⥤ SuperLine ℤ).IsEquivalence where
  full := (fullyFaithfulInducedFunctor _).full
  faithful := (fullyFaithfulInducedFunctor _).faithful
  essSurj := ⟨fun L => ⟨L.degree, (nonempty_iso_ofDegree L).map Iso.symm⟩⟩

/-- The sign of an isomorphism. -/
private noncomputable def factor {d e : TwoLines} (f : d ⟶ e) : ℤˣ :=
  (Equiv.ofBijective _ (signHom_bijective f.hom.degree_eq)).symm f.hom

private theorem signHom_factor {d e : TwoLines} (f : d ⟶ e) :
    signHom f.hom.degree_eq (factor f) = f.hom :=
  (Equiv.ofBijective _ (signHom_bijective f.hom.degree_eq)).apply_symm_apply f.hom

private theorem factor_eq_iff {d e : TwoLines} {f : d ⟶ e} {s : ℤˣ} :
    factor f = s ↔ f.hom = signHom f.hom.degree_eq s :=
  (Equiv.ofBijective _ (signHom_bijective f.hom.degree_eq)).symm_apply_eq

private theorem factor_comp {d e k : TwoLines} (f : d ⟶ e) (g : e ⟶ k) :
    factor (f ≫ g) = factor f * factor g :=
  factor_eq_iff.2 <| by
    rw [← signHom_comp f.hom.degree_eq g.hom.degree_eq, signHom_factor, signHom_factor]
    rfl

private theorem hom_ext_factor {d e : TwoLines} {f g : d ⟶ e} (h : factor f = factor g) : f = g :=
  InducedCategory.hom_ext (by rw [← signHom_factor f, ← signHom_factor g, h])

private theorem factor_eqToHom {d e : TwoLines} (h : d = e) : factor (eqToHom h) = 1 := by
  subst h
  exact factor_eq_iff.2 (signHom_one rfl).symm

private theorem chain_ext {l : ℕ} {F G : ComposableArrows TwoLines l}
    (h₀ : ∀ i, F.obj i = G.obj i)
    (h₁ : ∀ {i j : Fin (l + 1)} (f : i ⟶ j), factor (F.map f) = factor (G.map f)) : F = G :=
  CategoryTheory.Functor.ext h₀ fun i j f => hom_ext_factor <| by
    rw [factor_comp, factor_comp, factor_eqToHom, factor_eqToHom, one_mul, mul_one, h₁]

/-- The chain of isomorphisms of a simplex of the proofs: all lines have the given degree, and the
isomorphisms have the given signs. -/
def chain {l : ℕ} (x : ZMod 2 × signCocycles l) : ComposableArrows TwoLines l where
  obj _ := x.1
  map {i j} _ := InducedCategory.homMk (signHom rfl (sgn (x.2.1 i j)))
  map_id i := InducedCategory.hom_ext <| (congrArg (fun s => signHom rfl (sgn s))
    (signCocycles.apply_self x.2 i)).trans (signHom_one rfl)
  map_comp {i j k} _ _ := InducedCategory.hom_ext <|
    (congrArg (signHom rfl) ((congrArg sgn (x.2.2 i j k).symm).trans (sgn_add _ _))).trans
      (signHom_comp rfl rfl _ _).symm

private theorem factor_chain {l : ℕ} (x : ZMod 2 × signCocycles l) {i j : Fin (l + 1)} (f : i ⟶ j) :
    factor ((chain x).map f) = sgn (x.2.1 i j) :=
  factor_eq_iff.2 rfl

private theorem chain_bijective (l : ℕ) : Function.Bijective (chain (l := l)) := by
  constructor
  · intro x y h
    have hd : x.1 = y.1 := congrArg (fun F : ComposableArrows TwoLines l => F.obj 0) h
    have hs : ∀ {i j : Fin (l + 1)}, i ≤ j → x.2.1 i j = y.2.1 i j := fun hij =>
      sgn_bijective.1 ((factor_chain x (homOfLE hij)).symm.trans ((congrArg
        (fun F : ComposableArrows TwoLines l => factor (F.map (homOfLE hij))) h).trans
          (factor_chain y (homOfLE hij))))
    refine Prod.ext hd (Subtype.ext (funext fun i => funext fun j => ?_))
    rcases le_total i j with hij | hij
    · exact hs hij
    · rw [← signCocycles.apply_symm, hs hij, signCocycles.apply_symm]
  · intro F
    choose c hc using fun i : Fin (l + 1) => sgn_bijective.2 (factor (F.map (homOfLE i.zero_le)))
    refine ⟨(F.obj 0, signCoboundary c), chain_ext (fun i =>
      (F.map (homOfLE i.zero_le)).hom.degree_eq) fun {i j} f => (factor_chain _ f).trans ?_⟩
    have h : factor (F.map (homOfLE j.zero_le)) =
        factor (F.map (homOfLE i.zero_le)) * factor (F.map f) :=
      (congrArg factor (F.map_comp (homOfLE i.zero_le) f)).trans (factor_comp _ _)
    change sgn (c i + c j) = _
    rw [sgn_add, hc, hc, h, ← mul_assoc, Int.units_mul_self, one_mul]

/-- The sum of two simplices of the proofs is the tensor product of the chains of isomorphisms. -/
theorem chain_add {l : ℕ} (x y : ZMod 2 × signCocycles l) {i j : Fin (l + 1)} (f : i ⟶ j) :
    (((chain x).map f).hom ⊗ₘ ((chain y).map f).hom) ≫ (signTensor x.1 y.1).hom =
      (signTensor x.1 y.1).hom ≫ ((chain (x + y)).map f).hom :=
  (generates_one.tmul generates_one).hom_ext <| by
    change (sgn (x.2.1 i j) * 1 * (sgn (y.2.1 i j) * 1) : ℤ) =
      sgn (x.2.1 i j + y.2.1 i j) * (1 * 1)
    rw [sgn_add]
    push_cast
    ring

/-- The simplicial set of the proofs is the nerve of the two lines. -/
noncomputable def lineChainsIso : lineChains ⋙ forget AddCommMonCat ≅ nerve TwoLines :=
  NatIso.ofComponents (F := lineChains ⋙ forget AddCommMonCat) (G := nerve TwoLines)
    fun n => Equiv.toIso (.ofBijective chain (chain_bijective n.unop.len))

/-- **The Γ-space of graded lines is not that of a simplicial commutative monoid**, up to zigzags of
levelwise weak equivalences, if `1` and `-1` are different. -/
theorem not_eqvGen_gammaSpace {R : Type u} [CommRing R] (h : (-1 : R) ≠ 1)
    (A : SimplicialObject AddCommMonCat.{u + 1}) :
    ¬ Relation.EqvGen (fun X Y : SegalGamma ⥤ SSet.{u + 1} =>
      ∃ f : X ⟶ Y, ∀ m, IsWeakEquivalence (f.app m)) (chains R) (GammaMonoid.gammaSpace.obj A) :=
  fun H => by
    have h' := GammaSpace.braiding_self_of_hasTrivialExchange
      ((GammaSpace.hasTrivialExchange_iff_of_eqvGen H).2
        (GammaSpace.hasTrivialExchange_gammaSpace A)) (ofDegree R 1)
    exact absurd (((braiding_self_eq_id_iff _).1 h').resolve_right h)
      (by decide : (1 : ZMod 2) ≠ 0)

/-- **The two Γ-spaces of chains of isomorphisms are different**: that of the simplicial commutative
monoid of the proofs has no sign in its exchange, and no zigzag of levelwise weak equivalences
connects it with the official one. -/
theorem not_eqvGen_lineChains : ¬ Relation.EqvGen (fun X Y : SegalGamma ⥤ SSet.{1} =>
    ∃ f : X ⟶ Y, ∀ m, IsWeakEquivalence (f.app m)) (chains ℤ)
      (GammaMonoid.gammaSpace.obj (lineChains ⋙ AddCommMonCat.uliftFunctor.{1})) :=
  not_eqvGen_gammaSpace (by decide) _

end Published2.Links.HigherCategory
